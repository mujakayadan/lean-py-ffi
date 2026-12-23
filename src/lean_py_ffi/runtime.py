"""Runtime loader and boundary contract enforcement for verified Lean 4 extensions."""

from __future__ import annotations

import ast
import ctypes
import math
import operator
import os
import sys
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Any

from lean_py_ffi.manifest import ExportSpec, FfiType, validate_precondition_expr

_INT64_MIN = -(1 << 63)
_INT64_MAX = (1 << 63) - 1
_UINT64_MAX = (1 << 64) - 1


class VerificationError(RuntimeError):
    """Raised when a Lean 4 proof audit, axiom check, or native init fails."""


class PreconditionError(ValueError):
    """Raised when untrusted Python arguments violate a verified boundary contract."""


class LeanExceptError(RuntimeError):
    """Raised when a Lean 4 function returning `Except String α` returns `Except.error`."""


_BIN_OPS: dict[type[ast.operator], Callable[[Any, Any], Any]] = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.FloorDiv: operator.floordiv,
    ast.Mod: operator.mod,
    ast.Pow: operator.pow,
}

_UNARY_OPS: dict[type[ast.unaryop], Callable[[Any], Any]] = {
    ast.UAdd: operator.pos,
    ast.USub: operator.neg,
    ast.Not: operator.not_,
}

_CMP_OPS: dict[type[ast.cmpop], Callable[[Any, Any], bool]] = {
    ast.Eq: operator.eq,
    ast.NotEq: operator.ne,
    ast.Lt: operator.lt,
    ast.LtE: operator.le,
    ast.Gt: operator.gt,
    ast.GtE: operator.ge,
    ast.Is: operator.is_,
    ast.IsNot: operator.is_not,
}

_SAFE_FUNCS: dict[str, Callable[..., Any]] = {
    "len": len,
    "abs": abs,
    "min": min,
    "max": max,
}


def _eval_node(node: ast.AST, env: dict[str, Any]) -> Any:
    if isinstance(node, ast.Expression):
        return _eval_node(node.body, env)
    if isinstance(node, ast.Constant):
        return node.value
    if isinstance(node, ast.Name):
        if node.id in env:
            return env[node.id]
        raise PreconditionError(f"Unknown variable in precondition: {node.id}")
    if isinstance(node, ast.UnaryOp):
        return _UNARY_OPS[type(node.op)](_eval_node(node.operand, env))
    if isinstance(node, ast.BinOp):
        return _BIN_OPS[type(node.op)](_eval_node(node.left, env), _eval_node(node.right, env))
    if isinstance(node, ast.BoolOp):
        if isinstance(node.op, ast.And):
            return all(bool(_eval_node(v, env)) for v in node.values)
        if isinstance(node.op, ast.Or):
            return any(bool(_eval_node(v, env)) for v in node.values)
    if isinstance(node, ast.Compare):
        left = _eval_node(node.left, env)
        for op, comparator in zip(node.ops, node.comparators, strict=True):
            right = _eval_node(comparator, env)
            if not _CMP_OPS[type(op)](left, right):
                return False
            left = right
        return True
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        fn = _SAFE_FUNCS.get(node.func.id)
        if fn is None:
            raise PreconditionError(f"Disallowed call in precondition: {node.func.id}")
        args = [_eval_node(arg, env) for arg in node.args]
        return fn(*args)
    raise PreconditionError(f"Unsupported precondition AST node: {type(node).__name__}")


def eval_precondition(expr: str, env: dict[str, Any]) -> bool:
    """Evaluate a validated precondition expression without using Python's eval()."""
    validate_precondition_expr(expr, frozenset(env.keys()))
    tree = ast.parse(expr, mode="eval")
    return bool(_eval_node(tree, env))


def _check_int64(name: str, value: Any) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise PreconditionError(
            f"Parameter '{name}' must be int (not bool), got {type(value).__name__}"
        )
    if value < _INT64_MIN or value > _INT64_MAX:
        raise PreconditionError(
            f"Parameter '{name}'={value} out of int64 range [{_INT64_MIN}, {_INT64_MAX}]"
        )
    return value


def _check_uint64(name: str, value: Any) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise PreconditionError(
            f"Parameter '{name}' must be int (not bool), got {type(value).__name__}"
        )
    if value < 0 or value > _UINT64_MAX:
        raise PreconditionError(
            f"Parameter '{name}'={value} out of uint64 range [0, {_UINT64_MAX}]"
        )
    return value


def _dummy_c_args(ffi_type: FfiType) -> list[Any]:
    """Return placeholder C arguments used when passing `None` for an `option[T]`."""
    if ffi_type.kind in ("int64", "uint64", "bool"):
        return [0]
    if ffi_type.kind == "float64":
        return [0.0]
    if ffi_type.kind == "str":
        return [b""]
    if ffi_type.kind in ("bytes", "array"):
        return [None, 0]
    raise PreconditionError(f"Unsupported option inner type: {ffi_type!r}")


def _check_arg(name: str, value: Any, ffi_type: FfiType) -> list[Any]:
    """Validate a Python argument and marshal it into one or more C ABI arguments."""
    if ffi_type.kind == "int64":
        return [_check_int64(name, value)]
    if ffi_type.kind == "uint64":
        return [_check_uint64(name, value)]
    if ffi_type.kind == "bool":
        if not isinstance(value, bool):
            raise PreconditionError(
                f"Parameter '{name}' must be bool, got {type(value).__name__}"
            )
        return [1 if value else 0]
    if ffi_type.kind == "float64":
        if isinstance(value, bool) or not isinstance(value, (int, float)):
            raise PreconditionError(
                f"Parameter '{name}' must be float, got {type(value).__name__}"
            )
        fval = float(value)
        if math.isnan(fval) or math.isinf(fval):
            raise PreconditionError(f"Parameter '{name}' must be finite float, got {fval}")
        return [fval]
    if ffi_type.kind == "str":
        if not isinstance(value, str):
            raise PreconditionError(
                f"Parameter '{name}' must be str, got {type(value).__name__}"
            )
        encoded = value.encode("utf-8")
        if b"\x00" in encoded:
            raise PreconditionError(f"Parameter '{name}' must not contain NUL bytes")
        return [encoded]
    if ffi_type.kind == "bytes":
        if not isinstance(value, (bytes, bytearray)):
            raise PreconditionError(
                f"Parameter '{name}' must be bytes, got {type(value).__name__}"
            )
        n = len(value)
        if n == 0:
            return [None, 0]
        buf = (ctypes.c_uint8 * n).from_buffer_copy(value)
        return [buf, n]
    if ffi_type.kind == "array" and ffi_type.inner is not None:
        if isinstance(value, (str, bytes, bytearray)) or not isinstance(value, Sequence):
            raise PreconditionError(
                f"Parameter '{name}' must be a sequence of ints, got {type(value).__name__}"
            )
        n = len(value)
        if ffi_type.inner.kind == "int64":
            checked = [_check_int64(f"{name}[{i}]", item) for i, item in enumerate(value)]
            if n == 0:
                return [None, 0]
            return [(ctypes.c_int64 * n)(*checked), n]
        checked = [_check_uint64(f"{name}[{i}]", item) for i, item in enumerate(value)]
        if n == 0:
            return [None, 0]
        return [(ctypes.c_uint64 * n)(*checked), n]
    if ffi_type.kind == "option" and ffi_type.inner is not None:
        if value is None:
            return [0, *_dummy_c_args(ffi_type.inner)]
        return [1, *_check_arg(name, value, ffi_type.inner)]
    raise PreconditionError(f"Unsupported FFI type: {ffi_type!r}")


def _ctypes_arg_types(ffi_type: FfiType) -> list[Any]:
    if ffi_type.kind == "int64":
        return [ctypes.c_int64]
    if ffi_type.kind == "uint64":
        return [ctypes.c_uint64]
    if ffi_type.kind == "bool":
        return [ctypes.c_uint8]
    if ffi_type.kind == "float64":
        return [ctypes.c_double]
    if ffi_type.kind == "str":
        return [ctypes.c_char_p]
    if ffi_type.kind == "bytes":
        return [ctypes.POINTER(ctypes.c_uint8), ctypes.c_uint64]
    if ffi_type.kind == "array" and ffi_type.inner is not None:
        elem_ct = ctypes.c_int64 if ffi_type.inner.kind == "int64" else ctypes.c_uint64
        return [ctypes.POINTER(elem_ct), ctypes.c_uint64]
    if ffi_type.kind == "option" and ffi_type.inner is not None:
        return [ctypes.c_uint8, *_ctypes_arg_types(ffi_type.inner)]
    raise PreconditionError(f"Unsupported FFI parameter type: {ffi_type!r}")


def _ctypes_ret_type(ffi_type: FfiType) -> Any:
    if ffi_type.kind == "int64":
        return ctypes.c_int64
    if ffi_type.kind == "uint64":
        return ctypes.c_uint64
    if ffi_type.kind == "bool":
        return ctypes.c_uint8
    if ffi_type.kind == "float64":
        return ctypes.c_double
    return ctypes.c_void_p


def _preload_posix_lean_runtime(dll_dirs: tuple[Path, ...]) -> list[ctypes.CDLL]:
    """Preload Lean's shared runtime with RTLD_GLOBAL on POSIX so dlopen resolves libleanshared."""
    ext = ".dylib" if sys.platform == "darwin" else ".so"
    names = (f"libleanshared_1{ext}", f"libleanshared{ext}")
    loaded: list[ctypes.CDLL] = []
    seen: set[str] = set()
    for name in names:
        for directory in dll_dirs:
            candidate = directory / name
            if candidate.is_file() and name not in seen:
                loaded.append(ctypes.CDLL(str(candidate), mode=ctypes.RTLD_GLOBAL))
                seen.add(name)
                break
    return loaded


class VerifiedLibrary:
    """Loaded native Lean 4 shared library with boundary contract enforcement."""

    def __init__(
        self,
        lib_path: Path,
        exports: tuple[ExportSpec, ...],
        dll_dirs: tuple[Path, ...] = (),
    ) -> None:
        self.lib_path = lib_path.resolve()
        if not self.lib_path.is_file():
            raise FileNotFoundError(f"Shared library not found: {self.lib_path}")

        self._dll_handles: list[Any] = []
        self._preloaded_libs: list[ctypes.CDLL] = []
        if sys.platform == "win32":
            for directory in (self.lib_path.parent, *dll_dirs):
                if directory.is_dir():
                    self._dll_handles.append(os.add_dll_directory(str(directory)))
        else:
            self._preloaded_libs = _preload_posix_lean_runtime((self.lib_path.parent, *dll_dirs))

        self._cdll = ctypes.CDLL(str(self.lib_path))

        init_fn = self._cdll.lean_py_ffi_init
        init_fn.argtypes = []
        init_fn.restype = ctypes.c_int32
        rc = init_fn()
        if rc != 0:
            raise VerificationError(
                f"Lean runtime initialization failed with error code {rc} for {self.lib_path}"
            )

        self._str_cstr = self._cdll.lean_py_ffi_str_cstr
        self._str_cstr.argtypes = [ctypes.c_void_p]
        self._str_cstr.restype = ctypes.c_void_p

        self._str_byte_size = self._cdll.lean_py_ffi_str_byte_size
        self._str_byte_size.argtypes = [ctypes.c_void_p]
        self._str_byte_size.restype = ctypes.c_uint64

        self._bytes_cptr = self._cdll.lean_py_ffi_bytes_cptr
        self._bytes_cptr.argtypes = [ctypes.c_void_p]
        self._bytes_cptr.restype = ctypes.c_void_p

        self._bytes_size = self._cdll.lean_py_ffi_bytes_size
        self._bytes_size.argtypes = [ctypes.c_void_p]
        self._bytes_size.restype = ctypes.c_uint64

        self._array_size = self._cdll.lean_py_ffi_array_size
        self._array_size.argtypes = [ctypes.c_void_p]
        self._array_size.restype = ctypes.c_uint64

        self._array_copy_i64 = self._cdll.lean_py_ffi_array_copy_i64
        self._array_copy_i64.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_int64)]
        self._array_copy_i64.restype = None

        self._array_copy_u64 = self._cdll.lean_py_ffi_array_copy_u64
        self._array_copy_u64.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint64)]
        self._array_copy_u64.restype = None

        self._obj_tag = self._cdll.lean_py_ffi_obj_tag
        self._obj_tag.argtypes = [ctypes.c_void_p]
        self._obj_tag.restype = ctypes.c_uint32

        self._ctor_get = self._cdll.lean_py_ffi_ctor_get
        self._ctor_get.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
        self._ctor_get.restype = ctypes.c_void_p

        self._unbox_i64 = self._cdll.lean_py_ffi_unbox_i64
        self._unbox_i64.argtypes = [ctypes.c_void_p]
        self._unbox_i64.restype = ctypes.c_int64

        self._unbox_u64 = self._cdll.lean_py_ffi_unbox_u64
        self._unbox_u64.argtypes = [ctypes.c_void_p]
        self._unbox_u64.restype = ctypes.c_uint64

        self._unbox_bool = self._cdll.lean_py_ffi_unbox_bool
        self._unbox_bool.argtypes = [ctypes.c_void_p]
        self._unbox_bool.restype = ctypes.c_uint8

        self._unbox_f64 = self._cdll.lean_py_ffi_unbox_f64
        self._unbox_f64.argtypes = [ctypes.c_void_p]
        self._unbox_f64.restype = ctypes.c_double

        self._dec_obj = self._cdll.lean_py_ffi_dec_obj
        self._dec_obj.argtypes = [ctypes.c_void_p]
        self._dec_obj.restype = None

        self._functions: dict[str, Callable[..., Any]] = {}
        for spec in exports:
            bound = self._bind_export(spec)
            self._functions[spec.name] = bound
            setattr(self, spec.name, bound)

    def _decode_borrowed_obj(self, obj: int, ffi_type: FfiType) -> Any:
        """Decode a borrowed `lean_object*` into a Python value without decrementing it."""
        if ffi_type.kind == "int64":
            return int(self._unbox_i64(obj))
        if ffi_type.kind == "uint64":
            return int(self._unbox_u64(obj))
        if ffi_type.kind == "bool":
            return bool(self._unbox_bool(obj))
        if ffi_type.kind == "float64":
            return float(self._unbox_f64(obj))
        if ffi_type.kind == "str":
            cstr_ptr = self._str_cstr(obj)
            nbytes = int(self._str_byte_size(obj))
            if nbytes == 0:
                return ""
            return ctypes.string_at(cstr_ptr, nbytes).decode("utf-8")
        if ffi_type.kind == "bytes":
            nbytes = int(self._bytes_size(obj))
            if nbytes == 0:
                return b""
            cptr = self._bytes_cptr(obj)
            return ctypes.string_at(cptr, nbytes)
        if ffi_type.kind == "array" and ffi_type.inner is not None:
            n = int(self._array_size(obj))
            if n == 0:
                return []
            if ffi_type.inner.kind == "int64":
                buf = (ctypes.c_int64 * n)()
                self._array_copy_i64(obj, buf)
                return list(buf)
            buf = (ctypes.c_uint64 * n)()
            self._array_copy_u64(obj, buf)
            return list(buf)
        raise VerificationError(f"Unsupported borrowed object decode type: {ffi_type!r}")

    def _decode_return(self, fn_name: str, result: Any, ffi_type: FfiType) -> Any:
        if ffi_type.kind == "bool":
            return bool(result)
        if ffi_type.is_scalar:
            return result
        if not result:
            raise VerificationError(f"{fn_name}() returned NULL Lean object")
        try:
            if ffi_type.kind == "option" and ffi_type.inner is not None:
                tag = int(self._obj_tag(result))
                if tag == 0:
                    return None
                inner_obj = self._ctor_get(result, 0)
                return self._decode_borrowed_obj(inner_obj, ffi_type.inner)
            if ffi_type.kind == "except" and ffi_type.inner is not None:
                tag = int(self._obj_tag(result))
                inner_obj = self._ctor_get(result, 0)
                if tag == 0:
                    err_msg = self._decode_borrowed_obj(inner_obj, FfiType(kind="str"))
                    raise LeanExceptError(err_msg)
                return self._decode_borrowed_obj(inner_obj, ffi_type.inner)
            return self._decode_borrowed_obj(result, ffi_type)
        finally:
            self._dec_obj(result)

    def _bind_export(self, spec: ExportSpec) -> Callable[..., Any]:
        shim_name = f"lean_py_ffi_call_{spec.name}"
        raw_fn = getattr(self._cdll, shim_name)
        argtypes: list[Any] = []
        for p in spec.params:
            argtypes.extend(_ctypes_arg_types(p.type))
        raw_fn.argtypes = argtypes
        raw_fn.restype = _ctypes_ret_type(spec.returns)

        compiled_requires = [
            (req, ast.parse(req, mode="eval")) for req in spec.requires
        ]

        def wrapper(*args: Any, **kwargs: Any) -> Any:
            if len(args) + len(kwargs) != len(spec.params):
                raise TypeError(
                    f"{spec.name}() takes {len(spec.params)} arguments "
                    f"({len(args) + len(kwargs)} given)"
                )
            env: dict[str, Any] = {}
            c_args: list[Any] = []
            for idx, param in enumerate(spec.params):
                if idx < len(args):
                    if param.name in kwargs:
                        raise TypeError(f"{spec.name}() got multiple values for '{param.name}'")
                    val = args[idx]
                elif param.name in kwargs:
                    val = kwargs[param.name]
                else:
                    raise TypeError(f"{spec.name}() missing required argument '{param.name}'")
                c_args.extend(_check_arg(param.name, val, param.type))
                env[param.name] = val

            for req_str, req_ast in compiled_requires:
                if not bool(_eval_node(req_ast, env)):
                    raise PreconditionError(
                        f"Precondition failed for {spec.name}(): {req_str!r} with {env}"
                    )

            result = raw_fn(*c_args)
            return self._decode_return(spec.name, result, spec.returns)

        wrapper.__name__ = spec.name
        return wrapper

    def close(self) -> None:
        for handle in self._dll_handles:
            handle.close()
        self._dll_handles.clear()


def discover_lean_dll_dirs(lean_toolchain: str | None = None) -> tuple[Path, ...]:
    """Locate Lean 4 runtime library directories at runtime without hardcoding host paths."""
    candidates: list[Path] = []
    sysroot = os.environ.get("LEAN_SYSROOT")
    if sysroot:
        candidates.append(Path(sysroot))
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    if lean_toolchain:
        tc_dir_name = lean_toolchain.strip().replace("/", "--").replace(":", "---")
        candidates.append(elan_home / "toolchains" / tc_dir_name)

    dirs: list[Path] = []
    for root in candidates:
        for sub in ("bin", "lib", "lib/lean"):
            p = root / sub
            if p.is_dir() and p not in dirs:
                dirs.append(p)
    return tuple(dirs)


def load_verified_library(
    lib_path: Path | str,
    exports: tuple[ExportSpec, ...],
    dll_dirs: tuple[Path, ...] = (),
) -> VerifiedLibrary:
    return VerifiedLibrary(Path(lib_path), exports, dll_dirs)
