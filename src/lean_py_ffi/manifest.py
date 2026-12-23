"""Manifest schema and strict boundary validation for lean-py-ffi."""

from __future__ import annotations

import ast
import re
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_LEAN_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*$")

DEFAULT_ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Quot.sound", "Classical.choice"}
)

_SCALAR_KINDS = frozenset({"int64", "uint64", "bool", "float64"})
_BASE_KINDS = _SCALAR_KINDS | frozenset({"str", "bytes"})
_ARRAY_ELEM_KINDS = frozenset({"int64", "uint64"})


@dataclass(frozen=True)
class FfiType:
    """Typed representation of a supported Lean 4 <-> Python FFI type."""

    kind: str
    inner: FfiType | None = None
    error: FfiType | None = None

    @classmethod
    def parse(cls, raw: str, *, allow_except: bool = True) -> FfiType:
        if not isinstance(raw, str):
            raise TypeError(f"FFI type must be a string, got {type(raw).__name__}")
        spec = raw.strip()
        if spec in _BASE_KINDS:
            return cls(kind=spec)

        if spec.startswith("array[") and spec.endswith("]"):
            elem_raw = spec[len("array[") : -1].strip()
            if elem_raw not in _ARRAY_ELEM_KINDS:
                raise ValueError(
                    f"Unsupported array element type {elem_raw!r}; "
                    f"supported: {sorted(_ARRAY_ELEM_KINDS)}"
                )
            return cls(kind="array", inner=cls(kind=elem_raw))

        if spec.startswith("option[") and spec.endswith("]"):
            inner_raw = spec[len("option[") : -1].strip()
            inner = cls.parse(inner_raw, allow_except=False)
            if inner.kind in ("option", "except"):
                raise ValueError(f"Nested wrapper types are not supported: {raw!r}")
            return cls(kind="option", inner=inner)

        if spec.startswith("except[") and spec.endswith("]"):
            if not allow_except:
                raise ValueError(f"`except[...]` is only supported as a return type: {raw!r}")
            body = spec[len("except[") : -1]
            parts = [p.strip() for p in body.split(",", maxsplit=1)]
            if len(parts) != 2 or parts[0] != "str":
                raise ValueError(
                    f"Only `except[str, <type>]` is supported, got {raw!r}"
                )
            ok_type = cls.parse(parts[1], allow_except=False)
            if ok_type.kind in ("option", "except"):
                raise ValueError(f"Nested wrapper types are not supported: {raw!r}")
            return cls(kind="except", error=cls(kind="str"), inner=ok_type)

        raise ValueError(f"Unsupported FFI type: {raw!r}")

    @property
    def canonical(self) -> str:
        if self.kind == "array" and self.inner is not None:
            return f"array[{self.inner.canonical}]"
        if self.kind == "option" and self.inner is not None:
            return f"option[{self.inner.canonical}]"
        if self.kind == "except" and self.error is not None and self.inner is not None:
            return f"except[{self.error.canonical}, {self.inner.canonical}]"
        return self.kind

    @property
    def is_scalar(self) -> bool:
        return self.kind in _SCALAR_KINDS

    @property
    def lean_c_type(self) -> str:
        return {
            "int64": "int64_t",
            "uint64": "uint64_t",
            "bool": "uint8_t",
            "float64": "double",
        }.get(self.kind, "lean_object*")

    @property
    def c_abi_return_type(self) -> str:
        return self.lean_c_type

    @property
    def lean_type_expr(self) -> str:
        if self.kind == "int64":
            return "Int64"
        if self.kind == "uint64":
            return "UInt64"
        if self.kind == "bool":
            return "Bool"
        if self.kind == "float64":
            return "Float"
        if self.kind == "str":
            return "String"
        if self.kind == "bytes":
            return "ByteArray"
        if self.kind == "array" and self.inner is not None:
            return f"Array {self.inner.lean_type_expr}"
        if self.kind == "option" and self.inner is not None:
            inner_expr = self.inner.lean_type_expr
            if " " in inner_expr:
                return f"Option ({inner_expr})"
            return f"Option {inner_expr}"
        if self.kind == "except" and self.error is not None and self.inner is not None:
            inner_expr = self.inner.lean_type_expr
            if " " in inner_expr:
                return f"Except {self.error.lean_type_expr} ({inner_expr})"
            return f"Except {self.error.lean_type_expr} {inner_expr}"
        raise ValueError(f"Cannot render Lean type expression for {self!r}")

    @property
    def python_param_annotation(self) -> str:
        if self.kind in ("int64", "uint64"):
            return "int"
        if self.kind == "bool":
            return "bool"
        if self.kind == "float64":
            return "float"
        if self.kind == "str":
            return "str"
        if self.kind == "bytes":
            return "bytes"
        if self.kind == "array" and self.inner is not None:
            return "Sequence[int]"
        if self.kind == "option" and self.inner is not None:
            return f"{self.inner.python_param_annotation} | None"
        raise ValueError(f"Unsupported parameter annotation for {self!r}")

    @property
    def python_return_annotation(self) -> str:
        if self.kind in ("int64", "uint64"):
            return "int"
        if self.kind == "bool":
            return "bool"
        if self.kind == "float64":
            return "float"
        if self.kind == "str":
            return "str"
        if self.kind == "bytes":
            return "bytes"
        if self.kind == "array" and self.inner is not None:
            return "list[int]"
        if self.kind == "option" and self.inner is not None:
            return f"{self.inner.python_return_annotation} | None"
        if self.kind == "except" and self.inner is not None:
            return self.inner.python_return_annotation
        raise ValueError(f"Unsupported return annotation for {self!r}")


_ALLOWED_CALLS = frozenset({"len", "abs", "min", "max"})


def validate_precondition_expr(expr: str, param_names: frozenset[str]) -> None:
    """Validate that a `requires` expression uses only safe, pure AST nodes."""
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError as exc:
        raise ValueError(f"Invalid requires expression {expr!r}: {exc}") from exc

    for node in ast.walk(tree):
        if isinstance(
            node,
            (
                ast.Expression,
                ast.BoolOp,
                ast.And,
                ast.Or,
                ast.BinOp,
                ast.Add,
                ast.Sub,
                ast.Mult,
                ast.FloorDiv,
                ast.Mod,
                ast.Pow,
                ast.UnaryOp,
                ast.UAdd,
                ast.USub,
                ast.Not,
                ast.Compare,
                ast.Eq,
                ast.NotEq,
                ast.Lt,
                ast.LtE,
                ast.Gt,
                ast.GtE,
                ast.Is,
                ast.IsNot,
                ast.Load,
            ),
        ):
            continue
        if isinstance(node, ast.Constant):
            if node.value is not None and not isinstance(node.value, (int, float, bool, str)):
                raise TypeError(
                    f"Disallowed constant type in requires {expr!r}: {type(node.value).__name__}"
                )
            continue
        if isinstance(node, ast.Name):
            if node.id not in param_names and node.id not in _ALLOWED_CALLS:
                raise ValueError(
                    f"Unknown identifier {node.id!r} in requires expression {expr!r}"
                )
            continue
        if isinstance(node, ast.Call):
            if (
                not isinstance(node.func, ast.Name)
                or node.func.id not in _ALLOWED_CALLS
                or node.keywords
            ):
                raise ValueError(f"Disallowed function call in requires expression {expr!r}")
            continue
        raise ValueError(
            f"Disallowed AST node {type(node).__name__} in requires expression {expr!r}"
        )


def _require_ident(value: str, label: str) -> str:
    if not isinstance(value, str) or not _IDENT_RE.match(value):
        raise ValueError(f"Invalid {label}: {value!r}")
    return value


def _require_lean_name(value: str, label: str) -> str:
    if not isinstance(value, str) or not _LEAN_NAME_RE.match(value):
        raise ValueError(f"Invalid {label}: {value!r}")
    return value


@dataclass(frozen=True)
class ParamSpec:
    name: str
    type: FfiType


@dataclass(frozen=True)
class ExportSpec:
    name: str
    c_symbol: str
    lean_decl: str
    params: tuple[ParamSpec, ...]
    returns: FfiType
    proof: str | None = None
    requires: tuple[str, ...] = ()


@dataclass(frozen=True)
class Manifest:
    name: str
    manifest_path: Path
    lean_dir: Path
    lean_module: str
    output_dir: Path
    exports: tuple[ExportSpec, ...]
    allowed_axioms: frozenset[str] = field(default_factory=lambda: DEFAULT_ALLOWED_AXIOMS)
    run_leanchecker: bool = True


def _resolve_within(base: Path, rel: str, label: str) -> Path:
    resolved = (base / rel).resolve()
    base_resolved = base.resolve()
    if resolved != base_resolved and base_resolved not in resolved.parents:
        raise ValueError(f"{label} ({rel!r}) escapes manifest directory {base_resolved}")
    return resolved


def load_manifest(path: Path | str) -> Manifest:
    manifest_path = Path(path).resolve()
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Manifest not found: {manifest_path}")

    with manifest_path.open("rb") as fh:
        raw = tomllib.load(fh)

    project = raw.get("project")
    if not isinstance(project, dict):
        raise TypeError("Manifest missing [project] table")

    name = _require_ident(project.get("name", ""), "project.name")
    lean_module = _require_lean_name(project.get("lean_module", ""), "project.lean_module")

    base_dir = manifest_path.parent
    lean_dir = _resolve_within(base_dir, str(project.get("lean_dir", ".")), "project.lean_dir")
    output_dir = _resolve_within(
        base_dir, str(project.get("output_dir", "dist")), "project.output_dir"
    )

    raw_axioms = project.get("allowed_axioms")
    if raw_axioms is None:
        allowed_axioms = DEFAULT_ALLOWED_AXIOMS
    else:
        if not isinstance(raw_axioms, list) or not all(isinstance(a, str) for a in raw_axioms):
            raise ValueError("project.allowed_axioms must be a list of strings")
        allowed_axioms = frozenset(_require_lean_name(a, "allowed_axiom") for a in raw_axioms)

    run_leanchecker = bool(project.get("run_leanchecker", True))

    raw_exports = raw.get("exports")
    if not isinstance(raw_exports, list) or not raw_exports:
        raise ValueError("Manifest must declare at least one [[exports]] entry")

    seen_names: set[str] = set()
    seen_symbols: set[str] = set()
    exports: list[ExportSpec] = []

    for entry in raw_exports:
        if not isinstance(entry, dict):
            raise TypeError("Each [[exports]] entry must be a table")
        fn_name = _require_ident(entry.get("name", ""), "exports.name")
        c_symbol = _require_ident(entry.get("c_symbol", ""), "exports.c_symbol")
        lean_decl = _require_lean_name(entry.get("lean_decl", ""), "exports.lean_decl")

        if fn_name in seen_names:
            raise ValueError(f"Duplicate export name: {fn_name}")
        if c_symbol in seen_symbols:
            raise ValueError(f"Duplicate C symbol: {c_symbol}")
        seen_names.add(fn_name)
        seen_symbols.add(c_symbol)

        proof_raw = entry.get("proof")
        proof = _require_lean_name(proof_raw, "exports.proof") if proof_raw is not None else None

        raw_params = entry.get("params", [])
        if not isinstance(raw_params, list):
            raise TypeError(f"exports.{fn_name}.params must be a list")
        params: list[ParamSpec] = []
        param_names: set[str] = set()
        for p in raw_params:
            if not isinstance(p, dict):
                raise TypeError(f"Invalid param spec in {fn_name}")
            p_name = _require_ident(p.get("name", ""), f"{fn_name}.param.name")
            if p_name in param_names:
                raise ValueError(f"Duplicate parameter {p_name!r} in {fn_name}")
            param_names.add(p_name)
            p_type = FfiType.parse(p.get("type", ""), allow_except=False)
            params.append(ParamSpec(name=p_name, type=p_type))

        returns = FfiType.parse(entry.get("returns", ""), allow_except=True)

        raw_requires = entry.get("requires", [])
        if not isinstance(raw_requires, list) or not all(
            isinstance(r, str) for r in raw_requires
        ):
            raise ValueError(f"exports.{fn_name}.requires must be a list of strings")
        frozen_params = frozenset(param_names)
        for req in raw_requires:
            validate_precondition_expr(req, frozen_params)

        exports.append(
            ExportSpec(
                name=fn_name,
                c_symbol=c_symbol,
                lean_decl=lean_decl,
                params=tuple(params),
                returns=returns,
                proof=proof,
                requires=tuple(raw_requires),
            )
        )

    return Manifest(
        name=name,
        manifest_path=manifest_path,
        lean_dir=lean_dir,
        lean_module=lean_module,
        output_dir=output_dir,
        exports=tuple(exports),
        allowed_axioms=allowed_axioms,
        run_leanchecker=run_leanchecker,
    )
