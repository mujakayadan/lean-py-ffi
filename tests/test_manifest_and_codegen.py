"""Unit tests for manifest validation, safe precondition evaluation, codegen, and scaffolding."""

from __future__ import annotations

from pathlib import Path

import pytest

from lean_py_ffi.audit import generate_audit_lean, parse_print_axioms_output
from lean_py_ffi.codegen import generate_c_shim, generate_pyi_stub
from lean_py_ffi.manifest import FfiType, load_manifest, validate_precondition_expr
from lean_py_ffi.runtime import eval_precondition
from lean_py_ffi.scaffold import init_project

EXAMPLE_MANIFEST = (
    Path(__file__).resolve().parent.parent
    / "examples"
    / "verified_ledger"
    / "lean-py-ffi.toml"
)


def test_load_example_manifest() -> None:
    manifest = load_manifest(EXAMPLE_MANIFEST)
    assert manifest.name == "verified_ledger"
    assert manifest.lean_module == "VerifiedLedger"
    assert len(manifest.exports) == 11
    assert manifest.exports[0].proof == "VerifiedLedger.clampI64_bounds"


@pytest.mark.parametrize(
    ("raw", "lean_expr", "py_param", "py_ret"),
    [
        ("bytes", "ByteArray", "bytes", "bytes"),
        ("array[int64]", "Array Int64", "Sequence[int]", "list[int]"),
        ("array[uint64]", "Array UInt64", "Sequence[int]", "list[int]"),
        ("option[int64]", "Option Int64", "int | None", "int | None"),
        ("option[bytes]", "Option ByteArray", "bytes | None", "bytes | None"),
        ("option[array[uint64]]", "Option (Array UInt64)", "Sequence[int] | None", "list[int] | None"),
    ],
)
def test_ffi_type_parsing(raw: str, lean_expr: str, py_param: str, py_ret: str) -> None:
    ft = FfiType.parse(raw, allow_except=False)
    assert ft.canonical == raw
    assert ft.lean_type_expr == lean_expr
    assert ft.python_param_annotation == py_param
    assert ft.python_return_annotation == py_ret


def test_ffi_type_except_parsing_and_rejections() -> None:
    ex = FfiType.parse("except[str, int64]", allow_except=True)
    assert ex.canonical == "except[str, int64]"
    assert ex.lean_type_expr == "Except String Int64"
    assert ex.python_return_annotation == "int"

    with pytest.raises(ValueError, match="only supported as a return type"):
        FfiType.parse("except[str, int64]", allow_except=False)
    with pytest.raises(ValueError, match="Nested wrapper"):
        FfiType.parse("option[option[int64]]")
    with pytest.raises(ValueError, match="Unsupported array element"):
        FfiType.parse("array[str]")
    with pytest.raises(ValueError, match="Only `except\\[str, <type>\\]`"):
        FfiType.parse("except[int64, int64]")


def test_manifest_rejects_path_escape(tmp_path: Path) -> None:
    bad = tmp_path / "lean-py-ffi.toml"
    bad.write_text(
        """
[project]
name = "bad_proj"
lean_dir = "../outside"
lean_module = "Bad"

[[exports]]
name = "f"
c_symbol = "c_f"
lean_decl = "Bad.f"
params = []
returns = "int64"
""",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="escapes manifest directory"):
        load_manifest(bad)


@pytest.mark.parametrize(
    "expr",
    [
        "__import__('os').system('echo hi')",
        "x.__class__",
        "unknown_var > 0",
        "eval('1+1')",
        "(lambda y: y)(x)",
    ],
)
def test_validate_precondition_rejects_unsafe_ast(expr: str) -> None:
    with pytest.raises(ValueError):
        validate_precondition_expr(expr, frozenset({"x"}))


def test_eval_precondition_safe_expressions() -> None:
    assert eval_precondition("lo <= hi and x >= 0", {"lo": 1, "hi": 5, "x": 0}) is True
    assert eval_precondition("lo <= hi", {"lo": 10, "hi": 5}) is False
    assert eval_precondition("len(account) > 0", {"account": "acct-1"}) is True
    assert eval_precondition("len(account) > 0", {"account": ""}) is False
    assert eval_precondition("opt is not None", {"opt": 42}) is True
    assert eval_precondition("opt is not None", {"opt": None}) is False
    with pytest.raises(ValueError):
        eval_precondition("foo > 0", {"bar": 1})


def test_parse_print_axioms_output() -> None:
    sample = """
'VerifiedLedger.clampI64_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'VerifiedLedger.withinCap_iff' does not depend on any axioms
'Bad.broken' depends on axioms: [sorryAx, propext]
"""
    parsed = parse_print_axioms_output(sample)
    assert parsed["VerifiedLedger.clampI64_bounds"] == ["propext", "Classical.choice", "Quot.sound"]
    assert parsed["VerifiedLedger.withinCap_iff"] == []
    assert "sorryAx" in parsed["Bad.broken"]


def test_codegen_c_shim_pyi_and_audit_lean() -> None:
    manifest = load_manifest(EXAMPLE_MANIFEST)
    shim = generate_c_shim(manifest)
    assert "initialize_VerifiedLedger" in shim
    assert "lean_py_ffi_call_clamp_i64" in shim
    assert "lean_py_ffi_call_format_receipt" in shim
    assert "lean_py_ffi_call_reverse_bytes" in shim
    assert "lean_py_ffi_call_scale_u64_array" in shim
    assert "lean_py_ffi_call_safe_div_i64" in shim
    assert "lean_py_ffi_call_unwrap_or_i64" in shim
    assert "lean_py_ffi_call_checked_withdraw" in shim
    assert "lean_py_ffi_mk_bytes" in shim
    assert "lean_py_ffi_mk_i64_array" in shim
    assert "lean_py_ffi_mk_u64_array" in shim
    assert "lean_py_ffi_mk_some" in shim
    assert "lean_py_ffi_dec_obj" in shim

    stub = generate_pyi_stub(manifest)
    assert "from collections.abc import Sequence" in stub
    assert "def clamp_i64(x: int, lo: int, hi: int) -> int: ..." in stub
    assert "def format_receipt(account: str, amount: int) -> str: ..." in stub
    assert "def reverse_bytes(data: bytes) -> bytes: ..." in stub
    assert "def scale_u64_array(xs: Sequence[int], factor: int) -> list[int]: ..." in stub
    assert "def safe_div_i64(num: int, denom: int) -> int | None: ..." in stub
    assert "def unwrap_or_i64(opt: int | None, fallback: int) -> int: ..." in stub
    assert "def checked_withdraw(balance: int, amount: int) -> int: ..." in stub
    assert "VERIFICATION_DIGEST: str" in stub

    audit_src = generate_audit_lean(manifest)
    assert "example : Int64 -> Int64 -> Int64 -> Int64 := @VerifiedLedger.clampI64" in audit_src
    assert "example : ByteArray -> ByteArray := @VerifiedLedger.reverseBytes" in audit_src
    assert "example : (Array UInt64) -> UInt64 -> (Array UInt64) := @VerifiedLedger.scaleU64Array" in audit_src
    assert "example : Int64 -> Int64 -> (Except String Int64) := @VerifiedLedger.checkedWithdraw" in audit_src
    assert "proofInfo.type.getUsedConstants.contains declName" in audit_src


def test_scaffold_init_project_and_overwrite_guard(tmp_path: Path) -> None:
    proj_dir = tmp_path / "my_core"
    written = init_project("my_core", proj_dir)
    names = {p.name for p in written}
    assert names == {
        "lean-toolchain",
        "lakefile.lean",
        "MyCore.lean",
        "lean-py-ffi.toml",
        "pyproject.toml",
    }
    manifest = load_manifest(proj_dir / "lean-py-ffi.toml")
    assert manifest.name == "my_core"
    assert manifest.lean_module == "MyCore"

    with pytest.raises(FileExistsError, match="Refusing to overwrite"):
        init_project("my_core", proj_dir)

    init_project("my_core", proj_dir, force=True)
