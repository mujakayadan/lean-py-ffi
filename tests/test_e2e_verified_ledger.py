"""End-to-end tests: Lean 4 proof audit, native compilation, Python FFI, and negative gates."""

from __future__ import annotations

import importlib.util
from pathlib import Path
from types import ModuleType

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from lean_py_ffi.audit import audit_project
from lean_py_ffi.builder import BuildResult, build_project
from lean_py_ffi.cli import main as cli_main
from lean_py_ffi.manifest import load_manifest
from lean_py_ffi.runtime import LeanExceptError, PreconditionError, VerificationError

EXAMPLE_MANIFEST = (
    Path(__file__).resolve().parent.parent
    / "examples"
    / "verified_ledger"
    / "lean-py-ffi.toml"
)

_INT64_MIN = -(1 << 63)
_INT64_MAX = (1 << 63) - 1
_UINT64_MAX = (1 << 64) - 1


def _import_module_from_path(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, str(path))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture(scope="module")
def built_ledger() -> tuple[BuildResult, ModuleType]:
    manifest = load_manifest(EXAMPLE_MANIFEST)
    res = build_project(manifest)
    mod = _import_module_from_path("verified_ledger_e2e", res.wrapper_path)
    return res, mod


def test_build_artifacts_and_verification_metadata(
    built_ledger: tuple[BuildResult, ModuleType],
) -> None:
    res, mod = built_ledger
    assert res.shared_lib_path.is_file()
    assert res.wrapper_path.is_file()
    assert res.stub_path.is_file()
    assert res.metadata_path.is_file()
    assert res.audit.leanchecker_passed is True
    assert len(res.audit.verification_digest) == 64

    info = mod.verification_info()
    assert info["lean_module"] == "VerifiedLedger"
    assert info["verification_digest"] == mod.VERIFICATION_DIGEST
    assert info["leanchecker_passed"] is True
    for axioms in info["decl_axioms"].values():
        assert "sorryAx" not in axioms


def test_native_calls_and_string_marshaling(
    built_ledger: tuple[BuildResult, ModuleType],
) -> None:
    _, mod = built_ledger
    assert mod.clamp_i64(50, 0, 100) == 50
    assert mod.clamp_i64(-10, 0, 100) == 0
    assert mod.clamp_i64(999, 0, 100) == 100
    assert mod.add_i64(100, 250) == 350
    assert mod.triangle_u64(10) == 55
    assert mod.triangle_u64(0) == 0
    assert mod.within_cap(50, 100) is True
    assert mod.within_cap(0, 100) is False
    assert mod.within_cap(101, 100) is False
    assert mod.format_receipt("acct-42", 1250) == "acct-42:1250"
    assert mod.format_receipt("ünicode-€", -7) == "ünicode-€:-7"


def test_bytes_arrays_option_and_except_marshaling(
    built_ledger: tuple[BuildResult, ModuleType],
) -> None:
    _, mod = built_ledger

    # ByteArray (including empty and embedded NUL bytes)
    assert mod.reverse_bytes(b"") == b""
    assert mod.reverse_bytes(b"\x00\x01\x02\xff\x00") == b"\x00\xff\x02\x01\x00"

    # Array UInt64 and Array Int64
    assert mod.scale_u64_array([], 5) == []
    assert mod.scale_u64_array((1, 2, 10, 1 << 32), 3) == [3, 6, 30, 3 * (1 << 32)]
    assert mod.sum_i64_array([]) == 0
    assert mod.sum_i64_array([-10, 25, -5, 100]) == 110

    # Option return and Option parameter
    assert mod.safe_div_i64(42, 6) == 7
    assert mod.safe_div_i64(42, 0) is None
    assert mod.unwrap_or_i64(None, -99) == -99
    assert mod.unwrap_or_i64(123, -99) == 123

    # Except String Int64 return
    assert mod.checked_withdraw(500, 125) == 375
    with pytest.raises(LeanExceptError, match="amount must be non-negative"):
        mod.checked_withdraw(500, -1)
    with pytest.raises(LeanExceptError, match="insufficient funds"):
        mod.checked_withdraw(500, 501)


def test_refcount_stability_under_repeated_heap_calls(
    built_ledger: tuple[BuildResult, ModuleType],
) -> None:
    """Exercise Lean refcounting across 2,000 iterations of heap-allocated FFI types."""
    _, mod = built_ledger
    payload = b"\x00\xab\xcd\xef" * 16
    expected_rev = payload[::-1]
    for i in range(2000):
        assert mod.format_receipt("stress", i) == f"stress:{i}"
        assert mod.reverse_bytes(payload) == expected_rev
        assert mod.scale_u64_array([1, 2, 3, 4], 2) == [2, 4, 6, 8]
        assert mod.safe_div_i64(i, 2) == i // 2
        assert mod.safe_div_i64(i, 0) is None
        assert mod.unwrap_or_i64(None if i % 2 == 0 else i, -1) == (-1 if i % 2 == 0 else i)
        if i % 2 == 0:
            assert mod.checked_withdraw(100, 10) == 90
        else:
            with pytest.raises(LeanExceptError, match="insufficient funds"):
                mod.checked_withdraw(10, 100)


@settings(max_examples=100)
@given(
    x=st.integers(min_value=_INT64_MIN, max_value=_INT64_MAX),
    a=st.integers(min_value=_INT64_MIN, max_value=_INT64_MAX),
    b=st.integers(min_value=_INT64_MIN, max_value=_INT64_MAX),
)
def test_differential_clamp_i64(
    built_ledger: tuple[BuildResult, ModuleType], x: int, a: int, b: int
) -> None:
    _, mod = built_ledger
    lo, hi = (a, b) if a <= b else (b, a)
    expected = max(lo, min(x, hi))
    got = mod.clamp_i64(x, lo, hi)
    assert got == expected
    assert lo <= got <= hi


@settings(max_examples=100)
@given(n=st.integers(min_value=0, max_value=(1 << 31) - 1))
def test_differential_triangle_u64(
    built_ledger: tuple[BuildResult, ModuleType], n: int
) -> None:
    _, mod = built_ledger
    got = mod.triangle_u64(n)
    assert 2 * got == n * (n + 1)


@settings(max_examples=50)
@given(data=st.binary(max_size=128))
def test_differential_reverse_bytes(
    built_ledger: tuple[BuildResult, ModuleType], data: bytes
) -> None:
    _, mod = built_ledger
    assert mod.reverse_bytes(data) == data[::-1]


@settings(max_examples=50)
@given(
    xs=st.lists(st.integers(min_value=0, max_value=1 << 30), max_size=32),
    factor=st.integers(min_value=0, max_value=1 << 30),
)
def test_differential_scale_u64_array(
    built_ledger: tuple[BuildResult, ModuleType], xs: list[int], factor: int
) -> None:
    _, mod = built_ledger
    assert mod.scale_u64_array(xs, factor) == [(x * factor) & _UINT64_MAX for x in xs]


def test_boundary_preconditions_enforced(
    built_ledger: tuple[BuildResult, ModuleType],
) -> None:
    _, mod = built_ledger

    with pytest.raises(PreconditionError, match="not bool"):
        mod.clamp_i64(True, 0, 10)  # type: ignore[arg-type]

    with pytest.raises(PreconditionError, match="out of int64 range"):
        mod.clamp_i64(_INT64_MAX + 1, 0, 10)

    with pytest.raises(PreconditionError, match="Precondition failed"):
        mod.clamp_i64(5, 10, 1)

    with pytest.raises(PreconditionError, match="Precondition failed"):
        mod.add_i64(_INT64_MAX, 1)

    with pytest.raises(PreconditionError, match="Precondition failed"):
        mod.triangle_u64(1 << 31)

    with pytest.raises(PreconditionError, match="Precondition failed"):
        mod.format_receipt("", 10)

    with pytest.raises(PreconditionError, match="NUL"):
        mod.format_receipt("bad\x00acct", 10)

    with pytest.raises(PreconditionError, match="must be bytes"):
        mod.reverse_bytes("not-bytes")  # type: ignore[arg-type]

    with pytest.raises(PreconditionError, match="not bool"):
        mod.sum_i64_array([1, True, 3])  # type: ignore[list-item]

    with pytest.raises(PreconditionError, match="out of uint64 range"):
        mod.scale_u64_array([-1], 2)


def _create_temp_lean_project(
    tmp_path: Path,
    lean_source: str,
    *,
    returns: str = "int64",
    proof: str | None = "BadMod.idI64_spec",
    requires: list[str] | None = None,
) -> Path:
    (tmp_path / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (tmp_path / "lakefile.lean").write_text(
        """import Lake
open Lake DSL

package «bad_proj» where

@[default_target]
lean_lib «BadMod» where
  roots := #[`BadMod]
""",
        encoding="utf-8",
    )
    (tmp_path / "BadMod.lean").write_text(lean_source, encoding="utf-8")
    manifest_lines = [
        "[project]",
        'name = "bad_proj"',
        'lean_dir = "."',
        'lean_module = "BadMod"',
        "",
        "[[exports]]",
        'name = "id_i64"',
        'c_symbol = "bad_id_i64"',
        'lean_decl = "BadMod.idI64"',
    ]
    if proof is not None:
        manifest_lines.append(f'proof = "{proof}"')
    manifest_lines.append('params = [{ name = "x", type = "int64" }]')
    manifest_lines.append(f'returns = "{returns}"')
    if requires:
        req_str = ", ".join(f'"{r}"' for r in requires)
        manifest_lines.append(f"requires = [{req_str}]")

    manifest_path = tmp_path / "lean-py-ffi.toml"
    manifest_path.write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")
    return manifest_path


def test_audit_rejects_sorry(tmp_path: Path) -> None:
    manifest_path = _create_temp_lean_project(
        tmp_path,
        """namespace BadMod
@[export bad_id_i64]
def idI64 (x : Int64) : Int64 := x

theorem idI64_spec (x : Int64) : idI64 x = x + 1 := by
  sorry
end BadMod
""",
    )
    manifest = load_manifest(manifest_path)
    with pytest.raises(VerificationError, match="sorryAx"):
        audit_project(manifest)


def test_audit_rejects_custom_axiom(tmp_path: Path) -> None:
    manifest_path = _create_temp_lean_project(
        tmp_path,
        """namespace BadMod
axiom cheat : ∀ x : Int64, x = x + 1

@[export bad_id_i64]
def idI64 (x : Int64) : Int64 := x

theorem idI64_spec (x : Int64) : idI64 x = x + 1 := cheat x
end BadMod
""",
    )
    manifest = load_manifest(manifest_path)
    with pytest.raises(VerificationError, match="disallowed axioms: BadMod.cheat"):
        audit_project(manifest)


def test_audit_rejects_unrelated_proof(tmp_path: Path) -> None:
    manifest_path = _create_temp_lean_project(
        tmp_path,
        """namespace BadMod
@[export bad_id_i64]
def idI64 (x : Int64) : Int64 := x

theorem idI64_spec : True := trivial
end BadMod
""",
    )
    manifest = load_manifest(manifest_path)
    with pytest.raises(VerificationError, match="does not reference"):
        audit_project(manifest)


def test_audit_rejects_non_prop_proof(tmp_path: Path) -> None:
    manifest_path = _create_temp_lean_project(
        tmp_path,
        """namespace BadMod
@[export bad_id_i64]
def idI64 (x : Int64) : Int64 := x

def idI64_spec : Int64 := 0
end BadMod
""",
    )
    manifest = load_manifest(manifest_path)
    with pytest.raises(VerificationError, match="not a Prop theorem"):
        audit_project(manifest)


def test_audit_rejects_signature_mismatch(tmp_path: Path) -> None:
    manifest_path = _create_temp_lean_project(
        tmp_path,
        """namespace BadMod
@[export bad_id_i64]
def idI64 (x : Int64) : Int64 := x

theorem idI64_spec (x : Int64) : idI64 x = x := rfl
end BadMod
""",
        returns="uint64",
    )
    manifest = load_manifest(manifest_path)
    with pytest.raises(VerificationError, match="(?i)type mismatch"):
        audit_project(manifest)


def test_audit_rejects_missing_requires_hypothesis(tmp_path: Path) -> None:
    manifest_path = _create_temp_lean_project(
        tmp_path,
        """namespace BadMod
@[export bad_id_i64]
def idI64 (x : Int64) : Int64 := x

theorem idI64_spec (x : Int64) : idI64 x = x := rfl
end BadMod
""",
        requires=["x >= 0"],
    )
    manifest = load_manifest(manifest_path)
    with pytest.raises(VerificationError, match="no Prop hypothesis"):
        audit_project(manifest)


def test_cli_init_and_build_end_to_end(tmp_path: Path) -> None:
    proj_dir = tmp_path / "mini_core"
    rc = cli_main(["init", "mini_core", "--dir", str(proj_dir)])
    assert rc == 0

    manifest = load_manifest(proj_dir / "lean-py-ffi.toml")
    res = build_project(manifest)
    mod = _import_module_from_path("mini_core_e2e", res.wrapper_path)
    assert mod.clamp_i64(50, 0, 10) == 10
    assert mod.clamp_i64(-5, 0, 10) == 0
