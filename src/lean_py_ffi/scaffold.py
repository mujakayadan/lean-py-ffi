"""Project scaffolder for `lean-py-ffi init`."""

from __future__ import annotations

import re
from pathlib import Path

_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
DEFAULT_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"


def _to_pascal_case(name: str) -> str:
    parts = [p for p in name.split("_") if p]
    return "".join(p[:1].upper() + p[1:] for p in parts)


def init_project(
    name: str,
    target_dir: Path,
    *,
    lean_toolchain: str = DEFAULT_LEAN_TOOLCHAIN,
    force: bool = False,
) -> list[Path]:
    """Scaffold a starter verified Lean 4 + Python FFI project with Hatchling build hook."""
    if not _IDENT_RE.match(name):
        raise ValueError(f"Project name must be a valid identifier, got {name!r}")

    module_name = _to_pascal_case(name)
    c_prefix = name.lower()
    target_dir = target_dir.resolve()
    target_dir.mkdir(parents=True, exist_ok=True)

    files: dict[Path, str] = {
        target_dir / "lean-toolchain": f"{lean_toolchain.strip()}\n",
        target_dir / "lakefile.lean": (
            "import Lake\n"
            "open Lake DSL\n\n"
            f"package «{name}» where\n\n"
            "@[default_target]\n"
            f"lean_lib «{module_name}» where\n"
            f"  roots := #[`{module_name}]\n"
        ),
        target_dir / f"{module_name}.lean": (
            f"namespace {module_name}\n\n"
            "/-- Clamp an `Int64` value into `[lo, hi]`. -/\n"
            f"@[export {c_prefix}_clamp_i64]\n"
            "def clampI64 (x lo hi : Int64) : Int64 :=\n"
            "  if x < lo then lo\n"
            "  else if x > hi then hi\n"
            "  else x\n\n"
            "/-- Formal guarantee: whenever `lo ≤ hi`, `clampI64 x lo hi` lies in `[lo, hi]`. -/\n"
            "theorem clampI64_bounds (x lo hi : Int64) (h : lo ≤ hi) :\n"
            "    lo ≤ clampI64 x lo hi ∧ clampI64 x lo hi ≤ hi := by\n"
            "  unfold clampI64\n"
            "  rw [Int64.le_iff_toInt_le] at h\n"
            "  split\n"
            "  · constructor\n"
            "    · exact Int64.le_refl lo\n"
            "    · exact Int64.le_iff_toInt_le.mpr h\n"
            "  · rename_i hnotlt\n"
            "    rw [Int64.lt_iff_toInt_lt] at hnotlt\n"
            "    split\n"
            "    · constructor\n"
            "      · exact Int64.le_iff_toInt_le.mpr h\n"
            "      · exact Int64.le_refl hi\n"
            "    · rename_i hnotgt\n"
            "      change ¬hi < x at hnotgt\n"
            "      rw [Int64.lt_iff_toInt_lt] at hnotgt\n"
            "      constructor\n"
            "      · exact Int64.le_iff_toInt_le.mpr (by omega)\n"
            "      · exact Int64.le_iff_toInt_le.mpr (by omega)\n\n"
            f"end {module_name}\n"
        ),
        target_dir / "lean-py-ffi.toml": (
            "[project]\n"
            f'name = "{name}"\n'
            'lean_dir = "."\n'
            f'lean_module = "{module_name}"\n'
            'output_dir = "dist"\n\n'
            "[[exports]]\n"
            'name = "clamp_i64"\n'
            f'c_symbol = "{c_prefix}_clamp_i64"\n'
            f'lean_decl = "{module_name}.clampI64"\n'
            f'proof = "{module_name}.clampI64_bounds"\n'
            "params = [\n"
            '  { name = "x", type = "int64" },\n'
            '  { name = "lo", type = "int64" },\n'
            '  { name = "hi", type = "int64" },\n'
            "]\n"
            'returns = "int64"\n'
            'requires = ["lo <= hi"]\n'
        ),
        target_dir / "pyproject.toml": (
            "[build-system]\n"
            'requires = ["hatchling==1.27.0", "lean-py-ffi"]\n'
            'build-backend = "hatchling.build"\n\n'
            "[project]\n"
            f'name = "{name.replace("_", "-")}"\n'
            'version = "0.1.0"\n'
            'requires-python = ">=3.11"\n'
            'dependencies = ["lean-py-ffi"]\n\n'
            "[tool.hatch.build.hooks.lean-py-ffi]\n"
            'manifest = "lean-py-ffi.toml"\n'
        ),
    }

    if not force:
        existing = [p for p in files if p.exists()]
        if existing:
            names = ", ".join(p.name for p in existing)
            raise FileExistsError(
                f"Refusing to overwrite existing file(s) in {target_dir}: {names} "
                "(pass --force to overwrite)"
            )

    written: list[Path] = []
    for path, content in files.items():
        path.write_text(content, encoding="utf-8")
        written.append(path)
    return written
