"""Native shared library builder for verified Lean 4 Python extensions."""

from __future__ import annotations

import json
import logging
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

from lean_py_ffi.audit import AuditResult, audit_project
from lean_py_ffi.codegen import (
    generate_c_shim,
    generate_pyi_stub,
    generate_python_wrapper,
)
from lean_py_ffi.manifest import Manifest
from lean_py_ffi.runtime import VerificationError

logger = logging.getLogger("lean_py_ffi.builder")


@dataclass(frozen=True)
class BuildResult:
    audit: AuditResult
    shared_lib_path: Path
    wrapper_path: Path
    stub_path: Path
    metadata_path: Path


def shared_lib_name(project_name: str) -> str:
    if sys.platform == "win32":
        return f"{project_name}.dll"
    if sys.platform == "darwin":
        return f"lib{project_name}.dylib"
    return f"lib{project_name}.so"


def _collect_lean_c_sources(lean_dir: Path) -> list[Path]:
    ir_dir = lean_dir / ".lake" / "build" / "ir"
    if not ir_dir.is_dir():
        raise VerificationError(f"Lean IR directory not found: {ir_dir}")
    sources = sorted(ir_dir.rglob("*.c"))
    if not sources:
        raise VerificationError(f"No generated Lean C sources found under {ir_dir}")
    return sources


_INIT_DECL_RE = re.compile(
    r"LEAN_EXPORT\s+lean_object\*\s+(initialize_[A-Za-z0-9_]+)\(([^)]*)\)"
)


def _detect_module_init(lean_dir: Path, lean_module: str) -> tuple[str, bool]:
    """Detect the exact Lean C initializer symbol and arity from Lake's generated C IR."""
    ir_file = lean_dir / ".lake" / "build" / "ir" / f"{lean_module.replace('.', '/')}.c"
    if not ir_file.is_file():
        raise VerificationError(f"Expected Lean C IR file for {lean_module} at {ir_file}")
    text = ir_file.read_text(encoding="utf-8", errors="replace")
    match = _INIT_DECL_RE.search(text)
    if not match:
        raise VerificationError(f"Could not locate module initializer symbol in {ir_file}")
    symbol = match.group(1)
    params = match.group(2)
    takes_world = "," in params
    return symbol, takes_world


def build_project(manifest: Manifest) -> BuildResult:
    """Audit proofs, compile Lean C IR + C shim into a native shared library, and emit bindings."""
    audit = audit_project(manifest)

    lean_c_sources = _collect_lean_c_sources(manifest.lean_dir)
    init_symbol, init_takes_world = _detect_module_init(manifest.lean_dir, manifest.lean_module)

    manifest.output_dir.mkdir(parents=True, exist_ok=True)
    lib_filename = shared_lib_name(manifest.name)
    lib_path = manifest.output_dir / lib_filename

    shim_code = generate_c_shim(
        manifest,
        init_symbol=init_symbol,
        init_takes_world=init_takes_world,
    )

    with tempfile.TemporaryDirectory(prefix="lean_py_ffi_build_") as tmp_dir:
        shim_path = Path(tmp_dir) / "_lean_py_ffi_shim.c"
        shim_path.write_text(shim_code, encoding="utf-8")

        cmd = [
            "lake",
            "env",
            "leanc",
            "-shared",
            "-O2",
            str(shim_path),
            *(str(src) for src in lean_c_sources),
            "-o",
            str(lib_path),
            "-lleanshared",
        ]
        if sys.platform != "win32":
            cmd.insert(4, "-fPIC")

        logger.info("Compiling native extension: %s", " ".join(cmd))
        proc = subprocess.run(
            cmd,
            cwd=str(manifest.lean_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        if proc.returncode != 0:
            parts = [p.strip() for p in (proc.stdout, proc.stderr) if p and p.strip()]
            details = "\n".join(parts)
            raise VerificationError(
                f"Native C-FFI compilation failed (exit {proc.returncode}):\n{details}"
            )

    wrapper_path = manifest.output_dir / f"{manifest.name}.py"
    stub_path = manifest.output_dir / f"{manifest.name}.pyi"
    metadata_path = manifest.output_dir / "verification.json"

    wrapper_path.write_text(
        generate_python_wrapper(
            manifest=manifest,
            shared_lib_filename=lib_filename,
            verification_digest=audit.verification_digest,
            lean_toolchain=audit.lean_toolchain,
        ),
        encoding="utf-8",
    )
    stub_path.write_text(generate_pyi_stub(manifest), encoding="utf-8")

    metadata = {
        "project": manifest.name,
        "lean_module": manifest.lean_module,
        "lean_toolchain": audit.lean_toolchain,
        "verification_digest": audit.verification_digest,
        "leanchecker_passed": audit.leanchecker_passed,
        "allowed_axioms": sorted(manifest.allowed_axioms),
        "decl_axioms": audit.decl_axioms,
        "shared_library": lib_filename,
        "exports": [
            {
                "name": s.name,
                "c_symbol": s.c_symbol,
                "lean_decl": s.lean_decl,
                "proof": s.proof,
                "requires": list(s.requires),
            }
            for s in manifest.exports
        ],
    }
    metadata_path.write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")

    return BuildResult(
        audit=audit,
        shared_lib_path=lib_path,
        wrapper_path=wrapper_path,
        stub_path=stub_path,
        metadata_path=metadata_path,
    )
