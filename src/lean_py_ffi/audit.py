"""Formal proof audit: lake build, signature/proof binding, #print axioms, leanchecker, digest."""

from __future__ import annotations

import hashlib
import logging
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

from lean_py_ffi.manifest import ExportSpec, Manifest
from lean_py_ffi.runtime import VerificationError

logger = logging.getLogger("lean_py_ffi.audit")

_NO_AXIOMS_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")
_DEPENDS_AXIOMS_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")


@dataclass(frozen=True)
class AuditResult:
    lean_toolchain: str
    verification_digest: str
    decl_axioms: dict[str, list[str]]
    leanchecker_passed: bool


def _run_cmd(args: list[str], cwd: Path, label: str) -> subprocess.CompletedProcess[str]:
    logger.info("Running %s: %s", label, " ".join(args))
    proc = subprocess.run(
        args,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        parts = [p.strip() for p in (proc.stdout, proc.stderr) if p and p.strip()]
        details = "\n".join(parts)
        raise VerificationError(f"{label} failed (exit {proc.returncode}):\n{details}")
    return proc


def compute_verification_digest(manifest: Manifest) -> tuple[str, str]:
    """Compute a deterministic SHA-256 over toolchain, lakefile, Lean sources, and manifest."""
    toolchain_file = manifest.lean_dir / "lean-toolchain"
    if not toolchain_file.is_file():
        raise VerificationError(
            f"Missing pinned lean-toolchain file in {manifest.lean_dir}"
        )
    lean_toolchain = toolchain_file.read_text(encoding="utf-8").strip()

    hasher = hashlib.sha256()
    files: list[Path] = [manifest.manifest_path, toolchain_file]

    for lakefile_name in ("lakefile.lean", "lakefile.toml"):
        candidate = manifest.lean_dir / lakefile_name
        if candidate.is_file():
            files.append(candidate)

    for lean_file in sorted(manifest.lean_dir.rglob("*.lean")):
        if ".lake" in lean_file.parts:
            continue
        if lean_file not in files:
            files.append(lean_file)

    for file_path in sorted(
        set(files), key=lambda p: str(p.relative_to(manifest.manifest_path.parent))
    ):
        rel = file_path.relative_to(manifest.manifest_path.parent).as_posix()
        hasher.update(rel.encode("utf-8"))
        hasher.update(b"\x00")
        hasher.update(file_path.read_bytes())
        hasher.update(b"\x00")

    return lean_toolchain, hasher.hexdigest()


def parse_print_axioms_output(output: str) -> dict[str, list[str]]:
    """Parse Lean `#print axioms` lines into a mapping of declaration -> axiom list."""
    result: dict[str, list[str]] = {}
    for raw_line in output.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_none = _NO_AXIOMS_RE.match(line)
        if m_none:
            result[m_none.group(1)] = []
            continue
        m_deps = _DEPENDS_AXIOMS_RE.match(line)
        if m_deps:
            axioms = [a.strip() for a in m_deps.group(2).split(",") if a.strip()]
            result[m_deps.group(1)] = axioms
    return result


def _expected_lean_signature(spec: ExportSpec) -> str:
    parts: list[str] = []
    for p in spec.params:
        expr = p.type.lean_type_expr
        parts.append(f"({expr})" if " " in expr else expr)
    ret_expr = spec.returns.lean_type_expr
    parts.append(f"({ret_expr})" if " " in ret_expr else ret_expr)
    return " -> ".join(parts)


def generate_audit_lean(manifest: Manifest) -> str:
    """Generate the Lean 4 audit script checking signatures, proof binding, and axioms."""
    targets: list[str] = []
    for spec in manifest.exports:
        if spec.lean_decl not in targets:
            targets.append(spec.lean_decl)
        if spec.proof and spec.proof not in targets:
            targets.append(spec.proof)

    lines: list[str] = [
        "import Lean",
        f"import {manifest.lean_module}",
        "",
    ]

    for spec in manifest.exports:
        sig = _expected_lean_signature(spec)
        lines.append(f"example : {sig} := @{spec.lean_decl}")

    proof_checks = [
        (spec.lean_decl, spec.proof, bool(spec.requires))
        for spec in manifest.exports
        if spec.proof
    ]
    if proof_checks:
        lines.extend(
            [
                "",
                "open Lean Meta in",
                "#eval show MetaM Unit from do",
                "  let env <- getEnv",
                "  let checks : List (Name × Name × Bool) := [",
            ]
        )
        for decl_name, proof_name, has_req in proof_checks:
            req_lit = "true" if has_req else "false"
            lines.append(f"    (`{decl_name}, `{proof_name}, {req_lit}),")
        lines.extend(
            [
                "  ]",
                "  for (declName, proofName, hasRequires) in checks do",
                "    let some proofInfo := env.find? proofName",
                '      | throwError "Missing proof declaration: {proofName}"',
                "    if !(<- isProp proofInfo.type) then",
                '      throwError "Proof `{proofName}` is not a Prop theorem"',
                "    if !proofInfo.type.getUsedConstants.contains declName then",
                '      throwError "Proof `{proofName}` statement does not reference `{declName}`"',
                "    if hasRequires then",
                "      let hasPropHyp <- forallTelescope proofInfo.type fun fvars _ => do",
                "        let mut found := false",
                "        for fv in fvars do",
                "          if <- isProp (<- inferType fv) then",
                "            found := true",
                "        pure found",
                "      if !hasPropHyp then",
                '        throwError "Proof `{proofName}` has no Prop hypothesis for declared `requires`"',
            ]
        )

    lines.append("")
    for decl in targets:
        lines.append(f"#print axioms {decl}")

    return "\n".join(lines) + "\n"


def audit_project(manifest: Manifest) -> AuditResult:
    """Build the Lean 4 project and enforce signature, proof-binding, axiom, and kernel gates."""
    if shutil.which("lake") is None:
        raise VerificationError("`lake` executable not found on PATH. Install Lean 4 via elan.")

    lean_toolchain, digest = compute_verification_digest(manifest)

    _run_cmd(["lake", "build"], cwd=manifest.lean_dir, label="lake build")

    targets: list[str] = []
    for spec in manifest.exports:
        if spec.lean_decl not in targets:
            targets.append(spec.lean_decl)
        if spec.proof and spec.proof not in targets:
            targets.append(spec.proof)

    audit_source = generate_audit_lean(manifest)

    with tempfile.TemporaryDirectory(prefix="lean_py_ffi_audit_") as tmp_dir:
        audit_file = Path(tmp_dir) / "Audit.lean"
        audit_file.write_text(audit_source, encoding="utf-8")
        proc = _run_cmd(
            ["lake", "env", "lean", str(audit_file)],
            cwd=manifest.lean_dir,
            label="Lean proof & axiom audit",
        )

    decl_axioms = parse_print_axioms_output(proc.stdout)
    violations: list[str] = []

    for decl in targets:
        if decl not in decl_axioms:
            violations.append(f"Missing #print axioms output for `{decl}`")
            continue
        axioms = decl_axioms[decl]
        if "sorryAx" in axioms:
            violations.append(f"`{decl}` depends on `sorryAx` (incomplete proof)")
        disallowed = sorted(set(axioms) - manifest.allowed_axioms - {"sorryAx"})
        if disallowed:
            violations.append(
                f"`{decl}` depends on disallowed axioms: {', '.join(disallowed)}"
            )

    if violations:
        raise VerificationError(
            "Formal verification audit failed:\n- " + "\n- ".join(violations)
        )

    leanchecker_passed = False
    if manifest.run_leanchecker:
        checker = subprocess.run(
            ["lake", "env", "leanchecker", manifest.lean_module],
            cwd=str(manifest.lean_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        if checker.returncode != 0:
            details = (checker.stderr or checker.stdout).strip()
            raise VerificationError(
                f"Independent kernel check (`leanchecker`) failed:\n{details}"
            )
        leanchecker_passed = True

    return AuditResult(
        lean_toolchain=lean_toolchain,
        verification_digest=digest,
        decl_axioms=decl_axioms,
        leanchecker_passed=leanchecker_passed,
    )
