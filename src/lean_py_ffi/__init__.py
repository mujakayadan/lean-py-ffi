"""Compile formally verified Lean 4 modules into native Python extensions."""

from lean_py_ffi.audit import AuditResult, audit_project
from lean_py_ffi.builder import BuildResult, build_project
from lean_py_ffi.manifest import ExportSpec, FfiType, Manifest, ParamSpec, load_manifest
from lean_py_ffi.runtime import (
    LeanExceptError,
    PreconditionError,
    VerificationError,
    VerifiedLibrary,
    load_verified_library,
)

__all__ = [
    "AuditResult",
    "BuildResult",
    "ExportSpec",
    "FfiType",
    "LeanExceptError",
    "Manifest",
    "ParamSpec",
    "PreconditionError",
    "VerificationError",
    "VerifiedLibrary",
    "audit_project",
    "build_project",
    "load_manifest",
    "load_verified_library",
]
