"""Command-line interface for lean-py-ffi."""

from __future__ import annotations

import argparse
import json
import logging
import sys
from pathlib import Path

from lean_py_ffi.audit import audit_project
from lean_py_ffi.builder import build_project
from lean_py_ffi.manifest import load_manifest
from lean_py_ffi.runtime import VerificationError
from lean_py_ffi.scaffold import DEFAULT_LEAN_TOOLCHAIN, init_project


def _configure_logging(verbose: bool) -> None:
    level = logging.INFO if verbose else logging.WARNING
    logging.basicConfig(
        level=level,
        format="%(asctime)s %(levelname)s [%(name)s] %(message)s",
        stream=sys.stderr,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="lean-py-ffi",
        description="Audit and compile verified Lean 4 modules into native Python extensions.",
    )
    parser.add_argument("-v", "--verbose", action="store_true", help="Enable verbose logging.")
    sub = parser.add_subparsers(dest="command", required=True)

    for cmd_name, help_text in (
        ("audit", "Run lake build, signature/proof-binding, #print axioms gate, and leanchecker."),
        ("build", "Audit proofs and compile the native shared library + Python stubs."),
        ("check", "Alias for build (audit + compile) for CI pipelines."),
    ):
        p = sub.add_parser(cmd_name, help=help_text)
        p.add_argument(
            "manifest",
            nargs="?",
            default="lean-py-ffi.toml",
            help="Path to lean-py-ffi.toml (default: ./lean-py-ffi.toml).",
        )

    init_p = sub.add_parser(
        "init",
        help="Scaffold a starter verified Lean 4 + Python FFI project.",
    )
    init_p.add_argument("name", help="Python module / package identifier (e.g. verified_math).")
    init_p.add_argument(
        "--dir",
        default=None,
        help="Target directory (default: ./<name>).",
    )
    init_p.add_argument(
        "--toolchain",
        default=DEFAULT_LEAN_TOOLCHAIN,
        help=f"Pinned Lean 4 toolchain (default: {DEFAULT_LEAN_TOOLCHAIN}).",
    )
    init_p.add_argument(
        "--force",
        action="store_true",
        help="Overwrite existing scaffold files.",
    )

    args = parser.parse_args(argv)
    _configure_logging(args.verbose)

    try:
        if args.command == "init":
            target_dir = Path(args.dir) if args.dir else Path(args.name)
            written = init_project(
                args.name,
                target_dir,
                lean_toolchain=args.toolchain,
                force=args.force,
            )
            payload = {
                "status": "ok",
                "command": "init",
                "project": args.name,
                "directory": str(target_dir.resolve()),
                "files": [str(p) for p in written],
            }
            print(json.dumps(payload, indent=2))
            return 0

        manifest = load_manifest(Path(args.manifest))
        if args.command == "audit":
            res = audit_project(manifest)
            payload = {
                "status": "ok",
                "command": "audit",
                "project": manifest.name,
                "lean_toolchain": res.lean_toolchain,
                "verification_digest": res.verification_digest,
                "leanchecker_passed": res.leanchecker_passed,
                "decl_axioms": res.decl_axioms,
            }
            print(json.dumps(payload, indent=2))
            return 0

        build_res = build_project(manifest)
        payload = {
            "status": "ok",
            "command": args.command,
            "project": manifest.name,
            "lean_toolchain": build_res.audit.lean_toolchain,
            "verification_digest": build_res.audit.verification_digest,
            "leanchecker_passed": build_res.audit.leanchecker_passed,
            "shared_library": str(build_res.shared_lib_path),
            "wrapper": str(build_res.wrapper_path),
            "stub": str(build_res.stub_path),
            "metadata": str(build_res.metadata_path),
        }
        print(json.dumps(payload, indent=2))
        return 0
    except (FileExistsError, FileNotFoundError, TypeError, ValueError, VerificationError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
