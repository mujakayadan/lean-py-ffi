"""Hatchling build hook for compiling verified Lean 4 extensions into Python wheels."""

from __future__ import annotations

from pathlib import Path
from typing import Any

from hatchling.builders.hooks.plugin.interface import BuildHookInterface
from hatchling.plugin import hookimpl

from lean_py_ffi.builder import build_project
from lean_py_ffi.manifest import load_manifest


class LeanPyFfiBuildHook(BuildHookInterface):  # type: ignore[type-arg]
    """Build hook registered under `[tool.hatch.build.hooks.lean-py-ffi]`."""

    PLUGIN_NAME = "lean-py-ffi"

    def initialize(self, version: str, build_data: dict[str, Any]) -> None:
        if self.target_name != "wheel":
            return

        manifest_rel = str(self.config.get("manifest", "lean-py-ffi.toml"))
        manifest_path = (Path(self.root) / manifest_rel).resolve()
        manifest = load_manifest(manifest_path)
        result = build_project(manifest)

        build_data["pure_python"] = False
        build_data["infer_tag"] = True

        package_prefix = str(self.config.get("package_dir", "")).strip("/")
        force_include: dict[str, str] = build_data.setdefault("force_include", {})
        for artifact in (
            result.shared_lib_path,
            result.wrapper_path,
            result.stub_path,
            result.metadata_path,
        ):
            dest = f"{package_prefix}/{artifact.name}" if package_prefix else artifact.name
            force_include[str(artifact)] = dest


@hookimpl
def hatch_register_build_hook() -> type[LeanPyFfiBuildHook]:
    return LeanPyFfiBuildHook
