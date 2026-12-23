# lean-py-ffi

Compile formally verified **Lean 4** modules into native Python shared libraries (`.dll` / `.so` / `.dylib`) with generated `.pyi` type stubs, runtime boundary precondition checks, strict Lean proof-binding audits, and a Hatchling wheel build hook.

## Why "Verified Core, Dynamic Shell"

Translating arbitrary Python into a proof assistant puts a partial model of CPython semantics inside the Trusted Computing Base (TCB). `lean-py-ffi` takes the inverse approach:

- **Formally proven (Lean 4 kernel + `leanchecker`):** Every exported Lean declaration has its Lean type signature checked against the manifest, its `proof` theorem verified to be a `Prop` that references `lean_decl` (and carries a `Prop` hypothesis whenever `requires` preconditions are declared), and its dependencies audited via `#print axioms` (zero `sorryAx`, only `propext`, `Quot.sound`, `Classical.choice` by default) plus independent `leanchecker` verification.
- **Trusted Computing Base (unproven):** Lean 4 kernel, Lean-to-C compiler (`leanc`), platform C linker, the generated freestanding C ABI shim, and Python runtime boundary validators (`requires`). CPython execution semantics stay outside the core proof boundary.

## Quickstart

Requirements: Python 3.11+, `uv`, and Lean 4 via `elan` (example pinned to `leanprover/lean4:v4.36.0`).

```bash
uv sync
uv run lean-py-ffi build examples/verified_ledger/lean-py-ffi.toml
uv run pytest
```

Scaffold a new verified project:

```bash
uv run lean-py-ffi init verified_math
uv run lean-py-ffi build verified_math/lean-py-ffi.toml
```

## Supported FFI Types

| Manifest Type | Lean 4 Type | Python Parameter | Python Return |
| --- | --- | --- | --- |
| `int64` | `Int64` | `int` | `int` |
| `uint64` | `UInt64` | `int` | `int` |
| `bool` | `Bool` | `bool` | `bool` |
| `float64` | `Float` | `float` | `float` |
| `str` | `String` | `str` | `str` |
| `bytes` | `ByteArray` | `bytes` | `bytes` |
| `array[int64]` | `Array Int64` | `Sequence[int]` | `list[int]` |
| `array[uint64]` | `Array UInt64` | `Sequence[int]` | `list[int]` |
| `option[T]` | `Option T` | `T \| None` | `T \| None` |
| `except[str, T]` | `Except String T` | *(return only)* | `T` (raises `LeanExceptError` on `Except.error`) |

The generated C ABI shim is freestanding (`<lean/lean.h>` and `<stdint.h>` only—no external C SDK or libc headers required on Windows) and releases every returned Lean heap object via `lean_py_ffi_dec_obj` in `try`/`finally`.

## Manifest (`lean-py-ffi.toml`)

```toml
[project]
name = "verified_ledger"
lean_dir = "."
lean_module = "VerifiedLedger"
output_dir = "dist"

[[exports]]
name = "clamp_i64"
c_symbol = "vl_clamp_i64"
lean_decl = "VerifiedLedger.clampI64"
proof = "VerifiedLedger.clampI64_bounds"
params = [
  { name = "x", type = "int64" },
  { name = "lo", type = "int64" },
  { name = "hi", type = "int64" },
]
returns = "int64"
requires = ["lo <= hi"]
```

## CLI

```bash
lean-py-ffi init <name> [--dir DIR]         # scaffold a starter Lean 4 + Python project
lean-py-ffi audit path/to/lean-py-ffi.toml  # lake build + signature/proof-binding + #print axioms + leanchecker
lean-py-ffi build path/to/lean-py-ffi.toml  # audit + native shared lib + .py/.pyi + verification.json
lean-py-ffi check path/to/lean-py-ffi.toml  # CI alias for build
```

## Packaging Prebuilt Wheels (Hatchling Build Hook)

`lean-py-ffi` registers a Hatchling build hook (`lean-py-ffi`) with zero runtime dependencies. In a consumer project's `pyproject.toml`:

```toml
[build-system]
requires = ["hatchling==1.27.0", "lean-py-ffi"]
build-backend = "hatchling.build"

[tool.hatch.build.hooks.lean-py-ffi]
manifest = "lean-py-ffi.toml"
```

## License

Apache-2.0
