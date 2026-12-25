# TruthMines Lean 4 Formalizations

Every Lean 4 module under `TruthMines/` is discovered automatically by `lakefile.toml` (`globs = ["TruthMines.+"]`) and audited in CI by `tools/verify_lean.py` for zero `sorry` warnings, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Directory layout

| Directory | Contents |
| --- | --- |
| [`Core/`](Core/README.md) | Shared classical mathematical infrastructure and pure-kernel verification engines, organized by subject (with `NumberTheory/` public entry points in [`Core/NumberTheory/README.md`](Core/NumberTheory/README.md) and third-party attributions in [`Core/NOTICE`](Core/NOTICE)) |
| `Results/<Pkg>/` | New result packages separating formal claim specifications (`Statement.lean`) from proofs (`Solution.lean`) |
| `TruthMines/<LegacyPkg>/` | Pre-existing top-level result packages, each with its own `README.md` |
| [`KroneckerSDP/`](KroneckerSDP/README.md) | Zero-import pure-kernel Kronecker-product integer Gram, Cholesky, and PSD certificate engine (`KroneckerSDP/Core.lean`, `KroneckerSDP/Sound.lean`) |

For package layout rules, contribution workflow, and local verification commands, see [`CONTRIBUTING.md`](../CONTRIBUTING.md); for the long-term target architecture, see [`ARCHITECTURE.md`](../ARCHITECTURE.md).
