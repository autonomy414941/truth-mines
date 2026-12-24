# TruthMines Lean 4 Formalizations

Every Lean 4 module under `TruthMines/` is discovered automatically by `lakefile.toml` (`globs = ["TruthMines.+"]`) and audited in CI by `tools/verify_lean.py` for zero `sorry` warnings, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each problem lives in its own topic-named directory (`TruthMines/<Topic>/`) with its own `README.md`. No central package list or root import file is maintained manually.

## Shared theory foundations

All reusable mathematical theories and pure-kernel verification engines are cataloged in [`Core/README.md`](Core/README.md), organized by subject (`Algebra/`, `Analysis/`, `Automata/`, `Combinatorics/`, `Complexity/`, `Distributed/`, `FieldTheory/`, `GameTheory/`, `Geometry/`, `InformationTheory/`, `LinearAlgebra/`, `MeasureTheory/`, `NumberTheory/`, `OperatorTheory/`, `Probability/`, `RingTheory/`, and `Verification/`), together with a public entry-point map for the large `NumberTheory/` libraries in [`Core/NumberTheory/README.md`](Core/NumberTheory/README.md) and third-party license attributions in [`Core/NOTICE`](Core/NOTICE).

| Directory / Module | Role |
| --- | --- |
| [Core/README.md](Core/README.md) | Canonical subject-indexed catalog of shared mathematical theories, pure-kernel certificate engines, and `NumberTheory/` public entry points |
| [KroneckerSDP/README.md](KroneckerSDP/README.md) | Zero-import pure-kernel Kronecker-product integer Gram, Cholesky, and PSD certificate engine (`KroneckerSDP/Core.lean`, `KroneckerSDP/Sound.lean`) |

### Note on even-dimensional Bessel profiles

The shared Euclidean density and spherical Bessel foundations (`Core.Geometry.EuclideanPeriodization`, `Core.Geometry.TorusSpectralDual`, `Core.Geometry.SphericalRotationalAverage`, `Core.Analysis.BesselKernels`, `Core.Analysis.BesselEnvelopes`, and `Core.Verification.SphericalBessel*`) power the dimension-specific unit-distance density certificates. Even-dimensional certificates from 10D through 20D build on [UnitDistanceDensity10D/SphericalProfiles.lean](UnitDistanceDensity10D/SphericalProfiles.lean) via `eq_sphericalOmega_add_two` and `abs_sphericalOmega_sub_even_series_le` (for example, see the [12D profile](UnitDistanceDensity12D/Spherical12DProfile.lean), [rotational average](UnitDistanceDensity12D/RotationalAverage.lean), and [spectral bound](UnitDistanceDensity12D/SpectralDual.lean)).

Place new reusable theories under the matching subject directory of `Core/` so that other topics can import them cleanly.
