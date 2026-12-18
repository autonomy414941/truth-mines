# three-dim-kreiss-constant

Status: solved
Target: Determine the exact three-dimensional arbitrary-norm Kreiss matrix constant C(3) = 27/4 = 6.75 < 3e.
PR: https://github.com/tomato414941/truth-mines/pull/783 (Merged into main at 2026-12-18T00:11:11Z, commit ce750f67cb1a, unanimous 2/2 independent multi-vendor approval)

## Verified Results

- **Lean 4 (`Lean`)**: `TruthMines.ArbitraryNormCubicKreiss.{Defs,SecondPower,NilpotentLowerBounds,LargeU,CubicSharpBanach,Main}` compile cleanly (`standard` axioms only, zero `sorry`, and zero unused declarations reachable from `Main.lean`):
  - `NilpotentLowerBounds.lean` unconditionally proves `27/4 <= C_{||.||}(E)` on every finite-dimensional complex normed space with `finrank_C E >= 3` by rescaling an index-3 nilpotent operator via `(r - 1)/r^3 <= 4/27`.
  - `SecondPower.lean` unconditionally proves `||A^2|| <= (27/4) K` on every complex Banach space from Cauchy's resolvent formula on `|z| = 3/2`.
  - `Defs.lean` and `LargeU.lean` prove exact confluent-safe two-point and three-point resolvent interpolants and settle `u >= 28` in Lean.
  - `CubicSharpBanach.lean` and `Main.lean` reduce `k >= 3, 0 < u < 28` via root ordering, rotation, `ConjSpace` conjugation, nilpotency at `rho = 0`, `eta`-dilation, and quadratic degeneracy to `hCert : BoundedCubicResolventCoverHolds`, establishing `arbitraryNormKreissConstant 3 = 27/4 < 3e` and `normKreissMultiplier E = 27/4` for every 3-dimensional complex normed space `E` under `hCert`.
- **Certificate Verification (`computation`)**: `certificates/three-dim-kreiss-constant/verify.cpp` (IEEE-754 `FE_UPWARD` outward-rounded interval arithmetic, four-branch scalar metric pre-filter, and first-order Taylor-model branch-and-bound over `grid.json` covering exterior `d_c >= 14` and compact core `d_c <= 14`), `verify_rational.py` (exact `Fraction` audit of `grid.json`, all 2,610 `DeepInterior` cells with `max_deep = 6.5199 <= 6.75`, and 42 `Q(i)` benchmark evaluations of Lean's exact envelopes), and `DERIVATION.md` passed both `standard` and `heavy` CI certificate gates and received unanimous `APPROVE` (Review #14, `id: 6402529140`) before merging.
