# Log Manin Conjecture with Power-Saving Error Term for Non-Split Binary Cubic Campana Orbifolds

Status: open

## Problem Statement

Prove the Log Manin Conjecture with explicit power-saving error term and exact positivity criterion for Campana points on non-split binary cubic orbifolds `(P^1_Q, (1/2) V(F))` across **all** separable integer binary cubic forms `F(X, Y) in Z[X, Y]` (`disc(F) != 0`), directly advancing `open-problems.md` Table 2 `[62] Manin Conjecture` (Value 62; Pieropan-Smeets-Tanimoto-Varilly-Alvarado, Proc. LMS 123 (2021), Conjecture 1.1; Moerman `arXiv:2512.07654`, Conjecture 1.2):

1. `power_saving` & `asymptotic`: `N_F(B) = C_F * sqrt(B) + O_F(B^{1/2 - delta})` with `delta > 0`.
2. `constant_pos_iff` & `constant_pos_of_monic`: `0 < C_F <-> exists (x, y) in Z^2_prim, F(x, y) != 0 /\ Campana.Full 2 |F(x, y)|` (in particular `0 < C_F` unconditionally whenever `|F.c3| = 1`, covering every monic separable and every monic irreducible `S_3` or `C_3` binary cubic form).

## Progress (`w-a717`, Lean 4)

- External & internal prior-art checks complete (`0` overlaps: `SquarefulTriples`, `DihedralPoints`, `SphericalPoints` only treat split `[0, 1, inf]`; Streeter 2021 & Pohl 2026 only treat toric degree-2 quadratics; Barreto-Price `hexagon:2612.02325v1` only treats ordinary rational points `m = 1`; `plane-cubic-campana-manin` `#845` treats smooth plane cubics in `P^2`; `rank-one-wonderful-campana` treats `PGL_2` quadric in `P^3`).
- Pure Lean 4 modules built (`0 sorry`, `0 native_decide`, standard 3 axioms only) on `fork/binary-cubic-campana`:
  - `TruthMines/BinaryCubicCampana/Model.lean` (`Lean` built): `BinaryCubic`, `SL2Z`, `campanaPoints`, `positiveCampana`, `resRoot`, `stratum`.
  - `TruthMines/BinaryCubicCampana/TernaryConic.lean` (`Lean` built): Cassels `3D` isotropic seed bound, basepoint-free stereographic conic parameterization, `2`-to-`1` antipodal fibers.
  - `TruthMines/BinaryCubicCampana/BelyiTail.lean` (`Lean` built): homogeneous Belyi pullback + uniform polynomial `abc` tail bound `O_{F, eps}(B^{1/2 + eps} / sqrt(D))`.
  - `TruthMines/BinaryCubicCampana/CubicAlgebra.lean` (`Lean` built): `Z[T]/(g(T))`, `conicMat`, complex roots & inverse-Vandermonde bounds, finite `2`-torsion `mu2Finset`, `SqEquiv`.
  - `QuadDescent.lean` / `CubicDescent.lean` (`Lean` written, splitting into 2 files for low-RSS build), followed by `QuarticStratum.lean` and `Asymptotic.lean`.
