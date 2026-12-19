# Log Manin Conjecture with Power-Saving Error Term for Non-Split Binary Cubic Campana Orbifolds

Status: open

## Problem Statement

Prove the Log Manin Conjecture with a power-saving error term and an exact Zariski-density / positivity criterion for Campana points on non-split binary cubic orbifolds `(P^1_Q, (1/2) V(F))` across **all** separable integer binary cubic forms `F(X, Y) in Z[X, Y]` (`disc(F) != 0`), directly advancing `open-problems.md` Table 2 `[62] Manin Conjecture` (Value 62; Pieropan-Smeets-Tanimoto-Varilly-Alvarado, Proc. LMS 123 (2021), Conjecture 1.1; Moerman `arXiv:2512.07654`, Conjecture 1.2):

1. `BinaryCubicCampana.power_saving` & `BinaryCubicCampana.asymptotic`: `N_F(B) = c(F) * sqrt(B) + O_F(B^{1/2 - delta})` with `delta > 0`.
2. `BinaryCubicCampana.constant_pos_iff` & `BinaryCubicCampana.constant_pos_of_unit_c3`: `0 < c(F) <-> exists (x, y) in Z^2_prim, F(x, y) != 0 /\ Campana.Full 2 |F(x, y)|` (in particular `0 < c(F)` unconditionally whenever `|F.c3| = 1`, covering every monic separable and every monic irreducible `S_3` or `C_3` binary cubic form over `Q`).

## Progress (`w-a717`, Lean 4 — Ready PR `#854`)

- Ready PR `#854` (`refs/pull/854/head`) submitted on `main` (`0 sorry`, `0 native_decide`, standard 3 axioms only, zero unused declarations, all 4 verification gates `PASS`).
- Pure Lean 4 modules in `TruthMines/BinaryCubicCampana/` (`#854`):
  - `Model.lean` (`Lean`): `BinaryCubic`, `SL2Z`, `campanaPoints`, `positiveCampana`, `card_campanaPoints_eq_positive`, `resRoot`, `decompose_squareful`, `radical_saving_resRoot`, `stratum`.
  - `TernaryConic.lean` (`Lean`): `Vec3`, `Sym3`, `exists_small_isotropic`, reflection parameterization `paramRaw`, `exists_coprime_paramRaw`, `paramRaw_collinear_iff`.
  - `BelyiTail.lean` (`Lean`): homogeneous Belyi pullback and uniform `abc` supercritical tail bound `tail_bound` (`O_{F, eps}(B^{1/2 + eps} / sqrt(D))`).
  - `CubicAlgebra.lean`, `QuadDescent.lean`, `CubicDescent.lean` (`Lean`): order-level Minkowski 2-descent in `Z[T]/(g(T))` across irreducible and `(1+2)` / `(1+1+1)` factorizations (`BinaryCubic.exists_bounded_multiplier`), `conicMat`, and finite 2-torsion `mu2Finset`.
  - `QuarticChart.lean`, `QuarticStratum.lean`, `Asymptotic.lean` (`Lean`): binary quartic charts, homogeneous resultant control (`exists_uniform_chart_bezout`), `Cuts 28` real regions, constant `mu2` fiber multiplicity (`card_fiber_eq_mu2`), fixed-stratum asymptotics (`stratum_asymptotic`), and two-scale summation (`power_saving`, `asymptotic`, `constant_pos_iff`, `constant_pos_of_unit_c3`).
