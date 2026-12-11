---
status: obstructed
summary: Unconditional two-clause collapse of Alpöge's PolynomialValues.Statement (AnySector.DegreeTwo → SectorPacking), exact parabolic sector slope formula, d ≥ 3 cone-vanishing barrier, and exact reduction of quadratic FewIfBelow to canonical norm forms u^2 + D v^2.
---

# `PolynomialValues` two-clause sector collapse and quadratic `FewIfBelow` reduction

Checked on 2026-12-11. In Levent Alpöge's 41 Lean 4 problem statements (`PolynomialValues.lean`,
released December 7, 2026; [Waterloo commentary, §38](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-PolynomialValues)
and [§XI](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#sec-XI)),
`PolynomialValues.Statement` conjoins three assertions:
1. `FewIfBelow`: every `f : MvPolynomial (Fin 2) ℚ` bounded below on `ℤ × ℤ` satisfies Landau's
   `O(N / √(log N))` value-count bound (`LandauFew f`);
2. `AnySector.DegreeTwo`: every `f : MvPolynomial (Fin 2) ℝ` bijecting `(ℤ × ℤ) ∩ sector s t`
   (`s < t`) onto `ℕ` has `f.totalDegree = 2`;
3. `SectorPacking`: every `f : MvPolynomial (Fin 2) ℝ` bijecting `{z : ℕ × ℕ | z.2 ≤ α z.1}`
   (`0 < α`) onto `ℕ` has `f.totalDegree = 2 ∧ ¬ Irrational α`.

Classical background includes Landau (1908) and Bernays (1912) on the `c N / √(log N)` count of
integers represented by positive-definite binary quadratic forms, Fueter and Pólya (1923,
[PDF](https://ngzh.ch/wp-content/uploads/2024/07/68_14.pdf)) on quadratic bijections `ℕ × ℕ → ℕ`,
Lew and Rosenberg (*J. Number Theory* 10 (1978), Parts I & II,
[doi:10.1016/0022-314X(78)90035-5](https://doi.org/10.1016/0022-314X(78)90035-5),
[doi:10.1016/0022-314X(78)90036-7](https://doi.org/10.1016/0022-314X(78)90036-7)) on quadratic
sector bijections (parabolic discriminant and slope rationality) and degree-`3`/`4` exclusion, and
Nathanson (*J. Algebra Appl.* 13 (2014), 1350165) on rational semigroup-sector Cantor polynomials.

## Verified reductions and structural classifications (`TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew`)

- **Unconditional degree-`≤ 2` `SectorPacking` and exact parabolic slope formula.**
  Using Jacobi quadratic reciprocity (`jacobiSym.quadratic_reciprocity_one_mod_four'`) and
  Dirichlet's theorem on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`,
  `Nat.forall_exists_prime_gt_and_zmodEq`), `sector_quad_discr_eq_zero` rules out all non-square
  discriminants across `ℤ × ℤ` (via prime-square `p ‖ V² - Δ U²` obstructions) and all positive
  square discriminants `b² - 4 a c = s² > 0` on `sectorSet α` (via cone-kernel collisions or
  large-prime factorization bounds). Primitive parabolic factorization
  `2 f(x, y) = r₀ (p x + q y)² + d x + e y + f₀` (`1 ≤ r₀`, `1 ≤ p`, `p.Coprime q.natAbs`) and
  asymptotic comparison of `#parabolicSliceFinset α p q K` (`parabolic_sector_exact_slope`) prove
  `f.totalDegree = 2`, `q = -m ≤ 0`, and `α = (r₀ p²) / (1 + r₀ p m) ∈ ℚ` (`¬ Irrational α`),
  giving a pure-kernel proof of the quadratic slope rationality theorem of Lew–Rosenberg (1978,
  Part I).
- **Cross-clause elimination of `SectorPacking` (`AnySector.DegreeTwo → SectorPacking`).**
  Identifying `(ℤ × ℤ) ∩ sector 0 (Real.arctan α)` (`0 < α`) with `{z : ℕ × ℕ | z.2 ≤ α z.1}`
  (`int_mem_sector_zero_arctan_iff`) shows that `AnySector.DegreeTwo` immediately forces
  `f.totalDegree = 2` for any `SectorPacking` candidate, whereupon `sectorPacking_of_totalDegree_le_two`
  supplies `¬ Irrational α` unconditionally (`anySector_degreeTwo_implies_sectorPacking`). This
  eliminates Clause (c) (`SectorPacking`) from `PolynomialValues.Statement` without weakening
  (`polynomialValuesStatement_iff_fewIfBelow_and_degreeTwo`), a redundancy not listed in §XI of the
  Waterloo 41-statement audit.
- **Quadratic `FewIfBelow` trichotomy and exact reduction to canonical norm forms `u² + D v²`.**
  For `f : MvPolynomial (Fin 2) ℚ` of `f.totalDegree ≤ 2` with homogeneous discriminant
  `Δ = B² - 4 A C`: every hyperbolic polynomial (`Δ > 0`) fails `BddBelow` along an explicit
  rational-axis lattice ray `(2 A) X₀ + B Y₀ = 0` (`not_bddBelow_integerEvaluation_of_pos_discriminant`);
  every bounded-below parabolic polynomial (`Δ = 0`) collapses via `2 A E = B D` to an affine
  square of one integer linear form (`#T = O(√N)`), satisfying `LandauFew f` unconditionally
  (`fewIfBelow_of_parabolic_quadratic`); and completing the square over `ℤ` for `Δ < 0` yields the
  exact non-weakening equivalence `fewIfBelow_totalDegree_le_two_iff_normFormLandauFew` between
  degree-`≤ 2` `FewIfBelow` and `NormFormLandauFew` (`LandauFew (X₀² + D X₁²)` for all `1 ≤ D`).

## Verified obstructions for first-pass approaches

- **All-degree `d ≥ 3` sector bijections concentrate along cone-vanishing rays.**
  Naive volume/growth counting rules out degree `d ≥ 3` on `sectorSet α` only when the top
  homogeneous part `topRayPoly f d θ = f_d(1, θ)` is bounded away from zero on `[0, α]`
  (`higher_degree_pos_top_part_not_surjOn_sector`, `#preimages ≤ O(N^{2/3}) < N + 1`). When `f`
  bijects `sectorSet α` onto `ℕ` with `d ≥ 3`, `higher_degree_sectorPacking_forces_cone_zero`
  proves that `0 ≤ topRayPoly f d θ` across `[0, α]` and `topRayPoly f d θ₀ = 0` for at least one
  ray `θ₀ ∈ [0, α]`, so ruling out `d ≥ 5` (`AnySector.DegreeTwo`) requires controlling sub-leading
  jets in cuspidal neighborhoods around multiple-root rays `θ₀ ∈ [0, α]`.
- **Qualitative Dirichlet primes-in-AP does not yet yield `NormFormLandauFew` in pure Mathlib.**
  While `Mathlib.NumberTheory.LSeries.PrimesInAP` proves qualitative infinitude and divergence of
  `∑_{p ≡ a (q)} 1/p`, deducing `NormFormLandauFew` (`#T ≤ C N / √(log N)` for `u² + D v²`) via the
  Landau–Bernays–Selberg sieve requires a quantitative lower bound
  `∑_{p ≤ z, (-D / p) = -1} 1/p ≥ (1/2) log log z - O_D(1)` (Mertens' theorem in arithmetic
  progressions with quantitative remainder), isolating the exact analytic ingredient remaining for
  the elliptic degree-`2` case of `FewIfBelow`.
