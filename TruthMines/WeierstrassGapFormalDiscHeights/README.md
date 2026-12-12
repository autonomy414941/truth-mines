# Positive-Genus Weierstrass-Gap Formal-Disc Heights

Pure-kernel Lean 4 formalization analyzing the positive-genus (`g ≥ 1`) formal-disc subalgebra
height predicates (`MilnorWood.IsPointedCurve`, `MilnorWood.IsDisc`, `MilnorWood.HeightLe`) from
Levent Alpöge's December 2026 41-file statement release (`SharpMordellConjecture.lean`, lines
44–65).

## Module Overview

- `WeierstrassSemigroupFiltration.lean`:
  - `IsWeierstrassPointedSubalgebra`, `FormalIsDisc`, and `FormalHeightLe` modeling
    `MilnorWood.IsPointedCurve` (with `Algebra.Smooth` separated out to test its necessity),
    `MilnorWood.IsDisc`, and `MilnorWood.HeightLe`.
  - Classical numerical-semigroup non-gap bound (`weierstrass_nongap_of_two_mul_genus_le`: every
    `k ≥ 2g` is a non-gap, hence every gap lies in `[1, 2g - 1]`), pure algebraic Riemann–Roch
    dimension formula (`finrank_poleFiltration_eq`: `dim_F A_{≤ k} = k + 1 - g` for all `k ≥ 2g`),
    and nonarchimedean `[2g, 4g] → [2g, ∞)` monic unit-coefficient propagation
    (`formalIsDisc_nonarchimedean_all_poles_ge`).
  - All-genus singular `g`-cusp obstruction (`cuspSubalgebra_formalHeightLe_all`,
    `cuspSubalgebra_not_bddBelow_formalHeightLe` for all `g ≥ 1`), scoped specifically to
    `MilnorWood.HeightLe` (`FormalHeightLe g`) and showing `Algebra.Smooth F A` is essential in
    `MilnorWood.IsPointedCurve g A`.
- `EllipticFormalDiscHeightBounds.lean`:
  - Picard power-series construction of `ellipticSubalgebra a₄ a₆ ⊂ F⸨X⸩` satisfying
    `y_ell^2 = x_ell^3 + a₄ x_ell + a₆` and `IsWeierstrassPointedSubalgebra 1`.
  - Coordinate-free upper-triangular Laurent coefficient isolation
    (`formalIsDisc_one_elliptic_invariant_bounds`) across **every** witness allowed by
    `MilnorWood.HeightLe 1` (arbitrary finite number-field extensions `E / F` and independently
    chosen place-by-place `F`-algebra embeddings `ι_v`), establishing the curve-uniform global
    lower bound `-(Module.finrank ℚ F : ℝ) * (Real.log ellipticArchCap / 12) ≤ h`
    (`elliptic_formalHeightLe_one_lower_bound`, `elliptic_bddBelow_formalHeightLe_one`).
  - Exact Bézout-ultrametric rational base-change height formula (`logHeight₁_ratCast_eq_finrank_mul`),
    extension-independent rational $j$-invariant lower bound
    (`elliptic_rat_formalHeightLe_one_ge_jInvariant_height`), and non-weakening Frey–Hellegouarch
    reduction (`freyElliptic_formalHeightLe_one_ge_abc_height`).
- `Questions.lean`: Frontier registry for the settled theorems and the remaining higher-genus
  (`g ≥ 2`) smooth pointed-curve lower-bound question.
