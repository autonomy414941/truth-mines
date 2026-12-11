# Serre Uniformity and Abelian Torsion Barriers

Pure-kernel Lean 4 formalization of Galois-image barriers, complex-multiplication lattice
obstructions, effective-epimorphism base-change reductions, and cross-regime specializations for
Alpöge's `SerreUniformityQuestion.lean` and `TorsionConjecture.lean`.

## Modules

* `SerreGaloisImageAndCmObstructions.lean`:
  * Verbatim `SerreUniformityQuestion` definitions and `Statement`.
  * `SL(2, ZMod p)` / `GL(2, ZMod p)` action barriers: `sl2_no_nonzero_fixed_vector`,
    `sl2_no_invariant_line`, `containsSpecialLinear_implies_no_rational_p_torsion`,
    `containsSpecialLinear_implies_no_rational_p_isogeny`, `sl2_perfect_of_prime_five_le`
    (via Whitehead transvection-diagonal identities), and `det_proper_subgroup_blocks_full`.
  * Lattice CM obstructions: `cm_multiplier_quadratic_order`, `gaussianPeriodPair_g₃_eq_zero`,
    `gaussianPeriodPair_g₂_re_pos` (via 4-fold symmetry and axial/off-axis domination
    `4 > (7/4)² = 49/16`), and `j1728_family_fails_withoutComplexMultiplication`.
  * Regime reductions: `strongUniformity_implies_serreUniformityRatAbove`,
    `serreUniformity_implies_serreUniformityRatAbove`, and
    `largeImageAbove_implies_rational_torsion_prime_bound`.
* `AbelianTorsionAndGaloisBarriers.lean`:
  * Verbatim `TorsionConjecture` definitions and `Statement`.
  * `specMap_epi_of_field` (via `isRegularEpi_of_flat_of_surjective_of_isAffine`),
    `baseChangePoint_injective`, `baseChangePoint_galois_fixed`, `baseChangePoint_isOfFinOrder`,
    and `torsionCM_second_conjunct_of_first`.
  * `arithmeticAction_one`, `arithmeticAction_mul`, `arithmeticAction_isOfFinOrder`,
    `cmSubfield`, and `cmFieldProperties_cyclotomic` (`∀ ζ, IsOfFinOrder ζ → IsCM ζ`).
  * `elliptic_largeImage_excludes_rational_torsion_order`.
* `Questions.lean`: `#frontier` registrations (`SerreUniformityConjecture`,
  `AbelianTorsionConjecture`, and four proved theorem packages).
