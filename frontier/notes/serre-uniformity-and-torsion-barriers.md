---
status: active
---

# Serre uniformity and abelian torsion barriers

Checked on 2026-12-11. This note records the pure-kernel Lean 4 formalization in
`TruthMines.SerreUniformityAndTorsionBarriers` targeting Alpöge's
`SerreUniformityQuestion.lean` and `TorsionConjecture.lean`.

## Open frontier

- **`SerreUniformityConjecture`**: `SerreUniformityQuestion.Statement`
  (`LargeImageAbove (2^2^2^20)`, `StrongUniformity`, `SerreUniformity`,
  `SerreUniformityRatAbove (2^2^161)`).
- **`AbelianTorsionConjecture`**: `TorsionConjecture.Statement`
  (`Torsion` and `CMFieldProperties`).

## Verified pure-kernel results and obstructions

1. **Galois-image torsion, isogeny, and commutator barriers (`SL(2, ZMod p)` / `GL(2, ZMod p)`)**:
   - `sl2_no_nonzero_fixed_vector` (`p ≥ 2`) and `sl2_no_invariant_line` (`p` prime) yield
     unconditional exclusions of `F`-rational `p`-torsion (`containsSpecialLinear_implies_no_rational_p_torsion`)
     and `F`-rational cyclic `p`-isogenies (`containsSpecialLinear_implies_no_rational_p_isogeny`)
     from `ContainsSpecialLinear W p`.
   - `sl2_perfect_of_prime_five_le` proves `[SL(2, ZMod p), SL(2, ZMod p)] = ⊤` for all primes
     `p ≥ 5` via Whitehead's transvection-diagonal identities and `[diag(2, 2⁻¹), E_ij(c)]`.
   - `det_proper_subgroup_blocks_full` shows why `¬ (p : ℤ) ∣ discr F` is essential whenever the
     determinant image lies in a proper subgroup of `(ZMod p)ˣ`.
2. **CM lattice quadratic-order obstruction and infinite `j = 1728` family**:
   - `cm_multiplier_quadratic_order` shows any lattice endomorphism satisfies `α² - t α + n = 0`
     over `ℤ` with `t² - 4n < 0` when `α.im ≠ 0`.
   - `gaussianPeriodPair_g₃_eq_zero` and `gaussianPeriodPair_g₂_re_pos` establish `g₃ = 0` and
     `g₂.re > 0` for `ℤ + ℤ i` purely from 4-fold symmetry and axial domination (`4 > (7/4)² = 49/16`).
   - `j1728_family_fails_withoutComplexMultiplication` proves every `y² = x³ + a x` (`a : ℚ`,
     `a ≠ 0`) is elliptic (`Δ ≠ 0`) and fails `WithoutComplexMultiplication`.
3. **Effective-epimorphism base-change reduction and cyclotomic CM**:
   - `specMap_epi_of_field` establishes `Epi (specMap i)` for any field homomorphism `i : F →+* R`
     (`Nontrivial R`), yielding `baseChangePoint_injective` and `torsionCM_second_conjunct_of_first`:
     bounding CM-fixed geometric torsion unconditionally bounds `K`-rational torsion.
   - `cmSubfield` and `cmFieldProperties_cyclotomic` prove `{x : Algebraic | IsCM x}` is a subfield
     containing every root of unity (`∀ ζ, IsOfFinOrder ζ → IsCM ζ`).
4. **Cross-regime specializations**:
   - `strongUniformity_implies_serreUniformityRatAbove` and `serreUniformity_implies_serreUniformityRatAbove`
     specialize `StrongUniformity` and `SerreUniformity` to `F = ℚ`.
   - `largeImageAbove_implies_rational_torsion_prime_bound` and
     `elliptic_largeImage_excludes_rational_torsion_order` connect `LargeImageAbove c` to
     explicit prime-order exclusion of `F`-rational torsion on non-CM elliptic curves.
