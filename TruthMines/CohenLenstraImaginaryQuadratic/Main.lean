module

public import TruthMines.CohenLenstraImaginaryQuadratic.BhargavaCubes
public import TruthMines.CohenLenstraImaginaryQuadratic.CubicDavenportReduction
public import TruthMines.CohenLenstraImaginaryQuadratic.CubicLocalDensity
public import TruthMines.CohenLenstraImaginaryQuadratic.CubicSquarefulTail
public import TruthMines.CohenLenstraImaginaryQuadratic.CubicSurjectionMoment
public import TruthMines.CohenLenstraImaginaryQuadratic.EulerProduct
public import TruthMines.CohenLenstraImaginaryQuadratic.GaussReducedForms
public import TruthMines.CohenLenstraImaginaryQuadratic.MomentInversion
public import TruthMines.CohenLenstraImaginaryQuadratic.PSylowSurjections
public import TruthMines.CohenLenstraImaginaryQuadratic.QBonferroni
public import TruthMines.CohenLenstraImaginaryQuadratic.QuadraticDiscriminant
public import TruthMines.CohenLenstraImaginaryQuadratic.Question
public import TruthMines.CohenLenstraImaginaryQuadratic.RadicandDensity
public import TruthMines.CohenLenstraImaginaryQuadratic.RelationLattices
public import TruthMines.CohenLenstraImaginaryQuadratic.UnramifiedExtensions

/-!
# Main target: Cohen–Lenstra heuristics for imaginary quadratic class groups

Target theorem module for the unit-rank-zero Cohen–Lenstra conjecture (`open-problems.md` L094,
64 pts) over imaginary quadratic fields `ℚ(√d)` (`d < 0` squarefree) at odd primes `p`.

Unconditional (`0` `sorry`) reduction chain established across the package:

1. `conjecture_of_surjection_moments` (`MomentInversion.lean`): reduces `Conjecture` across all
   exponents and ranks to `SurjectionMomentsConjecture` (`imagQuadSurjMoment H X → 1`).
2. `tendsto_imagQuadSurjMoment_iff_total_asymptotic` (`RadicandDensity.lean`): proves
   `|imagQuadRadicands X| = (3 / π ^ 2) X + O(√X)` and reduces `imagQuadSurjMoment H X → 1` to the
   total surjection asymptotic `(∑_{d ∈ imagQuadRadicands X} |Surj(Cl(K_d), H)|) / X → 3 / π ^ 2`.
3. `imagQuadClassSurjCount_eq_aut_mul_unramifiedExtCount`,
   `tendsto_imagQuadSurjMoment_iff_unramifiedExt_mean`, and
   `tendsto_imagQuadSurjMoment_iff_unramifiedExt_total` (`UnramifiedExtensions.lean`): proves via
   unconditional global class field theory (`ExtendedRiemannHypothesis.classFieldTheory : CFT.Full`)
   that `|Surj(Cl(K_d), H)| = |Aut(H)| · imagQuadUnramifiedExtCount H d` (counting unmarked
   subfields `L : IntermediateField ℚ ℂ` containing `imagQuadIntermediateField hd` unramified at all
   finite places with `Gal(L / K_d) ≃* H`).
4. `surjectionMomentsConjecture_iff_homMoments`, `card_injRelationGeneratorData_eq`, and
   `oddCyclicDegThreePresentation` (`RelationLattices.lean`): proves Pontryagin duality
   `|Surj(Cl(K_d), H)| = |Inj(H, Cl(K_d))|`, equivalence with unconstrained homomorphism moments
   `HomMomentsConjecture` (`imagQuadHomMoment H X → |Subgroup H|`), unit-group identification
   `|(𝓞 (ℚ(√d)))ˣ| = 2` for `d ∉ {-1, -3}`, and the `2 ^ N` principal-ideal relation-lattice
   parametrization with explicit degree-`3` (Bhargava-cube) relation bases.
5. `gaussReducedFormEquivClassGroup`, `gaussClassSection`, `mk_gaussClassSection`, and
   `gaussReducedForm_a_eq_one_iff` (`GaussReducedForms.lean`): proves the exact Gauss bijection
   `GaussReducedForm d ≃ ClassGroup (𝓞 (ℚ(√d)))`, height bound `3 * f.a ^ 2 ≤ imagQuadAbsDiscr d`,
   canonical reduced-ideal cross-section `gaussClassSection`, and characterization of the trivial
   class (`f.a = 1 ↔ f = principalGaussReducedForm hd`).
6. `bhargavaCubeEquivTripleGen`, `card_posHessianReducedCubicTuple_eq_surjCount`,
   `posHessianReducedCubicTuple_cusp_bounds`, and `card_oddCyclicLinkedBhargavaCubes_eq`
   (`BhargavaCubes.lean`): proves the exact Bhargava `2 × 2 × 2` integer-cube bijection for
   degree-`3` principal-ideal relations, automatic symmetry and `1`-to-`1` positive-`p`
   Hessian-reduced `ℤ⁴` parametrization of `C₃`-surjections with Davenport–Heilbronn cusp bounds
   (`D ≤ 4 a^3`, `3 p^2 ≤ 4 a`, `27 p^4 ≤ 16 D`), and the linked `2 × 2 × 2` Bhargava-cube
   parametrization for `C₅` and all odd cyclic groups `C_{2K+1}`.
7. `abs_sum_surjCount_zmod_three_sub_card_le` and `tendsto_cubicSieveDensity`
   (`CubicLocalDensity.lean`): connects the global `C₃`-surjection sum over `imagQuadRadicands X`
   to `posHessianFundFinset X`, evaluates the exact `2`-adic density `9 / 16` mod `4` and odd-prime
   cuspidal-cubic density `(1 - l ^ (-2)) ^ 2` mod `l ^ 2`, and proves CRT local density
   convergence to `36 / π ^ 4`.
8. `card_posHessianCuspStrip_le`, `card_posHessianBoxFinset_le`, `card_typeI_coprime_le`, and
   `card_typeI_dvd_p_le` (`CubicSquarefulTail.lean`): proves universal arithmetic-progression
   `(r₁, s)` fiber windows and three-zone `(p, q₁)` cusp-strip, box, and Type-I prime-square bounds.
9. `card_sl2z_orbit_posHessianBox_le`, `card_typeII_le`, and `card_squarefulTailFinset_le`
   (`CubicDavenportReduction.lean`): proves `SL₂(ℤ)` covariance, constructive Gauss reduction with
   `≤ 9` reduced orbit representatives, Davenport's projective-root Type-II reduction
   (`≤ C * X / l ^ 2`), and the uniform squareful-discriminant tail bound
   `≤ 150000 * X / Z + 2500 * X ^ (19 / 20)`.
10. `volume_K_strict_eq`, `tendsto_card_posHessianModFinset_div`,
    `tendsto_imagQuadSurjMoment_zmod_three`, `tendsto_imagQuadHomMoment_zmod_three`, and
    `tendsto_imagQuadUnramifiedCubicExt_mean` (`CubicSurjectionMoment.lean`): evaluates the 4D
    Tonelli volume `π ^ 2 / 12` of the real Hessian fundamental domain, proves the 4D
    geometry-of-numbers residue-class lattice asymptotic, and establishes the unconditional
    Davenport–Heilbronn `C₃`-surjection, `3`-torsion, and unramified-cubic-extension asymptotics.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Filter Topology

/-- Higher-order (`|H| ≥ 5`) arithmetic homomorphism-moment asymptotic over imaginary quadratic
class groups for odd primes `p` and finite abelian `p`-groups `H`. -/
private theorem imagQuad_hom_moments_higher
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (H : Type) [CommGroup H] [Fintype H] (hH : IsPGroup p H)
    (hcard5 : 5 ≤ Fintype.card H) :
    Tendsto (imagQuadHomMoment H) atTop (𝓝 (Fintype.card (Subgroup H) : ℝ)) := by
  sorry

/-- Arithmetic homomorphism-moment asymptotic over imaginary quadratic class groups: for every odd
prime `p` and every finite abelian `p`-group `H`, the empirical average of
`|Hom(H, Cl(𝓞_{ℚ(√d)}))|` over `d ∈ imagQuadRadicands X` converges to `|Subgroup H|` as `X → ∞`.
Groups of order `1` and `3` (`H ≃* C₃`) are proved unconditionally via `CubicSurjectionMoment`. -/
private theorem imagQuad_hom_moments : HomMomentsConjecture := by
  intro p hp hp2 H _ _ hH
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hH.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hk
  rcases k with _ | _ | k'
  · exact tendsto_imagQuadHomMoment_of_card_eq_one H (by simpa using hk)
  · rw [pow_one] at hk
    by_cases hp_eq3 : p = 3
    · exact tendsto_imagQuadHomMoment_of_card_eq_three H (hk.trans hp_eq3)
    · have hp5 : 5 ≤ p := by
        by_cases hp_eq4 : p = 4
        · subst hp_eq4; exfalso; exact absurd hp (by decide)
        · omega
      exact imagQuad_hom_moments_higher p hp hp2 H hH (by rw [hk]; exact hp5)
  · have h5 : 5 ≤ Fintype.card H := by
      rw [hk]
      calc
        5 ≤ 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (k' + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ p ^ (k' + 1 + 1) := Nat.pow_le_pow_left hp3 (k' + 1 + 1)
    exact imagQuad_hom_moments_higher p hp hp2 H hH h5

/-- Arithmetic surjection-moment asymptotic over imaginary quadratic class groups, deduced from
`imagQuad_hom_moments` via `surjectionMomentsConjecture_iff_homMoments`. -/
private theorem imagQuad_surjection_moments : SurjectionMomentsConjecture :=
  surjectionMomentsConjecture_iff_homMoments.mpr imagQuad_hom_moments

/-- **Cohen–Lenstra Conjecture for Imaginary Quadratic Class Groups**: for every odd prime `p`
and every finite abelian `p`-group `G`, the empirical proportion of imaginary quadratic fields
`ℚ(√d)` (`|disc(ℚ(√d))| ≤ X`) whose `p`-Sylow ideal class-group subgroup is isomorphic to `G`
tends to `cohenLenstraWeight p G` as `X → ∞`. -/
theorem cohen_lenstra_imaginary_quadratic : Conjecture :=
  conjecture_of_surjection_moments imagQuad_surjection_moments

end TruthMines.CohenLenstraImaginaryQuadratic
