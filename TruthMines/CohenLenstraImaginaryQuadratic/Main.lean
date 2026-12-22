module

public import TruthMines.CohenLenstraImaginaryQuadratic.BhargavaCubes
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
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

/-- Arithmetic homomorphism-moment asymptotic over imaginary quadratic class groups: for every odd
prime `p` and every finite abelian `p`-group `H`, the empirical average of
`|Hom(H, Cl(𝓞_{ℚ(√d)}))|` over `d ∈ imagQuadRadicands X` converges to `|Subgroup H|` as `X → ∞`. -/
private theorem imagQuad_hom_moments : HomMomentsConjecture := by
  sorry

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
