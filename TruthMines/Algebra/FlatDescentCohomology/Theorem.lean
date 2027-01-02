module

public import TruthMines.Algebra.FlatDescentCohomology.Statement
import TruthMines.Algebra.FlatDescentCohomology.Proof.CounitContraction

/-!
# Theorems on Faithfully Flat Descent Cohomology

Public theorem gateway for the generic additive-adjunction unit complex and
[Stacks Project, Lemma 59.16.4 (tag 03OA)](https://stacks.math.columbia.edu/tag/03OA).
-/

universe u v u' v'

namespace TruthMines.Algebra.FlatDescentCohomology

public theorem additive_adjunction_unit_complex :
    Claim.additive_adjunction_unit_complex.{u, v, u', v'} := by
  intro C _ _ D _ _ F G adj _ _ M
  refine ⟨augmentedUnit_naturality adj M,
    ⟨augmentedDifferential_comp adj M, fun _ => rfl, fun n => ?_⟩,
    augmentedDifferential_eq_sum adj M,
    contraction_unit adj M,
    contraction_naturality adj M,
    contraction_zero adj M,
    contraction_succ adj M⟩
  unfold augmentedComplex
  exact CochainComplex.of_d _ _ n

public theorem moduleDifferential_coface_structure :
    Claim.moduleDifferential_coface_structure.{u} := by
  intro R A _ _ f M
  exact ⟨moduleFace_zero f M, moduleFace_succ f M,
    moduleDifferential_eq_sum f M,
    moduleDifferential_comp f M⟩

public theorem faithfullyFlat_augmented_exact :
    Claim.faithfullyFlat_augmented_exact.{u} := by
  intro R A _ _ f hf M
  exact ⟨moduleAmitsur_injective f M hf, moduleAmitsur_exact f M hf,
    moduleDifferential_comp f M, moduleAugmentedAmitsur_exactAt f M hf⟩

public theorem faithfullyFlat_cohomology :
    Claim.faithfullyFlat_cohomology.{u} := by
  intro R A _ _ f hf M
  exact ⟨moduleAmitsur_hcomp f M,
    moduleAmitsur_exactAt_succ f M hf,
    moduleAmitsur_homology_isZero f M hf,
    moduleAmitsur_homology_zero f M hf,
    (moduleAmitsur_cycles_iso f M hf).hom,
    moduleAmitsur_cycles_hom_homologyπ f M hf,
    moduleAmitsur_cycles_hom_iCycles f M hf⟩

end TruthMines.Algebra.FlatDescentCohomology
