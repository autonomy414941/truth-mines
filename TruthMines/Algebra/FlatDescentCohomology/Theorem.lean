module

public import TruthMines.Algebra.FlatDescentCohomology.Statement
import TruthMines.Algebra.FlatDescentCohomology.Proof.CounitContraction

/-!
# Theorems on Faithfully Flat Descent Cohomology

Public theorem gateway for [Stacks Project, Lemma 59.16.4 (tag 03OA)](https://stacks.math.columbia.edu/tag/03OA).
-/

universe u

namespace TruthMines.Algebra.FlatDescentCohomology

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
