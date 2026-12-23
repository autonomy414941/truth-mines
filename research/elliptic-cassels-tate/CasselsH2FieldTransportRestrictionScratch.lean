import CasselsH2FieldTransportInflationScratch
import CasselsRelativeBrauerSemilinearScratch

set_option autoImplicit false
noncomputable section

namespace CasselsH2FieldTransportRestrictionScratch

open CategoryTheory Rep groupCohomology
open CasselsRelativeLocalCharacterScratch CasselsH2ActualGaloisTowerScratch
open CasselsRelativeH2FieldTransportScratch CasselsRelativeBrauerSemilinearScratch

variable {K C W C' W' : Type} [Field K] [Field C] [Field W] [Field C'] [Field W']
variable [Algebra K C] [Algebra C W] [Algebra K W] [IsScalarTower K C W]
variable [Algebra K C'] [Algebra C' W'] [Algebra K W'] [IsScalarTower K C' W']

/-- The actual subgroup restriction on field-unit cohomology
commutes with compatible field isomorphisms on all three levels. -/
theorem relativeH2FieldIso_restriction
    (eC : C ≃ₐ[K] C') (eW : W ≃ₐ[K] W')
    (h : ∀ x, eW (algebraMap C W x) = algebraMap C' W' (eC x)) :
    towerRestriction K C W ≫ (relativeH2SemilinearIso eC.toRingEquiv eW.toRingEquiv h).hom =
      (relativeH2FieldIso eW).hom ≫ towerRestriction K C' W' := by
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext s x
    rfl
  · apply LinearMap.ext
    intro x
    rfl

#print axioms relativeH2FieldIso_restriction

end CasselsH2FieldTransportRestrictionScratch
