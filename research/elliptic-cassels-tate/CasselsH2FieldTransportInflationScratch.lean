import CasselsRelativeH2FieldTransportScratch
import CasselsH2ActualGaloisTowerScratch

open CategoryTheory Rep groupCohomology
open CasselsRelativeH2FieldTransportScratch CasselsH2ActualGaloisTowerScratch

set_option autoImplicit false
noncomputable section

namespace CasselsH2FieldTransportInflationScratch

variable {K E W E' W' : Type} [Field K] [Field E] [Field W] [Field E'] [Field W']
variable [Algebra K E] [Algebra K W] [Algebra K E'] [Algebra K W']

private theorem autCongr_symm_commutes (e : W ≃ₐ[K] W') (s : Gal(W'/K)) (a : W) :
    e ((e.autCongr.symm s) a) = s (e a) := by
  change e (e.symm (s (e a))) = _
  exact e.apply_symm_apply _

variable [Algebra E W] [IsScalarTower K E W] [Algebra E' W'] [IsScalarTower K E' W']
variable [Normal K E] [Normal K E']

private theorem restriction_conj_commutes
    (eE : E ≃ₐ[K] E') (eW : W ≃ₐ[K] W')
    (h : ∀ x, eW (algebraMap E W x) = algebraMap E' W' (eE x)) :
    (AlgEquiv.restrictNormalHom E).comp eW.autCongr.symm.toMonoidHom =
      eE.autCongr.symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom E') := by
  ext s a
  apply (algebraMap E W).injective
  apply eW.injective
  let u : Gal(W/K) := eW.autCongr.symm s
  let v : Gal(E'/K) := s.restrictNormal E'
  change eW (algebraMap E W ((u.restrictNormal E) a)) =
    eW (algebraMap E W ((eE.autCongr.symm v) a))
  calc
    _ = eW (u (algebraMap E W a)) := congrArg eW (u.restrictNormal_commutes E a)
    _ = s (eW (algebraMap E W a)) := autCongr_symm_commutes eW s _
    _ = s (algebraMap E' W' (eE a)) := congrArg s (h a)
    _ = algebraMap E' W' (v (eE a)) := (s.restrictNormal_commutes E' (eE a)).symm
    _ = algebraMap E' W' (eE ((eE.autCongr.symm v) a)) :=
      congrArg (algebraMap E' W') (autCongr_symm_commutes eE v a).symm
    _ = _ := (h _).symm

/-- Transport across a commuting square of actual field inclusions
preserves the genuine inflation map on field-unit cohomology. -/
theorem relativeH2FieldIso_inflation
    (eE : E ≃ₐ[K] E') (eW : W ≃ₐ[K] W')
    (h : ∀ x, eW (algebraMap E W x) = algebraMap E' W' (eE x)) :
    towerInflation K E W ≫ (relativeH2FieldIso eW).hom =
      (relativeH2FieldIso eE).hom ≫ towerInflation K E' W' := by
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr (restriction_conj_commutes eE eW h)
  apply LinearMap.ext
  intro a
  apply congrArg Additive.ofMul
  apply Units.ext
  exact h a.toMul.val

#print axioms relativeH2FieldIso_inflation

end CasselsH2FieldTransportInflationScratch
