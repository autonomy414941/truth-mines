import CasselsRelativeBrauerSemilinearScratch
import CasselsH2ActualGaloisTowerScratch

set_option autoImplicit false
noncomputable section

namespace CasselsSemilinearBrauerTowersScratch

open CategoryTheory Rep groupCohomology
open CasselsRelativeBrauerSemilinearScratch CasselsH2ActualGaloisTowerScratch
open CasselsRelativeLocalCharacterScratch

variable {B C W B' C' W' : Type}
variable [Field B] [Field C] [Field W] [Field B'] [Field C'] [Field W']
variable [Algebra B C] [Algebra B W] [Algebra C W] [IsScalarTower B C W]
variable [Algebra B' C'] [Algebra B' W'] [Algebra C' W'] [IsScalarTower B' C' W']
variable (eB : B ≃+* B') (eC : C ≃+* C') (eW : W ≃+* W')
variable (hBC : ∀ x, eC (algebraMap B C x) = algebraMap B' C' (eB x))
variable (hBW : ∀ x, eW (algebraMap B W x) = algebraMap B' W' (eB x))
variable (hCW : ∀ x, eW (algebraMap C W x) = algebraMap C' W' (eC x))

/-- Changing the presentation of genuine field extensions transports
the actual restriction of Brauer classes. -/
theorem semilinear_restriction :
    towerRestriction B C W ≫ (relativeH2SemilinearIso eC eW hCW).hom =
      (relativeH2SemilinearIso eB eW hBW).hom ≫ towerRestriction B' C' W' := by
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext s x
    rfl
  · apply LinearMap.ext
    intro x
    rfl

variable [Normal B C] [Normal B' C']

include hCW in
/-- The reverse conjugations used to pull back cochains also preserve
restriction of automorphisms to the middle field. -/
theorem semilinear_normalRestriction :
    (AlgEquiv.restrictNormalHom C : Gal(W/B) →* _).comp
      (semilinearAutEquiv eB eW hBW).symm.toMonoidHom =
    (semilinearAutEquiv eB eC hBC).symm.toMonoidHom.comp
      (AlgEquiv.restrictNormalHom C' : Gal(W'/B') →* _) := by
  ext s x
  let g := (semilinearAutEquiv eB eW hBW).symm s
  let t := s.restrictNormal C'
  let q := (semilinearAutEquiv eB eC hBC).symm t
  change g.restrictNormal C x = q x
  apply (algebraMap C W).injective
  apply eW.injective
  calc
    eW (algebraMap C W (g.restrictNormal C x)) = eW (g (algebraMap C W x)) :=
      congrArg eW (g.restrictNormal_commutes C x)
    _ = s (eW (algebraMap C W x)) := eW.apply_symm_apply _
    _ = s (algebraMap C' W' (eC x)) := congrArg s (hCW x)
    _ = algebraMap C' W' (t (eC x)) := (s.restrictNormal_commutes C' _).symm
    _ = algebraMap C' W' (eC (q x)) :=
      congrArg (algebraMap C' W') (eC.apply_symm_apply _).symm
    _ = eW (algebraMap C W (q x)) := (hCW _).symm

include hCW in
/-- Changing presentations in an actual tower commutes with inflation,
including the map on field units. -/
theorem semilinear_inflation :
    towerInflation B C W ≫ (relativeH2SemilinearIso eB eW hBW).hom =
      (relativeH2SemilinearIso eB eC hBC).hom ≫ towerInflation B' C' W' := by
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · exact semilinear_normalRestriction eB eC eW hBC hBW hCW
  · apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    exact hCW (show Additive Cˣ from x).toMul.val

#print axioms semilinear_restriction
#print axioms semilinear_inflation

end CasselsSemilinearBrauerTowersScratch
