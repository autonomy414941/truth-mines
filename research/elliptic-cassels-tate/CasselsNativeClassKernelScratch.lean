import CasselsGlobalIdeleClassH2SizeScratch
import CasselsClassImageComparisonScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeClassKernelScratch

open CategoryTheory Rep groupCohomology
open CasselsActualIdeleSequenceScratch CasselsIdeleClassTowerScratch
open CasselsGlobalIdeleClassH2SizeScratch CasselsClassImageComparisonScratch
open scoped Classical

variable (K C W : Type) [Field K] [Field C] [Field W]
variable [NumberField K] [NumberField C] [NumberField W]
variable [Algebra K C] [Algebra K W] [Algebra C W] [IsScalarTower K C W]
variable [IsGalois K C] [IsGalois K W] [IsGalois C W]

abbrev toClassH2 : H2 (ideleRep K W) →+ classH2 K W :=
  ((groupCohomology.functor ℤ Gal(W/K) 2).map
    (classRepMap (K := K) (L := W))).hom.toAddMonoidHom

private abbrev S :=
  HInfRes (classRep K W) (kernelOnAut K C W) 2

/-- The actual inflation kernel is covered by idèles once one
idele class in it has the full arithmetic degree as its order. The
inequality and exact sequence are the native class-formation ones. -/
theorem class_inflation_is_idele_of_full_order
    (z : H2 (ideleRep K W))
    (hr : (S K C W).g (toClassH2 K W z) = 0)
    (ho : Module.finrank K C ≤ addOrderOf (toClassH2 K W z))
    (x : (S K C W).X₁) :
    ∃ y : H2 (ideleRep K W), toClassH2 K W y = (S K C W).f x := by
  let T := S K C W
  let e : classH2 K C ≃ T.X₁ := (towerLowerIso K C W 2).toLinearEquiv.toEquiv
  have hSize := global_classH2_size_le_degree K C
  letI : Finite (classH2 K C) := hSize.1
  letI : Finite T.X₁ := Finite.of_equiv _ e
  have hc : Nat.card T.X₁ ≤ addOrderOf (toClassH2 K W z) := by
    rw [← Nat.card_congr e]
    exact hSize.2.trans ho
  have he := class_tower_H2_exact K C W
  have hRange := image_in_second_range_of_full_order T.f.hom.toAddMonoidHom
    T.g.hom.toAddMonoidHom (toClassH2 K W) he.1 he.2 (toClassH2 K W z)
    hr ⟨z,rfl⟩ hc
  exact hRange ⟨x,rfl⟩

#print axioms class_inflation_is_idele_of_full_order

end CasselsNativeClassKernelScratch
