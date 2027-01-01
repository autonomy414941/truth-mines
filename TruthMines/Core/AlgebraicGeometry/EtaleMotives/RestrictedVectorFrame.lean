/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.QuotientPivotNeighborhood
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.KernelOfUnitCoordinate
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TensorModuleFrames
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Restriction of vector frames and their marked columns -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X : Scheme.{u}} {E L : X.Modules} {U V W : X.Opens} {d : ℕ}
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restriction on the actual slice site, keeping the marked basis. -/
def restrictVectorFrame (e : OpenVectorFrame E U d) (h : V ≤ U) : OpenVectorFrame E V d := by
  let F := SheafOfModules.overMap X.ringCatSheaf (homOfLE h)
  let A := fun _ : Fin d ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
  have : F.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  exact (Functor.mapBiproduct F A).symm ≪≫ F.mapIso e ≪≫
    (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app E

/-- Evaluation of the i-th marked column is the ordinary basis section. -/
theorem column_at_one (e : OpenVectorFrame E U d) (h : W ≤ U) (i : Fin d) :
    (biproduct.ι _ i ≫ e.hom).val.app (op (Over.mk (homOfLE h))) (1 : Γ(X,W)) = sectionBasis e h i := by
  apply (frameCoordinates e h).injective
  ext j
  rw [coordinates_apply]
  change ((biproduct.ι _ i ≫ e.hom) ≫ e.inv ≫ biproduct.π _ j).val.app (op (Over.mk (homOfLE h))) (1 : Γ(X,W)) = _
  by_cases hij : i = j
  · subst j; simp [sectionBasis, Pi.basisFun_apply]
  · simp [sectionBasis, Pi.basisFun_apply, hij, Ne.symm hij]
    rfl

theorem restrictVectorFrame_column (e : OpenVectorFrame E U d) (h : V ≤ U)
    (hv : W ≤ V) (i : Fin d) :
    sectionBasis (restrictVectorFrame e h) hv i = sectionBasis e (hv.trans h) i := by
  rw [← column_at_one, ← column_at_one]
  let F := SheafOfModules.overMap X.ringCatSheaf (homOfLE h)
  let A := fun _ : Fin d ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
  have : F.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  have H : biproduct.ι _ i ≫ (restrictVectorFrame e h).hom =
      F.map (biproduct.ι A i ≫ e.hom) ≫ (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).hom.app E := by
    simp only [restrictVectorFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapBiproduct_inv,
      Functor.mapIso_hom, biproduct.ι_desc_assoc, Functor.map_comp, Category.assoc, F, A]
    rfl
  rw [H]
  rfl
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
