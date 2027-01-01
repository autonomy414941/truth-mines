module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleFrames
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DenseModuleTensor

/-!
# The sheaf tensor product of actual scheme modules

The tensor is the established Core sheaf tensor from the geometric HKR
foundation (it uses Mathlib's native pointwise tensor and module
sheafification). We prove the additional frame results directly for
that object.
-/

@[expose] public section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TensorProduct
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
open PresheafOfModulesOfCommRing.Monoidal

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (M N : X.Modules)

private theorem nativeTensorMap_tmul {U V : X.Opensᵒᵖ} (f : U ⟶ V)
    (a : M.val.obj U) (b : N.val.obj U) :
    (sectionTensor (X.sheaf : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) M N).map f (a ⊗ₜ[X.sheaf.obj.obj U] b) =
      TensorProduct.tmul (X.sheaf.obj.obj V) (M := M.val.obj V) (N := N.val.obj V)
        (M.val.map f a) (N.val.map f b) :=
  tensorObj_map_tmul (R := X.sheaf.obj) (M₁ := M.val) (M₂ := N.val) f a b


/-- On a common frame chart, the tensor product of the two actual
rank-one module sections is itself a rank-one module with the product
frame. -/
def tensorFrameEquiv {U V : X.Opens} (e : OpenModuleFrame M U)
    (e' : OpenModuleFrame N U) (h : V ≤ U) :
    Γ(X,V) ≃ₗ[Γ(X,V)] (sectionTensor (X.sheaf : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) M N).obj (op V) :=
  (TensorProduct.rid Γ(X,V) Γ(X,V)).symm.trans
    (TensorProduct.congr (openFrameEquiv e h) (openFrameEquiv e' h))

@[simp]
theorem tensorFrameEquiv_apply {U V : X.Opens} (e : OpenModuleFrame M U)
    (e' : OpenModuleFrame N U) (h : V ≤ U) (r : Γ(X,V)) :
    tensorFrameEquiv M N e e' h r =
      (openFrameEquiv e h r) ⊗ₜ[Γ(X,V)] (openFrameEquiv e' h 1) := rfl

/-- The product frame equivalences commute with all restriction maps
on smaller opens of the chart. -/
theorem tensorFrameEquiv_restrict {U V W : X.Opens} (e : OpenModuleFrame M U)
    (e' : OpenModuleFrame N U) (h : V ≤ U) (hh : W ≤ V) (r : Γ(X,V)) :
    (sectionTensor (X.sheaf : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) M N).map (homOfLE hh).op (tensorFrameEquiv M N e e' h r) =
      tensorFrameEquiv M N e e' (hh.trans h) (X.presheaf.map (homOfLE hh).op r) := by
  calc
    _ = (M.presheaf.map (homOfLE hh).op (openFrameEquiv e h r)) ⊗ₜ[Γ(X,W)]
        (N.presheaf.map (homOfLE hh).op (openFrameEquiv e' h 1)) := by
      rw [tensorFrameEquiv_apply]
      exact nativeTensorMap_tmul M N (homOfLE hh).op
        (openFrameEquiv e h r) (openFrameEquiv e' h 1)
    _ = _ := by
      rw [openFrameEquiv_restrict, openFrameEquiv_restrict, map_one, tensorFrameEquiv_apply]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
