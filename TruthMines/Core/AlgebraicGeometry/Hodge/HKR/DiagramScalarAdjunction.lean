module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramScalarExtension
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-! # Universal property of the chartwise diagonal tensor

The explicit pointwise tensor functor is left adjoint to the native
restriction of scalar presheaves. No flatness of the multiplication
map and no global projectivity of bar terms is needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open DiagramExtension

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type v} [Category.{w} C] {R S : Cᵒᵖ ⥤ CommRingCat.{u}} (a : R ⟶ S)

private theorem transpose_unit {A B : CommRingCat.{u}} (φ : A ⟶ B) (M : ModuleCat.{u} A)
    (N : ModuleCat.{u} B) (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N) (x : M) :
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv M N).symm g ((1 : B) ⊗ₜ[A,φ.hom] x) = g x :=
  ConcreteCategory.congr_hom (((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv M N).apply_symm_apply g) x

/-- The usual tensor–restriction adjunction glues on the full category of
module presheaves. The unit is `m ↦ 1 ⊗ m` simultaneously on all charts. -/
def diagramExtensionHomEquiv (M : PresheafOfModulesOfCommRing.{u} R)
    (N : PresheafOfModulesOfCommRing.{u} S) :
    ((diagramExtension a).obj M ⟶ N) ≃ (M ⟶ (PresheafOfModulesOfCommRing.restrictScalars a).obj N) where
  toFun t := PresheafOfModulesOfCommRing.homMk
    (fun U => (ModuleCat.extendRestrictScalarsAdj (a.app U).hom).homEquiv _ _ (t.app U)) (by
      intro U V g
      ext x
      have h := PresheafOfModules.naturality_apply t g (unitTensor a M U x)
      change t.app V (transition a M g (unitTensor a M U x)) = N.map g (t.app U (unitTensor a M U x)) at h
      rw [transition_unit] at h
      exact h)
  invFun t := PresheafOfModulesOfCommRing.homMk
    (fun U => ((ModuleCat.extendRestrictScalarsAdj (a.app U).hom).homEquiv _ (N.obj U)).symm (t.app U)) (by
      intro U V g
      apply scalarExtension_hom_ext (a.app U)
      intro x
      let l := fun U => ((ModuleCat.extendRestrictScalarsAdj (a.app U).hom).homEquiv (M.obj U) (N.obj U)).symm (t.app U)
      change l V (transition a M g (unitTensor a M U x)) = N.map g (l U (unitTensor a M U x))
      rw [transition_unit]
      exact (transpose_unit (a.app V) _ _ (t.app V) (M.map g x)).trans
        ((PresheafOfModules.naturality_apply t g x).trans
          (congrArg (fun y : N.obj U => N.map g y) (transpose_unit (a.app U) _ _ (t.app U) x).symm)))
  left_inv t := by
    ext U : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (a.app U).hom).homEquiv _ _).symm_apply_apply _
  right_inv t := by
    ext U : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (a.app U).hom).homEquiv _ _).apply_symm_apply _

/-- Genuine left adjoint on diagrams of modules, not just an objectwise
tensor operation. -/
def diagramExtensionAdjunction :
    diagramExtension a ⊣ PresheafOfModulesOfCommRing.restrictScalars.{u} a :=
  Adjunction.mkOfHomEquiv
    { homEquiv := diagramExtensionHomEquiv a
      homEquiv_naturality_left_symm := fun f g => by
        ext U : 1
        exact (ModuleCat.extendRestrictScalarsAdj (a.app U).hom).homEquiv_naturality_left_symm (f.app U) (g.app U)
      homEquiv_naturality_right := fun f g => by
        ext U : 1
        exact (ModuleCat.extendRestrictScalarsAdj (a.app U).hom).homEquiv_naturality_right (f.app U) (g.app U) }

instance : (diagramExtension a).Additive := (diagramExtensionAdjunction a).left_adjoint_additive

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
