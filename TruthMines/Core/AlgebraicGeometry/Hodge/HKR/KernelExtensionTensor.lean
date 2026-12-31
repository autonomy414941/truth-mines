module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KernelScalarProjection

/-! # Extension of tensor products and composition on ring diagrams

These comparisons retain their unit-tensor formulas. They are used
together on the nonreduced middle term in the sequence of jets. -/
@[expose] public noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR GlobalHKR.DiagramExtension
universe u
variable {C : Type u} [Category.{u} C] {R E J : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (a : R ⟶ E) (q : E ⟶ J)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev extendCompChart (T : PresheafOfModulesOfCommRing.{u} R) (U : Cᵒᵖ) :=
  (ModuleCat.extendScalarsComp (a.app U).hom (q.app U).hom).app (T.obj U)

theorem extendCompChart_unit (T : PresheafOfModulesOfCommRing.{u} R) (U : Cᵒᵖ) (x : T.obj U) :
    (extendCompChart a q T U).hom (unitTensor (a ≫ q) T U x) =
      unitTensor q ((diagramExtension a).obj T) U (unitTensor a T U x) :=
  ModuleCat.extendScalarsComp_hom_app_one_tmul _ _ _ _

/-- Transitivity of scalar extension on diagrams under the native
comparison, with the order of the two distinct endpoint maps retained. -/
def extendCompDiagram (T : PresheafOfModulesOfCommRing.{u} R) :
    (diagramExtension (a ≫ q)).obj T ≅ (diagramExtension q).obj ((diagramExtension a).obj T) :=
  PresheafOfModules.isoMk (extendCompChart a q T) (by
    intro U V g
    apply scalarExtension_hom_ext ((a ≫ q).app U)
    intro x
    change (extendCompChart a q T V).hom (transition (a ≫ q) T g (unitTensor (a ≫ q) T U x)) =
      transition q ((diagramExtension a).obj T) g ((extendCompChart a q T U).hom (unitTensor (a ≫ q) T U x))
    rw [transition_unit, extendCompChart_unit, extendCompChart_unit, transition_unit]
    exact congrArg (unitTensor q ((diagramExtension a).obj T) V) (transition_unit a T g x).symm)

abbrev extendTensorChart (M N : PresheafOfModulesOfCommRing.{u} R) (U : Cᵒᵖ) :=
  (Functor.Monoidal.μIso (ModuleCat.extendScalars (a.app U).hom) (M.obj U) (N.obj U)).symm

theorem extendTensorChart_unit (M N : PresheafOfModulesOfCommRing.{u} R) (U : Cᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (extendTensorChart a M N U).hom (unitTensor a (M ⊗ N) U (m ⊗ₜ[R.obj U] n)) =
      unitTensor a M U m ⊗ₜ[E.obj U] unitTensor a N U n :=
  ModuleCat.extendScalars_δ_tmul ..

/-- Monoidal comparison on arbitrary module diagrams. In particular the
factors need not be free, projective, or even flat. -/
def extendTensorDiagram (M N : PresheafOfModulesOfCommRing.{u} R) :
    (diagramExtension a).obj (M ⊗ N) ≅ (diagramExtension a).obj M ⊗ (diagramExtension a).obj N :=
  PresheafOfModules.isoMk (extendTensorChart a M N) (by
    intro U V g
    apply scalarExtension_hom_ext (a.app U)
    intro x
    change (extendTensorChart a M N V).hom (transition a (M ⊗ N) g (unitTensor a (M ⊗ N) U x)) =
      (((diagramExtension a).obj M ⊗ (diagramExtension a).obj N).map g)
        ((extendTensorChart a M N U).hom (unitTensor a (M ⊗ N) U x))
    rw [transition_unit]
    induction (show M.obj U ⊗[R.obj U] N.obj U from x) using TensorProduct.inductionOn with
    | add x y hx hy =>
      have ha (W : Cᵒᵖ) (s t : (M ⊗ N).obj W) : unitTensor a (M ⊗ N) W (s+t) =
          unitTensor a (M ⊗ N) W s + unitTensor a (M ⊗ N) W t := TensorProduct.tmul_add ..
      simp only [map_add, ha, hx, hy]
    | tmul m n =>
      change (extendTensorChart a M N V).hom (unitTensor a (M ⊗ N) V (M.map g m ⊗ₜ[R.obj V] N.map g n)) = _
      rw [extendTensorChart_unit, extendTensorChart_unit]
      change _ = transition a M g (unitTensor a M U m) ⊗ₜ[E.obj V] transition a N g (unitTensor a N U n)
      rw [transition_unit, transition_unit])

/-- Composition along an explicitly identified second endpoint. -/
def extendCompTo (s : R ⟶ J) (hs : a ≫ q = s) (T : PresheafOfModulesOfCommRing.{u} R) :
    (diagramExtension q).obj ((diagramExtension a).obj T) ≅ (diagramExtension s).obj T := by
  subst s
  exact (extendCompDiagram a q T).symm

theorem extendCompTo_unit (s : R ⟶ J) (hs : a ≫ q = s)
    (T : PresheafOfModulesOfCommRing.{u} R) (U : Cᵒᵖ) (x : T.obj U) :
    ((extendCompTo a q s hs T).hom.app U) (unitTensor q ((diagramExtension a).obj T) U (unitTensor a T U x)) =
      unitTensor s T U x := by
  subst s
  change (extendCompChart a q T U).inv _ = _
  exact (extendCompChart a q T U).toLinearEquiv.symm_apply_eq.mpr (extendCompChart_unit a q T U x).symm

/-- Pure generators with arbitrary leading scalar, not just the
section 1 of the unit. This applies also to a conormal section of the
first infinitesimal neighborhood. -/
theorem extendTensorDiagram_inv_generator (N M : PresheafOfModulesOfCommRing.{u} R)
    (U : Cᵒᵖ) (b : E.obj U) (n : N.obj U) (m : M.obj U) :
    ((extendTensorDiagram a N M).inv.app U)
        ((show ((diagramExtension a).obj N).obj U from b ⊗ₜ[R.obj U,(a.app U).hom] n) ⊗ₜ[E.obj U]
          unitTensor a M U m) =
      b ⊗ₜ[R.obj U,(a.app U).hom] (n ⊗ₜ[R.obj U] m) := by
  let V := extendTensorChart a N M U
  have hg : V.inv (unitTensor a N U n ⊗ₜ[E.obj U] unitTensor a M U m) =
      unitTensor a (N ⊗ M) U (n ⊗ₜ[R.obj U] m) :=
    V.toLinearEquiv.symm_apply_eq.mpr (extendTensorChart_unit a N M U n m).symm
  have hb (T : PresheafOfModulesOfCommRing.{u} R) (y : T.obj U) :
      b • unitTensor a T U y = b ⊗ₜ[R.obj U,(a.app U).hom] y := by
    change b • ((1 : E.obj U) ⊗ₜ[R.obj U,(a.app U).hom] y) = _
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  change V.inv _ = _
  rw [← hb N n, ← TensorProduct.smul_tmul', V.inv.hom.map_smul, hg, hb]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
