module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramKernelAction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-! # Transporting a coefficient through the jet-quotient action

A kernel supported over a quotient ring retains the quotient's full
action when it is tensored with a coefficient. This is the projection
formula for restriction of modules along a ring diagram. It applies to
the nonreduced first neighborhood and does not identify its endpoints.
-/
@[expose] public noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR GlobalHKR.DiagramExtension
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Chart
variable {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
  (P : ModuleCat.{u} B) (T : ModuleCat.{u} A)

/-- The native cancellation of scalar extension, retaining the full
kernel scalar structure before a left endpoint is restricted. -/
def scalarProjectionChart :
    (ModuleCat.restrictScalars q).obj P ⊗ T ≅
      (ModuleCat.restrictScalars q).obj (P ⊗ (ModuleCat.extendScalars q).obj T) := by
  letI : Algebra A B := q.toAlgebra
  letI : Module A P := ((ModuleCat.restrictScalars q).obj P).isModule
  letI : IsScalarTower A B P := IsScalarTower.of_compHom A B P
  exact ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B B P T).symm.restrictScalars A).toModuleIso

theorem scalarProjectionChart_tmul (p : P) (m : T) :
    (scalarProjectionChart q P T).hom ((show (ModuleCat.restrictScalars q).obj P from p) ⊗ₜ[A] m) =
      p ⊗ₜ[B] (show (ModuleCat.extendScalars q).obj T from (1 : B) ⊗ₜ[A,q] m) := by
  let : Algebra A B := q.toAlgebra
  let : Module A P := ((ModuleCat.restrictScalars q).obj P).isModule
  let : IsScalarTower A B P := IsScalarTower.of_compHom A B P
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul A B B p m

end Chart
variable {C : Type u} [Category.{u} C] {E J : Cᵒᵖ ⥤ CommRingCat.{u}} (q : E ⟶ J)
  (P : PresheafOfModulesOfCommRing.{u} J) (T : PresheafOfModulesOfCommRing.{u} E)

/-- The projection formula is an isomorphism of whole diagrams, not
just an assertion about individual chart modules. -/
def scalarProjectionDiagram :
    (PresheafOfModulesOfCommRing.restrictScalars q).obj P ⊗ T ≅
      (PresheafOfModulesOfCommRing.restrictScalars q).obj (P ⊗ (diagramExtension q).obj T) :=
  PresheafOfModules.isoMk (fun U => scalarProjectionChart (q.app U).hom (P.obj U) (T.obj U)) (by
    intro U V g
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro p t
    have a := scalarProjectionChart_tmul (q.app U).hom (P.obj U) (T.obj U) p t
    have b := scalarProjectionChart_tmul (q.app V).hom (P.obj V) (T.obj V) (P.map g p) (T.map g t)
    let Q := (PresheafOfModulesOfCommRing.restrictScalars q).obj (P ⊗ (diagramExtension q).obj T)
    refine b.trans (Eq.trans ?_ (congrArg (fun z : Q.obj U => Q.map g z) a.symm))
    change P.map g p ⊗ₜ[J.obj V] unitTensor q T V (T.map g t) =
      P.map g p ⊗ₜ[J.obj V] transition q T g (unitTensor q T U t)
    rw [transition_unit])

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
