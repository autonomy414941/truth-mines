module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CartesianTensorSheaves
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # The actual dual of a cartesian bundle is cartesian

A finite projective module need not be free on an arbitrary affine
chart. The finite projective tensor–Hom equivalence gives base change of
its dual along arbitrary chart maps, not only étale maps or restrictions
between trivializations. -/
@[expose] public noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open ZariskiHKR
universe u
variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (P : PresheafOfModulesOfCommRing.{u} R)
  (h : ∀ ⦃U V : Cᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison P e))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Taking the actual chartwise dual preserves the cartesian comparison
for finite projective modules over the source chart ring. -/
theorem projectiveDualComparison {U V : Cᵒᵖ} (e : U ⟶ V)
    [Module.Finite (R.obj U) (P.obj U)] [Module.Projective (R.obj U) (P.obj U)] :
    IsIso (comparison (dualPresheaf P h) e) := by
  let : IsIso (comparison P e) := h e
  let A := R.obj U
  let B := R.obj V
  let L := P.obj U
  let N := P.obj V
  let : Algebra A B := (R.map e).hom.toAlgebra
  let j : B ⊗[A] L ≃ₗ[B] N := (asIso (comparison P e)).toLinearEquiv
  let d : B ⊗[A] Module.Dual A L ≃ₗ[A] Module.Dual B N :=
    (TensorProduct.comm A B (Module.Dual A L)).trans
      ((dualTensorHomEquiv A L B).trans (((LinearMap.liftBaseChangeEquiv B
        (R := A) (M := L) (N := B)).restrictScalars A).trans
          ((LinearEquiv.congrLeft B B j).restrictScalars A)))
  let g := comparison (dualPresheaf P h) e
  have agree (z : B ⊗[A] Module.Dual A L) : d z = g z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b φ =>
      apply dual_eq_of_image P e
      intro x
      have one : j.symm (P.map e x) = (1 : B) ⊗ₜ[A] x :=
        j.symm_apply_eq.mpr (comparison_one P e x).symm
      change (LinearMap.liftBaseChangeEquiv B (R := A)
        (dualTensorHomEquiv A L B (φ ⊗ₜ[A] b))) (j.symm (P.map e x)) =
          (show Module.Dual B N from g (b ⊗ₜ[A] φ)) (P.map e x)
      rw [one, LinearMap.liftBaseChange_one_tmul, dualTensorHomEquiv_tmul]
      have hb : b ⊗ₜ[A] φ = b • ((1 : B) ⊗ₜ[A] φ) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hb, g.hom.map_smul]
      have gu : g ((1 : B) ⊗ₜ[A] φ) = (dualPresheaf P h).map e φ :=
        comparison_one (dualPresheaf P h) e φ
      rw [show g.hom ((1 : B) ⊗ₜ[A] φ) = (dualPresheaf P h).map e φ from gu]
      change φ x • b = b * (dualMove P e φ (P.map e x))
      rw [dualMove_on_image]
      exact mul_comm _ _
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (fun z : B ⊗[A] Module.Dual A L => g z)
  rw [show (fun z : B ⊗[A] Module.Dual A L => g z) = d from funext (fun z => (agree z).symm)]
  exact d.bijective

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
