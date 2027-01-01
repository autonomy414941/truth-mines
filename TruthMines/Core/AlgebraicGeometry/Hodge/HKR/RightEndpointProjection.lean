module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KernelActionProjection

/-! # Forgetting the left endpoint of a bimodule action

The left and right scalar structures need not coincide before reduction.
As additive groups the two-sided action is tensor over the right
endpoint; this is the faithful comparison used to test exactness,
not a proposed equality of left-linear and right-linear maps.
-/
@[expose] public noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
universe u
variable {R E : Type u} [CommRing R] [CommRing E]
variable (l r : R →+* E)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On the underlying additive groups no equality of the two endpoint
actions is required to cancel the extension of the coefficient. -/
def forgetKernelIso (M : ModuleCat.{u} R) (P : ModuleCat.{u} E) :
    (forget₂ (ModuleCat.{u} R) Ab.{u}).obj ((coefficientKernel l r M).obj P) ≅
      (forget₂ (ModuleCat.{u} R) Ab.{u}).obj ((ModuleCat.restrictScalars r).obj P ⊗ M) := by
  letI : Algebra R E := r.toAlgebra
  letI : Module R P := ((ModuleCat.restrictScalars r).obj P).isModule
  letI : IsScalarTower R E P := IsScalarTower.of_compHom R E P
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R E E P M).toAddEquiv.toAddCommGrpIso

/-- In the inverse projection, a right tensor is inserted using the
canonical scalar-extension unit on the coefficient. -/
theorem forgetKernelIso_inv_tmul (M : ModuleCat.{u} R) (P : ModuleCat.{u} E)
    (x : P) (m : M) :
    (forgetKernelIso l r M P).inv
        ((show (ModuleCat.restrictScalars r).obj P from x) ⊗ₜ[R] m) =
      x ⊗ₜ[E] (show (ModuleCat.extendScalars r).obj M from (1 : E) ⊗ₜ[R,r] m) := by
  let : Algebra R E := r.toAlgebra
  let : Module R P := ((ModuleCat.restrictScalars r).obj P).isModule
  let : IsScalarTower R E P := IsScalarTower.of_compHom R E P
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R E E x m

/-- Comparison is natural in the original unreduced kernel; thus it
commutes with the bar differential before homology. -/
def forgetKernelNatIso (M : ModuleCat.{u} R) :
    coefficientKernel l r M ⋙ forget₂ (ModuleCat.{u} R) Ab.{u} ≅
      ModuleCat.restrictScalars r ⋙ tensorRight M ⋙ forget₂ (ModuleCat.{u} R) Ab.{u} :=
  (NatIso.ofComponents (fun P => (forgetKernelIso l r M P).symm) (fun {P Q} a => by
    apply AddCommGrpCat.hom_ext
    ext z
    change ↑((ModuleCat.restrictScalars r).obj P ⊗ M) at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x m =>
      exact (forgetKernelIso_inv_tmul l r M Q (a x) m).trans
        (congrArg (fun z => (coefficientKernel l r M).map a z)
          (forgetKernelIso_inv_tmul l r M P x m).symm))).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
