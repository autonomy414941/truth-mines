module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Reduction of a two-endpoint kernel action
Extension of the coefficient follows the right endpoint, while the output
is a module through the left endpoint. On a kernel supported on the reduced
diagonal these different structures canonically give the ordinary tensor.
-/
@[expose] public noncomputable section
open CategoryTheory
open scoped MonoidalCategory TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
universe u
variable {R E : Type u} [CommRing R] [CommRing E]
variable (l r : R →+* E) (μ : E →+* R)
variable (hl : μ.comp l = RingHom.id R) (hr : μ.comp r = RingHom.id R)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Tensor the kernel over its full envelope after extending a coefficient
from the right endpoint; the output retains the left endpoint action. -/
def coefficientKernel (M : ModuleCat.{u} R) : ModuleCat.{u} E ⥤ ModuleCat.{u} R :=
  MonoidalCategory.tensorRight ((ModuleCat.extendScalars r).obj M) ⋙ ModuleCat.restrictScalars l

instance coefficientKernel_additive (M : ModuleCat.{u} R) : (coefficientKernel l r M).Additive := by
  dsimp [coefficientKernel]
  infer_instance

def diagonalRestrictIso (i : R →+* E) (hi : μ.comp i = RingHom.id R) (N : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars i).obj ((ModuleCat.restrictScalars μ).obj N) ≅ N :=
  ((ModuleCat.restrictScalarsComp' i μ (RingHom.id R) hi.symm).app N).symm ≪≫
    (ModuleCat.restrictScalarsId R).app N

/-- The projection formula on the diagonal, without identifying the two
endpoint inclusions on the thickening or assuming the coefficient flat. -/
def diagonalKernelIso (M N : ModuleCat.{u} R) :
    (coefficientKernel l r M).obj ((ModuleCat.restrictScalars μ).obj N) ≅ N ⊗ M := by
  letI : Algebra R E := r.toAlgebra
  let Q := (ModuleCat.restrictScalars μ).obj N
  letI : Module R Q := (ModuleCat.restrictScalars r).obj Q |>.isModule
  letI : IsScalarTower R E Q := IsScalarTower.of_compHom R E Q
  let t := TensorProduct.AlgebraTensorModule.cancelBaseChange R E E Q M
  let q := (diagonalRestrictIso μ r hr N).toLinearEquiv
  let w := TensorProduct.congr q (LinearEquiv.refl R M)
  refine LinearEquiv.toModuleIso (AddEquiv.toLinearEquiv
    (M := ↑((coefficientKernel l r M).obj Q)) (M₂ := ↑(N ⊗ M))
    (t.toAddEquiv.trans w.toAddEquiv) ?_)
  intro a z
  let c := l a
  have h1 : μ (l a) = a := DFunLike.congr_fun hl a
  have h2 : μ (r a) = a := DFunLike.congr_fun hr a
  let z' : Q ⊗[E] (E ⊗[R] M) := z
  change w (t (c • z')) = a • w (t z')
  rw [t.map_smul, ← w.map_smul]
  apply congrArg w
  generalize t z' = y
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp [smul_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.smul_tmul']
    apply congrArg (fun z : Q => z ⊗ₜ[R] y)
    change μ (l a) • (show N from x) = μ (r a) • (show N from x)
    rw [h1,h2]

/-- On a generating tensor the diagonal action is the ordinary action of
the reduced scalar, not either unreduced endpoint. -/
theorem diagonalKernelIso_tmul (M N : ModuleCat.{u} R) (x : N) (b : E) (y : M) :
    (diagonalKernelIso l r μ hl hr M N).hom
      ((show (ModuleCat.restrictScalars μ).obj N from x) ⊗ₜ[E]
        (show (ModuleCat.extendScalars r).obj M from b ⊗ₜ[R,r] y)) =
      (μ b • x) ⊗ₜ[R] y := rfl

/-- The inverse on a pure tensor inserts the genuine unit of the
enveloping ring, independent of a choice of basis of the coefficient. -/
theorem diagonalKernelIso_inv_tmul (M N : ModuleCat.{u} R) (x : N) (y : M) :
    (diagonalKernelIso l r μ hl hr M N).inv (x ⊗ₜ[R] y) =
      ((show (ModuleCat.restrictScalars μ).obj N from x) ⊗ₜ[E]
        (show (ModuleCat.extendScalars r).obj M from (1 : E) ⊗ₜ[R,r] y)) := by
  apply (diagonalKernelIso l r μ hl hr M N).toLinearEquiv.injective
  refine ((diagonalKernelIso l r μ hl hr M N).toLinearEquiv.apply_symm_apply _).trans ?_
  exact ((diagonalKernelIso_tmul l r μ hl hr M N x 1 y).trans (by rw [map_one, one_smul])).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
