import TruthMines.CubicSurfaces.Modes

/-! # Passing the finite list of charts through the ultraproduct -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {ι L : Type} [Field L] {m : ℕ} {F : Form} {K l n : ℕ}
  {z : Slot m → L} {c : Fin m → L} {u : Ultrafilter ι} {w : ι → Batch F m K l n}
  {φ : L →+* Limit u}

structure Link (u : Ultrafilter ι) (w : ι → Batch F m K l n) (φ : L →+* Limit u)
    (z : Slot m → L) (c : Fin m → L) : Prop where
  base : φ ∘ z = coordinates u w
  other : φ ∘ c = extension u w

lemma through_mul (a b : ι → ℚ) : up u (fun i => a i * b i) = up u a * up u b :=
  map_mul (up u) a b

lemma through_neg (a : ι → ℚ) : up u (fun i => -a i) = -up u a := map_neg (up u) a

lemma through_inv (a : ι → ℚ) : up u (fun i => (a i)⁻¹) = (up u a)⁻¹ := Ultrafield.mk_inv _

lemma through_prod {α : Type} [Fintype α] (a : ι → α → ℚ) :
    up u (fun i => ∏ j, a i j) = ∏ j, up u (fun i => a i j) := by
  rw [← map_prod]
  exact congrArg (up u) (funext fun i => by simp)

variable (d : Link u w φ z c)
include d

lemma Link.zval (j : Slot m) : up u (fun i => (w i).coord j) = φ (z j) :=
  congrFun d.base.symm j

lemma Link.liftval (j : Fin m) (k : Fin 4) :
    up u (fun i => lift (w i).coord (w i).last j k) = φ (lift z c j k) := by
  rw [up_lift,map_lift,d.base,d.other]

lemma Link.gval (j : Fin m) (k : Fin 4) :
    up u (fun i => grad F (w i).coord (w i).last j k) = φ (grad F z c j k) := by
  rw [map_grad,d.base,d.other]
  exact up_form u w j _

variable [NeZero m]

lemma Link.shearval (j : Fin m) :
    up u (fun i => shear (w i).coord j) = φ (shear z j) := by
  have he (k : Fin m) : up u (fun i => linear (w i).coord k) = φ (linear z k) := by
    unfold linear
    rw [map_add φ,map_mul φ,← d.zval,← d.zval,← d.zval,← map_mul,← map_add]
    rfl
  by_cases h : j = 0
  · simpa [shear,h] using d.zval (some (0,0))
  simp only [shear,ite_eq_right_iff.mpr (fun e => (h e).elim),map_sub φ,← he,← map_sub]
  rfl

lemma Link.fval (a : Mode m) (j : Slot m) :
    up u (fun i => CubicSurfaces.functions (w i).coord (w i).last a j) =
      φ (CubicSurfaces.functions z c a j) := by
  rcases j with _|⟨j,k⟩
  · exact d.zval none
  cases a with
  | none =>
    fin_cases k
    · exact d.shearval j
    · exact d.zval (some (j,1))
  | some a =>
    simp only [functions,pair]
    generalize a j = r
    fin_cases r <;> fin_cases k <;>
      simp [ordinary,div_eq_mul_inv,through_mul,through_inv,d.liftval]

lemma Link.localval (a : Mode m) (j : Fin m) :
    up u (fun i => localJac F (w i).coord (w i).last j a) = φ (localJac F z c j a) := by
  cases a with
  | none =>
    simp [localJac,div_eq_mul_inv,through_mul,through_inv,d.shearval,d.zval,d.gval]
  | some a =>
    simp only [localJac]
    generalize a j = r
    fin_cases r <;>
      simp [ratio,div_eq_mul_inv,through_mul,through_inv,through_neg,d.liftval,d.gval]

lemma Link.jval (a : Mode m) :
    up u (fun i => jac F (w i).coord (w i).last a) = φ (jac F z c a) := by
  simp only [jac,div_eq_mul_inv,through_mul,through_inv,through_prod,d.zval,d.localval,
    d.gval,map_prod,map_mul,map_inv₀]

end CubicSurfaces
