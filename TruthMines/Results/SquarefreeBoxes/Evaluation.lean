module

public import TruthMines.Results.SquarefreeBoxes.Charts

/-! # Evaluation of charts along a generic sequence -/

@[expose] public section

open Filter TruthMines.Core.NumberTheory.Vojta.Geometry
noncomputable section
namespace SquarefreeBoxes

variable {κ σ ι : Type} (u : Ultrafilter κ) (x : κ → σ ⊕ ι → ℕ)

abbrev up (u : Ultrafilter κ) : (κ → ℚ) →+* Limit u := Ultrafield.mk

lemma up_value (p : Poly σ) (j : ι) :
    up u (fun i => value p (point (x i)) j) = value p (coord u x) j := by
  let z : σ ⊕ ι → κ → ℚ := fun a i => point (x i) a
  have he : value p z j = fun i => value p (point (x i)) j := by
    funext i
    exact map_value p z j (Pi.evalRingHom _ i)
  rw [← he, map_value]
  rfl

lemma up_chart (q : ι → Poly σ) (j : σ ⊕ ι) :
    up u (fun i => chart q (point (x i)) j) = chart q (coord u x) j := by
  cases j with
  | inl => rfl
  | inr j => exact up_value u x (q j) j

lemma up_prod {α : Type} [Fintype α] (f : κ → α → ℚ) :
    up u (fun i => ∏ j, f i j) = ∏ j, up u (fun i => f i j) := by
  rw [← map_prod]
  congr 1
  funext i
  simp only [Finset.prod_apply]

lemma up_mul (a b : κ → ℚ) :
    up u (fun i => a i * b i) = up u a * up u b := map_mul _ a b

lemma up_inv (a : κ → ℚ) :
    up u (fun i => (a i)⁻¹) = (up u a)⁻¹ := Ultrafield.mk_inv _

lemma up_jac [Fintype σ] [Fintype ι] (q : ι → Poly σ) :
    up u (fun i => jac q (point (x i))) = jac q (coord u x) := by
  simp only [jac, up_mul, up_prod, up_inv, up_value]
  rfl

end SquarefreeBoxes
