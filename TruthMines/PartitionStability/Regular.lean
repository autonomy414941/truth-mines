import TruthMines.PartitionStability.Evaluation
import Mathlib.Algebra.MvPolynomial.Eval

/-! Polynomial functions into an extension field, expressed as finite sums
of constants times polynomials with coefficients in the ground field. -/

open Finset MvPolynomial

namespace TruthMines.PartitionStability

noncomputable section

variable {V K E : Type} [Field K] [Field E] [Algebra K E]

inductive Regular : ((V → K) → E) → Prop
  | basic (c : E) (p : MvPolynomial V K) : Regular (fun z => eval z p • c)
  | add {f g : (V → K) → E} : Regular f → Regular g → Regular (fun z => f z + g z)

namespace Regular

variable {f g : (V → K) → E}

theorem const (c : E) : Regular (fun _ : V → K => c) := by
  simpa using basic c (1 : MvPolynomial V K)

theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun z => f z * g z) := by
  induction hf with
  | basic a p =>
    induction hg with
    | basic b q =>
      simpa only [map_mul, mul_smul, smul_mul_assoc, mul_smul_comm] using basic (a*b) (q*p)
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact add h₁ h₂
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact add h₁ h₂

theorem sum {J : Type} (s : Finset J) (u : J → (V → K) → E)
    (hu : ∀ j, Regular (u j)) : Regular (fun z => ∑ j ∈ s, u j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (V := V) (K := K) (0 : E))
  | @insert j s hj ih => simp only [sum_insert hj]; exact add (hu j) ih

theorem prod {J : Type} (s : Finset J) (u : J → (V → K) → E)
    (hu : ∀ j, Regular (u j)) : Regular (fun z => ∏ j ∈ s, u j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (V := V) (K := K) (1 : E))
  | @insert j s hj ih => simp only [prod_insert hj]; exact mul (hu j) ih

theorem coord (d : E →ₗ[K] K) (hf : Regular f) :
    ∃ p : MvPolynomial V K, ∀ z, eval z p = d (f z) := by
  induction hf with
  | basic c p => exact ⟨p * C (d c), by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨p,hp⟩ := h₁
    obtain ⟨q,hq⟩ := h₂
    exact ⟨p+q, by simp [hp,hq]⟩

theorem row {n : ℕ} {ι : Type} [Fintype ι] (c : Cut n ι E)
    (x : (V → K) → Fin n → ι → E) (hx : ∀ i j, Regular (fun z => x z i j)) (j : ι) :
    Regular (fun z => c.row (x z) j) := by
  classical
  unfold Cut.row
  refine sum _ (fun f z => if f c.pivot = j then
    c.coeff f * ∏ i ∈ univ.erase c.pivot, x z i (f i) else 0) ?_
  intro f
  by_cases h : f c.pivot = j
  · simp only [h, ite_true]
    exact mul (const _) (prod _ (fun (i : ↥c.mask) z => x z i (f i)) fun i => hx _ _)
  · simp only [h, ite_false]; exact const _

end Regular
end
end TruthMines.PartitionStability
