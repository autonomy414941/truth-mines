module

public import TruthMines.Results.HyperDeck.Family

/-!
# Tracking simultaneous errors through products and sums

Both the true and surrogate expressions have a common bound B. Allow
an absolute error of r exp(-L) B. Under products the bounds multiply
and the ranks add, so no independence or cancellation is required.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment Finset Real
open scoped ComplexConjugate

variable {n m r s : ℕ} {A B L : ℝ} {w u z v : ℂ}
open AverageTrace

def base (n : ℕ) := 2*((n:ℝ)+1)

lemma base_one (n : ℕ) : 1 ≤ base n := by unfold base; linarith [Nat.cast_nonneg (α := ℝ) n]

lemma base_pos (n : ℕ) : 0 < base n := zero_lt_one.trans_le (base_one n)

structure Near (L : ℝ) (r : ℕ) (B : ℝ) (x y : ℂ) : Prop where
  left : ‖x‖ ≤ B
  right : ‖y‖ ≤ B
  error : ‖x-y‖ ≤ (r:ℝ)*exp (-L)*B

namespace Near

lemma exact_value (hu : ‖u‖ ≤ B) (L : ℝ) (r : ℕ) : Near L r B u u :=
  ⟨hu,hu,by rw [sub_self,norm_zero]; exact mul_nonneg (by positivity) ((norm_nonneg _).trans hu)⟩

lemma widen (h : Near L r A u v) (hr : r ≤ s) (ha : A ≤ B) : Near L s B u v := by
  refine ⟨h.left.trans ha,h.right.trans ha,h.error.trans ?_⟩
  have hh := (norm_nonneg _).trans h.left
  gcongr

lemma raise (h : Near L r (base n^r) u v) (hr : r ≤ s) :
    Near L s (base n^s) u v := h.widen hr (pow_le_pow_right₀ (base_one n) hr)

lemma mul (h : Near L r A u v) (h' : Near L s B w z) :
    Near L (r+s) (A*B) (u*w) (v*z) := by
  have ha := (norm_nonneg _).trans h.left
  have hb := (norm_nonneg _).trans h'.left
  refine ⟨by rw [norm_mul]; gcongr; exacts [h.left,h'.left],
    by rw [norm_mul]; gcongr; exacts [h.right,h'.right],?_⟩
  rw [show u*w-v*z = (u-v)*w + v*(w-z) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Nat.cast_add]
  exact (add_le_add (mul_le_mul h.error h'.left (norm_nonneg _) (by positivity))
    (mul_le_mul h.right h'.error (norm_nonneg _) ha)).trans_eq (by ring)

lemma mix {α β : ℂ} (h : Near L r B u v) (h' : Near L r B w z) (hc : ‖α‖+‖β‖ ≤ 1) :
    Near L r B (α*u+β*w) (α*v+β*z) := by
  refine ⟨norm_mix hc h.left h'.left,norm_mix hc h.right h'.right,?_⟩
  rw [show α*u+β*w-(α*v+β*z) = α*(u-v)+β*(w-z) by ring]
  exact norm_mix hc h.error h'.error

lemma reflect (h : Near L r B u v) : Near L r B (conj u) (conj v) :=
  ⟨by simpa using h.left,by simpa using h.right,
    by rw [← map_sub,Complex.norm_conj]; exact h.error⟩

lemma sum {f g : ℕ → ℂ} (h : ∀ i < m, Near L r B (f i) (g i)) :
    Near L r (m*B) (∑ i ∈ range m, f i) (∑ i ∈ range m, g i) := by
  have hh {f : ℕ → ℂ} {B : ℝ} (hf : ∀ i < m, ‖f i‖ ≤ B) :
      ‖∑ i ∈ range m, f i‖ ≤ m*B :=
    (norm_sum_le _ _).trans ((sum_le_sum (fun i hi => hf i (mem_range.mp hi))).trans_eq
      (by simp))
  refine ⟨hh fun i hi => (h i hi).left,hh fun i hi => (h i hi).right,?_⟩
  rw [← sum_sub_distrib]
  exact (hh (fun i hi => (h i hi).error)).trans_eq (by ring)

end Near

end

end TruthMines.Results.HyperDeck
