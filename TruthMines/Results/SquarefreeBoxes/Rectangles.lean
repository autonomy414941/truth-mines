module

public import TruthMines.Results.SquarefreeBoxes.Statement
public import TruthMines.Results.SquarefreeBoxes.Lines

/-! # Averaging in one coordinate of an integral box -/

@[expose] public section

open Finset Function
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α]

@[simp] lemma mem_rect {x A : α → ℕ} : x ∈ rect A ↔ ∀ i, x i < A i := by
  simp [rect]

@[simp] lemma card_rect (A : α → ℕ) : #(rect A) = ∏ i, A i := by
  simp [rect]

def avg (g : (α → ℕ) → ℝ) (A : α → ℕ) : ℝ := (∑ x ∈ rect A, g x) / #(rect A)

lemma avg_change {g f : (α → ℕ) → ℝ} {C : ℝ} (hC : 0 ≤ C) {A : α → ℕ}
    (h : ∀ x ∈ rect A, |g x - f x| ≤ C) : |avg g A - avg f A| ≤ C := by
  by_cases ha : #(rect A) = 0
  · simpa only [avg, ha, Nat.cast_zero, div_zero, sub_zero, abs_zero] using hC
  rw [avg, avg, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) #(rect A)),
    div_le_iff₀ (by positivity), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum h).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]

variable [DecidableEq α]

lemma swap_in {x A : α → ℕ} {n N : ℕ} (i : α) (hx : x ∈ rect A) (hn : n < N) :
    (update x i n, x i) ∈ (rect (update A i N)) ×ˢ (range (A i)) := by
  refine mem_product.mpr ⟨mem_rect.mpr ?_,mem_range.mpr (mem_rect.mp hx i)⟩
  intro j
  by_cases h : j = i
  · simpa only [h, update_self] using hn
  · simpa only [update_of_ne h] using mem_rect.mp hx j

lemma swap_sum (g : (α → ℕ) → ℝ) (A : α → ℕ) (i : α) (N : ℕ) :
    ∑ x ∈ rect A, ∑ n ∈ range N, g (update x i n) =
      (A i : ℝ) * ∑ x ∈ rect (update A i N), g x := by
  let s := rect A ×ˢ range N
  let t := rect (update A i N) ×ˢ range (A i)
  let swap := fun z : (α → ℕ) × ℕ => (update z.1 i z.2,z.1 i)
  have he : (∑ z ∈ s, g (swap z).1) = ∑ z ∈ t, g z.1 := by
    refine sum_bij' (fun z _ => swap z) (fun z _ => swap z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      exact swap_in i (mem_product.mp hz).1 (mem_range.mp (mem_product.mp hz).2)
    · intro z hz
      simpa only [update_self,update_idem,update_eq_self] using swap_in i (mem_product.mp hz).1
        (mem_range.mp (mem_product.mp hz).2)
    · intro z _
      simp [swap]
    · intro z _
      simp [swap]
  simpa only [s, t, swap, sum_product, sum_const, card_range, nsmul_eq_mul, mul_sum] using he

theorem avg_update (g : (α → ℕ) → ℝ) (A : α → ℕ) (i : α) (hi : 0 < A i) (N : ℕ) :
    avg g (update A i N) =
      avg (fun x => mean (fun n => g (update x i n)) N) A := by
  have he := swap_sum (fun _ => 1) A i N
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at he
  unfold avg mean
  rw [← sum_div,div_div, swap_sum]
  rw [mul_comm (N : ℝ), he, mul_div_mul_left _ _ (by positivity : (A i : ℝ) ≠ 0)]

end SquarefreeBoxes
