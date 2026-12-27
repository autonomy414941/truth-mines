module

public import TruthMines.Results.SquarefreeBoxes.Rectangles

/-! # Capping all side lengths at half the height -/

@[expose] public section

open Finset Function
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] [DecidableEq α] {g : (α → ℕ) → ℝ} {C ε : ℝ}

lemma LineBound.change {i : α} (h : LineBound g i ε C) (hC : 0 < C)
    {A : α → ℕ} {H N : ℕ} (hh : 0 < H) (ha : ∀ j, A j ≤ H)
    (hi : H ≤ 2*A i) (hn : N ≤ H) (hl : H ≤ 2*N) :
    |avg g (update A i N) - avg g A| ≤ 2*C * (H : ℝ)^(ε-1/2) := by
  have hp : 0 < A i := by omega
  have he : avg g A = avg (fun x => mean (fun n => g (update x i n)) (A i)) A := by
    simpa only [update_eq_self] using avg_update g A i hp (A i)
  rw [avg_update g A i hp N, he]
  apply avg_change (by positivity)
  intro x hx
  have h₀ := h H hh x (mem_cube.mpr (fun j => (mem_rect.mp hx j).trans_le (ha j)))
  refine (abs_sub_le _ (mean (fun n => g (update x i n)) H) _).trans ?_
  rw [abs_sub_comm (mean _ H), mul_assoc, two_mul]
  exact add_le_add (h₀ N hn hl) (h₀ (A i) (ha i) hi)

def shorten (A : α → ℕ) (H : ℕ) (s : Finset α) (i : α) : ℕ :=
  if i ∈ s then min (A i) H else A i

lemma shortening (h : ∀ i, LineBound g i ε C) (hC : 0 < C)
    {A : α → ℕ} {H : ℕ} (hh : 0 < H) (ha : ∀ j, A j ≤ 2*H) (s : Finset α) :
    |avg g (shorten A H s) - avg g A| ≤ #s * (2*C * ((2*H : ℕ) : ℝ)^(ε-1/2)) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : shorten A H ∅ = A := by ext; simp [shorten]
    simp [he]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    apply (abs_sub_le _ (avg g (shorten A H s)) _).trans
    apply add_le_add _ ih
    have hu : shorten A H (insert i s) = update (shorten A H s) i (min (A i) H) := by
      funext j
      by_cases hj : j = i
      · simp [shorten,hj]
      · simp [shorten,hj,update_of_ne]
    rw [hu]
    have he : shorten A H s i = A i := by simp [shorten,hi]
    rcases le_total (A i) H with hl|hl
    · rw [min_eq_left hl, ← he, update_eq_self, sub_self, abs_zero]
      positivity
    · rw [min_eq_right hl]
      apply (h i).change hC (by omega) _ (by rw [he]; omega) (by omega) le_rfl
      intro j
      dsimp [shorten]
      split
      · exact le_trans (min_le_left _ _) (ha j)
      · exact ha j

theorem halve (h : ∀ i, LineBound g i ε C) (hC : 0 < C)
    {A : α → ℕ} {H : ℕ} (hh : 0 < H) (ha : ∀ j, A j ≤ 2*H) :
    |avg g A - avg g (fun j => min (A j) H)| ≤
      (Fintype.card α * (2*C)) * (2 * (H : ℝ))^(ε-1/2) := by
  have he : shorten A H univ = fun j => min (A j) H := by ext; simp [shorten]
  rw [abs_sub_comm, ← he, mul_assoc]
  simpa only [card_univ, Nat.cast_mul, Nat.cast_ofNat] using shortening h hC hh ha univ

end SquarefreeBoxes
