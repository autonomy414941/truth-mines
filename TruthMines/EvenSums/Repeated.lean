module

public import TruthMines.EvenSums.TwoSlots

/-!
# Bounding tuples with a repeated message by the preceding moment
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

variable {A : Type} [Fintype A] {a s : ℕ} {i j : Slots s}

def same (i j : Slots s) (x : A) (u : Tuple s A) : ℝ :=
  if i ≠ j ∧ u i = x ∧ u j = x then 1 else 0

def prev (s : ℕ) (f : A → Word a) := ∑ t : Points s a, ‖amp f t‖^(2*s-2)

theorem prev_nonneg (s : ℕ) (f : A → Word a) : 0 ≤ prev s f :=
  sum_nonneg (fun _ _ ↦ by positivity)

theorem fixed_collision (f : A → Word a) (i j : Slots s) (x : A) :
    volume s a * ∑ u ∈ hits s f, same i j x u ≤ prev s f := by
  by_cases h : i = j
  · simpa [same, h] using prev_nonneg s f
  let w (y : A) : ℝ := if y = x then 1 else 0
  have he (u : Tuple s A) : same i j x u = w (u i)*w (u j) := by
    unfold same w
    split_ifs <;> norm_num <;> tauto
  have hn (t : Points s a) : marked f w t = char (f x) t := by
    rw [marked, sum_eq_single x]
    · simp [w]
    · intro y _ hne
      simp [w, hne]
    · simp
  simp_rw [he, pair_formula h, hn]
  exact sum_le_sum (fun t _ ↦ (Complex.re_le_norm _).trans_eq (by
    simp only [norm_mul, norm_phase, norm_char, remaining_norm h, one_mul]))

def bad (s : ℕ) (f : A → Word a) := (hits s f).filter (fun u ↦ ¬Injective u)

theorem weighted_bad (s : ℕ) (f : A → Word a) (w : Tuple s A → ℝ)
    (hw : ∀ u, 0 ≤ w u) {v P : ℝ} (hv : 0 ≤ v)
    (h : ∀ i j x, v * ∑ u ∈ hits s f, same i j x u * w u ≤ P) :
    v * ∑ u ∈ bad s f, w u ≤ ((2*s:ℕ):ℝ)^2 * Fintype.card A * P := by
  have hh (u : Tuple s A) :
      (if ¬Injective u then (1:ℝ) else 0) ≤ ∑ i, ∑ j, ∑ x, same i j x u := by
    have hn (i j : Slots s) (x : A) : 0 ≤ same i j x u := by unfold same; split <;> simp
    split
    · rename_i h
      unfold Injective at h
      push Not at h
      obtain ⟨i,j,e,hij⟩ := h
      refine le_trans ?_ (single_le_sum (f := fun i ↦ ∑ j, ∑ x, same i j x u)
        (fun i _ ↦ sum_nonneg (fun j _ ↦ sum_nonneg (fun x _ ↦ hn i j x))) (mem_univ i))
      refine le_trans ?_ (single_le_sum (f := fun j ↦ ∑ x, same i j x u)
        (fun j _ ↦ sum_nonneg (fun x _ ↦ hn i j x)) (mem_univ j))
      refine le_trans ?_ (single_le_sum (f := fun x ↦ same i j x u)
        (fun x _ ↦ hn i j x) (mem_univ (u j)))
      simp [same, hij, e]
    · exact sum_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ sum_nonneg (fun x _ ↦ hn i j x)))
  have hm (u : Tuple s A) := mul_le_mul_of_nonneg_right (hh u) (hw u)
  simp only [ite_mul, one_mul, zero_mul, sum_mul] at hm
  have he := mul_le_mul_of_nonneg_left (sum_le_sum (s := hits s f) (fun u _ ↦ hm u)) hv
  rw [← sum_filter, sum_comm] at he
  refine he.trans ?_
  have hi (i j : Slots s) :
      v * ∑ u ∈ hits s f, ∑ x, same i j x u * w u ≤ Fintype.card A * P := by
    rw [sum_comm, mul_sum]
    exact (sum_le_sum (fun x _ ↦ h i j x)).trans_eq (by simp)
  have hj (i : Slots s) : v * ∑ u ∈ hits s f, ∑ j, ∑ x, same i j x u * w u ≤
      ((2*s:ℕ):ℝ) * (Fintype.card A * P) := by
    rw [sum_comm, mul_sum]
    exact (sum_le_sum (fun j _ ↦ hi i j)).trans_eq (by simp)
  rw [mul_sum]
  exact (sum_le_sum (fun i _ ↦ hj i)).trans_eq (by rw [sum_const,card_univ,card_slots,nsmul_eq_mul]; ring)

theorem bad_bound (s : ℕ) (f : A → Word a) :
    volume s a * ((bad s f).card : ℝ) ≤
      ((2*s:ℕ):ℝ)^2 * Fintype.card A * prev s f := by
  simpa using weighted_bad s f (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (volume_pos s a).le (P := prev s f) (by simpa using fixed_collision (s := s) f)

end TruthMines.EvenSums
