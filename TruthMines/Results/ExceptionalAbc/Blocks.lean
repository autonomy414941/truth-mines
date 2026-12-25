module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# An average distance bound on consecutive blocks of integers

An integer letter specifies a block and a position in the block. The price
of a block controls its contribution to the mean one-sided distance in
**every** list of letters, including lists with repeated entries. The
parameters `t` can be chosen independently at each block. This lets us use
a discretized logistic distribution in the counting argument.
-/

@[expose] public section

open Finset
noncomputable section

namespace TruthMines.Results.ExceptionalAbc

variable {d : ℕ} (w : Fin d → ℕ) (t : Fin d → ℝ)

/-- The disjoint union of blocks of lengths `w j`. -/
abbrev Letter := Σ j : Fin d, Fin (w j)

/-- Number of positions preceding a letter in block `k`. -/
def part (a : Letter w) (k : Fin d) : ℕ :=
  if k < a.1 then w k else if k = a.1 then a.2.val else 0

def code (a : Letter w) : ℕ := ∑ k, part w a k

lemma part_le (a : Letter w) (k : Fin d) : part w a k ≤ w k := by
  unfold part
  split_ifs with h h'
  · exact le_rfl
  · subst k
    exact a.2.isLt.le
  · exact Nat.zero_le _

lemma code_le (a : Letter w) : code w a ≤ ∑ k, w k :=
  sum_le_sum fun k _ => part_le w a k

private lemma code_lt_of_lt {a b : Letter w} (h : a.1 < b.1) : code w a < code w b := by
  apply sum_lt_sum
  · intro k _
    by_cases hk : k < b.1
    · simpa only [part, ite_eq_left hk] using part_le w a k
    · have h' := lt_of_lt_of_le h (le_of_not_gt hk)
      simp [part, h'.not_gt, h'.ne']
  · refine ⟨a.1, mem_univ _, ?_⟩
    simp [part, h]

lemma code_injective : Function.Injective (code w) := by
  intro a b hab
  rcases lt_trichotomy a.1 b.1 with h|h|h
  · exact ((code_lt_of_lt w h).ne hab).elim
  · obtain ⟨i, u⟩ := a
    obtain ⟨j, v⟩ := b
    change i = j at h
    subst j
    have step : ∀ x y : Fin (w i), x < y → code w ⟨i, x⟩ < code w ⟨i, y⟩ := by
      intro x y hxy
      apply sum_lt_sum
      · intro k _
        by_cases e : k = i
        · subst k
          simpa [part] using hxy.le
        · simp [part, e]
      · exact ⟨i, mem_univ _, by simpa [part] using hxy⟩
    rcases lt_trichotomy u v with h'|h'|h'
    · exact ((step _ _ h').ne hab).elim
    · rw [h']
    · exact ((step _ _ h').ne hab.symm).elim
  · exact ((code_lt_of_lt w h).ne hab.symm).elim

/-- Charge a block both endpoints, so the bound is uniform over its positions. -/
def price (j : Fin d) : ℝ :=
  (∑ k, if j ≤ k then (w k : ℝ) * (1 - t k)^2 else 0) +
  ∑ k, if k ≤ j then (w k : ℝ) * (t k)^2 else 0

lemma price_nonneg (j : Fin d) : 0 ≤ price w t j := by
  unfold price
  apply add_nonneg <;> apply sum_nonneg <;> intro k _ <;> split <;> positivity

lemma price_le (ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1) (j : Fin d) :
    price w t j ≤ 2 * ∑ k, (w k : ℝ) := by
  rw [two_mul]
  apply add_le_add <;> apply sum_le_sum <;> intro k _
  · split
    · apply mul_le_of_le_one_right (by positivity)
      nlinarith [(ht k).1, (ht k).2]
    · positivity
  · split
    · apply mul_le_of_le_one_right (by positivity)
      nlinarith [(ht k).1, (ht k).2]
    · positivity

private lemma block_bound {α : Type*} (C : Finset α) (u : α → ℕ) (W : ℕ)
    (hW : 0 < W) (hu : ∀ x, u x ≤ W) (r : ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, ((u x - u y : ℕ) : ℝ) ≤
      (#C : ℝ) * ∑ x ∈ C, (((W : ℝ) - u x) * (1 - r)^2 + (u x : ℝ) * r^2) := by
  have pos : (0 : ℝ) < W := by exact_mod_cast hW
  have bound (x : α) : (u x : ℝ) ≤ W := by exact_mod_cast hu x
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ ∑ x ∈ C, ∑ y ∈ C, (u x : ℝ) * ((W : ℝ) - u y) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      by_cases h : u y ≤ u x
      · rw [Nat.cast_sub h]
        nlinarith [mul_le_mul_of_nonneg_right (bound x) (Nat.cast_nonneg (α := ℝ) (u y))]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, mul_zero]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (bound y))
    _ = (∑ x ∈ C, (u x : ℝ)) * ((#C : ℝ) * W - ∑ x ∈ C, (u x : ℝ)) := by
      simp only [← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
      linarith only [sq_nonneg ((∑ x ∈ C, (u x : ℝ)) - (#C : ℝ) * W * (1 - r))]

private lemma price_ge_parts (a : Letter w) :
    ∑ k, (((w k : ℝ) - part w a k) * (1 - t k)^2 +
      (part w a k : ℝ) * (t k)^2) ≤ price w t a.1 := by
  rw [sum_add_distrib]
  apply add_le_add <;> apply sum_le_sum <;> intro k _
  · split
    · gcongr
      exact sub_le_self _ (by positivity)
    · rename_i h
      simp [part, lt_of_not_ge h]
  · split
    · gcongr
      exact part_le w a k
    · rename_i h
      have hk := lt_of_not_ge h
      simp [part, hk.not_gt, hk.ne']

private lemma code_sub_le (a b : Letter w) :
    code w a - code w b ≤ ∑ k, (part w a k - part w b k) := by
  apply Nat.sub_le_iff_le_add.mpr
  unfold code
  rw [← sum_add_distrib]
  exact sum_le_sum fun k _ => Nat.sub_le_iff_le_add.mp le_rfl

/-- One-sided mean distance bound. Its right hand side is additive over positions. -/
theorem sum_code_sub_le {α : Type*} (C : Finset α) (a : α → Letter w) (hw : ∀ k, 0 < w k) :
    ∑ x ∈ C, ∑ y ∈ C, ((code w (a x) - code w (a y) : ℕ) : ℝ) ≤
      (#C : ℝ) * ∑ x ∈ C, price w t (a x).1 := by
  calc
    _ ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ k, ((part w (a x) k - part w (a y) k : ℕ) : ℝ) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      exact_mod_cast code_sub_le w (a x) (a y)
    _ = ∑ k, ∑ x ∈ C, ∑ y ∈ C, ((part w (a x) k - part w (a y) k : ℕ) : ℝ) := by
      rw [sum_comm (s := C) (t := univ) (f := fun x k =>
        ∑ y ∈ C, ((part w (a x) k - part w (a y) k : ℕ) : ℝ)) |>.symm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ k, (#C : ℝ) * ∑ x ∈ C, (((w k : ℝ) - part w (a x) k) * (1 - t k)^2 +
        (part w (a x) k : ℝ) * (t k)^2) :=
      sum_le_sum fun k _ => block_bound C (fun x => part w (a x) k) (w k) (hw k)
        (fun x => part_le w (a x) k) (t k)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => price_ge_parts w t (a x))
        (by positivity)

end TruthMines.Results.ExceptionalAbc
