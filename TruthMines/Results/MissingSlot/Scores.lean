module

public import TruthMines.Results.MissingSlot.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A signed first-hit score for every event on ranks
-/

@[expose] public section


set_option autoImplicit false

namespace TruthMines.Results.MissingSlot

open Finset
open scoped Classical

variable {s : ℕ}

/-- The indicator of a rank event, extended by zero. -/
def mark (D : Finset (Candidate s)) (i : ℕ) : ℚ :=
  if h : i < s+1 then if (⟨i,h⟩ : Candidate s) ∈ D then 1 else 0 else 0

@[simp] theorem mark_val (D : Finset (Candidate s)) (r : Candidate s) :
    mark D r.val = if r ∈ D then 1 else 0 := by simp [mark, r.isLt]

theorem mark_bounds (D : Finset (Candidate s)) (i : ℕ) :
    0 ≤ mark D i ∧ mark D i ≤ 1 := by
  unfold mark
  split_ifs <;> norm_num

theorem mark_sum (D : Finset (Candidate s)) :
    ∑ i ∈ range (s+1), mark D i = (D.card : ℚ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp

/-- Average of the marked ranks still available. The empty tail value
only affects a comparison that can never occur. -/
def remaining (D : Finset (Candidate s)) (i : ℕ) : ℚ :=
  if i < s+1 then
    ((D.card : ℚ) - ∑ k ∈ range i, mark D k) / ((s : ℚ) + 1 - i)
  else 1/2

@[simp] theorem remaining_zero (D : Finset (Candidate s)) :
    remaining D 0 = (D.card : ℚ) / (s+1 : ℚ) := by simp [remaining]

@[simp] theorem remaining_end (D : Finset (Candidate s)) :
    remaining D (s+1) = 1/2 := by simp [remaining]

theorem remaining_mul (D : Finset (Candidate s)) (i : ℕ) (hi : i ≤ s+1) :
    ((s : ℚ)+1-i)*remaining D i = (D.card : ℚ) - ∑ k ∈ range i, mark D k := by
  rcases hi.eq_or_lt with h | h
  · subst i
    rw [mark_sum]
    push_cast
    ring
  · have hp : (0 : ℚ) < s + 1 - i := sub_pos.mpr (by exact_mod_cast h)
    rw [remaining, ite_eq_left h, mul_div_cancel₀ _ hp.ne']

theorem remaining_step (D : Finset (Candidate s)) (i : ℕ) (hi : i ≤ s) :
    ((s : ℚ)+1-i)*remaining D i = mark D i + ((s : ℚ)-i)*remaining D (i+1) := by
  have h := remaining_mul D (i+1) (by omega)
  rw [sum_range_succ] at h
  push_cast at h
  rw [remaining_mul D i (by omega)]
  linarith

theorem remaining_bounds (D : Finset (Candidate s)) (i : ℕ) (hi : i ≤ s+1) :
    0 ≤ remaining D i ∧ remaining D i ≤ 1 := by
  refine Nat.decreasingInduction'
    (P := fun k => 0 ≤ remaining D k ∧ remaining D k ≤ 1) ?_ hi ?_
  · intro k hk _ ih
    have hn : (0 : ℚ) ≤ s - k := sub_nonneg.mpr (by exact_mod_cast (show k ≤ s by omega))
    have hp : (0 : ℚ) < s + 1 - k := by linarith
    have ht := remaining_step D k (by omega)
    obtain ⟨hl, hu⟩ := mark_bounds D k
    constructor
    · apply le_of_mul_le_mul_left _ hp
      rw [ht, mul_zero]
      exact add_nonneg hl (mul_nonneg hn ih.1)
    · apply le_of_mul_le_mul_left _ hp
      rw [ht, mul_one]
      linarith [mul_le_mul_of_nonneg_left ih.2 hn]
  · rw [remaining_end]
    norm_num

def weight (D : Finset (Candidate s)) (i : ℕ) : ℚ :=
  remaining D i - remaining D (i+1)

theorem weight_bounds (D : Finset (Candidate s)) (r : Candidate s) :
    -(1/2 : ℚ) ≤ weight D r.val ∧ weight D r.val ≤ 1/2 := by
  have he := remaining_step D r.val (by omega)
  obtain ⟨hm, hM⟩ := mark_bounds D r.val
  obtain ⟨hu, hU⟩ := remaining_bounds D (r.val+1) (by omega)
  unfold weight
  rcases eq_or_lt_of_le (show r.val ≤ s by omega) with h | h
  · rw [h, remaining_end]
    obtain ⟨h1,h2⟩ := remaining_bounds D s (by omega)
    constructor <;> linarith
  have hq : (r.val : ℚ) + 1 ≤ s := by exact_mod_cast h
  have hp : (0 : ℚ) < s + 1 - r.val := by linarith
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith

def payoff (D : Finset (Candidate s)) (z : Candidate s × Bool) : ℚ :=
  if z.2 then weight D z.1.val else -weight D z.1.val

theorem payoff_bounds (D : Finset (Candidate s)) (z : Candidate s × Bool) :
    -(1/2 : ℚ) ≤ payoff D z ∧ payoff D z ≤ 1/2 := by
  have h := weight_bounds D z.1
  unfold payoff
  split
  · exact h
  · constructor <;> linarith

def score (D : Finset (Candidate s)) (r t : Candidate s) : ℚ :=
  if r < t then weight D r.val else if t < r then -weight D t.val else 0

theorem score_rev (D : Finset (Candidate s)) (r t : Candidate s) :
    score D t r = - score D r t := by
  rcases lt_trichotomy r t with h | h | h
  · simp [score, h, not_lt_of_ge h.le]
  · simp [score, h]
  · simp [score, h, not_lt_of_ge h.le]

theorem score_race (D : Finset (Candidate s)) (o : Order s)
    (a b : Candidate s) (h : a ≠ b) :
    score D (o a) (o b) = payoff D (race o a b) := by
  rcases lt_or_gt_of_ne (o.injective.ne h) with ha | hb
  · simp [score, race, payoff, min_eq_left ha.le, ha]
  · simp [score, race, payoff, min_eq_right hb.le, hb, not_lt_of_ge hb.le]

theorem before (f : ℕ → ℚ) (k : ℕ) (hk : k ≤ s+1) :
    (∑ t : Candidate s, if t.val < k then f t.val else 0) =
      ∑ i ∈ range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0), ← sum_filter]
  have he : (range (s+1)).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [he]

theorem score_parts (D : Finset (Candidate s)) (r t : Candidate s) :
    score D r t = weight D r.val -
      (if t.val < r.val+1 then weight D r.val else 0) -
      (if t.val < r.val then weight D t.val else 0) := by
  rcases lt_trichotomy r t with h | h | h
  · have h1 : ¬ t.val < r.val + 1 := Nat.not_lt.mpr h
    have h2 : ¬ t.val < r.val := Nat.not_lt.mpr (Fin.le_def.mp h.le)
    simp [score, h, h1, h2]
  · subst t
    simp [score]
  · have h1 : t.val < r.val := h
    have h2 : t.val < r.val+1 := Nat.lt_succ_of_lt h1
    simp [score, h, not_lt_of_ge h.le, h1, h2]

/-- For each actual rank ordering, the sum over all possible other
positions is the centered event. The equal-position score is zero. -/
theorem score_sum (D : Finset (Candidate s)) (r : Candidate s) :
    (∑ t : Candidate s, score D r t) =
      (if r ∈ D then 1 else 0) - (D.card : ℚ) / (s+1 : ℚ) := by
  simp_rw [score_parts]
  rw [sum_sub_distrib, sum_sub_distrib,
    before (fun _ => weight D r.val) (r.val+1) (by omega),
    before (weight D) r.val (by omega), sum_const, sum_const, card_univ,
    Fintype.card_fin, card_range, nsmul_eq_mul, nsmul_eq_mul]
  unfold weight
  rw [sum_range_sub', remaining_zero]
  have he := remaining_step D r.val (by omega)
  rw [mark_val] at he
  push_cast
  linarith

/-- Score of the comparison between the omitted candidate and row j. -/
def contest {X W : Type} (D : Finset (Candidate s)) (S : Student s X W)
    (w : X → W) (σ : Order s) (x : Board s X) (j : Fin s) : ℚ :=
  let o := S.rank x (replies σ w x)
  score D (o (σ 0)) (o (σ j.succ))

theorem contest_sum {X W : Type} (D : Finset (Candidate s)) (S : Student s X W)
    (w : X → W) (σ : Order s) (x : Board s X) :
    (∑ j : Fin s, contest D S w σ x j) =
      (if hit S w σ x ∈ D then 1 else 0) - (D.card : ℚ) / (s+1 : ℚ) := by
  let o := S.rank x (replies σ w x)
  have he := (σ.trans o).sum_comp (score D (hit S w σ x))
  rw [Fin.sum_univ_succ, score_sum] at he
  have hz : score D (hit S w σ x) ((σ.trans o) 0) = 0 := by
    change score D (hit S w σ x) (hit S w σ x) = 0
    simp [score]
  rw [hz, zero_add] at he
  exact he

end TruthMines.Results.MissingSlot
