module

public import TruthMines.Results.MahlerPeriods.Repetitions
public import TruthMines.Results.MahlerPeriods.DigitErrors
public import TruthMines.Results.MahlerPeriods.LinearComplexity

/-!
# Surviving blocks

A changed digit spoils at most n starting positions of blocks of
length n. When every block of the original prefix is distinct,
the comparison word has many distinct surviving factors.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Core.NumberTheory.Transcendence Finset Filter

variable {b K L n C : ℕ} {x y : ℝ}

private theorem bad_blocks (b : ℕ) (x y : ℝ) (n C : ℕ) :
    #{i ∈ Ico n (C * n - n) | ¬ block (digit b x) n i = block (digit b y) n i} ≤
      #(errors b x y n (C * n)) * n := by
  let s := errors b x y n (C * n)
  let t (j : ℕ) := Ico (j + 1 - n) (j + 1)
  apply le_trans (b := #(s.biUnion t)) (card_le_card ?_)
  · apply card_biUnion_le.trans
    have hc (j : ℕ) : #(t j) ≤ n := by unfold t; rw [Nat.card_Ico]; omega
    simpa using sum_le_sum (s := s) (fun j _ => hc j)
  intro i hi
  obtain ⟨hi, h⟩ := mem_filter.mp hi
  obtain ⟨hi, hi'⟩ := mem_Ico.mp hi
  have he : ∃ r : Fin n, digit b x (i + r.val) ≠ digit b y (i + r.val) := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨r, hr⟩ := he
  exact mem_biUnion.mpr ⟨i + r.val, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hr⟩,
    mem_Ico.mpr ⟨by omega, by omega⟩⟩

private theorem good_blocks (hb : 1 < b)
    (h : ∀ i j : ℕ, i < j → j ≤ C * n →
      block (digit b x) n i ≠ block (digit b x) n j) (y : ℝ) :
    #{i ∈ Ico n (C * n - n) | block (digit b x) n i = block (digit b y) n i} ≤
      complexity b y n := by
  let S := (Ico n (C * n - n)).filter fun i => block (digit b x) n i = block (digit b y) n i
  have hi : Set.InjOn (block (digit b y) n) S := by
    intro i hi j hj he
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    have he' := hi'.trans (he.trans hj'.symm)
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (h i j hij ((mem_Ico.mp hj).2.le.trans (Nat.sub_le _ _)) he').elim
    · exact hij
    · exact (h j i hij ((mem_Ico.mp hi).2.le.trans (Nat.sub_le _ _)) he'.symm).elim
  change #S ≤ (Set.range _).ncard
  rw [← Set.ncard_coe_finset, ← hi.ncard_image]
  exact Set.ncard_le_ncard (Set.image_subset_range _ _) (finite_blocks (finite_digits hb y) n)

private theorem choose_length (K L : ℕ) : ∃ j : ℕ, K + L * j + 2 < 2 ^ j := by
  have hs (j : ℕ) (hj : 4 ≤ j) : j * j ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      nlinarith
  let j := K + L + 5
  refine ⟨j, lt_of_lt_of_le ?_ (hs j (by unfold j; omega))⟩
  unfold j
  nlinarith

/-- An irrational curve period cannot agree with a linear-complexity
word up to only L changes per doubling on average, even if the word
itself is allowed to vary. -/
theorem period_errors (hb : 1 < b) (hx : Irrational x)
    (hp : (x : ℂ) ∈ Curves.periodField) (K L : ℕ) :
    ∃ j : ℕ, ∀ᶠ n in atTop, ∀ y : ℝ, LinearBound b y K →
      L * j < #(errors b x y n (2 ^ j * n)) := by
  obtain ⟨j, hj⟩ := choose_length K L
  refine ⟨j, ?_⟩
  filter_upwards [first_repetition hb hx hp (2 ^ j), eventually_gt_atTop 0] with n hn hn' y hy
  by_contra! he
  have hh := Nat.add_le_add ((good_blocks hb hn y).trans (hy n hn'))
    ((bad_blocks b x y n (2 ^ j)).trans (Nat.mul_le_mul_right _ he))
  rw [card_filter_add_card_filter_not, Nat.card_Ico] at hh
  have hlt := Nat.mul_lt_mul_of_pos_right hj hn'
  rw [add_mul, add_mul, two_mul] at hlt
  omega

end TruthMines.MahlerPeriods.Digits
