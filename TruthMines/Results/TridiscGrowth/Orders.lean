module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Three lexicographic orders

For two of the orders, fixing the digit indexed by the remaining axis makes
them opposite. This is the combinatorial fact behind the cost of the shifts.
-/

@[expose] public section

namespace TruthMines.Results.TridiscGrowth

abbrev Axis := Fin 3
abbrev Leaf (m : ℕ) := Axis → Fin m
abbrev Point := Axis → ℕ

variable {m : ℕ}

def digit (a : Axis) (j : Leaf m) (b : Axis) : Fin m :=
  if b = a then (j b).rev else j b

def rank (a : Axis) (j : Leaf m) : ℕ :=
  (↑(digit a j 0) * m + ↑(digit a j 1)) * m + ↑(digit a j 2)

private lemma append_lt {x y : ℕ} (h : x < y) (i : Fin m) :
    x * m + i.val < y * m := by
  have := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at this
  omega

lemma rank_lt (a : Axis) (j : Leaf m) : rank a j < m ^ 3 := by
  have h := append_lt (append_lt (digit a j 0).isLt (digit a j 1)) (digit a j 2)
  simpa only [rank, pow_succ, pow_zero, one_mul] using h

/-- Comparison by the first place of disagreement, oriented according to the axis. -/
lemma rank_lt_of_first (a b : Axis) {i j : Leaf m}
    (h : ∀ c, c < b → i c = j c)
    (hlt : if b = a then j b < i b else i b < j b) :
    rank a i < rank a j := by
  have he (c : Axis) (hc : c < b) : digit a i c = digit a j c := by
    simp only [digit, h c hc]
  have hd : (digit a i b).val < (digit a j b).val := by
    change digit a i b < digit a j b
    unfold digit
    by_cases k : b = a <;> simpa only [k, ↓reduceIte, Fin.rev_lt_rev] using hlt
  unfold rank
  fin_cases b
  · have hl := append_lt hd (digit a i 1)
    have hl' := append_lt (Nat.lt_of_lt_of_le hl (Nat.le_add_right _ (digit a j 1).val))
      (digit a i 2)
    exact Nat.lt_of_lt_of_le hl' (Nat.le_add_right _ _)
  · rw [he 0 (by decide)]
    exact Nat.lt_of_lt_of_le
      (append_lt (Nat.add_lt_add_left hd _) (digit a i 2)) (Nat.le_add_right _ _)
  · rw [he 0 (by decide), he 1 (by decide)]
    exact Nat.add_lt_add_left hd _

lemma first_diff {i j : Leaf m} (hne : i ≠ j) :
    ∃ b, (∀ c, c < b → i c = j c) ∧ i b ≠ j b := by
  let s := Finset.univ.filter fun c => i c ≠ j c
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact ⟨b, by simp [s, hb]⟩
  refine ⟨s.min' hs, fun c hc => ?_, (Finset.mem_filter.mp (s.min'_mem hs)).2⟩
  by_contra h
  exact (not_le_of_gt hc) (s.min'_le c (by simp [s, h]))

lemma rank_injective (a : Axis) : Function.Injective (rank (m := m) a) := by
  intro i j h
  by_contra hne
  obtain ⟨b, hb, hn⟩ := first_diff hne
  have hr := rank_lt_of_first a b hb
  have hs := rank_lt_of_first a b (i := j) (j := i) fun c hc => (hb c hc).symm
  by_cases k : b = a
  · rw [ite_eq_left k] at hr hs
    omega
  · rw [ite_eq_right k] at hr hs
    omega

lemma opposite {a b c : Axis} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {i j : Leaf m} (h : i b = j b) (ha : rank a i ≤ rank a j)
    (hc : rank c i ≤ rank c j) : i = j := by
  by_contra hne
  obtain ⟨d, hd, hn⟩ := first_diff hne
  have hdb : d ≠ b := by rintro rfl; contradiction
  have he : d = a ∨ d = c :=
    (show ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w ≠ y → w = x ∨ w = z by
      decide) a b c d hab hac hbc hdb
  have h' : ∀ k, k < d → j k = i k := fun k hk => (hd k hk).symm
  have hr := rank_lt_of_first a d h'
  have hs := rank_lt_of_first c d h'
  rcases he with e | e
  · rw [ite_eq_left e] at hr
    rw [ite_eq_right (e ▸ hac : d ≠ c)] at hs
    omega
  · rw [ite_eq_left e] at hs
    rw [ite_eq_right (e ▸ hac.symm : d ≠ a)] at hr
    omega

/-- The midpoint for the switch in each coordinate. -/
def mid (j : Leaf m) (a : Axis) : ℕ := 4 ^ rank a j

def tip (j : Leaf m) : Point := fun a => 2 * mid j a - 1

lemma mid_pos (j : Leaf m) (a : Axis) : 0 < mid j a :=
  Nat.pow_pos (by decide)

lemma mid_le_tip (j : Leaf m) (a : Axis) : mid j a ≤ tip j a := by
  have := mid_pos j a
  unfold tip
  omega

lemma rank_le_of_mid_le_tip {i j : Leaf m} {a : Axis} (h : mid i a ≤ tip j a) :
    rank a i ≤ rank a j := by
  by_contra! hlt
  have he := Nat.pow_le_pow_right (n := 4) (by decide) (Nat.succ_le_of_lt hlt)
  rw [pow_succ] at he
  unfold tip mid at h
  have : 0 < 4 ^ rank a j := Nat.pow_pos (by decide)
  omega

lemma mid_inj {i j : Leaf m} {a : Axis} (h : mid i a = mid j a) : i = j :=
  rank_injective a (le_antisymm (rank_le_of_mid_le_tip (h ▸ mid_le_tip j a : mid i a ≤ tip j a))
    (rank_le_of_mid_le_tip (h ▸ mid_le_tip i a : mid j a ≤ tip i a)))

lemma tip_injective : Function.Injective (tip (m := m)) := by
  intro i j h
  have he := congrFun h 0
  have hi := mid_pos i 0
  have hj := mid_pos j 0
  unfold tip at he
  apply mid_inj (a := 0)
  omega

end TruthMines.Results.TridiscGrowth
