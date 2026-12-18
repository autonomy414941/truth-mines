module

public import TruthMines.DiscreteCircle.Lower6
public import TruthMines.DiscreteCircle.Lower7
public import TruthMines.DiscreteCircle.Witness
public import TruthMines.DiscreteCircle.Strip
public import TruthMines.DiscreteCircle.Profiles

/-!
# The first nontrivial rational filling of an even cycle

Cossarini, *Discrete surfaces with length and area and minimal fillings
of the circle*, §14.1 (arXiv:2009.02415), asks for the first nontrivial
rational square-filling cost. At the 14-cycle the cost drops from the
usual 21 to 41/2. With boundary multiplicity m the exact number of
integral squares needed there is ⌈41m/2⌉.

For every fixed multiplicity m ≥ 2 the strict saving starts at the same
cycle length and persists at all larger even lengths. The single-copy
problem on longer cycles is left open.
-/

@[expose] public section

namespace TruthMines.DiscreteCircle

variable {n m a : ℕ}

private theorem lower_small (hn : n ≤ 6) (h : Possible n m a) : m*n.choose 2 ≤ a := by
  induction hn using Nat.decreasingInduction generalizing a with
  | self =>
    have := lower6 h
    rw [show Nat.choose 6 2 = 15 by decide]
    omega
  | of_succ n _ ih =>
    have ht := ih h.step
    rw [triangular_succ, Nat.mul_add] at ht
    omega

/-- On cycles through length twelve there is no saving at any multiplicity. -/
theorem minimum_small (hn : n ≤ 6) (m : ℕ) : Minimum n m (m*n.choose 2) := by
  refine ⟨?_, fun _ h ↦ lower_small hn h⟩
  simpa using (standard n).copies m

private theorem solution_seven (m : ℕ) : Possible 7 m ((41*m+1)/2) := by
  have he := double_seven.copies (m/2)
  have ho := (standard 7).copies (m%2)
  have h := he.add ho
  rw [show Nat.choose 7 2 = 21 by decide,
    show m/2*2+m%2*1 = m by omega, show m/2*41+m%2*21 = (41*m+1)/2 by omega] at h
  exact h

/-- Exact optimum for every integral multiple of the 14-cycle. -/
theorem minimum_seven (m : ℕ) : Minimum 7 m ((41*m+1)/2) := by
  refine ⟨solution_seven m, ?_⟩
  intro a ha
  have := lower7 ha
  omega

/-- The gap at the 14-cycle is genuine even after minimizing over
all integral fillings. -/
theorem gap : Minimum 7 1 21 ∧ RationalMinimumTwice 7 41 := by
  refine ⟨minimum_seven 1, ⟨2, 41, by decide, double_seven, by decide⟩, ?_⟩
  intro m a _ ha
  have := lower7 ha
  omega

/-- For each m ≥ 2, the usual m times the triangular number can be
beaten precisely when the cycle has length at least fourteen. -/
theorem saving_iff (n : ℕ) (hm : 2 ≤ m) :
    (∃ a, Possible n m a ∧ a < m*n.choose 2) ↔ 7 ≤ n := by
  constructor
  · rintro ⟨a, ha, h⟩
    by_contra! hn
    exact h.not_ge (lower_small (by omega) ha)
  · intro hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨_, solution_seven m, ?_⟩
      rw [show Nat.choose 7 2 = 21 by decide]
      omega
    | succ n _ ih =>
      obtain ⟨a, ha, h⟩ := ih
      refine ⟨_, ha.step, ?_⟩
      rw [triangular_succ, Nat.mul_add]
      omega

/-- Rational saving, quantifying over all positive common denominators. -/
theorem rational_saving_iff (n : ℕ) :
    (∃ m a, 0 < m ∧ Possible n m a ∧ a < m*n.choose 2) ↔ 7 ≤ n := by
  constructor
  · rintro ⟨m, a, _, ha, h⟩
    by_contra! hn
    exact h.not_ge (lower_small (by omega) ha)
  · intro hn
    obtain ⟨a, ha, h⟩ := (saving_iff n (le_refl 2)).mpr hn
    exact ⟨2, a, by decide, ha, h⟩

/-- The same threshold in terms of ordinary distance profiles to
consecutive anchors, without restricting the labels to the hull. -/
theorem profile_threshold (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (∃ a, ProfileFilling n m a ∧ a < m*n.choose 2) ↔ 7 ≤ n := by
  simp only [profile_iff (show 0 < n by omega), saving_iff n hm]

end TruthMines.DiscreteCircle
