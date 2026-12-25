module

public import TruthMines.Results.DiscreteCircle.Statement
import TruthMines.Results.DiscreteCircle.Lower6
import TruthMines.Results.DiscreteCircle.Lower7
import TruthMines.Results.DiscreteCircle.Witness
import TruthMines.Results.DiscreteCircle.Strip
import TruthMines.Results.DiscreteCircle.Profiles

/-!
# Proofs for Discrete Circle Filling Threshold
-/

namespace TruthMines.Results.DiscreteCircle

private theorem lower_small {n m a : ℕ} (hn : n ≤ 6) (h : Possible n m a) : m * n.choose 2 ≤ a := by
  induction hn using Nat.decreasingInduction generalizing a with
  | self =>
    have := lower6 h
    rw [show Nat.choose 6 2 = 15 by decide]
    omega
  | of_succ n _ ih =>
    have ht := ih h.step
    rw [triangular_succ, Nat.mul_add] at ht
    omega

public theorem minimum_small : Claim.minimum_small := by
  intro n hn m
  refine ⟨?_, fun _ h ↦ lower_small hn h⟩
  simpa using (standard n).copies m

private theorem solution_seven (m : ℕ) : Possible 7 m ((41 * m + 1) / 2) := by
  have he := double_seven.copies (m / 2)
  have ho := (standard 7).copies (m % 2)
  have h := he.add ho
  rw [show Nat.choose 7 2 = 21 by decide,
    show m / 2 * 2 + m % 2 * 1 = m by omega, show m / 2 * 41 + m % 2 * 21 = (41 * m + 1) / 2 by omega] at h
  exact h

public theorem minimum_seven : Claim.minimum_seven := by
  intro m
  refine ⟨solution_seven m, ?_⟩
  intro a ha
  have := lower7 ha
  omega

public theorem gap : Claim.gap := by
  refine ⟨minimum_seven 1, ⟨2, 41, by decide, double_seven, by decide⟩, ?_⟩
  intro m a _ ha
  have := lower7 ha
  omega

public theorem saving_iff : Claim.saving_iff := by
  intro m n hm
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

public theorem rational_saving_iff : Claim.rational_saving_iff := by
  intro n
  constructor
  · rintro ⟨m, a, _, ha, h⟩
    by_contra! hn
    exact h.not_ge (lower_small (by omega) ha)
  · intro hn
    obtain ⟨a, ha, h⟩ := (saving_iff n (le_refl 2)).mpr hn
    exact ⟨2, a, by decide, ha, h⟩

public theorem profile_threshold : Claim.profile_threshold := by
  intro n m hn hm
  simp only [profile_iff (show 0 < n by omega), saving_iff n hm]

end TruthMines.Results.DiscreteCircle
