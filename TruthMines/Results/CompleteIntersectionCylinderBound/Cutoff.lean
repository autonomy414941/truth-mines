module

public import TruthMines.Results.CompleteIntersectionCylinderBound.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The plane cutoff and the first quadratic generator
-/

public section

namespace TruthMines.Results.CompleteIntersectionCylinderBound

variable {c d r : ℕ}

theorem hilbert_nil_step (c j : ℕ) :
    hilbert c [] ((j : ℤ)+1) * ((j : ℤ)+1) = hilbert c [] j * (c+j+1 : ℤ) := by
  rw [show (j : ℤ)+1 = ↑(j+1 : ℕ) by omega, hilbert_nil, hilbert_nil]
  have h := Nat.choose_mul_succ_eq (c+j) c
  rw [show c+j+1-c = j+1 by omega, Nat.add_assoc] at h
  exact_mod_cast h.symm

private def slack (c : ℕ) (j : ℤ) : ℤ :=
  (c : ℤ) * (hilbert c [] (j-1) - hilbert c [] 2 + 2) - hilbert c [] j + c+1

private theorem slack_four (c : ℕ) :
    24 * slack c 4 =
      (c : ℤ) * ((c : ℤ) - 2) * (3 * ((c : ℤ)-2)^2 + 20 * ((c : ℤ)-2) + 17) := by
  have h1 := hilbert_nil_step c 1
  have h2 := hilbert_nil_step c 2
  have h3 := hilbert_nil_step c 3
  have h0 : hilbert c [] 1 = (c : ℤ) + 1 := by
    simp [hilbert, Nat.choose_succ_self_right]
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Int.reduceAdd] at h1 h2 h3
  rw [h0] at h1
  unfold slack
  rw [show (4:ℤ)-1 = 3 by decide]
  linear_combination
    (3 * (c:ℤ)^2 - 7 * (c : ℤ) - 12) * h1 + (6 * (c : ℤ) - 8) * h2 - 6 * h3

private theorem growth (hc : 0 < c) (hd : 1 ≤ d) :
    hilbert c [] ((d:ℤ)+1) < ((c:ℤ)+1) * hilbert c [] d := by
  have h : 0 < hilbert c [] d := by
    rw [hilbert_nil]
    exact_mod_cast Nat.choose_pos (show c ≤ c+d by omega)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (d:ℤ)+1 by omega)
  rw [hilbert_nil_step c d]
  have ht : 0 < hilbert c [] d * (c:ℤ) * (d:ℤ) :=
    mul_pos (mul_pos h (by omega)) (by omega)
  linarith

private theorem slack_increases (hc : 2 ≤ c) (hd : 1 ≤ d) :
    slack c d < slack c ((d:ℤ)+1) := by
  obtain ⟨p, rfl⟩ : ∃ p, c = p+1 := ⟨c-1, by omega⟩
  have hg := growth (show 0 < p by omega) hd
  unfold slack
  rw [add_sub_cancel_right, Nat.cast_add, Nat.cast_one]
  rw [← hilbert_diff p [] ((d:ℤ)+1), ← hilbert_diff p [] d, add_sub_cancel_right] at hg
  linarith

private theorem slack_nonneg (hc : 2 ≤ c) (hd : 4 ≤ d) :
    0 ≤ slack c d ∧ (slack c d < c → c = 2 ∧ d = 4) := by
  induction d, hd using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat]
    have hc' : 2 ≤ (c:ℤ) := by omega
    have hp : 0 < 3 * ((c : ℤ)-2)^2 + 20 * ((c:ℤ)-2) + 17 := by
      nlinarith [sq_nonneg ((c:ℤ)-2)]
    rcases hc.eq_or_lt with h | h
    · subst c
      have hf := slack_four 2
      norm_num at hf
      exact ⟨by omega, fun _ => by simp⟩
    · have hf := slack_four c
      have hcc : 3 ≤ (c:ℤ) := by omega
      have hh : 24 ≤ ((c:ℤ)-2) * (3 * ((c : ℤ)-2)^2 + 20 * ((c:ℤ)-2) + 17) := by
        apply le_trans _ (le_mul_of_one_le_left hp.le (show 1 ≤ (c:ℤ)-2 by omega))
        nlinarith [sq_nonneg ((c:ℤ)-2)]
      have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ (c:ℤ) by omega)
      rw [← mul_assoc, ← hf] at ht
      exact ⟨by omega, by omega⟩
  | succ n hn ih =>
    have hx := slack_increases hc (show 1 ≤ n by omega)
    rw [Nat.cast_succ]
    refine ⟨ih.1.trans hx.le, ?_⟩
    intro he
    obtain ⟨rfl, rfl⟩ := ih.2 (hx.trans he)
    change slack 2 5 < 2 at he
    norm_num [slack, hilbert, Nat.choose] at he

theorem binomial_cutoff (hc : 2 ≤ c) (hd : 4 ≤ d)
    (hr : c * r + c + 1 < (c+d).choose c) :
    (r:ℤ) - 1 ≤ hilbert c [] ((d:ℤ)-1) - hilbert c [] 2 ∧
      ((r:ℤ) - 1 = hilbert c [] ((d:ℤ)-1) - hilbert c [] 2 →
          c = 2 ∧ d = 4 ∧ r = 5) := by
  have hnat : (c:ℤ) * r + c + 1 < hilbert c [] d := by
    rw [hilbert_nil]
    exact_mod_cast hr
  obtain ⟨hs, hz⟩ := slack_nonneg hc hd
  unfold slack at hs hz
  constructor
  · have h : (r:ℤ) < hilbert c [] ((d:ℤ)-1) - hilbert c [] 2 + 2 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (c:ℤ) by omega)
      linarith
    omega
  · intro he
    have h' : (c:ℤ) * ((r:ℤ)-1) =
        c * (hilbert c [] ((d:ℤ)-1) - hilbert c [] 2) := by rw [he]
    have hz' := hz (by linarith)
    obtain ⟨rfl, rfl⟩ := hz'
    norm_num [hilbert, Nat.choose] at he
    exact ⟨rfl,rfl,by omega⟩

end TruthMines.Results.CompleteIntersectionCylinderBound
