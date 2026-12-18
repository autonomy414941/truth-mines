module

public import TruthMines.LargeAlphabetDeletion.Main

/-!
# Optimization over integer repetition lengths

Successive lengths tie at A = 2 log(1 + 1/k). Choose the smaller maximizer
at these transition points.
-/

@[expose] public section

namespace TruthMines.DeletionCrossover

noncomputable section

open Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

variable {A : ℝ}

/-- The gain in nats per surviving symbol at A = (1-d) log q. -/
def gain (A : ℝ) (k : ℕ) : ℝ := log k - (k-1)*A/2

def copies (A : ℝ) : ℕ := ⌈1 / (exp (A/2) - 1)⌉₊

def envelope (A : ℝ) : ℝ := gain A (copies A)

lemma copies_pos (hA : 0 < A) : 0 < copies A :=
  Nat.ceil_pos.mpr (one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))))

lemma copies_size (hA : 0 < A) : (copies A - 1)*A ≤ 2 := by
  have h : 0 < exp (A/2) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have b : (copies A : ℝ) < 1 / (exp (A/2) - 1) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hc : 0 ≤ (copies A : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast copies_pos hA)
  have v := (lt_div_iff₀ h).mp (show (copies A:ℝ)-1 < 1 / (exp (A/2) - 1) by linarith)
  nlinarith only [v, mul_le_mul_of_nonneg_left (add_one_le_exp (A/2)) hc]

lemma gain_diff (hk : 0 < k) (A : ℝ) :
    gain A (k+1) - gain A k = log (((k:ℝ)+1)/k) - A/2 := by
  rw [gain, gain, Nat.cast_add, Nat.cast_one, log_div (by positivity) (by positivity)]
  ring

lemma gain_increasing (hA : 0 < A) (hk : 0 < k) (h : k < copies A) :
    gain A k < gain A (k+1) := by
  have h₁ : 0 < exp (A/2) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have he := (lt_div_iff₀ h₁).mp (Nat.lt_ceil.mp h)
  rw [← sub_pos, gain_diff hk, sub_pos, lt_log_iff_exp_lt (by positivity),
    lt_div_iff₀ (by positivity)]
  linarith only [he]

lemma gain_decreasing (hA : 0 < A) (hk : copies A ≤ k) :
    gain A (k+1) ≤ gain A k := by
  have h := (copies_pos hA).trans_le hk
  have h₁ : 0 < exp (A/2) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have he := (div_le_iff₀ h₁).mp (Nat.ceil_le.mp hk)
  rw [← sub_nonpos, gain_diff h, sub_nonpos, log_le_iff_le_exp (by positivity),
    div_le_iff₀ (by positivity)]
  linarith only [he]

theorem gain_le_envelope (hA : 0 < A) (hk : 0 < k) :
    gain A k ≤ envelope A := by
  rcases le_total k (copies A) with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (gain_increasing hA hk hj).le.trans (ih (by omega))
  · clear hk
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (gain_decreasing hA hj).trans ih

lemma envelope_nonneg (hA : 0 < A) : 0 ≤ envelope A := by
  simpa [gain] using gain_le_envelope hA (by decide : 0 < 1)

theorem envelope_vanishes (hA : 0 < A) : envelope A = 0 ↔ 2*log 2 ≤ A := by
  constructor
  · intro h
    have b := gain_le_envelope hA (by decide : 0 < 2)
    rw [h, gain] at b
    norm_num at b
    linarith only [b]
  intro h
  have he := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp (show log 2 ≤ A/2 by linarith)
  have h₁ : 0 < exp (A/2) - 1 := by linarith
  have hc : copies A ≤ 1 := Nat.ceil_le.mpr ((div_le_iff₀ h₁).mpr (by push_cast; linarith))
  have cp := copies_pos hA
  simp [envelope, show copies A = 1 by omega, gain]

end

end TruthMines.DeletionCrossover
