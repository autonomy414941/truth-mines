module

public import TruthMines.ErasureGap.Budget
public import TruthMines.ErasureGap.Weights

/-!
# A uniform zero-error sum-rate gap for the agreement-or-erasure channel
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

variable {A B C I : Type} [Fintype I] [Fintype C] [Nontrivial C] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B] {X : A → I → C} {Y : B → I → C}

/-- The two codebooks can be completely arbitrary. The sum-rate gap
holds at every length, even if the alphabet grows with the length. -/
theorem uniform_erasure_gap (hd : Injective (output X Y)) :
    log (Fintype.card (A × B)) ≤ Fintype.card I * (1.49991 * log 2) := by
  obtain ⟨l,r,h⟩ := budget hd
  have he := penalty_log hd l r
  have hl := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  unfold ceiling at h
  linarith

theorem sum_rate_bits [Nonempty I] (hd : Injective (output X Y)) :
    (log (Fintype.card A) + log (Fintype.card B)) / log 2 / Fintype.card I ≤ 1.49991 := by
  have hh := uniform_erasure_gap hd
  rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hh
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
  linarith

end TruthMines.ErasureGap
