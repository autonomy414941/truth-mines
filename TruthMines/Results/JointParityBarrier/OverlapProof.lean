module
public import TruthMines.Results.JointParityBarrier.Statement
public import TruthMines.Results.JointParityBarrier.MomentProof
public import TruthMines.Results.JointParityBarrier.Projections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Spectral overlap from a common seed and arbitrary conditional projections. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

variable {H F : Label n → Label n → E →L[ℂ] E} {u : E} {a b : ℝ}

private theorem one_sector (hs : sound H b) (hf : sectors H F) (hab : a ≤ b)
    (u : E) (j : ℕ) (s t : Label n) :
    (1 + growth (b-a) (j+1)) * (if bit s t = 1 then ‖F s t u‖^2 else 0) +
      slope (b-a) (j+1) * (a * (if bit s t = 1 then ‖F s t u‖^2 else 0) -
        (if bit s t = 1 then ray (H s t) (F s t u) else 0)) ≤
      2 * (if bit s t = 1 then ‖test (H s t) b j u‖^2 else 0) := by
  by_cases he : bit s t = 1
  · obtain ⟨hp, hc⟩ := hf s t he
    simp only [ite_eq_left he]
    refine (test_square_support (hs s t).1 hab j (F s t u)).trans ?_
    rw [← commute_at (test_comm hc b j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hp.bound _) 2) (by norm_num)
  · simp [he]

public theorem sector_moment (hs : sound H b) (hf : sectors H F) (hab : a ≤ b)
    (he : energy H F u ≤ a * mass F u) (j : ℕ) :
    (1 + growth (b-a) (j+1)) * mass F u ≤ 2 * moment H b j u := by
  refine (le_add_of_nonneg_right (mul_nonneg
    (slope_nonneg (sub_nonneg.mpr hab) (j+1)) (sub_nonneg.mpr he))).trans ?_
  simp only [mass, energy, moment, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_le_sum fun s _ => sum_le_sum fun t _ => one_sector hs hf hab u j s t

public theorem overlap_verified : Claim.overlap := by
  intro n k E _ _ _ H F u c a b hc ha hab hb h hs hf hu he j
  exact (sector_moment hs hf hab he j).trans
    (square_moment_verified n k E H u c b hc (ha.trans hab) hb h hs hu j)

end
end TruthMines.Results.JointParityBarrier
