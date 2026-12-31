module
public import TruthMines.Results.JointParityBarrier.LogicalProof
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Eliminate the polynomial degree and state a direct inverse-square bound. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

public theorem logical_gap_verified : Claim.logical_gap := by
  intro n k w E _ _ _ σ _ _ G P Q H K F L u c b hc hw hb hb' hu h ha hd hf hl
  have ho : 1 ≤ 7/b := (le_div_iff₀ hb).mpr (by linarith)
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near ho (by norm_num : (1:ℝ) < 4)
  have hj := (le_div_iff₀ hb).mp h₁
  have ht := ((div_lt_iff₀ hb).mp h₂).le
  have hn := logical_verified n k w (j+1) E σ G P Q H K F L u c b hc hw hb hb' hu h ha hd hf hl ht
  have hr : (n:ℝ) < 2^(j+1+2) * ((w:ℝ)+2+k) := by exact_mod_cast hn
  calc
    b * (n:ℝ)^2 < b * (2^(j+1+2) * ((w:ℝ)+2+k))^2 :=
      mul_lt_mul_of_pos_left ((sq_lt_sq₀ (by positivity) (by positivity)).mpr hr) hb
    _ = 64 * (4^j*b) * ((w:ℝ)+2+k)^2 := by
      rw [show j+1+2 = j+3 by omega, pow_add, mul_pow, mul_pow, ← pow_mul, mul_comm j 2,
        pow_mul (2:ℝ) 2]
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hj]) (sq_nonneg _)

end
end TruthMines.Results.JointParityBarrier
