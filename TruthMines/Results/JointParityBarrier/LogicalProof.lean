module
public import TruthMines.Results.JointParityBarrier.SectorApprox
public import TruthMines.Results.JointParityBarrier.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A finite gap obstruction for both families of logical parity sectors. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {σ I : Type} [DecidableEq σ] [Fintype σ] [Fintype I]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


omit [CompleteSpace E] in
private theorem same_direction {x y u : E} {g : ℝ} (hg : 8 ≤ g) (hu : ‖u‖ = 1)
    (hx : ‖x - g • u‖ ≤ 2) (hy : ‖y - g • u‖ ≤ 2) : 1 ≤ ⟪x,y⟫_ℝ := by
  have hr : ‖g • u‖ = g := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hu, mul_one]
  have h₂ : ‖x - y‖ ≤ 4 := by
    have ha := norm_sub_le (x - g • u) (y - g • u)
    rw [sub_sub_sub_cancel_right] at ha
    linarith only [ha, hx, hy]
  have hn {v : E} (hv : ‖v - g • u‖ ≤ 2) : 6 ≤ ‖v‖ := by
    have hh := norm_sub_norm_le (g • u) v
    rw [norm_sub_rev, hr] at hh
    linarith only [hv, hg, hh]
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [norm_sub_sq_real] at h₃
  linarith only [h₃, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) (hn hx) 2,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) (hn hy) 2]

private theorem boosted_budget {w j n k : ℕ} {c : ℝ} (hc : 0 ≤ c) (hw : c+2 ≤ 2^w)
    (hn : 2^(j+2) * (w+2+k) ≤ n) :
    3^(2^j*k) * (3 * budget 0 c j)^2 / Real.sqrt (2^n) < 1 := by
  have h₁ : 4 * budget 0 c j ≤ 2^(2^j*(w+2)) := by simpa using budget_upper 0 hc hw j
  have h₂ : 3 * budget 0 c j < 2^(2^j*(w+2)) := by
    linarith only [h₁, budget_pos 0 hc j]
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 4) (2^j*k)
  rw [div_lt_one (by positivity : 0 < Real.sqrt ((2:ℝ)^n))]
  calc
    _ < (4:ℝ)^(2^j*k) * (2^(2^j*(w+2)))^2 := by
      have h₄ : 0 < 3 * budget 0 c j := mul_pos (by norm_num) (budget_pos 0 hc j)
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₃ (by nlinarith only [h₂, h₄])
        (sq_nonneg _) (by positivity)
    _ = (2:ℝ)^(2^(j+1)*(w+2+k)) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      rw [pow_succ]
      ring
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity), ← pow_mul]
      apply pow_le_pow_right₀ (by norm_num)
      rwa [show 2^(j+2) * (w+2+k) = 2^(j+1) * (w+2+k) * 2 by rw [pow_succ (2:ℕ) (j+1)]; ring] at hn

public theorem logical_verified : Claim.logical := by
  intro n k w j E _ _ _ σ _ _ G P Q H K F L u c b hc hw hb hb' hu h ha hd hf hl hj
  by_contra! hn
  let U := fun s => boost (H s) b j
  let V := fun t => boost (K t) b j
  have hr : Logical P Q U V := ⟨h.first, h.second, h.signs,
    fun s t => boost_comm (h.pa s t) _ _, fun s t => boost_comm (h.pb s t) _ _,
    fun s t => boost_comm (h.qa s t) _ _, fun s t => boost_comm (h.qb s t) _ _⟩
  have h₁ := hr.cross (fun s => boost_self (hf s).self _ _)
    (ha.boost_bound hc hb.le hb' j) (hd.boost_bound hc hb.le hb' j) hu.le hu.le
  have hx : ‖correlation P U u - growth b j • u‖ ≤ 2 := by
    rw [correlation_apply]
    exact average_error _ _ (fun s => (hf s).approx hb.le (h.first s) hu j)
  have hy : ‖correlation Q V u - growth b j • u‖ ≤ 2 := by
    rw [correlation_apply]
    exact average_error _ _ (fun t => (hl t).approx hb.le (h.second t) hu j)
  have hg : 8 ≤ growth b j := by linarith only [growth_quad b j, hj]
  exact not_lt.mpr ((same_direction hg hu hx hy).trans h₁) (boosted_budget hc hw hn)

end
end TruthMines.Results.JointParityBarrier
