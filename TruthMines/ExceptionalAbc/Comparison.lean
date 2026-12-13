import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp

/-!
# Comparing the logarithmic height and radical saving

The construction gives a free nonnegative cost `K`. An arithmetic-geometric
mean estimate optimizes over this parameter without estimating the
selected cost level. All logarithms are natural.
-/

open Filter Real
open scoped Topology
noncomputable section

namespace ExceptionalAbc

variable {κ ε X H B G K n : ℝ}

/-- The slack tends to zero with ε. -/
theorem choose_slack (hκ : 0 < κ) (hlt : κ < 4 * √(exp 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      κ^2 * (1 + ε) * exp (4 * ε - 1) < 4 * (2 - ε)^2 * (1 - ε) := by
  let f := fun ε : ℝ => κ^2 * (1 + ε) * exp (4 * ε - 1)
  let g := fun ε : ℝ => 4 * (2 - ε)^2 * (1 - ε)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have h₀ : f 0 < g 0 := by
    have h₁ : κ^2 < 16 * exp 1 := by
      have h₂ : κ^2 < (4 * √(exp 1))^2 := by gcongr
      rw [mul_pow, sq_sqrt (exp_pos _).le] at h₂
      linarith
    simp only [f, g, add_zero, mul_one, mul_zero, sub_zero, zero_sub, exp_neg]
    rw [← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    linarith
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 4 ∧ f ε < g ε := by
    filter_upwards [hpos, (hf.eventually_lt hg h₀).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds]
      with ε he hfg he'
    exact ⟨he, he', hfg⟩
  exact hall.exists

/-- Monotonicity of the correction term above logarithmic height `exp 2`. -/
lemma correction_mono (hH : 0 < H) (hlog : 2 ≤ log H) (hle : H ≤ B) :
    √H / log H ≤ √B / log B := by
  have hB := hH.trans_le hle
  have hs := sqrt_pos.mpr hH
  have ht := sqrt_pos.mpr hB
  have hu : 1 ≤ √B / √H := (one_le_div hs).mpr (sqrt_le_sqrt hle)
  have hv := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne', log_sqrt hB.le, log_sqrt hH.le] at hv
  have hw : log B ≤ (√B / √H) * log H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hlog)]
  rw [div_le_div_iff₀ (by linarith : 0 < log H) (by linarith [log_le_log hH hle] : 0 < log B)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hs] at hw
  linarith

/-- Constant prefactor in the upper bound for logarithmic height. -/
def factor (ε : ℝ) := (1 + ε) * exp (4 * ε - 1)

lemma factor_pos (hε : 0 < ε) : 0 < factor ε := by
  unfold factor
  positivity

private lemma height_log_lower {F : ℝ} (hf : 0 < F) (hε : 0 < ε) (he : ε < 1 / 4) (hx : 0 < X)
    (hl : 0 < log X) (hn : (1 - ε) * X ≤ n * (log X)^2)
    (hk : ε * n ≤ K) (hB : 0 < B) (e : B = F * X * K * log X)
    (hj : log (log X) - log (F * ε * (1 - ε)) ≤ ε * log X) :
    (2 - ε) * log X ≤ log B := by
  have hθ : 0 < 1 - ε := by linarith
  have hq : 0 < F * ε * (1 - ε) := by positivity
  have h : F * ε * (1 - ε) * X^2 ≤ B * log X := by
    rw [e]
    calc
      _ = F * X * ε * ((1 - ε) * X) := by ring
      _ ≤ F * X * ε * (n * (log X)^2) := by gcongr
      _ = F * X * (ε * n) * (log X)^2 := by ring
      _ ≤ F * X * K * (log X)^2 := by gcongr
      _ = _ := by ring
  have h' := log_le_log (by positivity) h
  rw [log_mul hq.ne' (by positivity), log_pow, log_mul hB.ne' hl.ne'] at h'
  push_cast at h'
  linarith only [h', hj]

private lemma compare_squares {F : ℝ} (hf : 0 < F) (he : ε < 1 / 4)
    (hc : κ^2 * F < 4 * (2 - ε)^2 * (1 - ε))
    (hx : 0 < X) (hl : 0 < log X) (hG : (1 - ε) * X < G * log X)
    (hk : 0 < K) (e : B = F * X * K * log X)
    (hlog : (2 - ε) * log X ≤ log B) :
    (κ * √B)^2 < ((G + K) * log B)^2 := by
  have hb : 0 < B := by rw [e]; positivity
  have he' : 0 < 2 - ε := by linarith
  have hg : 0 < G := pos_of_mul_pos_left
    (lt_trans (mul_pos (by linarith : 0 < 1 - ε) hx) hG) hl.le
  rw [mul_pow, sq_sqrt hb.le, mul_pow]
  calc
    _ = (κ^2 * F) * (X * K * log X) := by rw [e]; ring
    _ < (4 * (2 - ε)^2 * (1 - ε)) * (X * K * log X) :=
      mul_lt_mul_of_pos_right hc (by positivity)
    _ = 4 * (2 - ε)^2 * ((1 - ε) * X) * (K * log X) := by ring
    _ ≤ 4 * (2 - ε)^2 * (G * log X) * (K * log X) := by gcongr
    _ = (4 * G * K) * ((2 - ε) * log X)^2 := by ring
    _ ≤ (G + K)^2 * (log B)^2 := by
      have hm : 4 * G * K ≤ (G + K)^2 := by nlinarith [sq_nonneg (G - K)]
      gcongr

/-- Convert the cost and prime bounds for any positive height prefactor. -/
theorem compare_saving_with_factor {F : ℝ} (hf : 0 < F) (hκ : 0 < κ) (hε : 0 < ε) (he : ε < 1 / 4)
    (hc : κ^2 * F < 4 * (2 - ε)^2 * (1 - ε))
    (hx : 0 < X) (hl : 0 < log X) (hG : (1 - ε) * X < G * log X)
    (hn : (1 - ε) * X ≤ n * (log X)^2) (hk : ε * n ≤ K) (hK : 0 < K)
    (hj : log (log X) - log (F * ε * (1 - ε)) ≤ ε * log X)
    (hH : 0 < H) (hlog : 2 ≤ log H) (hB : H ≤ F * X * K * log X) :
    κ * √H / log H < G + K := by
  let B := F * X * K * log X
  have hb := hH.trans_le hB
  have hlB : 0 < log B := by linarith [log_le_log hH hB]
  have hg : 0 < G := pos_of_mul_pos_left
    (lt_trans (mul_pos (by linarith : 0 < 1 - ε) hx) hG) hl.le
  have he₁ := height_log_lower hf hε he hx hl hn hk hb rfl hj
  have hs := compare_squares hf he hc hx hl hG hK rfl he₁
  rw [mul_div_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (correction_mono hH hlog hB) hκ.le) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hlB]
  by_contra! h
  exact (not_le_of_gt hs) (pow_le_pow_left₀ (by positivity) h _)

/-- Convert the cost and prime bounds to the exceptional-triple constant. -/
theorem compare_saving (hκ : 0 < κ) (hε : 0 < ε) (he : ε < 1 / 4)
    (hc : κ^2 * factor ε < 4 * (2 - ε)^2 * (1 - ε))
    (hx : 0 < X) (hl : 0 < log X) (hG : (1 - ε) * X < G * log X)
    (hn : (1 - ε) * X ≤ n * (log X)^2) (hk : ε * n ≤ K) (hK : 0 < K)
    (hj : log (log X) - log (factor ε * ε * (1 - ε)) ≤ ε * log X)
    (hH : 0 < H) (hlog : 2 ≤ log H) (hB : H ≤ factor ε * X * K * log X) :
    κ * √H / log H < G + K :=
  compare_saving_with_factor (factor_pos hε) hκ hε he hc hx hl hG hn hk hK hj hH hlog hB

end ExceptionalAbc
