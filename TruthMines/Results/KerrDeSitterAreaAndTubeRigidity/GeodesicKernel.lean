module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Smooth radial kernels for the hyperbolic endpoint interpolation

These functions avoid taking a nonsmooth square root of squared distance at
a point where the two maps agree. The logarithmic kernel is analytic inside
the disk; the two evolution kernels are entire in their squared argument.
-/
@[expose] public section
noncomputable section
open Filter Set FormalMultilinearSeries
open scoped ENNReal NNReal Topology

namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial

def lc (n : ℕ) : ℝ := 1 / (2 * (n:ℝ) + 1)
def ec (j n : ℕ) : ℝ := 1 / (Nat.factorial (2*n+j) : ℝ)

def logKernel := ofScalarsSum lc (E:=ℝ)
def evolution (j : ℕ) := ofScalarsSum (ec j) (E:=ℝ)

private theorem log_radius : (1:ℝ≥0∞) ≤ (ofScalars ℝ lc).radius := by
  apply (ofScalars ℝ lc).le_radius_of_bound (r:=1) 1
  intro n
  rw [ofScalars_norm,Real.norm_eq_abs,abs_of_nonneg (by unfold lc; positivity)]
  simp only [NNReal.coe_one,one_pow,mul_one]
  unfold lc
  apply (div_le_iff₀ (by positivity)).2
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem logKernel_analytic {x : ℝ} (h : |x| < 1) : AnalyticAt ℝ logKernel x := by
  apply ((ofScalars ℝ lc).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one log_radius)).analyticAt_of_mem
  apply lt_of_lt_of_le _ log_radius
  rw [edist_dist,dist_zero_right]
  rw [← ENNReal.ofReal_one,Real.norm_eq_abs]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 h

private theorem ec_radius (j : ℕ) : (ofScalars ℝ (ec j)).radius = ⊤ := by
  apply (ofScalars ℝ (ec j)).radius_eq_top_of_summable_norm
  intro r
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (Real.summable_pow_div_factorial (r:ℝ))
  intro n
  rw [ofScalars_norm,Real.norm_eq_abs,abs_of_nonneg (by unfold ec; positivity)]
  unfold ec
  rw [one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.factorial_le (show n ≤ 2*n+j by omega)

theorem evolution_analytic (j : ℕ) (x : ℝ) : AnalyticAt ℝ (evolution j) x := by
  have h := (ofScalars ℝ (ec j)).hasFPowerSeriesOnBall (by rw [ec_radius]; exact ENNReal.zero_lt_top)
  apply h.analyticAt_of_mem
  rw [ec_radius]
  exact edist_lt_top _ _

theorem logKernel_square {v : ℝ} (hv : |v| < 1) :
    v * logKernel (v^2) = Real.artanh v := by
  rw [Real.artanh_eq_half_log (by exact ⟨(abs_lt.mp hv).1.le,(abs_lt.mp hv).2.le⟩),
    Real.log_div (by linarith [(abs_lt.mp hv).1] : 1+v ≠ 0)
      (by linarith [(abs_lt.mp hv).2] : 1-v ≠ 0)]
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one hv).tsum_eq
  rw [logKernel,ofScalars_sum_eq,← tsum_mul_left]
  calc
    _ = 1/2 * (∑' k : ℕ, (2:ℝ)*(1/(2*(k:ℝ)+1))*v^(2*k+1)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [lc,smul_eq_mul,pow_succ,pow_mul]
      ring
    _ = _ := by rw [h]

theorem evolution_cosh (z : ℝ) : evolution 0 (z^2) = Real.cosh z := by
  rw [evolution,ofScalars_sum_eq,Real.cosh_eq_tsum]
  apply tsum_congr
  intro n
  simp only [ec,Nat.add_zero,smul_eq_mul,pow_mul,div_eq_mul_inv,one_mul]
  ring

theorem evolution_sinh (z : ℝ) : z * evolution 1 (z^2) = Real.sinh z := by
  rw [evolution,ofScalars_sum_eq,Real.sinh_eq_tsum,← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [ec,smul_eq_mul,pow_succ,pow_mul,div_eq_mul_inv,one_mul]
  ring

@[simp] theorem logKernel_zero : logKernel 0 = 1 := by
  rw [logKernel,ofScalarsSum_zero]
  norm_num [lc]

@[simp] theorem evolution_zero (j : ℕ) : evolution j 0 = ec j 0 := by
  rw [evolution,ofScalarsSum_zero]
  simp

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial
