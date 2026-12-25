module

public import TruthMines.Results.Unlinking.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A Gaussian tilt controlled by independence

The expectation of the tilt is bounded by the volume dilation R³.
A fourth power gives one more power of R, enough to detect even a
linear variation of the second polynomial. -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Results.Unlinking


def tilt (d : ℕ) (a R z : ℝ) :=
  Real.exp ((1 - R⁻¹^2) * gauge d a z / 2)

@[fun_prop] theorem continuous_tilt (d : ℕ) (a R : ℝ) : Continuous (tilt d a R) := by
  unfold tilt
  fun_prop

theorem tilt_pos (d : ℕ) (a R z : ℝ) : 0 < tilt d a R z := Real.exp_pos _

variable {f g : V → ℝ} {d e : ℕ} {v : V} {R : ℝ}

theorem tilt_bound (hf : Form f d) (hv : Peak f d v) (hr : 1 ≤ R) (x : V) :
    weight x * tilt d (f v) R (f x) ≤ weight (R⁻¹ • x) := by
  have hh : R⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr)
  unfold weight tilt
  rw [mul_assoc, ← Real.exp_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg c_pos.le _)
  nlinarith [mul_le_mul_of_nonneg_left (hv.gauge_le hf.pos x) (sub_nonneg.mpr hh)]

theorem tilt_integral (hf : Form f d) (hv : Peak f d v) (hr : 1 ≤ R) :
    Integrable (fun x => tilt d (f v) R (f x)) μ ∧ ∫ x, tilt d (f v) R (f x) ∂μ ≤ R^3 := by
  have hi := dilate_integrable (show 0 < R by linarith)
  rw [integrable_mu, integral_mu]
  have hi' : Integrable (fun x => weight x * tilt d (f v) R (f x)) := by
    refine hi.mono' (continuous_weight.mul ((continuous_tilt _ _ _).comp
      hf.cont)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_pos (weight_pos x) (tilt_pos _ _ _ _)).le]
    exact tilt_bound hf hv hr x
  exact ⟨hi', (integral_mono hi' hi (tilt_bound hf hv hr)).trans_eq (dilate_mass (by linarith))⟩

def probe (d : ℕ) (f g : V → ℝ) (v : V) (R : ℝ) (y : V) :=
  let x := R • v + y
  weight x * (tilt d (f v) R (f x) * g x ^ 4) / R^4

theorem probe_nn (y : V) : 0 ≤ probe d f g v R y := by
  unfold probe
  exact div_nonneg (mul_nonneg (weight_pos _).le (mul_nonneg (tilt_pos _ _ _ _).le
    (by positivity))) (by positivity)

theorem probe_integral (hf : Form f d) (hg : Form g e) (hv : Peak f d v)
    (hi : IndepFun f g μ) (hr : 1 ≤ R) :
    Integrable (probe d f g v R) ∧ ∫ y, probe d f g v R y ≤ (∫ x, g x ^ 4 ∂μ) / R := by
  obtain ⟨ht, ht'⟩ := tilt_integral hf hv hr
  have hind : IndepFun (fun x => tilt d (f v) R (f x)) (fun x => g x ^ 4) μ :=
    hi.comp (continuous_tilt _ _ _).measurable (by fun_prop : Measurable (fun x : ℝ => x^4))
  have hi' : Integrable (fun x => tilt d (f v) R (f x) * g x ^ 4) μ :=
    hind.integrable_mul ht hg.fourth
  refine ⟨(((integrable_mu _).mp hi').comp_add_left (R • v)).div_const _, ?_⟩
  have hr' : 0 < R := by linarith
  unfold probe
  rw [integral_div, integral_add_left_eq_self
    (fun x => weight x * (tilt d (f v) R (f x) * g x ^ 4)), ← integral_mu,
    hind.integral_fun_mul_eq_mul_integral ht.aestronglyMeasurable hg.fourth.aestronglyMeasurable]
  have hc : 0 ≤ ∫ x, g x ^ 4 ∂μ := integral_nonneg fun _ => by positivity
  calc
    _ ≤ R^3 * (∫ x, g x ^ 4 ∂μ) / R^4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht' hc) (by positivity)
    _ = _ := by field_simp

end TruthMines.Results.Unlinking
