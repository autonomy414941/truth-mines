module

public import TruthMines.Results.LacunarySeries.Residue

/-!
# A common normalization for colliding labels

A real exponential is exactly multiplicative in its real label.
Dividing by it puts all powers with the same limiting exponent,
and their reciprocals, in the ring of subexponential sequences.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open Filter Real
open scoped Classical Topology

variable {s : Scale} {z : ℂ} {r b : ℝ} {e : ℕ → ℕ} {a : ℕ → ℂ}

/-- Magnitude at real label `r`, with logarithmic slope `b`. -/
def magnitude (s : Scale) (b r : ℝ) (n : ℕ) : ℂ := exp (r * b * s.t n)

theorem magnitude_ne (s : Scale) (b r : ℝ) (n : ℕ) : magnitude s b r n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (exp_pos _).ne'

theorem magnitude_norm (s : Scale) (b r : ℝ) (n : ℕ) :
    ‖magnitude s b r n‖ = exp (r * b * s.t n) := by
  rw [magnitude, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

@[simp] theorem magnitude_zero (s : Scale) (b : ℝ) : magnitude s b 0 = 1 := by
  ext n; simp [magnitude]

theorem magnitude_add (s : Scale) (b x y : ℝ) :
    magnitude s b (x+y) = magnitude s b x * magnitude s b y := by
  funext n
  simp only [magnitude, add_mul, exp_add, Complex.ofReal_mul, Pi.mul_apply]

theorem magnitude_fast (s : Scale) (hb : b < 0) (hr : 0 < r) :
    Fast s (magnitude s b r) := by
  have hp := neg_pos.mpr (mul_neg_of_pos_of_neg hr hb)
  refine ⟨_, half_pos hp, decays_of_bound (C := 1) (half_lt_self hp) ?_⟩
  exact .of_forall fun n => by rw [magnitude_norm, neg_neg, one_mul]

theorem slow_of_log (hne : ∀ n, a n ≠ 0)
    (ht : Tendsto (fun n => log ‖a n‖ / s.t n) s.along (𝓝 0)) :
    Slow s a := by
  intro t h
  have h' : t < t/2 := by linarith
  refine decays_of_bound (C := 1) h' ?_
  filter_upwards [s.positive, ht.eventually_lt_const (show 0 < -(t/2) by linarith)]
    with n hn ha
  rw [one_mul, ← log_le_log_iff (norm_pos_iff.mpr (hne n)) (exp_pos _), log_exp]
  exact ((div_lt_iff₀ hn).mp ha).le

/-- Power left after removing the common magnitude at the label. -/
def residualPower (s : Scale) (z : ℂ) (r : ℝ) (e : ℕ → ℕ) (n : ℕ) : ℂ :=
  z ^ e n / magnitude s (log ‖z‖) r n

theorem residualPower_ne (s : Scale) (hz : z ≠ 0) (r : ℝ) (e : ℕ → ℕ) (n : ℕ) :
    residualPower s z r e n ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hz) (magnitude_ne _ _ _ _)

theorem residualPower_log (hz : z ≠ 0)
    (he : Tendsto (fun n => (e n : ℝ) / s.t n) s.along (𝓝 r)) :
    Tendsto (fun n => log ‖residualPower s z r e n‖ / s.t n) s.along (𝓝 0) := by
  have ht := (he.sub_const r).mul_const (log ‖z‖)
  rw [sub_self, zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [s.positive] with n hn
  rw [residualPower, norm_div, norm_pow, magnitude_norm, log_div
    (pow_ne_zero _ (norm_pos_iff.mpr hz).ne') (exp_pos _).ne', log_pow, log_exp]
  field_simp

theorem residualPower_slow (hz : z ≠ 0)
    (he : Tendsto (fun n => (e n : ℝ) / s.t n) s.along (𝓝 r)) :
    Slow s (residualPower s z r e) :=
  slow_of_log (residualPower_ne s hz _ _) (residualPower_log hz he)

theorem residualPower_red_ne (hz : z ≠ 0)
    (he : Tendsto (fun n => (e n : ℝ) / s.t n) s.along (𝓝 r)) :
    s.red (residualPower s z r e) ≠ 0 := by
  let a := residualPower s z r e
  have hi : Slow s a⁻¹ := by
    refine slow_of_log (fun n => inv_ne_zero (residualPower_ne _ hz _ _ _)) ?_
    simpa only [a, Pi.inv_apply, norm_inv, log_inv, neg_div, neg_zero] using
      (residualPower_log hz he).neg
  have hp : a * a⁻¹ = fun _ => 1 :=
    funext fun n => mul_inv_cancel₀ (residualPower_ne _ hz _ _ n)
  have he' := Scale.red_mul (residualPower_slow hz he) hi
  change s.red (a * a⁻¹) = _ at he'
  rw [hp, Scale.red_const, map_one] at he'
  exact left_ne_zero_of_mul (he' ▸ one_ne_zero)

end TruthMines.LacunarySeries
