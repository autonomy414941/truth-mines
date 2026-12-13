module

public import TruthMines.PlanarSlicing.Scale

/-!
# A line test with logarithmic cost

For a displacement of size d, take the Taylor estimate at scale h+d
and then return to the original scale h. The cost of this change is
linear for the profile and logarithmic for the slope. The only other
price is an exponential moment at the second endpoint.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

/-- The scale-h modular, equal to h times the Young function at d/h. -/
def logFee (h d : ℝ) := d * log (1+d/h)

lemma logFee_nonneg (hh : 0 < h) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ logFee h d :=
  mul_nonneg hd (log_nonneg (le_add_of_nonneg_right (by positivity)))

private lemma linear_fee (hh : 0 < h) {d : ℝ} (hd : 0 ≤ d) :
    d ≤ h + logFee h d := by
  have H := log_le_sub_one_of_pos (show 0 < (1+d/h)⁻¹ by positivity)
  rw [log_inv] at H
  unfold logFee
  have h1 : d - h ≤ d * (1-(1+d/h)⁻¹) := by
    rw [show (1+d/h)⁻¹ = h/(h+d) by field_simp]
    field_simp
    nlinarith
  have H' : d - h ≤ d * log (1+d/h) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith only [H]) hd)
  linarith only [H']

private lemma young (hh : 0 < h) {d : ℝ} (hd : 0 ≤ d) (a : ℝ) :
    d * a ≤ 60 * logFee h d + 60 * h * exp (a/60) := by
  have hp : 0 < 1+d/h := by positivity
  have H := add_one_le_exp (a/60 - log (1+d/h))
  rw [exp_sub, exp_log hp] at H
  have h1 : d * (exp (a/60) / (1+d/h)) ≤ h * exp (a/60) := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    field_simp
    nlinarith [exp_pos (a/60)]
  unfold logFee
  linarith only [hd, (mul_le_mul_of_nonneg_left H hd).trans h1]

def logPrice := 10*(π*10) + 60

lemma logPrice_pos : 0 < logPrice := by unfold logPrice; positivity

def linePenalty (s : ℝ) := 8*(π*10) + 60*exp (|s|/60)

lemma linePenalty_continuous : Continuous linePenalty := by unfold linePenalty; fun_prop

theorem log_line (hh : 0 < h) (hg : Bounded g) (hz : ‖z‖ = 1) (u v : ℝ) :
    profile h g z u - profile h g z v ≤
      logPrice * logFee h |u-v| + h * linePenalty (field h g z v) := by
  let d := |u-v|
  let H := h+d
  have hd : 0 ≤ d := abs_nonneg _
  have hH : h ≤ H := le_add_of_nonneg_right hd
  have h0 := hh.trans_le hH
  have he : H-h = d := by unfold H; ring
  have hr : H/h = 1+d/h := by unfold H; field_simp
  have hA := line_remainder h0 hg hz u v
  have hB : profile H g z u - profile H g z v - (u-v) * field H g z v ≤
      4*(π*10)*d := by
    apply le_of_mul_le_mul_left _ h0
    refine hA.trans ?_
    have h1 : (u-v)^2 ≤ H*d := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hh.le) hd
    rw [mul_left_comm H]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hC : (u-v) * field H g z v ≤
      d * |field h g z v| + 2*(π*10)*logFee h d := by
    have H' := field_scale hh hH hg hz v
    rw [hr] at H'
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h1 := (abs_sub_abs_le_abs_sub (field H g z v) (field h g z v)).trans H'
    change d * _ ≤ _
    unfold logFee
    linarith only [mul_le_mul_of_nonneg_left h1 hd]
  have hU := (abs_le.mp (profile_scale hh hH hg hz u)).1
  have hV := (abs_le.mp (profile_scale hh hH hg hz v)).2
  rw [he] at hU hV
  change _ ≤ logPrice * logFee h d + h * _
  unfold logPrice linePenalty
  linarith only [hU, hV, hB, hC, young hh hd |field h g z v|,
    mul_le_mul_of_nonneg_left (linear_fee hh hd) (show 0 ≤ π by positivity)]

end TruthMines.PlanarSlicing
