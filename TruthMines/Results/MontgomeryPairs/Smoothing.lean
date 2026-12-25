module

public import TruthMines.Results.MontgomeryPairs.Tail
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the endpoints of a cosine integral

For frequency x, wave x is the primitive vanishing at zero.
An additional average of the endpoint over [t-r,t+r] gives a product
of sinc functions. The bound −0.218 on each factor is sufficient.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace TruthMines.Results.MontgomeryPairs

private theorem sin_lower {t : ℝ} (ht : 0 ≤ t) : -0.218*t ≤ sin t := by
  rcases le_total t π with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht).trans
      (sin_nonneg_of_nonneg_of_le_pi ht h)
  rcases le_total (3*π/2) t with hb | hb
  · linarith [Real.pi_gt_d2, (abs_le.mp (abs_sin_le_one t)).1]
  let v := (3*π/2-t)/2
  have hv : 0 ≤ v := by unfold v; linarith
  have hu : v ≤ 1 := by unfold v; linarith [Real.pi_lt_four]
  have he : t = π + (π/2 - 2*v) := by unfold v; ring
  have eq : sin t = 2*sin v ^ 2 - 1 := by
    conv_lhs => rw [he,sin_add,sin_pi,cos_pi,sin_pi_div_two_sub,cos_two_mul']
    linarith only [sin_sq_add_cos_sq v]
  have hl := sin_ge_sub_cube hv
  rcases le_total v (1/2) with ha | ha
  · have hs : 0.95*v ≤ sin v := by
      nlinarith only [hl,hv,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv ha 2) hv]
    have hs' := pow_le_pow_left₀ (by positivity) hs 2
    linarith only [eq,hs',he,Real.pi_gt_d2,sq_nonneg (v-218/1805)]
  · have hs : 0.8*v ≤ sin v := by
      nlinarith only [hl,hv,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hu 2) hv]
    have hs' := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith only [eq,hs',he,Real.pi_gt_d2,ha,sq_nonneg (v-1/2)]

def wave (x t : ℝ) : ℝ := if x = 0 then t else sin (t*x) / x

def smooth (x r t : ℝ) : ℝ := wave x t * (wave x r / r)

theorem wave_cont (x : ℝ) : Continuous (wave x) := by
  unfold wave
  split <;> fun_prop

theorem integral_cosine (x a b : ℝ) :
    (∫ t in a..b, cos (t*x)) = wave x b - wave x a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((show Continuous (fun t => cos (t*x)) by fun_prop).intervalIntegrable a b)
  intro t _
  unfold wave
  split
  · subst x
    simpa using hasDerivAt_id' t
  · rename_i hx
    simpa [hx] using (((hasDerivAt_id' t).mul_const x).sin.div_const x)

theorem integral_wave (x t : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ u in t-r..t+r, wave x u) = (2*r)*smooth x r t := by
  by_cases hx : x = 0
  · subst x
    have hh : ∀ u, HasDerivAt (fun v : ℝ => v^2/2) u u := by
      intro u
      simpa using (((hasDerivAt_id' u).pow 2).div_const 2)
    simp only [wave,smooth,ite_true,div_self hr.ne',mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh u)
      (continuous_id.intervalIntegrable _ _)]
    ring
  have H (u : ℝ) : HasDerivAt (fun v => -cos (v*x) / x^2) (wave x u) u := by
    have hh := ((((hasDerivAt_id' u).mul_const x).cos.neg).div_const (x^2))
    convert hh using 1
    simp only [wave,hx,↓reduceIte]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => H u)
    ((wave_cont x).intervalIntegrable _ _)]
  simp only [smooth,wave,hx,↓reduceIte, add_mul, sub_mul, cos_sub,cos_add]
  field_simp
  ring

private theorem wave_lip (x a b : ℝ) : |wave x b - wave x a| ≤ |b-a| := by
  by_cases hx : x = 0
  · simp [wave,hx]
  simp only [wave,hx,↓reduceIte, ← sub_div, abs_div]
  rw [div_le_iff₀ (abs_pos.mpr hx), ← abs_mul, sub_mul]
  exact abs_sin_sub_sin_le _ _

private theorem wave_range (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    -0.218*t ≤ wave x t ∧ wave x t ≤ t := by
  have hh := wave_lip x 0 t
  have he : wave x 0 = 0 := by simp [wave]
  rw [he, sub_zero, sub_zero, abs_of_nonneg ht] at hh
  refine ⟨?_,(abs_le.mp hh).2⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hs := sin_lower (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht hx.le))
    rw [sin_neg] at hs
    simp only [wave, hx.ne, ↓reduceIte]
    apply (le_div_iff_of_neg hx).mpr
    linarith
  · simp only [wave,ite_true]
    linarith
  · simp only [wave,hx.ne',↓reduceIte]
    exact (le_div_iff₀ hx).mpr (by linarith only [sin_lower (mul_nonneg ht hx.le)])

private theorem smooth_lip {r : ℝ} (hr : 0 < r) (x a b : ℝ) :
    |smooth x r b - smooth x r a| ≤ |b-a| := by
  have he := wave_lip x 0 r
  have hz : wave x 0 = 0 := by simp [wave]
  rw [hz,sub_zero,sub_zero,abs_of_pos hr] at he
  rw [smooth,smooth, ← sub_mul, abs_mul, abs_div, abs_of_pos hr]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hr).mpr he)).trans (wave_lip _ _ _)

private theorem smooth_range {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (x : ℝ) :
    -0.218*t ≤ smooth x r t := by
  obtain ⟨hl,hu⟩ := wave_range x ht
  obtain ⟨hl',hu'⟩ := wave_range x hr.le
  rw [smooth, ← mul_div_assoc, le_div_iff₀ hr]
  rcases le_total 0 (wave x t) with hp | hp
  · linarith only [mul_le_mul_of_nonneg_left hl' hp, mul_le_mul_of_nonneg_right hu hr.le]
  · linarith only [mul_le_mul_of_nonpos_left hu' hp, mul_le_mul_of_nonneg_right hl hr.le]

private theorem smooth_decay {r x : ℝ} (hr : 0 < r) (hx : x ≠ 0) (t : ℝ) :
    |smooth x r t| ≤ (1/x^2)*(1/r) := by
  simp only [smooth,wave,hx,↓reduceIte,abs_mul,abs_div,abs_of_pos hr]
  calc
    _ ≤ 1/|x| * (1/|x|/r) := by
      gcongr <;> apply abs_sin_le_one
    _ = _ := by
      rw [← mul_div_assoc, div_mul_div_comm, ← sq |x|, sq_abs]
      ring

def near (δ x : ℝ) : ℝ := if |x| ≤ δ then 1 else 0

theorem smooth_upper {x r w a b δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (hw : w ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    w*(smooth x r b - smooth x r a) ≤ near δ x * (b-a) + far δ x * (2/r) := by
  rcases le_or_gt |x| δ with hh | hh
  · simp only [near, far, hh, not_lt.mpr hh, ↓reduceIte, one_mul,zero_mul,add_zero]
    have he := (abs_le.mp (smooth_lip hr x a b)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
    exact (mul_le_mul_of_nonneg_left he hw.1).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hab) hw.2)
  · simp only [near,far,hh,not_le.mpr hh,↓reduceIte,zero_mul,zero_add]
    have hd' := smooth_decay hr (abs_pos.mp (hd.trans hh))
    have ht : smooth x r b - smooth x r a ≤ 1/x^2*(2/r) := by
      rw [show (2:ℝ)/r = 2*(1/r) by ring]
      linarith only [(abs_le.mp (hd' b)).2, (abs_le.mp (hd' a)).1]
    exact (mul_le_mul_of_nonneg_left ht hw.1).trans
      (mul_le_of_le_one_left (by positivity) hw.2)

theorem smooth_lower {x r w t δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (hw : w ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    near δ x * (-0.218*t) - far δ x * (1/r) ≤ w * smooth x r t := by
  rcases le_or_gt |x| δ with hh | hh
  · simp only [near,far,hh,not_lt.mpr hh,↓reduceIte,one_mul,zero_mul,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left (smooth_range hr ht x) hw.1,
      mul_le_mul_of_nonneg_right hw.2 ht]
  · simp only [near,far,hh,not_le.mpr hh,↓reduceIte,zero_mul,zero_sub]
    have hh' := (abs_le.mp (smooth_decay hr (abs_pos.mp (hd.trans hh)) t)).1
    linarith only [mul_le_mul_of_nonneg_left hh' hw.1,
      mul_le_mul_of_nonneg_right hw.2 (by positivity : 0 ≤ 1/x^2 * (1/r))]

end TruthMines.Results.MontgomeryPairs
