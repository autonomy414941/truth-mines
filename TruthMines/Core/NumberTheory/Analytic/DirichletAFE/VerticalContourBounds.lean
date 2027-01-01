module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContours
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Vertical-contour translation, moving poles and integrable majorants

The normalized vertical integral is translated by shifting its real line and
ordinate together. The existing single-pole contour theorem gives the
translated-pole form. Integrable quadratic-decay bounds for one integral and
for finite sums allow independent real shifts in each sample.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour

open Complex Finset MeasureTheory Filter Set
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE

def line (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

@[simp] theorem line_re (x t : ℝ) : (line x t).re = x := by simp [line]
@[simp] theorem line_im (x t : ℝ) : (line x t).im = t := by simp [line]

theorem line_parts (z : ℂ) : line z.re z.im = z := Complex.re_add_im z

theorem line_translate (x t : ℝ) (z : ℂ) :
    line (x - z.re) t + z = line x (t + z.im) := by
  apply Complex.ext <;> simp

theorem integral_translate (G : ℂ → ℂ) (x : ℝ) (z : ℂ) :
    verticalIntegral (fun w => G (w + z)) (x - z.re) = verticalIntegral G x := by
  change (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, G (line (x - z.re) t + z)) =
    (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, G (line x t))
  simp_rw [line_translate]
  rw [integral_add_right_eq_self (fun t => G (line x t))]

theorem height_add (v w : ℝ) : 1 + |v + w| ≤ (1 + |v|) * (1 + |w|) := by
  nlinarith [abs_add_le v w, mul_nonneg (abs_nonneg v) (abs_nonneg w)]

theorem height_sub (v w : ℝ) : 1 + |v| ≤ (1 + |v + w|) * (1 + |w|) := by
  simpa using height_add (v + w) (-w)

theorem height_shift {x y z : ℝ} (h : x ≤ y * z) (hx : 0 < x) (hy : 0 < y)
    {C : ℝ} (hC : 0 ≤ C) :
    C / y ^ 2 ≤ C * z ^ 2 / x ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_comm (z ^ 2), ← mul_pow]
  gcongr

/-- Shift a vertical contour across one arbitrary simple pole p.
The condition -2 < a - p.re is inherited from the existing zero-pole contour
formula, whose auxiliary comparison kernel has its additional pole at -2. -/
theorem vertical_pole {a b : ℝ} {p : ℂ} (ha' : -2 < a - p.re)
    (ha : a < p.re) (hb : p.re < b)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖F z‖ ≤ C / (1 + |z.im|) ^ 2) :
    verticalIntegral (fun z => F z / (z - p)) b =
      verticalIntegral (fun z => F z / (z - p)) a + F p := by
  let H := fun w => F (w + p)
  have hH : DifferentiableOn ℂ H {w : ℂ | a - p.re ≤ w.re ∧ w.re ≤ b - p.re} := by
    refine hf.comp (differentiable_id.add_const p).differentiableOn ?_
    intro w hw
    change a ≤ (w + p).re ∧ (w + p).re ≤ b
    rw [add_re]
    exact ⟨sub_le_iff_le_add.mp hw.1, le_sub_iff_add_le.mp hw.2⟩
  have hH' (w : ℂ) (hw : a - p.re ≤ w.re) (hw' : w.re ≤ b - p.re) :
      ‖H w‖ ≤ C * (1 + |p.im|) ^ 2 / (1 + |w.im|) ^ 2 := by
    refine (h (w + p) (by rw [add_re]; linarith) (by rw [add_re]; linarith)).trans ?_
    rw [add_im]
    exact height_shift (height_sub w.im p.im) (by positivity) (by positivity) hC
  have he := (vertical_shift_single_pole ha' (sub_neg.mpr ha) (sub_pos.mpr hb)
    (by positivity) hH hH').2.2
  rw [← integral_translate (fun z => F z / (z - p)) b p,
    ← integral_translate (fun z => F z / (z - p)) a p]
  simpa only [H, add_sub_cancel_right, zero_add] using he

def intWeight (t : ℝ) : ℝ := ((1 + |t|) ^ 2)⁻¹

theorem intWeight_integrable : Integrable intWeight := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  simp_rw [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |(_ : ℝ)|), Real.rpow_ofNat] at h
  exact h

def intBound : ℝ := (2 * Real.pi)⁻¹ * (∫ t : ℝ, intWeight t)

theorem intBound_nonneg : 0 ≤ intBound :=
  mul_nonneg (by positivity) (integral_nonneg (fun t => by unfold intWeight; positivity))

theorem norm_vertical_le {H : ℂ → ℂ} {x C : ℝ}
    (hb : ∀ t : ℝ, ‖H (line x t)‖ ≤ C / (1 + |t|) ^ 2) :
    ‖verticalIntegral H x‖ ≤ intBound * C := by
  unfold verticalIntegral intBound
  rw [norm_mul, norm_inv, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (intWeight_integrable.mul_const _) (Eventually.of_forall fun t => ?_)
  simpa only [intWeight, line, mul_comm _ C, ← div_eq_mul_inv] using hb t

/-- The real shifts may depend on the sample. Only the integration
variable is shared across the sum. -/
theorem sum_norm_vertical_le {ι : Type*} {J : Finset ι} {H : ι → ℂ → ℂ} {x : ι → ℝ}
    {C : ℝ} (hi : ∀ j ∈ J, Integrable (fun t : ℝ => H j (line (x j) t)))
    (hb : ∀ t : ℝ, (∑ j ∈ J, ‖H j (line (x j) t)‖) ≤ C / (1 + |t|) ^ 2) :
    (∑ j ∈ J, ‖verticalIntegral (H j) (x j)‖) ≤ intBound * C := by
  unfold verticalIntegral intBound
  simp only [norm_mul, norm_inv, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, ← Finset.mul_sum]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (Finset.sum_le_sum fun j _ =>
    norm_integral_le_integral_norm (fun t : ℝ => H j (line (x j) t))) ?_
  rw [← integral_finsetSum J (fun j hj => (hi j hj).norm), ← integral_mul_const]
  apply integral_mono (integrable_finsetSum _ (fun j hj => (hi j hj).norm))
    (intWeight_integrable.mul_const _)
  intro t
  simpa only [intWeight, mul_comm _ C, ← div_eq_mul_inv] using hb t

end TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour
