/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Optimized stable-horizon area-coordinate test
The axisymmetric horizon Jacobi form, evaluated on the single family
of genuine smooth test functions `sqrt (1 + c*z^2)`, gives the sharp
strict angular-momentum inequality. This is the analytic test in
B1's cold-area-gap argument, prior to the geometric proof of strict
stability of a horizon. `R2` denotes the actual area divided by `4π`;
`L` is the dimensionless cosmological constant `Λ*R2`. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.StableAreaTest

def shape (c z : ℝ) : ℝ := 1 + c*z^2

def trial (c z : ℝ) : ℝ := Real.sqrt (shape c z)

def twistDensity (R2 : ℝ) (f Y : ℝ → ℝ) (z : ℝ) : ℝ :=
  (deriv Y z)^2/(4*R2^2*f z)

def jacobiDensity (R2 L : ℝ) (f Y α : ℝ → ℝ) (z : ℝ) : ℝ :=
  f z*(deriv α z)^2 -
    (1/2:ℝ)*deriv (deriv f) z*(α z)^2 -
    L*(α z)^2 - twistDensity R2 f Y z*(α z)^2

def jacobiForm (R2 L : ℝ) (f Y α : ℝ → ℝ) : ℝ :=
  ∫ z in (-1:ℝ)..1, jacobiDensity R2 L f Y α z

theorem shape_pos {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : 0 < shape c z := by
  unfold shape
  positivity

theorem shape_smooth (c : ℝ) : ContDiff ℝ ∞ (shape c) := by
  unfold shape
  fun_prop

theorem trial_smooth {c : ℝ} (hc : 0 ≤ c) : ContDiff ℝ ∞ (trial c) :=
  (shape_smooth c).sqrt (fun z => (shape_pos hc z).ne')

theorem trial_sq {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    trial c z ^ 2 = shape c z :=
  Real.sq_sqrt (shape_pos hc z).le

theorem shape_derivative (c z : ℝ) : HasDerivAt (shape c) (2*c*z) z := by
  unfold shape
  convert (((hasDerivAt_id z).pow 2).const_mul c).const_add 1 using 1 <;> simp <;> ring

theorem trial_derivative {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    HasDerivAt (trial c) (c*z / trial c z) z := by
  have h := (Real.hasDerivAt_sqrt (shape_pos hc z).ne').comp z (shape_derivative c z)
  convert h using 1
  · rfl
  · change c*z / Real.sqrt (shape c z) = _
    field_simp [(Real.sqrt_pos.2 (shape_pos hc z)).ne']

private theorem derivative_sq {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    deriv (trial c) z ^ 2 = c^2*z^2/shape c z := by
  rw [(trial_derivative hc z).deriv, div_pow, trial_sq hc]
  ring

def primitive (f : ℝ → ℝ) (L c z : ℝ) : ℝ :=
  -(1/2:ℝ)*deriv f z*shape c z + c*z*f z - L*(z+c*z^3/3)

theorem primitive_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (L c z : ℝ) :
    HasDerivAt (primitive f L c)
      (-(1/2:ℝ)*deriv (deriv f) z*shape c z + c*f z - L*shape c z) z := by
  have hf' : ContDiff ℝ 1 (deriv f) := by
    simpa using (hf.iterate_deriv' 1 1)
  have h1 := ((hf'.differentiable (by decide) z).hasDerivAt.const_mul
      (-(1/2:ℝ))).mul (shape_derivative c z)
  have h2 := ((hasDerivAt_id z).const_mul c).mul
    (hf.differentiable (by decide) z).hasDerivAt
  have hpoly := (((hasDerivAt_id z).pow 3).const_mul c).div_const 3
  have h3 := ((hasDerivAt_id z).add hpoly).const_mul L
  convert (h1.add h2).sub h3 using 1
  · funext y
    simp [primitive,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  · simp [shape]
    ring

theorem exact_trial_density {f Y : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ContDiff ℝ 2 f) (R2 L z : ℝ) :
    jacobiDensity R2 L f Y (trial c) z =
      deriv (primitive f L c) z -
        (c*f z/shape c z + shape c z*twistDensity R2 f Y z) := by
  rw [jacobiDensity, derivative_sq hc, trial_sq hc, (primitive_derivative hf L c z).deriv]
  unfold shape
  have hn := (shape_pos hc z).ne'
  unfold shape at hn
  field_simp [hn]
  ring

theorem integral_trial_identity {R2 L c : ℝ} {f Y : ℝ → ℝ}
    (hc : 0 ≤ c) (hf : ContDiff ℝ 2 f)
    (hfl : f (-1) = 0) (hfr : f 1 = 0)
    (hdl : deriv f (-1) = 2) (hdr : deriv f 1 = -2)
    (htw : IntervalIntegrable (twistDensity R2 f Y) volume (-1) 1) :
    jacobiForm R2 L f Y (trial c) =
      2*(1-L+c*(1-L/3)) -
      ∫ z in (-1:ℝ)..1, (c*f z/shape c z + shape c z*twistDensity R2 f Y z) := by
  have hf' : ContDiff ℝ 1 (deriv f) := by
    simpa using (hf.iterate_deriv' 1 1)
  have hf'' : Continuous (deriv (deriv f)) := by
    have ht : ContDiff ℝ 0 (deriv (deriv f)) := by
      simpa using (hf'.iterate_deriv' 0 1)
    exact ht.continuous
  have hpr : Continuous (primitive f L c) := by
    unfold primitive
    exact (((continuous_const.mul hf'.continuous).mul (shape_smooth c).continuous).add
      ((continuous_const.mul continuous_id).mul hf.continuous)).sub (by fun_prop)
  let g := fun z => -(1/2:ℝ)*deriv (deriv f) z*shape c z+c*f z-L*shape c z
  have hg : Continuous g := by
    exact (((continuous_const.mul hf'').mul (shape_smooth c).continuous).add
      (continuous_const.mul hf.continuous)).sub (continuous_const.mul (shape_smooth c).continuous)
  have hgder : ∀ z, HasDerivAt (primitive f L c) (g z) z :=
    fun z => primitive_derivative hf L c z
  have df : (fun z => deriv (primitive f L c) z) = g := funext fun z => (hgder z).deriv
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ) ≤ 1) hpr.continuousOn
    (fun z _ => hgder z) (hg.intervalIntegrable _ _)
  have hreg : Continuous (fun z => c*f z/shape c z) :=
    (continuous_const.mul hf.continuous).div (shape_smooth c).continuous
      (fun z => (shape_pos hc z).ne')
  have htw' : IntervalIntegrable (fun z => shape c z*twistDensity R2 f Y z) volume (-1) 1 :=
    htw.continuousOn_mul (shape_smooth c).continuous.continuousOn
  have I : IntervalIntegrable (fun z => c*f z/shape c z + shape c z*twistDensity R2 f Y z)
      volume (-1) 1 := (hreg.intervalIntegrable _ _).add htw'
  unfold jacobiForm
  simp only [exact_trial_density hc hf R2 L, df]
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) I, hFTC]
  simp [primitive, hfl, hfr, hdl, hdr, shape]
  ring

theorem pointwise_trial_cost {R2 c : ℝ} {f Y : ℝ → ℝ}
    (hR : 0 < R2) (hc : 0 ≤ c) {z : ℝ} (hf : 0 ≤ f z)
    (hz : f z = 0 → deriv Y z = 0) :
    Real.sqrt c/R2*|deriv Y z| ≤
      c*f z/shape c z + shape c z*twistDensity R2 f Y z := by
  by_cases h : f z = 0
  · simp [h,hz h,twistDensity]
  have fpos : 0 < f z := lt_of_le_of_ne hf (Ne.symm h)
  have A := shape_pos hc z
  have B := Real.sq_sqrt hc
  have H : 0 ≤ (2*R2*Real.sqrt c*f z - shape c z*|deriv Y z|)^2 :=
    sq_nonneg _
  unfold twistDensity
  have hd : 0 < 4*R2^2*f z*shape c z := by positivity
  have he : (c*f z/shape c z + shape c z*((deriv Y z)^2/(4*R2^2*f z)) -
       Real.sqrt c/R2*|deriv Y z|)*(4*R2^2*f z*shape c z) =
        (2*R2*Real.sqrt c*f z-shape c z*|deriv Y z|)^2 := by
    field_simp [hR.ne',h,A.ne']
    have hsq : |deriv Y z|^2 = (deriv Y z)^2 := sq_abs _
    linear_combination (norm := ring) (-4*R2^2*(f z)^2)*B - (shape c z)^2*hsq
  have hnn : 0 ≤ (c*f z/shape c z + shape c z*((deriv Y z)^2/(4*R2^2*f z)) -
       Real.sqrt c/R2*|deriv Y z|)*(4*R2^2*f z*shape c z) := he.symm ▸ H
  by_contra! hn
  exact (not_lt_of_ge hnn) (mul_neg_of_neg_of_pos (sub_neg.mpr hn) hd)

theorem strict_stable_area_spin {R2 L J : ℝ} {f Y : ℝ → ℝ}
    (hR : 0 < R2) (hL : 0 < L) (hf : ContDiff ℝ 2 f) (hY : ContDiff ℝ 1 Y)
    (hfl : f (-1) = 0) (hfr : f 1 = 0)
    (hdl : deriv f (-1) = 2) (hdr : deriv f 1 = -2)
    (hfpos : ∀ z ∈ Ioo (-1:ℝ) 1, 0 < f z)
    (hYl : deriv Y (-1) = 0) (hYr : deriv Y 1 = 0)
    (hjump : Y 1 - Y (-1) = 8*J)
    (htw : IntervalIntegrable (twistDensity R2 f Y) volume (-1) 1)
    (hstable : ∀ c ≥ 0, 0 < jacobiForm R2 L f Y (trial c)) :
    L < 1 ∧ |J| < R2/2*Real.sqrt ((1-L)*(1-L/3)) := by
  have hf_nn (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : 0 ≤ f z := by
    rcases eq_or_lt_of_le hz.1 with h|hl
    · rw [← h, hfl]
    rcases eq_or_lt_of_le hz.2 with h|hr
    · rw [h, hfr]
    exact (hfpos z ⟨hl,hr⟩).le
  have hYT (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) (he : f z = 0) :
      deriv Y z = 0 := by
    rcases eq_or_lt_of_le hz.1 with h|hl
    · rw [← h,hYl]
    rcases eq_or_lt_of_le hz.2 with h|hr
    · rw [h,hYr]
    exact ((hfpos z ⟨hl,hr⟩).ne' he).elim
  have h0 := hstable 0 le_rfl
  rw [integral_trial_identity le_rfl hf hfl hfr hdl hdr htw] at h0
  simp [shape] at h0
  have htwnn : 0 ≤ ∫ z in (-1:ℝ)..1, twistDensity R2 f Y z := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro z hz
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hf_nn z hz))
  have hL1 : L < 1 := by linarith
  refine ⟨hL1,?_⟩
  let c := (1-L)/(1-L/3)
  have hd : 0 < 1-L/3 := by linarith
  have hc : 0 < c := div_pos (sub_pos.mpr hL1) hd
  have hh := hstable c hc.le
  rw [integral_trial_identity hc.le hf hfl hfr hdl hdr htw] at hh
  have hY' : Continuous (deriv Y) := by
    have ht : ContDiff ℝ 0 (deriv Y) := by simpa using hY.iterate_deriv' 0 1
    exact ht.continuous
  have hreg : Continuous (fun z => c*f z/shape c z) :=
    (continuous_const.mul hf.continuous).div (shape_smooth c).continuous
      (fun z => (shape_pos hc.le z).ne')
  have htw' : IntervalIntegrable (fun z => shape c z*twistDensity R2 f Y z) volume (-1) 1 :=
    htw.continuousOn_mul (shape_smooth c).continuous.continuousOn
  have hcst : IntervalIntegrable (fun z => c*f z/shape c z+shape c z*twistDensity R2 f Y z)
      volume (-1) 1 := (hreg.intervalIntegrable _ _).add htw'
  have hm := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ)≤1)
    ((continuous_const.mul hY'.abs).intervalIntegrable _ _) hcst
    (fun z hz => pointwise_trial_cost hR hc.le (hf_nn z hz) (hYT z hz))
  change (∫ z in (-1:ℝ)..1, Real.sqrt c/R2*|deriv Y z|) ≤ _ at hm
  rw [intervalIntegral.integral_const_mul] at hm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ) ≤ 1) hY.continuous.continuousOn
    (fun z _ => (hY.differentiable (by decide) z).hasDerivAt)
    (hY'.intervalIntegrable _ _)
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (μ:=volume) (f:=deriv Y) (by norm_num : (-1:ℝ) ≤ 1)
  rw [hFTC,hjump,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)] at habs
  have hcost := (mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ Real.sqrt c/R2)).trans hm
  have hcost' : Real.sqrt c/R2*(8*|J|) < 2*(1-L+c*(1-L/3)) := by linarith
  have heq : c*(1-L/3)=1-L := by
    dsimp [c]
    exact div_mul_cancel₀ _ hd.ne'
  rw [heq] at hcost'
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hsq := Real.sq_sqrt hc.le
  have hprod : c*(1-L/3)^2 = (1-L)*(1-L/3) := by
    calc _ = (c*(1-L/3))*(1-L/3) := by ring
      _ = _ := by rw [heq]
  have hroot : Real.sqrt ((1-L)*(1-L/3)) = Real.sqrt c*(1-L/3) := by
    rw [← hprod, Real.sqrt_mul hc.le, Real.sqrt_sq_eq_abs, abs_of_pos hd]
  rw [hroot]
  have hp := (div_lt_iff₀ hR).mp (show Real.sqrt c*(8*|J|)/R2 < 2*(1-L+(1-L)) by
    convert hcost' using 1 <;> ring)
  rw [← heq, ← hsq, Real.sqrt_sq hs.le] at hp
  by_contra! h
  have h' := mul_le_mul_of_nonneg_left h hs.le
  nlinarith only [hp,h']
end TruthMines.Results.KerrDeSitterUniqueness.StableAreaTest
