module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Haar
public import TruthMines.Results.YangMills4DMassGap.RainbowBessel.FirstZero
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Entire normalized SU(2) one-link Bessel integral
The complex Haar integral of exp(z halfTrace) equals the standard entire
normalized modified Bessel series of order one at z²/4. Imaginary
arguments give the actual spherical Fourier kernel Ω₄. No zero-division
convention or real-only analytic continuation is needed.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RainbowBessel

open TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

noncomputable section

open _root_.MeasureTheory Set
open TruthMines.Core.Analysis.BesselKernels
open TruthMines.Core.Analysis.BesselEnvelopes

private theorem abs_half_trace_le_one (u : SUN 2) : |halfTrace u| ≤ 1 := by
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp u.2).1)
  norm_num at h
  rw [halfTrace,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2 (by simpa using h)

private theorem halfTrace_even_moment (m : ℕ) :
    (∫ u : SUN 2, (halfTrace u)^(2*m) ∂sunHaar 2) =
      ((2*m).factorial : ℝ) / (4^m * (m.factorial : ℝ) * ((m+1).factorial : ℝ)) := by
  rw [integral_halfTrace_sunHaar (fun t => t^(2*m)) (continuous_id.pow _)]
  have he : (∫ θ in (0:ℝ)..Real.pi, Real.sin θ^2 * Real.cos θ^(2*m)) =
      ∫ θ in (0:ℝ)..Real.pi, Real.cos θ^(2*m) * Real.sin θ^2 := by
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  rw [he,integral_cos_pow_two_mul_mul_sin_sq]
  field_simp [Real.pi_ne_zero, Nat.factorial_ne_zero]

private theorem halfTrace_odd_moment (m : ℕ) :
    (∫ u : SUN 2, (halfTrace u)^(2*m+1) ∂sunHaar 2) = 0 := by
  rw [integral_halfTrace_sunHaar (fun t => t^(2*m+1)) (continuous_id.pow _)]
  let f θ := Real.sin θ^2 * Real.cos θ^(2*m+1)
  have hcomp := intervalIntegral.integral_comp_sub_left f Real.pi (a:=0) (b:=Real.pi)
  rw [sub_self,sub_zero] at hcomp
  have hf (θ : ℝ) : f (Real.pi-θ) = -f θ := by
    have hn : (-Real.cos θ)^(2*m)=(Real.cos θ)^(2*m) := by
      simp only [pow_mul,neg_sq]
    have ho : (-Real.cos θ)^(2*m+1)=-(Real.cos θ)^(2*m+1) := by
      rw [pow_succ,hn,pow_succ]
      ring
    simp only [f,Real.sin_pi_sub,Real.cos_pi_sub,ho]
    ring
  simp_rw [hf,intervalIntegral.integral_neg] at hcomp
  have hz : (∫ θ in (0:ℝ)..Real.pi,f θ) = 0 := by linarith
  change (2/Real.pi)*(∫ θ in (0:ℝ)..Real.pi,f θ)=0
  rw [hz,mul_zero]

/-- The genuine complex one-link Haar integral, expressed with the
existing entire modified Bessel kernel (including at z=0). -/
theorem integral_complex_exp_halfTrace (z : ℂ) :
    (∫ u : SUN 2, Complex.exp (z*(halfTrace u:ℂ)) ∂sunHaar 2) =
      ∑' k : ℕ,(z^2/4)^k/((k.factorial:ℂ)*((k+1).factorial:ℂ)) := by
  let F (k : ℕ) (u : SUN 2) := (z*(halfTrace u:ℂ))^k/(k.factorial:ℂ)
  let a (k : ℕ) := ‖z‖^k/(k.factorial:ℝ)
  have hF (k : ℕ) : Continuous (F k) := by
    dsimp [F]
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_halfTrace)).pow _).div_const _
  have hI (k : ℕ) : Integrable (F k) (sunHaar 2) :=
    (hF k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (k : ℕ) (u : SUN 2) : ‖F k u‖ ≤ a k := by
    simp only [F,a,norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_half_trace_le_one u)
  have hJ (k : ℕ) : (∫ u : SUN 2, ‖F k u‖ ∂sunHaar 2) ≤ a k := by
    calc
      _ ≤ ∫ _u : SUN 2, a k ∂sunHaar 2 :=
        integral_mono (hI k).norm (integrable_const _) (hb k)
      _ = _ := by simp
  have hs : Summable (fun k => ∫ u : SUN 2, ‖F k u‖ ∂sunHaar 2) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hJ
      (Real.summable_pow_div_factorial ‖z‖)
  have he (u : SUN 2) : Complex.exp (z*(halfTrace u:ℂ)) = ∑' k, F k u := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (z*(halfTrace u:ℂ))).tsum_eq.symm
  simp_rw [he,← integral_tsum_of_summable_integral_norm hI hs]
  let B (k : ℕ) := ∫ u : SUN 2, F k u ∂sunHaar 2
  have hbS : Summable B := Summable.of_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_integral_le_integral_norm _)
      hs)
  have hs_even : Summable (fun k : ℕ => B (2*k)) :=
    hbS.comp_injective (i:=fun k : ℕ=>2*k) (by intro i j h; dsimp at h; omega)
  have hs_odd : Summable (fun k : ℕ => B (2*k+1)) :=
    hbS.comp_injective (i:=fun k : ℕ=>2*k+1) (by intro i j h; dsimp at h; omega)
  have hB (k : ℕ) : B k = (z^k/(k.factorial:ℂ)) *
      ((∫ u : SUN 2, (halfTrace u)^k ∂sunHaar 2 : ℝ):ℂ) := by
    change (∫ u : SUN 2,F k u ∂sunHaar 2)=_
    have hF' (u : SUN 2) : F k u =
        (z^k/(k.factorial:ℂ))*(((halfTrace u)^k:ℝ):ℂ) := by
      dsimp [F]
      push_cast
      rw [mul_pow]
      ring
    simp_rw [hF',integral_const_mul]
    rw [integral_complex_ofReal]
  have heven (k : ℕ) : B (2*k) =
      (z^2/4)^k/((k.factorial:ℂ)*((k+1).factorial:ℂ)) := by
    rw [hB,halfTrace_even_moment]
    push_cast
    rw [pow_mul,div_pow]
    field_simp [Nat.factorial_ne_zero]
  change (∑' k, B k)=_
  have hodd (k : ℕ) : B (2*k+1)=0 := by
    rw [hB,halfTrace_odd_moment,Complex.ofReal_zero,mul_zero]
  rw [← tsum_even_add_odd hs_even hs_odd]
  simp_rw [heven,hodd,tsum_zero,add_zero]

/-- The imaginary-axis value of the entire modified Bessel factor is
the real normalized spherical Fourier kernel. -/
theorem normalizedBesselSeries_one_imaginary (t : ℝ) :
    (∑' k : ℕ,(((t:ℂ)*Complex.I)^2/4)^k/((k.factorial:ℂ)*((k+1).factorial:ℂ))) = (omega4 t:ℂ) := by
  rw [← integral_complex_exp_halfTrace]
  have hf (u : SUN 2) := show Complex.exp ((t:ℂ)*Complex.I*(halfTrace u:ℂ)) =
      (Real.cos (t*halfTrace u):ℂ)+(Real.sin (t*halfTrace u):ℂ)*Complex.I by
    rw [show (t:ℂ)*Complex.I*(halfTrace u:ℂ)=((t*halfTrace u:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp_rw [hf]
  have hc : Continuous (fun u : SUN 2 => (Real.cos (t*halfTrace u):ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_halfTrace))
  have hs : Continuous (fun u : SUN 2 => (Real.sin (t*halfTrace u):ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul continuous_halfTrace))).mul continuous_const
  rw [integral_add (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_mul_const,integral_complex_ofReal,integral_complex_ofReal]
  rw [integral_halfTrace_sunHaar (fun x=>Real.cos (t*x)) (by fun_prop),
    integral_halfTrace_sunHaar (fun x=>Real.sin (t*x)) (by fun_prop)]
  let f θ := Real.sin θ^2 * Real.sin (t*Real.cos θ)
  have hcomp := intervalIntegral.integral_comp_sub_left f Real.pi (a:=0) (b:=Real.pi)
  rw [sub_self,sub_zero] at hcomp
  have hf' (θ : ℝ) : f (Real.pi-θ) = -f θ := by
    simp [f,Real.sin_pi_sub,Real.cos_pi_sub,mul_neg,Real.sin_neg]
  simp_rw [hf',intervalIntegral.integral_neg] at hcomp
  have hz : (∫ θ in (0:ℝ)..Real.pi,f θ) = 0 := by linarith
  rw [show (∫ θ in (0:ℝ)..Real.pi,Real.sin θ^2*Real.sin (t*Real.cos θ)) =
      ∫ θ in (0:ℝ)..Real.pi,f θ by rfl,hz,mul_zero,Complex.ofReal_zero,zero_mul,add_zero]
  unfold omega4
  congr 2
  apply intervalIntegral.integral_congr
  intro θ _
  ring

theorem normalizedBesselSeries_one_zero :
    (∑' k : ℕ,(0:ℂ)^k/((k.factorial:ℂ)*((k+1).factorial:ℂ)))=1 := by
  simpa using (integral_complex_exp_halfTrace 0).symm

end
end TruthMines.Results.YangMills4DMassGap.RainbowBessel
