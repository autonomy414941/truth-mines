module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Wave
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! # The real log-Gaussian Mellin transform in the Godement row integral -/
@[expose] public section
noncomputable section
open Set Matrix MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

theorem exp_cpow_real (t:ℝ)(s:ℂ):
    ((Real.exp t:ℝ):ℂ)^s=Complex.exp ((t:ℂ)*s):=by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),
    ←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]

/-- The logarithmic Mellin density. There is no total-integral convention
in the convergence assertion below. -/
def logGaussianDensity (s:ℂ)(t:ℝ):ℂ :=
  Complex.exp ((t:ℂ)*s)*(Real.exp (-Real.pi*(Real.exp t)^2):ℂ)

private theorem exp_substitution (s:ℂ)(t:ℝ):
    |Real.exp t| • (((Real.exp t:ℝ):ℂ)^(s-1)*(Real.exp (-Real.pi*(Real.exp t)^2):ℂ))=
    logGaussianDensity s t:=by
  rw [abs_of_pos (Real.exp_pos t),Complex.real_smul,←mul_assoc]
  have nz:((Real.exp t:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have H: ((Real.exp t:ℝ):ℂ)*((Real.exp t:ℝ):ℂ)^(s-1)=((Real.exp t:ℝ):ℂ)^s:=by
    nth_rw 1 [← Complex.cpow_one ((Real.exp t:ℝ):ℂ)]
    rw [←Complex.cpow_add _ _ nz];congr 1;ring
  rw [H,exp_cpow_real];rfl

private theorem positiveGaussian_integrable {s:ℂ}(hs:0<s.re):
    IntegrableOn (fun x:ℝ=>(x:ℂ)^(s-1)*(Real.exp (-Real.pi*x^2):ℂ)) (Ioi 0):=by
  have h:=integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (s:=s.re-1) (by linarith)
  have hm:AEStronglyMeasurable (fun x:ℝ=>(x:ℂ)^(s-1)*(Real.exp (-Real.pi*x^2):ℂ))
      (volume.restrict (Ioi 0)):=by fun_prop
  refine (integrable_norm_iff hm).mp (h.congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  simp

theorem integrable_logGaussian {s:ℂ}(hs:0<s.re):Integrable (logGaussianDensity s):=by
  have ee:=positiveGaussian_integrable hs
  have im:Real.exp '' (univ:Set ℝ)=Ioi 0:=by simp [Real.range_exp]
  rw [←im] at ee
  have h:=(integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn _).mp ee
  simpa only [exp_substitution, integrableOn_univ] using h

theorem twice_logGaussian {s:ℂ}(hs:0<s.re):
    2*(∫t:ℝ,logGaussianDensity s t)=Complex.Gammaℝ s:=by
  have h:=integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun x:ℝ=>(x:ℂ)^(s-1)*(Real.exp (-Real.pi*x^2):ℂ))
  simp only [image_univ,Real.range_exp,exp_substitution,setIntegral_univ] at h
  rw [←h,TruthMines.Core.NumberTheory.Transcendence.Wave.radial_gaussian_mellin Real.pi_pos hs,
    Complex.Gammaℝ_def,neg_div]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
