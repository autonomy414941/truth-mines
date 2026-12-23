module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankOne
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RealIwasawa
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.Jacquet
public import Mathlib.MeasureTheory.Integral.Pi
/-! # The affine Gaussian row in the real Godement section

Logarithmic integration in the final positive coefficient, together with
the genuine Lebesgue integral in every previous entry, extracts exactly
one real gamma factor and one Gram Jacobian. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {k:ℕ}

def standardRowGaussian (x:Fin k→ℝ):ℝ:=∏i,Real.exp (-Real.pi*(x i)^2)

theorem standardRowGaussian_eq (x:Fin k→ℝ):
    standardRowGaussian x=Real.exp (-Real.pi*∑i,(x i)^2):=by
  rw [Finset.mul_sum,Real.exp_sum];rfl

theorem affineRowGaussian (A:Matrix (Fin k) (Fin k) ℝ)(hA:A.det≠0)(v:Fin k→ℝ):
    Integrable (fun x:Fin k→ℝ=>standardRowGaussian (A*ᵥx+v)) ∧
    (∫x:Fin k→ℝ,standardRowGaussian (A*ᵥx+v))=|A.det⁻¹|:=by
  let f: (Fin k→ℝ)→ℝ:=fun y=>standardRowGaussian (y+v)
  have ai:Integrable (standardRowGaussian (k:=k)):=
    Integrable.fintype_prod (fun _=>integrable_exp_neg_mul_sq Real.pi_pos)
  have integral_one:(∫x:Fin k→ℝ,standardRowGaussian x)=1:=by
    unfold standardRowGaussian
    rw [integral_fintype_prod_volume_eq_prod (fun (_:Fin k)(z:ℝ)=>Real.exp (-Real.pi*z^2))]
    have ii:(∫z:ℝ,Real.exp (-Real.pi*z^2))=1:=by rw [integral_gaussian,div_self Real.pi_ne_zero,Real.sqrt_one]
    simp only [ii,Finset.prod_const_one]
  have fi:Integrable f:=ai.comp_add_right v
  have fm:Measurable f:=by unfold f standardRowGaussian;fun_prop
  have T:Measurable (Matrix.toLin' A):=(Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  constructor
  · have H:Integrable f (Measure.map (Matrix.toLin' A) volume):=by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hA]
      exact fi.smul_measure ENNReal.ofReal_ne_top
    exact H.comp_measurable T
  · change (∫x:Fin k→ℝ,f (Matrix.toLin' A x))=_
    rw [←integral_map T.aemeasurable fm.aestronglyMeasurable,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hA,integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
    change |A.det⁻¹| * (∫x:Fin k→ℝ,standardRowGaussian (x+v))=_
    rw [integral_add_right_eq_self,integral_one,mul_one]

def scaledLogMellin (s:ℂ)(δ y:ℝ):ℂ:=
  Complex.exp ((y:ℂ)*s)*(Real.exp (-Real.pi*(δ*Real.exp y)^2):ℂ)

private theorem scaledLogMellin_shift (s:ℂ){δ:ℝ}(hd:0<δ)(y:ℝ):
    scaledLogMellin s δ y=Complex.exp (-(Real.log δ:ℂ)*s)*
      logGaussianDensity s (y+Real.log δ):=by
  unfold scaledLogMellin logGaussianDensity
  rw [Real.exp_add,Real.exp_log hd,mul_comm δ (Real.exp y),←mul_assoc,←Complex.exp_add]
  congr 2;push_cast;ring

theorem scaledLogMellin_mass {s:ℂ}(hs:0<s.re){δ:ℝ}(hd:0<δ):
    Integrable (scaledLogMellin s δ) ∧
    2*(∫y:ℝ,scaledLogMellin s δ y)=(δ:ℂ)^(-s)*Complex.Gammaℝ s:=by
  have co:Complex.exp (-(Real.log δ:ℂ)*s)=(δ:ℂ)^(-s):=by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne'),←Complex.ofReal_log hd.le]
    congr 1;ring
  constructor
  · have fe:scaledLogMellin s δ=(fun y:ℝ=>Complex.exp (-(Real.log δ:ℂ)*s)*logGaussianDensity s (y+Real.log δ)):=funext (scaledLogMellin_shift s hd)
    rw [fe]
    exact ((integrable_logGaussian hs).comp_add_right (Real.log δ)).const_mul _
  · simp_rw [scaledLogMellin_shift _ hd]
    rw [integral_const_mul,integral_add_right_eq_self,co,←twice_logGaussian hs]
    ring

def godementRowKernel (A:Matrix (Fin k) (Fin k) ℝ)(v:Fin k→ℝ)(δ:ℝ)(s:ℂ)
    (p:ℝ×(Fin k→ℝ)):ℂ:=
  scaledLogMellin s δ p.1*(standardRowGaussian (A*ᵥp.2+(Real.exp p.1) • v):ℂ)

/-- Exact pivot-row Gaussian Mellin integral, with all shifts allowed and
joint absolute convergence. -/
theorem godementRow_integral (A:Matrix (Fin k) (Fin k) ℝ)(hA:A.det≠0)(v:Fin k→ℝ)
    {δ:ℝ}(hδ:0<δ){s:ℂ}(hs:0<s.re):
    Integrable (godementRowKernel A v δ s) ((volume:Measure ℝ).prod volume) ∧
    2*(∫p,godementRowKernel A v δ s p ∂((volume:Measure ℝ).prod volume))=
      ((|A.det⁻¹|:ℝ):ℂ)*(δ:ℂ)^(-s)*Complex.Gammaℝ s:=by
  let f:=godementRowKernel A v δ s
  let J:=|A.det⁻¹|
  have H:=scaledLogMellin_mass hs hδ
  have hF:Measurable f:=by
    unfold f godementRowKernel scaledLogMellin standardRowGaussian Matrix.mulVec dotProduct;fun_prop
  have joint:Integrable f ((volume:Measure ℝ).prod volume):=by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with y
      exact (affineRowGaussian A hA (Real.exp y • v)).1.ofReal.const_mul (scaledLogMellin s δ y)
    · refine (H.1.norm.mul_const J).congr ?_
      filter_upwards with y
      change ‖scaledLogMellin s δ y‖*J=∫x:Fin k→ℝ,‖f (y,x)‖
      simp only [f,godementRowKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have ab (x:Fin k→ℝ):|standardRowGaussian (A*ᵥx+Real.exp y • v)|=
          standardRowGaussian (A*ᵥx+Real.exp y • v):=
        abs_of_pos (Finset.prod_pos (fun i _=>Real.exp_pos _))
      simp_rw [ab]
      rw [integral_const_mul,(affineRowGaussian A hA (Real.exp y • v)).2]
  refine ⟨joint,?_⟩
  change 2*(∫p,f p ∂((volume:Measure ℝ).prod volume))=_
  rw [integral_prod f joint]
  have inner (y:ℝ):(∫x:Fin k→ℝ,f (y,x))=scaledLogMellin s δ y*(J:ℂ):=by
    change (∫x:Fin k→ℝ,scaledLogMellin s δ y*(standardRowGaussian (A*ᵥx+Real.exp y • v):ℂ))=_
    rw [integral_const_mul,integral_complex_ofReal,(affineRowGaussian A hA (Real.exp y • v)).2]
  simp_rw [inner]
  rw [integral_mul_const,←mul_assoc,H.2]
  ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godementRow_integral
