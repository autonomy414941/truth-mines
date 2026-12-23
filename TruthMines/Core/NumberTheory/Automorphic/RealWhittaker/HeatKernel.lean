module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankOne
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod
/-! # The heat-kernel formula used in the first nontrivial Jacquet integral

We prove product integrability before interchanging the Jacquet coordinate
and the positive Laplace parameter. The oscillatory sign is the same
negative Fourier character as in the unipotent integral.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped FourierTransform
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

def jacquetHeat (z:ℂ)(t q x:ℝ):ℂ :=
  (q:ℂ)^(z-1)*(Real.exp (-(Real.pi*t^2)*q):ℂ)*
    (Real.exp (-(Real.pi*q)*x^2):ℂ)*(Real.fourierChar (-x):ℂ)

private theorem heat_norm (z:ℂ)(t q x:ℝ)(hq:0<q):
    ‖jacquetHeat z t q x‖=q^(z.re-1)*Real.exp (-(Real.pi*t^2)*q)*Real.exp (-(Real.pi*q)*x^2):=by
  unfold jacquetHeat
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hq,Complex.sub_re,Complex.one_re,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Circle.norm_coe,mul_one]

private theorem heat_mass (z:ℂ)(t q:ℝ)(hq:0<q):
    (∫x:ℝ,‖jacquetHeat z t q x‖)=q^(z.re-3/2)*Real.exp (-(Real.pi*t^2)*q):=by
  simp_rw [heat_norm z t q _ hq]
  rw [integral_const_mul,integral_gaussian]
  have e:Real.pi/(Real.pi*q)=q⁻¹:=by field_simp
  rw [e,Real.sqrt_inv,Real.sqrt_eq_rpow,←Real.rpow_neg hq.le]
  calc
    _=(q^(z.re-1)*q^(-(1/2):ℝ))*Real.exp (-(Real.pi*t^2)*q):=by ring
    _=_:=by rw [←Real.rpow_add hq];congr 2;ring

theorem jacquetHeat_integrable {z:ℂ}{t:ℝ}(hz:1/2<z.re)(ht:0<t):
    Integrable (fun p:ℝ×ℝ=>jacquetHeat z t p.1 p.2) ((volume.restrict (Ioi 0)).prod volume):=by
  have hm:Measurable (fun p:ℝ×ℝ=>jacquetHeat z t p.1 p.2):=by
    unfold jacquetHeat;fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hin:= (integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hq)).const_mul
      (q^(z.re-1)*Real.exp (-(Real.pi*t^2)*q))
    refine (integrable_norm_iff ?_).mp (hin.congr ?_)
    · exact (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x=>(heat_norm z t q x hq).symm
  · have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=z.re-3/2)
      (b:=Real.pi*t^2) (by linarith) (by norm_num) (by positivity)
    have h' : IntegrableOn (fun q:ℝ=>q^(z.re-3/2)*Real.exp (-(Real.pi*t^2)*q)) (Ioi 0):=by
      simpa using h
    refine h'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact (heat_mass z t q hq).symm

private theorem gaussian_fourier_unit {q:ℝ}(hq:0<q):
    (∫x:ℝ,(Real.exp (-(Real.pi*q)*x^2):ℂ)*(Real.fourierChar (-x):ℂ))=
    ((q:ℂ)^(1/2:ℂ))⁻¹*Complex.exp (-(Real.pi:ℂ)/q):=by
  have Q:0<(q:ℂ).re:=hq
  have h:=congrFun (fourier_gaussian_pi (b:=(q:ℂ)) Q) (1:ℝ)
  rw [Real.fourier_real_eq] at h
  simp only [mul_one,one_pow,Complex.ofReal_one,one_div,Circle.smul_def,smul_eq_mul] at h
  calc
    _=∫x:ℝ,(Real.fourierChar (-x):ℂ)*Complex.exp (-(Real.pi:ℂ)*(q:ℂ)*(x:ℂ)^2):=by
      apply integral_congr_ae
      filter_upwards with x
      rw [Complex.ofReal_exp,mul_comm]
      congr 2;push_cast;ring
    _=_:=by simpa only [one_div] using h

private theorem integrate_heat_x (z:ℂ)(t q:ℝ)(hq:0<q):
    (∫x:ℝ,jacquetHeat z t q x)=
    (q:ℂ)^(z-1)*(Real.exp (-(Real.pi*t^2)*q):ℂ)*
    (((q:ℂ)^(1/2:ℂ))⁻¹*Complex.exp (-(Real.pi:ℂ)/q)):=by
  unfold jacquetHeat
  simp_rw [mul_assoc ((q:ℂ)^(z-1)*(Real.exp (-(Real.pi*t^2)*q):ℂ))]
  rw [integral_const_mul,gaussian_fourier_unit hq]

private theorem integrate_heat_q {z:ℂ}{t:ℝ}(hz:0<z.re)(ht:0<t)(x:ℝ):
    (∫q:ℝ in Ioi 0,jacquetHeat z t q x)=
    ((1:ℂ)/((Real.pi*(t^2+x^2):ℝ):ℂ))^z*Complex.Gamma z*(Real.fourierChar (-x):ℂ):=by
  have hp:0<Real.pi*(t^2+x^2):=by positivity
  have e:=Complex.integral_cpow_mul_exp_neg_mul_Ioi hz hp
  rw [←e,←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q _
  have e' : (Real.exp (-(Real.pi*t^2)*q):ℂ)*(Real.exp (-(Real.pi*q)*x^2):ℂ)=
      Complex.exp (-((Real.pi*(t^2+x^2):ℝ):ℂ)*(q:ℂ)):=by
    rw [←Complex.ofReal_mul,←Real.exp_add,Complex.ofReal_exp]
    congr 1;push_cast;ring
  dsimp only [jacquetHeat]
  rw [mul_assoc ((q:ℂ)^(z-1)),e',neg_mul]

/-- Absolute convergence and the actual Fourier transform of the rank-two
rational Jacquet density; the positive integral on the right is of Bessel
type, obtained without postulating a special-function identity. -/
theorem rankTwo_heat_exchange {z:ℂ}{t:ℝ}(hz:1/2<z.re)(ht:0<t):
    Integrable (fun x:ℝ=>((1:ℂ)/((Real.pi*(t^2+x^2):ℝ):ℂ))^z*Complex.Gamma z*
      (Real.fourierChar (-x):ℂ)) ∧
    (∫x:ℝ,((1:ℂ)/((Real.pi*(t^2+x^2):ℝ):ℂ))^z*Complex.Gamma z*(Real.fourierChar (-x):ℂ))=
    ∫q:ℝ in Ioi 0,(q:ℂ)^(z-1)*(Real.exp (-(Real.pi*t^2)*q):ℂ)*
      (((q:ℂ)^(1/2:ℂ))⁻¹*Complex.exp (-(Real.pi:ℂ)/q)):=by
  have h:=jacquetHeat_integrable hz ht
  have zp:0<z.re:=by linarith
  constructor
  · exact h.integral_prod_right.congr (Filter.Eventually.of_forall fun x=>integrate_heat_q zp ht x)
  · simp_rw [←integrate_heat_q zp ht]
    have sw:(∫x:ℝ,∫q:ℝ in Ioi 0,jacquetHeat z t q x)=∫q:ℝ in Ioi 0,∫x:ℝ,jacquetHeat z t q x :=
      (integral_integral_swap (f:=fun q x:ℝ=>jacquetHeat z t q x) h).symm
    rw [sw]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    exact integrate_heat_x z t q hq

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.rankTwo_heat_exchange
