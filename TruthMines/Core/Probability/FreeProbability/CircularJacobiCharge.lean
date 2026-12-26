/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularJacobiDiskDensity
public import TruthMines.Core.Probability.FreeProbability.CircularJacobiCauchy

/-! # The exact complex-charge circular and disk normalizers

These are the genuine conjugate-charge scalar integrals in
Bourgade–Nikeghbali–Rouault (2009), Lemma 3.1 and Theorem 3.2. The
terminal circle uses the rotated scalar Cayley chart. The disk is
integrated in polar coordinates around the distinguished charge point,
and its remaining angle integral is the same exact circle law.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Complex Real Finset Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.DirichletSimplex
attribute [local fun_prop] continuous_un1Entry

/-- The actual (nonnegative real) complex charge, using the log of the
individual reflected factor. It makes no choice of a total determinant
logarithm. The value at the singular point is immaterial to the laws. -/
def jacobiChargeWeight (δ z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2*(δ*Complex.log (1-star z)).re))

@[fun_prop] theorem measurable_jacobiChargeWeight (δ : ℂ) :
    Measurable (jacobiChargeWeight δ) := by unfold jacobiChargeWeight;fun_prop

/-- On the regular disk and circle domain the nonnegative real
weight is exactly the standard product of conjugate complex powers. -/
theorem jacobiChargeWeight_cpow (δ z : ℂ) (hz : 0<(1-z).re) :
    ((jacobiChargeWeight δ z).toReal:ℂ)=(1-star z)^δ*(1-z)^(star δ) := by
  have hne : 1-z≠0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hreal : 0<(1-star z).re := by simpa [Complex.star_def,Complex.sub_re] using hz
  have hne' : 1-star z≠0 := by
    intro h
    rw [h] at hreal
    simp at hreal
  have harg : Complex.arg (1-star z)≠π := by
    intro h
    exact (not_lt_of_ge hreal.le) (Complex.arg_eq_pi_iff.mp h).1
  have hlog : Complex.log (1-z)=star (Complex.log (1-star z)) := by
    rw [show (1-z:ℂ)=star (1-star z) by simp]
    exact Complex.log_conj _ harg
  rw [jacobiChargeWeight,ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.ofReal_exp,
    Complex.cpow_def_of_ne_zero hne',Complex.cpow_def_of_ne_zero hne,← Complex.exp_add,hlog]
  congr 1
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring

/-- The exact scalar charge mass relative to the base disk law of
shape k>0, or to circle Haar at k=0. -/
def jacobiChargeNormalizer (k : ℝ) (δ : ℂ) : ℝ :=
  Real.Gamma (k+1)*Real.Gamma (k+1+2*δ.re)/‖Complex.Gamma ((k+1:ℝ)+δ)‖^2

theorem jacobiChargeNormalizer_pos (k : ℝ) (δ : ℂ) (hk : 0≤k) (hδ : -(1/2:ℝ)<δ.re) :
    0<jacobiChargeNormalizer k δ := by
  unfold jacobiChargeNormalizer
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (pow_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith))) _)

private def negPhase : UN 1 := un1Scalar (z:=(-1:ℂ)) (by simp)
private def chargeCayley (t : ℝ) : UN 1 := negPhase*scalarCayleyChart t

private theorem chargeCayley_preserving :
    MeasurePreserving chargeCayley (cauchyMeasure 0 1) (unHaar 1) :=
  (measurePreserving_mul_left (unHaar 1) negPhase).comp scalarCayleyChart_measurePreserving

private theorem reflected_chargeCayley (t : ℝ) :
    1-star (un1Entry (chargeCayley t))=2/(1+Complex.I*(t:ℂ)) := by
  rw [chargeCayley,un1Entry_mul,negPhase,un1Entry_scalar,scalarCayleyChart_entry]
  simp only [neg_one_mul,Complex.star_def,map_neg,map_div₀,map_add,map_sub,map_one,map_mul,
    Complex.conj_I,Complex.conj_ofReal,neg_mul,mul_neg,sub_neg_eq_add]
  field_simp [scalar_one_add_I_ne_zero t] <;> ring

private theorem chargeCauchy_integrand (δ : ℂ) (t : ℝ) :
    cauchyPDF 0 1 t*jacobiChargeWeight δ (un1Entry (chargeCayley t))=
      ENNReal.ofReal (2^(2*δ.re)/π*complexCauchyPower (δ+1) t) := by
  let w := 1+Complex.I*(t:ℂ)
  have hw : w≠0 := scalar_one_add_I_ne_zero t
  have hwre : 0<w.re := by simp [w,Complex.mul_re]
  have harg : Complex.arg w≠π := by
    intro he
    exact (not_lt_of_ge hwre.le) (Complex.arg_eq_pi_iff.mp he).1
  have hlog : Complex.log (2/w)=Real.log 2-Complex.log w := by
    rw [div_eq_mul_inv,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.log_ofReal_mul (by norm_num : 0<(2:ℝ)) (inv_ne_zero hw),Complex.log_inv w harg,sub_eq_add_neg]
  have hnorm : ‖w‖>0 := norm_pos_iff.mpr hw
  have hsq : ‖w‖^2=1+t^2 := by
    unfold w
    rw [← Complex.normSq_eq_norm_sq,scalar_one_add_I_normSq]
  have hexp : Real.exp (2*(Complex.log w).re)=1+t^2 := by
    rw [Complex.log_re,← hsq,← Real.rpow_natCast,
      Real.rpow_def_of_pos hnorm]
    congr 1
    push_cast
    ring
  have hExpNeg : (1+t^2)⁻¹=Real.exp (-(2*(Complex.log w).re)) := by rw [Real.exp_neg,hexp]
  rw [cauchyPDF_standard,jacobiChargeWeight,reflected_chargeCayley]
  change ENNReal.ofReal ((π*(1+t^2))⁻¹)*ENNReal.ofReal (Real.exp (2*(δ*Complex.log (2/w)).re))=_
  rw [← ENNReal.ofReal_mul (by positivity),hlog,complexCauchyPower_exp,
    mul_inv,hExpNeg,Real.rpow_def_of_pos (by norm_num : 0<(2:ℝ))]
  congr 1
  rw [show (Real.log 2*(2*δ.re))=(2*δ.re*Real.log 2) by ring]
  rw [show 2*(δ*((Real.log 2:ℂ)-Complex.log w)).re=
      2*δ.re*Real.log 2-2*(δ*Complex.log w).re by simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im];ring,
    Real.exp_sub,div_eq_mul_inv,← Real.exp_neg]
  have he : -(2*(Complex.log w).re)+ -(2*(δ*Complex.log w).re)=
      2*((-(δ+1))*Complex.log w).re := by simp [Complex.mul_re];ring
  rw [show π⁻¹ * Real.exp (-(2*(Complex.log w).re))*
       (Real.exp (2*δ.re*Real.log 2)*Real.exp (-(2*(δ*Complex.log w).re)))=
      Real.exp (2*δ.re*Real.log 2)/π*
        (Real.exp (-(2*(Complex.log w).re))*Real.exp (-(2*(δ*Complex.log w).re))) by ring,
    ← Real.exp_add,he]

/-- Exact terminal circle mass for every complex charge in the
integrable domain, including negative real parts. -/
theorem jacobiCircle_charge_mass (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) :
    (∫⁻ z : UN 1,jacobiChargeWeight δ (un1Entry z) ∂unHaar 1)=
      ENNReal.ofReal (jacobiChargeNormalizer 0 δ) := by
  have hm : Measurable (fun z : UN 1=>jacobiChargeWeight δ (un1Entry z)) :=
    (measurable_jacobiChargeWeight δ).comp continuous_un1Entry.measurable
  have hmc : Measurable (fun t : ℝ=>jacobiChargeWeight δ (un1Entry (chargeCayley t))) :=
    hm.comp chargeCayley_preserving.measurable
  rw [← chargeCayley_preserving.map_eq,lintegral_map hm chargeCayley_preserving.measurable,
    cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmc]
  simp only [Pi.mul_apply]
  simp_rw [chargeCauchy_integrand]
  have hA : (1/2:ℝ)<(δ+1).re := by simp;linarith
  have hi := integrable_complexCauchyPower (δ+1) hA
  have hnon (t : ℝ) : 0≤complexCauchyPower (δ+1) t := by unfold complexCauchyPower;positivity
  simp_rw [ENNReal.ofReal_mul (show 0≤(2:ℝ)^(2*δ.re)/π by positivity)]
  have hC : Measurable (fun t : ℝ=>ENNReal.ofReal (complexCauchyPower (δ+1) t)) := by
    unfold complexCauchyPower;fun_prop
  rw [lintegral_const_mul _ hC,← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall hnon),complexCauchyPower_integral (δ+1) hA,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold jacobiChargeNormalizer
  simp only [zero_add,Complex.add_re,Complex.one_re,Complex.ofReal_one,Real.Gamma_one,one_mul]
  have hΓ : ‖Complex.Gamma (δ+1)‖≠0 := norm_ne_zero_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by linarith : 0<(δ+1).re))
  have hp : (2:ℝ)^(2*δ.re)*2^(-(2*(δ.re+1)-1))=2⁻¹ := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),
      show 2*δ.re+ -(2*(δ.re+1)-1)= -1 by ring,Real.rpow_neg_one]
  rw [show (Real.Gamma (2*(δ.re+1)-1))=Real.Gamma (1+2*δ.re) by congr 1;ring,
    show ((1:ℂ)+δ)=δ+1 by ring]
  calc
    _=(2^(2*δ.re)*2^(-(2*(δ.re+1)-1)))*2*Real.Gamma (1+2*δ.re)/‖Complex.Gamma (δ+1)‖^2 := by
      field_simp [Real.pi_ne_zero,hΓ] <;> ring
    _=_ := by rw [hp];ring

private theorem charge_polar_shift (δ : ℂ) (r θ : ℝ) (hr : 0<r)
    (hθ : θ∈Set.Ioo (-(π/2)) (π/2)) :
    jacobiChargeWeight δ (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))=
      ENNReal.ofReal (r^(2*δ.re)*Real.exp (2*δ.im*θ)) := by
  unfold jacobiChargeWeight
  have he : 1-star (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))=
      (r:ℂ)*Complex.exp (-((θ:ℂ)*Complex.I)) := by
    simp [Complex.star_def,← Complex.exp_conj,← neg_mul]
  rw [he,Complex.log_ofReal_mul hr (Complex.exp_ne_zero _),Complex.log_exp]
  · congr 1
    rw [show 2*(δ*((Real.log r:ℂ)+ -((θ:ℂ)*Complex.I))).re=
        Real.log r*(2*δ.re)+2*δ.im*θ by simp [Complex.mul_re];ring,
      Real.exp_add,← Real.rpow_def_of_pos hr]
  · simp [Complex.mul_im];linarith [hθ.2,Real.pi_pos]
  · simp [Complex.mul_im];linarith [hθ.1,Real.pi_pos]

private def halfAngleNode (θ : ℝ) : ℂ := -Complex.exp ((2*θ:ℝ)*Complex.I)

private theorem halfAngleNode_shift (θ : ℝ) :
    halfAngleNode θ=1-(↑(2*Real.cos θ):ℂ)*Complex.exp ((θ:ℂ)*Complex.I) := by
  unfold halfAngleNode
  have he : ((2*θ:ℝ):ℂ)=2*(θ:ℂ) := by push_cast;ring
  rw [he,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_two_mul,Complex.sin_two_mul,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  push_cast
  ring

private theorem halfAngle_integral (f : ℂ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ θ in Set.Ioo (-(π/2)) (π/2),f (halfAngleNode θ))=
      ENNReal.ofReal π*(∫⁻ z : UN 1,f (un1Entry z) ∂unHaar 1) := by
  have hR := measurePreserving_mul_left (unHaar 1) negPhase
  have hm : Measurable (fun z : UN 1=>f (un1Entry z)) := hf.comp continuous_un1Entry.measurable
  have he : (∫⁻ z : UN 1,f (un1Entry z) ∂unHaar 1)=
      ENNReal.ofReal ((2*π)⁻¹)*(∫⁻ x in Set.Ioo (-π) π,f (-Complex.exp ((x:ℂ)*Complex.I))) := by
    have hrot : Measurable (fun z : UN 1=>f (un1Entry (negPhase*z))) := hm.comp hR.measurable
    rw [← hR.map_eq,lintegral_map hm hR.measurable,← jacobiAngleUnitary_law,
      lintegral_map hrot continuous_jacobiAngleUnitary.measurable,lintegral_smul_measure]
    simp [un1Entry_mul,negPhase,jacobiAngleUnitary_entry,smul_eq_mul]
  have hImage : (fun θ : ℝ=>2*θ) '' Set.Ioo (-(π/2)) (π/2)=Set.Ioo (-π) π := by
    ext t
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      exact ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
    · intro ht
      refine ⟨t/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,by ring⟩
  have hd (θ : ℝ) : HasDerivAt (fun x : ℝ=>2*x) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2:ℝ)
  have hI : Set.InjOn (fun x : ℝ=>2*x) (Set.Ioo (-(π/2)) (π/2)) := by
    intro x _ y _ h
    linarith
  rw [← hImage,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _=>(hd θ).hasDerivWithinAt) hI] at he
  simp only [abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  have hF : Measurable (fun θ : ℝ=>f (-Complex.exp ((2*θ:ℝ)*Complex.I))) := hf.comp (by fun_prop)
  rw [lintegral_const_mul _ hF,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)] at he
  have hc : π*((2*π)⁻¹*(2:ℝ))=1 := by field_simp [Real.pi_ne_zero]
  rw [he,← mul_assoc,← ENNReal.ofReal_mul Real.pi_pos.le,hc,ENNReal.ofReal_one,one_mul] <;> rfl

private theorem shifted_normSq (r θ : ℝ) :
    Complex.normSq (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))=1-2*r*Real.cos θ+r^2 := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,mul_one,zero_add,add_zero,sub_zero]
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith [congrArg (fun x : ℝ=>r^2*x) h]

private theorem shifted_in_disk (r θ : ℝ) (hr : 0<r) :
    Complex.normSq (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))<1 ↔ r<2*Real.cos θ := by
  rw [shifted_normSq]
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hn)]
  · intro h
    nlinarith [mul_pos hr (sub_pos.mpr h)]

private theorem cos_nonpositive_outside_half (θ : ℝ) (hθ : θ∈Set.Ioo (-π) π)
    (hn : θ∉Set.Ioo (-(π/2)) (π/2)) : Real.cos θ≤0 := by
  by_cases h : θ≤ -(π/2)
  · rw [← Real.cos_neg θ]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hθ.1,Real.pi_pos])
  · have hh : π/2≤θ := by
      by_contra! hs
      exact hn ⟨lt_of_not_ge h,hs⟩
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hh (by linarith [hθ.2,Real.pi_pos])

private theorem diskPolar_radial_factor (k : ℝ) (δ : ℂ) (hk : 0<k)
    (θ : ℝ) (hθ : θ∈Set.Ioo (-(π/2)) (π/2)) (r : ℝ)
    (hr : r∈Set.Ioo (0:ℝ) (2*Real.cos θ)) :
    ENNReal.ofReal r*diskLebesgueDensity k (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))*
      jacobiChargeWeight δ (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))=
      ENNReal.ofReal (k/π*Real.exp (2*δ.im*θ))*
        ENNReal.ofReal (r^(k+2*δ.re)*(2*Real.cos θ-r)^(k-1)) := by
  have hD : (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))∈
      {z : ℂ|Complex.normSq z<1} := (shifted_in_disk r θ hr.1).mpr hr.2
  rw [diskLebesgueDensity,Set.indicator_of_mem hD,
    shifted_normSq,charge_polar_shift δ r θ hr.1 hθ]
  have hshift : 1-(1-2*r*Real.cos θ+r^2)=r*(2*Real.cos θ-r) := by ring
  have hK : 0≤k/π*(r^(k-1)*(2*Real.cos θ-r)^(k-1)) :=
    mul_nonneg (div_nonneg hk.le Real.pi_pos.le)
      (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _))
  have hcoef : 0≤k/π*Real.exp (2*δ.im*θ) :=
    mul_nonneg (div_nonneg hk.le Real.pi_pos.le) (Real.exp_pos _).le
  rw [hshift,Real.mul_rpow hr.1.le (sub_nonneg.mpr hr.2.le),
    ← ENNReal.ofReal_mul hr.1.le,← ENNReal.ofReal_mul (mul_nonneg hr.1.le hK),
    ← ENNReal.ofReal_mul hcoef]
  congr 1
  have hpow : r*r^(k-1)*r^(2*δ.re)=r^(k+2*δ.re) := by
    nth_rewrite 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hr.1,← Real.rpow_add hr.1]
    congr 2
    ring
  calc
    _=(k/π*Real.exp (2*δ.im*θ))*(r*r^(k-1)*r^(2*δ.re)*(2*Real.cos θ-r)^(k-1)) := by ring
    _=_ := by rw [hpow]

private theorem diskPolar_radial_integral (k : ℝ) (δ : ℂ) (hk : 0<k)
    (hδ : -(1/2:ℝ)<δ.re) (θ : ℝ) (hθ : θ∈Set.Ioo (-(π/2)) (π/2)) :
    (∫⁻ r in Set.Ioi (0:ℝ),
      ENNReal.ofReal r*diskLebesgueDensity k (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))*
        jacobiChargeWeight δ (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)))=
      ENNReal.ofReal (k/π*ProbabilityTheory.beta (k+2*δ.re+1) k)*
        jacobiChargeWeight (δ+(k:ℂ)) (halfAngleNode θ) := by
  let R := 2*Real.cos θ
  have hR : 0<R := mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo hθ)
  let F : ℝ→ℝ≥0∞ := fun r=>ENNReal.ofReal r*
    diskLebesgueDensity k (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))*
    jacobiChargeWeight δ (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))
  let G : ℝ→ℝ≥0∞ := fun r=>ENNReal.ofReal (k/π*Real.exp (2*δ.im*θ))*
    ENNReal.ofReal (r^(k+2*δ.re)*(R-r)^(k-1))
  have hEq : (∫⁻ r in Set.Ioi (0:ℝ),F r)=∫⁻ r in Set.Ioo (0:ℝ) R,G r := by
    rw [← lintegral_indicator measurableSet_Ioi,← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro r
    by_cases hr : 0<r
    · rw [Set.indicator_of_mem (show r∈Set.Ioi (0:ℝ) from hr)]
      by_cases hB : r<R
      · rw [Set.indicator_of_mem (show r∈Set.Ioo (0:ℝ) R from ⟨hr,hB⟩)]
        exact diskPolar_radial_factor k δ hk θ hθ r ⟨hr,hB⟩
      · rw [Set.indicator_of_notMem (show r∉Set.Ioo (0:ℝ) R from fun h=>hB h.2)]
        unfold F diskLebesgueDensity
        have hD : (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))∉{z : ℂ|Complex.normSq z<1} :=
          fun h=>hB ((shifted_in_disk r θ hr).mp h)
        rw [Set.indicator_of_notMem hD,mul_zero,zero_mul]
    · rw [Set.indicator_of_notMem (show r∉Set.Ioi (0:ℝ) from hr),Set.indicator_of_notMem (show r∉Set.Ioo (0:ℝ) R from fun h=>hr h.1)]
  rw [hEq]
  have hG : Measurable (fun r : ℝ=>ENNReal.ofReal (r^(k+2*δ.re)*(R-r)^(k-1))) := by fun_prop
  rw [show G=(fun r=>ENNReal.ofReal (k/π*Real.exp (2*δ.im*θ))*
      ENNReal.ofReal (r^(k+2*δ.re)*(R-r)^(k-1))) from rfl,
    lintegral_const_mul _ hG]
  have hB := betaWeight_scaled_lintegral (k+2*δ.re+1) k R (by linarith) hk hR
  have hβ : 0<ProbabilityTheory.beta (k+2*δ.re+1) k :=
    ProbabilityTheory.beta_pos (by linarith) hk
  have hcoef : 0≤k/π*Real.exp (2*δ.im*θ) :=
    mul_nonneg (div_nonneg hk.le Real.pi_pos.le) (Real.exp_pos _).le
  have hcoefβ : 0≤k/π*ProbabilityTheory.beta (k+2*δ.re+1) k :=
    mul_nonneg (div_nonneg hk.le Real.pi_pos.le) hβ.le
  have hB' : (∫⁻ r in Set.Ioo (0:ℝ) R,ENNReal.ofReal (r^(k+2*δ.re)*(R-r)^(k-1)))=
      ENNReal.ofReal (R^(k+2*δ.re+1+k-1)*ProbabilityTheory.beta (k+2*δ.re+1) k) := by
    have he : k+2*δ.re+1-1=k+2*δ.re := by ring
    rw [he] at hB
    exact hB
  rw [hB',halfAngleNode_shift θ,charge_polar_shift (δ+(k:ℂ)) R θ hR hθ,
    ← ENNReal.ofReal_mul hcoef,← ENNReal.ofReal_mul hcoefβ]
  congr 1
  simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero]
  rw [show k+2*δ.re+1+k-1=2*(δ.re+k) by ring]
  ring

/-- The genuine normalized disk coefficient's complex charge
mass, at every positive radial shape and every allowed complex charge. -/
theorem jacobiDisk_charge_mass (k : ℝ) (δ : ℂ) (hk : 0<k) (hδ : -(1/2:ℝ)<δ.re) :
    (∫⁻ z,jacobiChargeWeight δ z ∂complexDiskLaw k)=ENNReal.ofReal (jacobiChargeNormalizer k δ) := by
  rw [complexDiskLaw_density k hk,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_diskLebesgueDensity k) (measurable_jacobiChargeWeight δ)]
  let F : ℂ→ℝ≥0∞ := diskLebesgueDensity k*jacobiChargeWeight δ
  have hF : Measurable F := (measurable_diskLebesgueDensity k).mul (measurable_jacobiChargeWeight δ)
  have hshift : MeasurePreserving (fun z : ℂ=>1-z) volume volume :=
    (measurePreserving_add_left (volume : Measure ℂ) 1).comp (Measure.measurePreserving_neg _)
  change (∫⁻ z,F z ∂volume)=_
  rw [← hshift.map_eq,lintegral_map hF hshift.measurable,
    ← Complex.lintegral_comp_polarCoord_symm,polarCoord_target,Measure.volume_eq_prod]
  have hpol (p : ℝ×ℝ) : Complex.polarCoord.symm p=(p.1:ℂ)*Complex.exp ((p.2:ℂ)*Complex.I) := by
    rw [Complex.polarCoord_symm_apply,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  simp only [smul_eq_mul,hpol,F,Pi.mul_apply,mul_assoc]
  rw [setLIntegral_prod_symm _ (by
    have hm (k : ℝ) : Measurable (diskLebesgueDensity k) := measurable_diskLebesgueDensity k
    fun_prop)]
  let H : ℝ→ℝ≥0∞ := fun θ=>ENNReal.ofReal (k/π*ProbabilityTheory.beta (k+2*δ.re+1) k)*
    jacobiChargeWeight (δ+(k:ℂ)) (halfAngleNode θ)
  have hangular : (∫⁻ θ in Set.Ioo (-π) π,
      ∫⁻ r in Set.Ioi (0:ℝ),ENNReal.ofReal r*
        (diskLebesgueDensity k (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))*
        jacobiChargeWeight δ (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))))=
      ∫⁻ θ in Set.Ioo (-(π/2)) (π/2),H θ := by
    rw [← lintegral_indicator (μ:=volume) measurableSet_Ioo,← lintegral_indicator (μ:=volume) measurableSet_Ioo]
    apply lintegral_congr
    intro θ
    by_cases hθ : θ∈Set.Ioo (-π) π
    · rw [Set.indicator_of_mem hθ]
      by_cases hs : θ∈Set.Ioo (-(π/2)) (π/2)
      · rw [Set.indicator_of_mem hs]
        simp_rw [← mul_assoc]
        exact diskPolar_radial_integral k δ hk hδ θ hs
      · rw [Set.indicator_of_notMem hs]
        have hc := cos_nonpositive_outside_half θ hθ hs
        apply setLIntegral_eq_zero measurableSet_Ioi
        intro r hr
        have hn : ¬Complex.normSq (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))<1 :=
          fun h=>by have := (shifted_in_disk r θ hr).mp h; linarith [(show 0<r from hr)]
        change ENNReal.ofReal r*(diskLebesgueDensity k (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))*
          jacobiChargeWeight δ (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)))=0
        unfold diskLebesgueDensity
        rw [Set.indicator_of_notMem (show (1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))∉{z : ℂ|Complex.normSq z<1} from hn),zero_mul,mul_zero]
    · rw [Set.indicator_of_notMem hθ,Set.indicator_of_notMem (show θ∉Set.Ioo (-(π/2)) (π/2) from
        fun ht=>hθ ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2,Real.pi_pos]⟩)]
  rw [hangular]
  unfold H
  rw [lintegral_const_mul'' _ (by unfold halfAngleNode;fun_prop),
    halfAngle_integral _ (measurable_jacobiChargeWeight _),
    jacobiCircle_charge_mass _ (by simp;linarith)]
  have hB : 0<ProbabilityTheory.beta (k+2*δ.re+1) k := ProbabilityTheory.beta_pos (by linarith) hk
  have hc : 0≤k/π*ProbabilityTheory.beta (k+2*δ.re+1) k :=
    mul_nonneg (div_nonneg hk.le Real.pi_pos.le) hB.le
  rw [← mul_assoc,← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (mul_nonneg hc Real.pi_pos.le)]
  congr 1
  unfold jacobiChargeNormalizer ProbabilityTheory.beta
  simp only [zero_add,Complex.add_re,Complex.ofReal_re,Complex.ofReal_one,Real.Gamma_one,one_mul]
  rw [show ((1:ℂ)+ (δ+(k:ℂ)))=((k+1:ℝ):ℂ)+δ by push_cast;ring,
    show 1+2*(δ.re+k)=k+2*δ.re+1+k by ring,
    show k+2*δ.re+1=k+1+2*δ.re by ring,
    Real.Gamma_add_one hk.ne']
  have hG := Real.Gamma_pos_of_pos (show 0<k+1+2*δ.re+k by linarith)
  have hn : ‖Complex.Gamma (((k+1:ℝ):ℂ)+δ)‖≠0 :=
    norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith))
  field_simp [Real.pi_ne_zero,hG.ne',hn]
  <;> ring

/-- The actual rotated Cayley chart avoids the distinguished unit point
almost everywhere under circle Haar. -/
theorem ae_jacobi_charge_regular :
    ∀ᵐ z : UN 1 ∂unHaar 1,un1Entry z≠1 := by
  have hm : MeasurableSet {z : UN 1|un1Entry z≠1} :=
    (isClosed_eq continuous_un1Entry continuous_const).measurableSet.compl
  rw [← chargeCayley_preserving.map_eq,ae_map_iff chargeCayley_preserving.measurable.aemeasurable hm]
  exact Filter.Eventually.of_forall fun t ht=>by
    have h := reflected_chargeCayley t
    rw [ht,star_one,sub_self] at h
    exact (div_ne_zero (by norm_num) (scalar_one_add_I_ne_zero t)) h.symm

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
