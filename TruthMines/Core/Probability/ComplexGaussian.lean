/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TruthMines.Core.LinearAlgebra.Unitary

/-! # Centered complex Gaussian probability and exact mixed moments

The standard radial density on the actual complex Lebesgue measure is
(πv)⁻¹ exp(-‖z‖²/v). For v>0 it is a probability, agrees with the
product of independent centered real Gaussians of variance v/2, and
its exact mixed moments are δ_ab a! v^a. Rotation invariance kills
the unequal moments and Mathlib's radial Gamma integral evaluates
the equal ones.

See Diaconis–Shahshahani, *On the eigenvalues of random matrices*,
J. Appl. Probab. 31A (1994), Lemma 1.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Complex Real Set Filter ProbabilityTheory
open TruthMines.Core
open TruthMines.Core.LinearAlgebra
namespace TruthMines.Core.Probability.ComplexGaussian

def gaussianDensity (v : ℝ) (z : ℂ) : ℝ :=
  (Real.pi*v)⁻¹ * Real.exp (-(‖z‖^2)/v)

def cGaussian (v : ℝ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (gaussianDensity v z))

theorem gaussianDensity_nonneg {v : ℝ} (hv : 0<v) (z : ℂ) : 0 ≤ gaussianDensity v z := by
  unfold gaussianDensity
  positivity

theorem continuous_gaussianDensity (v : ℝ) : Continuous (gaussianDensity v) := by
  unfold gaussianDensity
  fun_prop

theorem integral_cGaussian_real {v : ℝ} (hv : 0<v) (f : ℂ → ℝ) :
    (∫ z, f z ∂cGaussian v) = ∫ z, gaussianDensity v z * f z := by
  rw [cGaussian,integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards [] with z
    rw [ENNReal.toReal_ofReal (gaussianDensity_nonneg hv z),smul_eq_mul]
  · exact ENNReal.measurable_ofReal.comp (continuous_gaussianDensity v).measurable
  · filter_upwards [] with z
    exact ENNReal.ofReal_lt_top

theorem integral_cGaussian_complex {v : ℝ} (hv : 0<v) (f : ℂ → ℂ) :
    (∫ z, f z ∂cGaussian v) = ∫ z, (gaussianDensity v z:ℂ) * f z := by
  rw [cGaussian,integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards [] with z
    rw [ENNReal.toReal_ofReal (gaussianDensity_nonneg hv z),Complex.real_smul]
  · exact ENNReal.measurable_ofReal.comp (continuous_gaussianDensity v).measurable
  · filter_upwards [] with z
    exact ENNReal.ofReal_lt_top

theorem radialMoment {v : ℝ} (hv : 0<v) (n : ℕ) :
    (∫ z : ℂ, ‖z‖^(2*n) ∂cGaussian v) = n.factorial * v^n := by
  rw [integral_cGaussian_real hv]
  have he (z : ℂ) : gaussianDensity v z * ‖z‖^(2*n) =
      (Real.pi*v)⁻¹ * (‖z‖^((2*n:ℕ):ℝ) * Real.exp (-v⁻¹ * ‖z‖^(2:ℝ))) := by
    unfold gaussianDensity
    rw [Real.rpow_natCast,Real.rpow_two]
    rw [show -(‖z‖^2)/v = -v⁻¹*‖z‖^2 by ring]
    ring
  simp_rw [he]
  have hq0 : (-2:ℝ)<((2*n:ℕ):ℝ) := by
    have hnon : 0≤((2*n:ℕ):ℝ) := by positivity
    linarith
  rw [integral_const_mul,Complex.integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((2*n:ℕ):ℝ)) (b:=v⁻¹) (by norm_num) hq0 (inv_pos.mpr hv)]
  have hq : (((2*n:ℕ):ℝ)+2)/(2:ℝ) = (n:ℝ)+1 := by push_cast; ring
  rw [hq,Real.Gamma_nat_eq_factorial]
  have hq' : (-(((2*n:ℕ):ℝ)+2))/(2:ℝ) = -((n:ℝ)+1) := by rw [neg_div,hq]
  rw [hq',Real.rpow_neg (inv_nonneg.mpr hv.le),Real.inv_rpow hv.le,inv_inv,← Nat.cast_succ,Real.rpow_natCast,pow_succ]
  field_simp [Real.pi_ne_zero,hv.ne']

theorem cGaussian_probability {v : ℝ} (hv : 0<v) : IsProbabilityMeasure (cGaussian v) := by
  have h := radialMoment hv 0
  simp only [mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,integral_const,smul_eq_mul,mul_one,measureReal_def] at h
  have hfin : cGaussian v univ ≠ ⊤ := by
    intro hh
    rw [hh,ENNReal.toReal_top] at h
    norm_num at h
  exact ⟨(ENNReal.toReal_eq_toReal_iff' hfin (by simp)).mp (by simpa using h)⟩

theorem integrable_radialMoment {v : ℝ} (hv : 0<v) (n : ℕ) :
    Integrable (fun z : ℂ => ‖z‖^(2*n)) (cGaussian v) := by
  by_contra h
  have he := radialMoment hv n
  rw [integral_undef h] at he
  have hp : 0 < (n.factorial:ℝ) * v^n := by positivity
  linarith

theorem gaussianMixed_integrable {v : ℝ} (hv : 0<v) (a b : ℕ) :
    Integrable (fun z : ℂ => z^a*star z^b) (cGaussian v) := by
  let inst := cGaussian_probability hv
  have hf : Continuous (fun z : ℂ => z^a*star z^b) := by fun_prop
  have h := (integrable_const (1:ℝ)).add (integrable_radialMoment hv (a+b))
  apply h.mono' hf.aestronglyMeasurable
  filter_upwards [] with z
  simp only [norm_mul,norm_pow,norm_star,← pow_add]
  change ‖z‖^(a+b) ≤ 1+‖z‖^(2*(a+b))
  by_cases hz : ‖z‖≤1
  · have hn : ‖z‖^(a+b)≤1 := pow_le_one₀ (norm_nonneg _) hz
    exact hn.trans (le_add_of_nonneg_right (by positivity))
  · have hpow : ‖z‖^(a+b) ≤ ‖z‖^(2*(a+b)) := pow_le_pow_right₀ (le_of_not_ge hz) (by omega)
    exact hpow.trans (by linarith)

private theorem unit_rotation_neg (a b : ℕ) (hab : a≠b) :
    ∃ w : Circle, (w:ℂ)^a * star ((w:ℂ)^b) = -1 := by
  let n : ℤ := (a:ℤ)-(b:ℤ)
  have hn : n≠0 := by dsimp [n]; omega
  let θ : ℝ := Real.pi/(n:ℝ)
  let z : ℂ := Complex.exp ((θ:ℂ)*Complex.I)
  have hz : ‖z‖=1 := by simp [z,Complex.norm_exp,Complex.mul_re]
  refine ⟨⟨z,mem_sphere_zero_iff_norm.mpr hz⟩,?_⟩
  change z^a*star (z^b) = -1
  have hstar' : star z=z⁻¹ := by
    have hzn : z≠0 := by intro h; simp [h] at hz
    symm
    apply (mul_eq_one_iff_inv_eq₀ hzn).1
    rw [complex_mul_star_eq_norm_sq,hz]
    norm_num
  rw [star_pow,hstar',← zpow_natCast,← zpow_natCast,_root_.inv_zpow,← div_eq_mul_inv,← zpow_sub₀ (by
    intro h; simp [h] at hz)]
  change z^n = -1
  dsimp [z]
  rw [← Complex.exp_int_mul,show (n:ℂ)*((θ:ℂ)*Complex.I)=(Real.pi:ℂ)*Complex.I by
    dsimp [θ]; push_cast; field_simp [show (n:ℂ)≠0 by exact_mod_cast hn]]
  exact Complex.exp_pi_mul_I

theorem gaussianMixed {v : ℝ} (hv : 0<v) (a b : ℕ) :
    (∫ z : ℂ, z^a*star z^b ∂cGaussian v) =
      if a=b then (a.factorial:ℂ)*(v:ℂ)^a else 0 := by
  by_cases hab : a=b
  · subst b
    rw [ite_eq_left rfl]
    have he (z : ℂ) : z^a*star z^a = ((‖z‖^(2*a):ℝ):ℂ) := by
      rw [← star_pow,complex_mul_star_eq_norm_sq,norm_pow,← pow_mul,mul_comm a 2]
    simp_rw [he]
    rw [integral_complex_ofReal,radialMoment hv a]
    push_cast
    rfl
  · rw [ite_eq_right hab,integral_cGaussian_complex hv]
    obtain ⟨w,hw⟩ := unit_rotation_neg a b hab
    let f : ℂ → ℂ := fun z => (gaussianDensity v z:ℂ) * (z^a*star z^b)
    have hp := (rotation w).measurePreserving
    have he := hp.integral_comp (rotation w).toHomeomorph.measurableEmbedding f
    have hn (z : ℂ) : f (rotation w z) = -f z := by
      unfold f gaussianDensity
      rw [rotation_apply,norm_mul,Circle.norm_coe,one_mul,mul_pow,star_mul,mul_pow]
      have hw' : (w:ℂ)^a*(star (w:ℂ))^b = -1 := by simpa only [star_pow] using hw
      calc
        _ = ((w:ℂ)^a*(star (w:ℂ))^b)*
            (((Real.pi*v)⁻¹*Real.exp (-(‖z‖^2)/v):ℝ):ℂ)*(z^a*star z^b) := by ring
        _ = _ := by rw [hw']; ring
    simp_rw [hn,integral_neg] at he
    change (∫ z, f z) = 0
    linear_combination -(1/2:ℂ)*he

def halfVariance (v : ℝ) (hv : 0<v) : ℝ≥0 := ⟨v/2,by positivity⟩

/-- The actual radial complex normal is precisely a pair of independent
real centered normals with variance v/2. -/
theorem cGaussian_realProd {v : ℝ} (hv : 0<v) :
    Measure.map Complex.measurableEquivRealProd (cGaussian v) =
      (gaussianReal 0 (halfVariance v hv)).prod (gaussianReal 0 (halfVariance v hv)) := by
  let u := halfVariance v hv
  have hu : u≠0 := by
    intro h
    have he := congrArg (fun x : ℝ≥0 => (x:ℝ)) h
    change v/2=0 at he
    linarith
  let g := gaussianPDF 0 u
  have hg : Measurable g := measurable_gaussianPDF 0 u
  have hd (z : ℂ) : ENNReal.ofReal (gaussianDensity v z) = g z.re * g z.im := by
    have he : gaussianPDFReal 0 u z.re * gaussianPDFReal 0 u z.im = gaussianDensity v z := by
      unfold gaussianPDFReal gaussianDensity
      change ((√(2*Real.pi*(v/2)))⁻¹ * Real.exp (-(z.re-0)^2/(2*(v/2)))) *
        ((√(2*Real.pi*(v/2)))⁻¹ * Real.exp (-(z.im-0)^2/(2*(v/2)))) = _
      rw [show 2*Real.pi*(v/2)=Real.pi*v by ring,show 2*(v/2)=v by ring]
      simp only [sub_zero]
      rw [Complex.sq_norm,Complex.normSq_apply]
      have hs : (√(Real.pi*v))⁻¹*(√(Real.pi*v))⁻¹=(Real.pi*v)⁻¹ := by
        rw [← mul_inv,← pow_two,Real.sq_sqrt (by positivity)]
      have he' : -z.re^2/v+-z.im^2/v=-(z.re^2+z.im^2)/v := by ring
      calc
        _ = ((√(Real.pi*v))⁻¹*(√(Real.pi*v))⁻¹) *
          (Real.exp (-z.re^2/v)*Real.exp (-z.im^2/v)) := by ring
        _ = _ := by rw [hs,← Real.exp_add,he']; ring_nf
    dsimp [g,gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),he]
  rw [gaussianReal_of_var_ne_zero _ hu,MeasureTheory.prod_withDensity hg hg]
  change Measure.map Complex.measurableEquivRealProd (cGaussian v) =
    ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity (fun p => g p.1*g p.2)
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply Complex.measurableEquivRealProd.measurable hs,cGaussian,
    withDensity_apply _ (Complex.measurableEquivRealProd.measurable hs),withDensity_apply _ hs]
  simp_rw [hd]
  exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage hs
    ((hg.comp measurable_fst).mul (hg.comp measurable_snd))

end TruthMines.Core.Probability.ComplexGaussian
