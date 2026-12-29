/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVTilt
public import TruthMines.Core.Probability.FreeProbability.HermitianCayleyCauchy
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The native complex radial disk law as Lebesgue density

The independent squared radius and uniform Haar phase used in the
circular beta matrix model are exactly the two-dimensional Lebesgue
disk density of Killip–Nenciu. This provides the native density for
the complex-charge circular Jacobi model.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Complex Real Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.DirichletSimplex
local instance : Fact (0<(2*Real.pi:ℝ)) := ⟨by positivity⟩
attribute [local fun_prop] continuous_un1Entry

def jacobiAngleUnitary (t : ℝ) : UN 1 :=
  angleUnitary (t : AddCircle (2*Real.pi))

@[fun_prop] theorem continuous_jacobiAngleUnitary : Continuous jacobiAngleUnitary :=
  continuous_angleUnitary.comp (AddCircle.continuous_mk' _)

theorem jacobiAngleUnitary_entry (t : ℝ) :
    un1Entry (jacobiAngleUnitary t)=Complex.exp ((t:ℂ)*Complex.I) := by
  unfold jacobiAngleUnitary angleUnitary
  rw [un1Entry_scalar,AddCircle.toCircle_apply_mk,div_self (by positivity : 2*Real.pi≠0),
    one_mul,Circle.coe_exp]

/-- The actual normalized Haar angular parameterization. -/
theorem jacobiAngleUnitary_law :
    Measure.map jacobiAngleUnitary
      (ENNReal.ofReal ((2*Real.pi)⁻¹) • (volume : Measure ℝ).restrict (Set.Ioo (-π) π))=unHaar 1 := by
  rw [← cauchyMeasure_scaled_arctan,Measure.map_map continuous_jacobiAngleUnitary.measurable
    (by fun_prop : Measurable (fun x : ℝ=>2*Real.arctan x))]
  exact scalarCayleyChart_measurePreserving.map_eq

private theorem betaOne_pdf (k : ℝ) (hk : 0<k) (t : ℝ) :
    betaPDF 1 k t=(Set.Ioo (0:ℝ) 1).indicator (fun r=>ENNReal.ofReal (k*(1-r)^(k-1))) t := by
  by_cases ht : t∈Set.Ioo (0:ℝ) 1
  · rw [Set.indicator_of_mem ht,betaPDF_of_pos_lt_one ht.1 ht.2,beta_one_normalizer k hk]
    simp
  · rw [Set.indicator_of_notMem ht,betaPDF_eq,if_neg (show ¬(0<t ∧ t<1) from ht),ENNReal.ofReal_zero]

private theorem sq_image_unitInterval :
    (fun r : ℝ=>r^2) '' Set.Ioo (0:ℝ) 1=Set.Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨pow_pos hr.1 _,by nlinarith [hr.1,hr.2,mul_pos hr.1 (sub_pos.mpr hr.2)]⟩
  · intro ht
    refine ⟨Real.sqrt t,⟨Real.sqrt_pos.2 ht.1,?_⟩,Real.sq_sqrt ht.1.le⟩
    exact (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by simpa using ht.2)

private theorem betaOne_lintegral_sqrt (k : ℝ) (hk : 0<k)
    (g : ℝ→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t,g t ∂betaMeasure 1 k)=
      ∫⁻ r in Set.Ioo (0:ℝ) 1,ENNReal.ofReal (2*r)*ENNReal.ofReal (k*(1-r^2)^(k-1))*g (r^2) := by
  let w : ℝ→ℝ≥0∞ := fun t=>ENNReal.ofReal (k*(1-t)^(k-1))*g t
  unfold betaMeasure
  have hb : Measurable (betaPDF 1 k) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal 1 k)
  rw [lintegral_withDensity_eq_lintegral_mul _ hb hg]
  have he : betaPDF 1 k*g=(Set.Ioo (0:ℝ) 1).indicator w := by
    funext t
    rw [Pi.mul_apply,betaOne_pdf k hk]
    by_cases ht : t∈Set.Ioo (0:ℝ) 1 <;> simp [ht,w]
  rw [he,lintegral_indicator measurableSet_Ioo]
  nth_rewrite 1 [← sq_image_unitInterval]
  have hder (r : ℝ) : HasDerivAt (fun x : ℝ=>x^2) (2*r) r := by simpa using (hasDerivAt_pow 2 r)
  have hi : Set.InjOn (fun r : ℝ=>r^2) (Set.Ioo (0:ℝ) 1) := by
    intro r hr u hu h
    nlinarith [hr.1,hu.1]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun r _=>(hder r).hasDerivWithinAt) hi]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  change ENNReal.ofReal (abs (2*r)) * w (r^2)=ENNReal.ofReal (2*r)*ENNReal.ofReal (k*(1-r^2)^(k-1))*g (r^2)
  rw [abs_of_pos (mul_pos (by norm_num) hr.1)]
  simp only [w,mul_assoc]

private theorem disk_angle_integral (f : ℂ→ℝ≥0∞) (hf : Measurable f) (t : ℝ) :
    (∫⁻ z,f ((Real.sqrt t:ℂ)*un1Entry z) ∂unHaar 1)=
      ENNReal.ofReal ((2*π)⁻¹)*(∫⁻ θ in Set.Ioo (-π) π,
        f ((Real.sqrt t:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))) := by
  have hF : Measurable (fun z : UN 1=>f ((Real.sqrt t:ℂ)*un1Entry z)) :=
    hf.comp (by fun_prop)
  rw [← jacobiAngleUnitary_law,lintegral_map hF continuous_jacobiAngleUnitary.measurable,
    lintegral_smul_measure]
  simp_rw [jacobiAngleUnitary_entry,smul_eq_mul]

private theorem disk_lintegral_radial (k : ℝ) (hk : 0<k) (f : ℂ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z,f z ∂complexDiskLaw k)=
      ∫⁻ r in Set.Ioo (0:ℝ) 1, ∫⁻ θ in Set.Ioo (-π) π,
        ENNReal.ofReal (k/π*r*(1-r^2)^(k-1))*f ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) := by
  let F : ℝ×UN 1→ℝ≥0∞ := fun p=>f ((Real.sqrt p.1:ℂ)*un1Entry p.2)
  have hF : Measurable F := hf.comp (by fun_prop)
  let g : ℝ→ℝ≥0∞ := fun t=>∫⁻ z,F (t,z) ∂unHaar 1
  have hg : Measurable g := hF.lintegral_prod_right'
  rw [complexDiskLaw,lintegral_map hf (by fun_prop)]
  change (∫⁻ p,F p ∂(betaMeasure 1 k).prod (unHaar 1))=_
  rw [lintegral_prod _ hF.aemeasurable]
  change (∫⁻ t,g t ∂betaMeasure 1 k)=_
  rw [betaOne_lintegral_sqrt k hk g hg]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  change ENNReal.ofReal (2*r)*ENNReal.ofReal (k*(1-r^2)^(k-1))*
    (∫⁻ z,f ((Real.sqrt (r^2):ℂ)*un1Entry z) ∂unHaar 1)=_
  rw [disk_angle_integral f hf (r^2),Real.sqrt_sq hr.1.le]
  change _=∫⁻ θ in Set.Ioo (-π) π,ENNReal.ofReal (k/π*r*(1-r^2)^(k-1))*f ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))
  have hφ : Measurable (fun θ : ℝ=>f ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))) :=
    hf.comp (by fun_prop)
  rw [lintegral_const_mul _ hφ]
  have hr0 : 0≤r := hr.1.le
  have hrad : 0≤1-r^2 := by nlinarith [hr.2,mul_nonneg hr0 (sub_nonneg.mpr hr.2.le)]
  have hK : 0≤k*(1-r^2)^(k-1) := mul_nonneg hk.le (Real.rpow_nonneg hrad _)
  have h2r : 0≤2*r := by positivity
  rw [← mul_assoc,← ENNReal.ofReal_mul h2r,
    ← ENNReal.ofReal_mul (mul_nonneg h2r hK)]
  congr 2
  field_simp [Real.pi_ne_zero]
  <;> ring

def diskLebesgueDensity (k : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ({z : ℂ|Complex.normSq z<1}).indicator
    (fun z=>ENNReal.ofReal (k/π*(1-Complex.normSq z)^(k-1))) z

@[fun_prop] theorem measurable_diskLebesgueDensity (k : ℝ) :
    Measurable (diskLebesgueDensity k) := by
  unfold diskLebesgueDensity
  refine (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator ?_
  exact (isOpen_lt Complex.continuous_normSq continuous_const).measurableSet

private theorem normSq_polar_exp (r θ : ℝ) :
    Complex.normSq ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))=r^2 := by
  rw [map_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,Complex.norm_exp]
  simp [Complex.mul_re,pow_two]

/-- The original Lebesgue density of the circular beta disk coordinate,
with exact normalizer and support. -/
theorem complexDiskLaw_density (k : ℝ) (hk : 0<k) :
    complexDiskLaw k=volume.withDensity (diskLebesgueDensity k) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [disk_lintegral_radial k hk f hf,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_diskLebesgueDensity k) hf,
    ← Complex.lintegral_comp_polarCoord_symm]
  rw [polarCoord_target,Measure.volume_eq_prod]
  have hpol (p : ℝ×ℝ) : Complex.polarCoord.symm p=(p.1:ℂ)*Complex.exp ((p.2:ℂ)*Complex.I) := by
    rw [Complex.polarCoord_symm_apply,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  simp only [smul_eq_mul,hpol,Pi.mul_apply]
  rw [setLIntegral_prod _ (by fun_prop)]
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases h0 : 0<r
  · rw [Set.indicator_of_mem (show r∈Set.Ioi (0:ℝ) from h0)]
    by_cases h1 : r<1
    · rw [Set.indicator_of_mem (show r∈Set.Ioo (0:ℝ) 1 from ⟨h0,h1⟩)]
      apply lintegral_congr
      intro θ
      have hB : Complex.normSq ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))<1 := by
        rw [normSq_polar_exp]
        nlinarith [mul_pos h0 (sub_pos.mpr h1),h0,h1]
      have hD : diskLebesgueDensity k ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))=
          ENNReal.ofReal (k/π*(1-r^2)^(k-1)) := by
        unfold diskLebesgueDensity
        rw [Set.indicator_of_mem (show (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)∈{z : ℂ|Complex.normSq z<1} from hB),
          normSq_polar_exp]
      rw [hD]
      simp only [Prod.fst,Prod.snd,← mul_assoc]
      rw [← ENNReal.ofReal_mul h0.le]
      congr 2
      ring
    · rw [Set.indicator_of_notMem (show r∉Set.Ioo (0:ℝ) 1 from fun h=>h1 h.2)]
      have h2 : ¬r^2<1 := by push_neg at h1 ⊢;nlinarith
      simp [diskLebesgueDensity,normSq_polar_exp,h2]
  · rw [Set.indicator_of_notMem (show r∉Set.Ioi (0:ℝ) from h0),Set.indicator_of_notMem (show r∉Set.Ioo (0:ℝ) 1 from fun h=>h0 h.1)]

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
