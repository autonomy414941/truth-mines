/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.SemicircleMoments
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Marchenko–Pastur probability measure

Reweight the genuine shifted semicircular law, including its singular
square case, and add the exact atom at zero. Fourier orthogonality
on Haar U(1) gives the total mass in all regimes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace TruthMines.Core.Probability.FreeProbability.MarchenkoPastur
open TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

def shiftedCircle (r : ℝ) (v : UN 1) : ℝ := 1+r^2+2*r*(un1Entry v).re

theorem shiftedCircle_normSq (r : ℝ) (v : UN 1) :
    shiftedCircle r v=Complex.normSq (1+(r:ℂ)*un1Entry v) := by
  have h := Complex.sq_norm (un1Entry v)
  rw [un1Entry_norm,one_pow,Complex.normSq_apply] at h
  unfold shiftedCircle
  rw [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  simp only [Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,zero_add]
  nlinarith [congrArg (fun x:ℝ=>r^2*x) h]

theorem shiftedCircle_nonneg (r : ℝ) (v : UN 1) : 0≤shiftedCircle r v := by
  rw [shiftedCircle_normSq]
  exact Complex.normSq_nonneg _

theorem denominator_norm_lower {r : ℝ} (hr : 0≤r) (v : UN 1) :
    1-r≤‖1+(r:ℂ)*un1Entry v‖ := by
  have h := norm_sub_le (1+(r:ℂ)*un1Entry v) ((r:ℂ)*un1Entry v)
  rw [add_sub_cancel_right,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
    un1Entry_norm,mul_one] at h
  linarith

theorem denominator_ne_zero {r : ℝ} (hr : 0≤r) (hr1 : r<1) (v : UN 1) :
    1+(r:ℂ)*un1Entry v≠0 := by
  intro h
  have h' := denominator_norm_lower hr v
  rw [h,norm_zero] at h'
  linarith

def mpCircleResolvent (r : ℝ) (v : UN 1) : ℂ :=
  (1-un1Entry v^2)/(1+(r:ℂ)*un1Entry v)

theorem continuous_mpCircleResolvent {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    Continuous (mpCircleResolvent r) :=
  (continuous_const.sub (continuous_un1Entry.pow 2)).div
    (continuous_const.add (continuous_const.mul continuous_un1Entry))
    (denominator_ne_zero hr hr1)

theorem mpCircleResolvent_norm_le {r : ℝ} (hr : 0≤r) (hr1 : r<1) (v : UN 1) :
    ‖mpCircleResolvent r v‖≤2/(1-r) := by
  rw [mpCircleResolvent,norm_div]
  have htop := norm_sub_le (1:ℂ) (un1Entry v^2)
  rw [norm_one,norm_pow,un1Entry_norm,one_pow] at htop
  norm_num at htop
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (denominator_norm_lower hr v)
    |>.trans' (div_le_div_of_nonneg_right htop (norm_nonneg _))

theorem integral_geometric_term (r : ℝ) (k : ℕ) :
    (∫ v : UN 1, (-((r:ℂ)))^k*(un1Entry v^k-un1Entry v^(k+2)) ∂unHaar 1)
      = if k=0 then 1 else 0 := by
  rw [integral_const_mul,integral_sub]
  · have h₁ := integral_un1Entry_mixed k 0
    have h₂ := integral_un1Entry_mixed (k+2) 0
    simp only [pow_zero,mul_one] at h₁ h₂
    rw [h₁,h₂,ite_eq_right (by omega : k+2≠0)]
    split_ifs with h <;> simp [h]
  · exact (continuous_un1Entry.pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (continuous_un1Entry.pow (k+2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mpCircleResolvent_partial {r : ℝ} (hr : 0≤r) (hr1 : r<1) (v : UN 1) (k : ℕ) :
    mpCircleResolvent r v-(∑ j∈range k,(-((r:ℂ)))^j*(un1Entry v^j-un1Entry v^(j+2)))=
      mpCircleResolvent r v*(-((r:ℂ))*un1Entry v)^k := by
  let z := un1Entry v
  let f := mpCircleResolvent r v
  have h : f*(1+(r:ℂ)*z)=1-z^2 := by
    exact div_mul_cancel₀ _ (denominator_ne_zero hr hr1 v)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ ((-((r:ℂ)))*un1Entry v) k]
    have he : (-((r:ℂ)))^k*(z^k-z^(k+2))=((-((r:ℂ)))*z)^k*(1-z^2) := by
      rw [mul_pow,pow_add]; ring
    change f-(∑ j∈range k,(-((r:ℂ)))^j*(z^j-z^(j+2))+
      (-((r:ℂ)))^k*(z^k-z^(k+2)))=f*(((-((r:ℂ)))*z)^k*((-((r:ℂ)))*z))
    rw [he,← h,← sub_sub,ih]
    ring

theorem integral_mpCircleResolvent {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    (∫ v : UN 1,mpCircleResolvent r v ∂unHaar 1)=1 := by
  let f := mpCircleResolvent r
  let term (j : ℕ) (v : UN 1) := (-((r:ℂ)))^j*(un1Entry v^j-un1Entry v^(j+2))
  have hf : Integrable f (unHaar 1) :=
    (continuous_mpCircleResolvent hr hr1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht (j : ℕ) : Integrable (term j) (unHaar 1) :=
    (((continuous_un1Entry.pow j).sub (continuous_un1Entry.pow (j+2))).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound (k : ℕ) : ‖(∫ v : UN 1, f v ∂unHaar 1)-1‖≤(2/(1-r))*r^(k+1) := by
    have hi : (∫ v : UN 1,∑ j∈range (k+1),term j v ∂unHaar 1)=1 := by
      rw [integral_finsetSum _ (fun j _=>ht j)]
      simp_rw [show ∀ j : ℕ,(∫ v,term j v ∂unHaar 1)=if j=0 then 1 else 0 from integral_geometric_term r]
      simp
    rw [← hi,← integral_sub hf (integrable_finsetSum _ (fun j _=>ht j))]
    have h := norm_integral_le_of_norm_le_const (μ:=unHaar 1) (C:=(2/(1-r))*r^(k+1))
      (f:=fun v=>f v-∑ j∈range (k+1),term j v) (ae_of_all _ (fun v=>by
        change ‖mpCircleResolvent r v-(∑ j∈range (k+1),(-((r:ℂ)))^j*
          (un1Entry v^j-un1Entry v^(j+2)))‖≤_
        rw [mpCircleResolvent_partial hr hr1,norm_mul,norm_pow,norm_mul,norm_neg,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg hr,un1Entry_norm,mul_one]
        exact mul_le_mul_of_nonneg_right (mpCircleResolvent_norm_le hr hr1 v) (by positivity)))
    simpa using h
  have hlim : Tendsto (fun k : ℕ=>(2/(1-r))*r^(k+1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.mul h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ge_of_tendsto' hlim hbound) (norm_nonneg _)))


theorem shiftedCircle_pos {r : ℝ} (hr : 0≤r) (hrne : r≠1) (v : UN 1) :
    0<shiftedCircle r v := by
  have hb := (abs_le.mp (Complex.abs_re_le_norm (un1Entry v)))
  rw [un1Entry_norm] at hb
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hrne)
  unfold shiftedCircle
  nlinarith [mul_nonneg hr (show 0≤(un1Entry v).re+1 by linarith)]

def mpWeight (r : ℝ) (v : UN 1) : ℝ :=
  if r=1 then 1-(un1Entry v).re else r^2*semicircleWeight v/shiftedCircle r v

theorem mpWeight_nonneg (r : ℝ) (v : UN 1) :
    0≤mpWeight r v := by
  unfold mpWeight
  split_ifs with h
  · have hb := (abs_le.mp (Complex.abs_re_le_norm (un1Entry v))).2
    rw [un1Entry_norm] at hb
    linarith
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (semicircleWeight_nonneg v))
      (shiftedCircle_nonneg r v)

theorem continuous_shiftedCircle (r : ℝ) : Continuous (shiftedCircle r) :=
  continuous_const.add (continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry))

theorem continuous_mpWeight {r : ℝ} (hr : 0≤r) : Continuous (mpWeight r) := by
  unfold mpWeight
  by_cases h : r=1
  · simp only [h,ite_true]
    exact continuous_const.sub (Complex.continuous_re.comp continuous_un1Entry)
  · simp only [h,ite_false]
    exact (continuous_const.mul continuous_semicircleWeight).div (continuous_shiftedCircle r)
      (fun v=>(shiftedCircle_pos hr h v).ne')

theorem mpWeight_mul_shiftedCircle {r : ℝ} (hr : 0≤r) (v : UN 1) :
    mpWeight r v*shiftedCircle r v=r^2*semicircleWeight v := by
  by_cases h : r=1
  · subst r
    rw [mpWeight,ite_eq_left rfl,shiftedCircle,semicircleWeight]
    have he := real_sq_eq_harmonic (un1Entry_norm v)
    nlinarith
  · rw [mpWeight,ite_eq_right h,div_mul_cancel₀ _ (shiftedCircle_pos hr h v).ne']

theorem mpCircleResolvent_re (r : ℝ) (v : UN 1) :
    (mpCircleResolvent r v).re=semicircleWeight v/shiftedCircle r v := by
  rw [mpCircleResolvent,Complex.div_re,← shiftedCircle_normSq,← add_div]
  congr 1
  rw [semicircleWeight,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  simp only [zero_mul,sub_zero,add_zero,zero_add,zero_sub]
  have h := Complex.sq_norm (un1Entry v)
  rw [un1Entry_norm,one_pow,Complex.normSq_apply] at h
  rw [pow_two,Complex.mul_re,Complex.mul_im]
  nlinarith [congrArg (fun x:ℝ=>r*(un1Entry v).re*x) h]

theorem integral_mpWeight_small {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    (∫ v : UN 1,mpWeight r v ∂unHaar 1)=r^2 := by
  have he (v : UN 1) : mpWeight r v=r^2*(mpCircleResolvent r v).re := by
    rw [mpWeight,ite_eq_right hr1.ne,mpCircleResolvent_re r]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  change r^2*(∫ v : UN 1,RCLike.re (mpCircleResolvent r v) ∂unHaar 1)=_
  rw [integral_re ((continuous_mpCircleResolvent hr hr1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),integral_mpCircleResolvent hr hr1]
  simp

theorem mpWeight_inv {r : ℝ} (hr : 1<r) (v : UN 1) :
    mpWeight r v=r^2*mpWeight r⁻¹ v := by
  have hr0 : 0<r := by linarith
  have hi : r⁻¹<1 := inv_lt_one_of_one_lt₀ hr
  have he : shiftedCircle r v=r^2*shiftedCircle r⁻¹ v := by
    unfold shiftedCircle
    field_simp
    ring
  rw [mpWeight,ite_eq_right hr.ne',mpWeight,ite_eq_right hi.ne,he]
  have hpos := shiftedCircle_pos (inv_nonneg.mpr hr0.le) hi.ne v
  field_simp [hr0.ne',hpos.ne']

theorem integral_mpWeight {r : ℝ} (hr : 0≤r) :
    (∫ v : UN 1,mpWeight r v ∂unHaar 1)=min (r^2) 1 := by
  rcases lt_trichotomy r 1 with h|rfl|h
  · rw [integral_mpWeight_small hr h,min_eq_left]
    nlinarith
  · simp only [mpWeight,ite_true,one_pow,min_self]
    have hi : Integrable (fun v : UN 1=>(un1Entry v).re) (unHaar 1) :=
      (Complex.continuous_re.comp continuous_un1Entry).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const _) hi]
    have hh := realCircleMoment_haar 1 (by norm_num)
    change (∫ v : UN 1,(un1Entry v^1).re ∂unHaar 1)=0 at hh
    simpa using hh
  · simp_rw [mpWeight_inv h]
    rw [integral_const_mul,integral_mpWeight_small (inv_nonneg.mpr hr) (inv_lt_one_of_one_lt₀ h),min_eq_right]
    · field_simp
    · nlinarith


/-- The continuous component of the free Poisson law at rate r². -/
def mpContinuous (r : ℝ) : Measure ℝ :=
  (circleWeightedHaar (mpWeight r)).map (shiftedCircle r)

theorem mpContinuous_univ {r : ℝ} (hr : 0≤r) :
    mpContinuous r Set.univ=ENNReal.ofReal (min (r^2) 1) := by
  rw [mpContinuous,Measure.map_apply (continuous_shiftedCircle r).measurable MeasurableSet.univ,
    Set.preimage_univ,circleWeightedHaar,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_mpWeight hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ (mpWeight_nonneg r)),integral_mpWeight hr]

/-- The genuine Marchenko–Pastur probability measure at rate r². -/
def mpLaw (r : ℝ) : Measure ℝ :=
  mpContinuous r+ENNReal.ofReal (max (1-r^2) 0) • Measure.dirac 0

theorem mpLaw_probability {r : ℝ} (hr : 0≤r) : IsProbabilityMeasure (mpLaw r) := by
  constructor
  rw [mpLaw,Measure.add_apply _ _ Set.univ,mpContinuous_univ hr,Measure.smul_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (le_min (sq_nonneg _) zero_le_one) (le_max_right _ _)]
  by_cases h : r^2≤1
  · rw [min_eq_left h,max_eq_left (by linarith : 0≤1-r^2)]
    ring_nf
    exact ENNReal.ofReal_one
  · rw [min_eq_right (le_of_not_ge h),max_eq_right (by linarith : 1-r^2≤0),add_zero,ENNReal.ofReal_one]

theorem mpCircle_finite {r : ℝ} (hr : 0≤r) : IsFiniteMeasure (circleWeightedHaar (mpWeight r)) := by
  constructor
  have h : mpContinuous r Set.univ=circleWeightedHaar (mpWeight r) Set.univ := by
    rw [mpContinuous,Measure.map_apply (continuous_shiftedCircle r).measurable MeasurableSet.univ,Set.preimage_univ]
  rw [← h,mpContinuous_univ hr]
  exact ENNReal.ofReal_lt_top

theorem mpContinuous_integrable_pow {r : ℝ} (hr : 0≤r) (n : ℕ) :
    Integrable (fun x : ℝ=>x^n) (mpContinuous r) := by
  have := mpCircle_finite hr
  rw [mpContinuous,integrable_map_measure
    (show AEStronglyMeasurable (fun x : ℝ=>x^n) _ from
      (continuous_id.pow n).aestronglyMeasurable) (continuous_shiftedCircle r).aemeasurable]
  exact ((continuous_shiftedCircle r).pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mpLaw_integrable_pow {r : ℝ} (hr : 0≤r) (n : ℕ) :
    Integrable (fun x : ℝ=>x^n) (mpLaw r) :=
  (mpContinuous_integrable_pow hr n).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)

theorem mpLaw_moment_succ {r : ℝ} (hr : 0≤r) (n : ℕ) :
    (∫ x : ℝ,x^(n+1) ∂mpLaw r)=r^2*(∫ v : UN 1,(shiftedCircle r v)^n ∂semicircleHaar) := by
  have hm : AEStronglyMeasurable (fun x : ℝ=>x^(n+1)) (mpContinuous r) :=
    (continuous_id.pow (n+1)).aestronglyMeasurable
  have hmap := mpContinuous_integrable_pow hr (n+1)
  have hdirac : Integrable (fun x : ℝ=>x^(n+1)) (ENNReal.ofReal (max (1-r^2) 0) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [mpLaw,integral_add_measure hmap hdirac,integral_smul_measure,integral_dirac]
  simp only [zero_pow (Nat.succ_ne_zero n),smul_zero,add_zero]
  rw [mpContinuous,integral_map (continuous_shiftedCircle r).aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ=>x^(n+1))
      ((circleWeightedHaar (mpWeight r)).map (shiftedCircle r)) from hm),
    integral_circleWeightedHaar (continuous_mpWeight hr).measurable (mpWeight_nonneg r)]
  have he (v : UN 1) : mpWeight r v*(shiftedCircle r v)^(n+1)=
      r^2*(semicircleWeight v*(shiftedCircle r v)^n) := by
    rw [pow_succ',← mul_assoc,mpWeight_mul_shiftedCircle hr,mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,semicircleHaar,integral_circleWeightedHaar continuous_semicircleWeight.measurable semicircleWeight_nonneg]

theorem shiftedCircle_bounds {r : ℝ} (hr : 0≤r) (v : UN 1) :
    shiftedCircle r v∈Set.Icc ((r-1)^2) ((r+1)^2) := by
  have hb := (abs_le.mp (Complex.abs_re_le_norm (un1Entry v)))
  rw [un1Entry_norm] at hb
  constructor <;> unfold shiftedCircle
  · nlinarith [mul_nonneg hr (show 0≤(un1Entry v).re+1 by linarith [hb.1])]
  · nlinarith [mul_nonneg hr (show 0≤1-(un1Entry v).re by linarith [hb.2])]

theorem mpLaw_supported {r : ℝ} (hr : 0≤r) :
    ∀ᵐ x ∂mpLaw r,x∈({0}:Set ℝ)∪Set.Icc ((r-1)^2) ((r+1)^2) := by
  rw [mpLaw,ae_add_measure_iff]
  constructor
  · unfold mpContinuous
    have hm : MeasurableSet {x : ℝ | x∈({0}:Set ℝ)∪Set.Icc ((r-1)^2) ((r+1)^2)} :=
      (measurableSet_singleton _).union measurableSet_Icc
    exact (ae_map_iff (continuous_shiftedCircle r).aemeasurable hm).mpr
      (ae_of_all _ (fun v=>Or.inr (shiftedCircle_bounds hr v)))
  · apply Measure.ae_smul_measure
    simp [ae_dirac_eq]

private theorem un1_entry_inj : Function.Injective un1Entry := by
  intro u v h
  apply Subtype.ext
  ext i j
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i
  subst j
  exact h

theorem shiftedCircle_zero_null (μ : Measure (UN 1)) [NullSingletonClass μ]
    {r : ℝ} (hr : 0≤r) : μ (shiftedCircle r ⁻¹' ({0}:Set ℝ))=0 := by
  by_cases h : r=1
  · subst r
    by_cases he : ∃ v : UN 1,shiftedCircle 1 v=0
    · obtain ⟨v0,hv0⟩ := he
      have hsub : shiftedCircle 1 ⁻¹' {0}⊆{v0} := by
        intro v hv
        have hv' : shiftedCircle 1 v=0 := hv
        have hre (u : UN 1) (hu : shiftedCircle 1 u=0) : (un1Entry u).re=(-1:ℝ) := by
          unfold shiftedCircle at hu
          linarith
        have him (u : UN 1) (hu : shiftedCircle 1 u=0) : (un1Entry u).im=0 := by
          have hnorm := Complex.sq_norm (un1Entry u)
          rw [un1Entry_norm,one_pow,Complex.normSq_apply,hre u hu] at hnorm
          nlinarith
        apply Set.mem_singleton_iff.mpr
        apply un1_entry_inj
        apply Complex.ext
        · rw [hre v hv',hre v0 hv0]
        · rw [him v hv',him v0 hv0]
      exact measure_mono_null hsub (measure_singleton _)
    · have hzero : shiftedCircle 1 ⁻¹' ({0}:Set ℝ)=∅ := by
        ext v
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
        exact fun hv=>he ⟨v,hv⟩
      rw [hzero,measure_empty]
  · have he : shiftedCircle r ⁻¹' ({0}:Set ℝ)=∅ := by
      ext v
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
      exact (shiftedCircle_pos hr h v).ne'
    rw [he,measure_empty]

theorem mpContinuous_zero_atom {r : ℝ} (hr : 0≤r) : mpContinuous r {0}=0 := by
  rw [mpContinuous,Measure.map_apply (continuous_shiftedCircle r).measurable (measurableSet_singleton _)]
  exact shiftedCircle_zero_null _ hr

theorem mpLaw_zero_atom {r : ℝ} (hr : 0≤r) :
    mpLaw r {0}=ENNReal.ofReal (max (1-r^2) 0) := by
  rw [mpLaw,Measure.add_apply _ _ {0},mpContinuous_zero_atom hr,Measure.smul_apply]
  simp


/-- The continuous part is exactly the shifted semicircle reweighted
by r²/x. In particular the square case includes the endpoint x=0
without a singularity hypothesis. -/
theorem mpContinuous_shifted_density {r : ℝ} (hr : 0≤r) :
    mpContinuous r=((semicircleLaw r).map (fun x=>1+r^2+x)).withDensity
      (fun x=>ENNReal.ofReal (r^2/x)) := by
  have hmap : (semicircleLaw r).map (fun x=>1+r^2+x)=semicircleHaar.map (shiftedCircle r) := by
    unfold semicircleLaw
    rw [Measure.map_map (show Measurable (fun x : ℝ=>1+r^2+x) from (continuous_const.add continuous_id).measurable)
      (show Measurable (fun v : UN 1=>r*(2*(un1Entry v).re)) from
        (continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry))).measurable)]
    congr 1
    funext v
    unfold Function.comp shiftedCircle
    ring
  rw [hmap]
  ext s hs
  let w : ℝ→ℝ≥0∞ := fun x=>ENNReal.ofReal (r^2/x)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)
  have hY := (continuous_shiftedCircle r).measurable
  change mpContinuous r s=((semicircleHaar.map (shiftedCircle r)).withDensity w) s
  rw [mpContinuous,Measure.map_apply hY hs,circleWeightedHaar,withDensity_apply _ (hY hs),
    withDensity_apply _ hs,← lintegral_indicator (hY hs),← lintegral_indicator hs,
    lintegral_map (hw.indicator hs) hY,semicircleHaar,circleWeightedHaar,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun v : UN 1=>ENNReal.ofReal (semicircleWeight v)) from
        ENNReal.measurable_ofReal.comp continuous_semicircleWeight.measurable)
      (show Measurable (fun v : UN 1=>s.indicator w (shiftedCircle r v)) from
        (hw.indicator hs).comp hY)]
  have hne : ∀ᵐ v ∂unHaar 1,shiftedCircle r v≠0 := by
    rw [ae_iff]
    have he : {a : UN 1 | ¬shiftedCircle r a≠0}=shiftedCircle r ⁻¹' ({0}:Set ℝ) := by
      ext a; simp
    rw [he]
    exact shiftedCircle_zero_null (unHaar 1) hr
  apply lintegral_congr_ae
  filter_upwards [hne] with v hv
  by_cases hs' : shiftedCircle r v∈s
  · rw [Set.indicator_of_mem (show v∈shiftedCircle r ⁻¹' s from hs'),Pi.mul_apply,Set.indicator_of_mem hs']
    simp only [w]
    rw [← ENNReal.ofReal_mul (semicircleWeight_nonneg v)]
    congr 1
    have h := (eq_div_iff hv).mpr (mpWeight_mul_shiftedCircle hr v)
    rw [h]
    ring
  · have hvs : v∉shiftedCircle r ⁻¹' s := hs'
    rw [Set.indicator_of_notMem hvs,Pi.mul_apply,Set.indicator_of_notMem hs',mul_zero]

theorem mpLaw_zero : mpLaw 0=Measure.dirac 0 := by
  have hw : mpWeight 0=fun _=>0 := by
    funext v
    simp [mpWeight]
  simp [mpLaw,mpContinuous,circleWeightedHaar,hw]

end TruthMines.Core.Probability.FreeProbability.MarchenkoPastur
