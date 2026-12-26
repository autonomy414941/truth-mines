/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUEEigenvalueIntegral
public import Mathlib.Topology.Baire.Lemmas
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-! # Normalized GUE eigenvalue probability and the full orbital transform -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped BigOperators NNReal ENNReal Topology
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
variable {N : ℕ}

theorem continuous_realDiagonal (N : ℕ) : Continuous (@realDiagonal N) := by
  unfold realDiagonal
  exact Continuous.matrix_diagonal (continuous_pi (fun i=>Complex.continuous_ofReal.comp (continuous_apply i)))

theorem continuous_orbitalDiagonal (N : ℕ) : Continuous (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2) := by
  unfold orbitalDiagonal
  have hU : Continuous (fun p : (Fin N→ℝ)×UN N=>p.2.val) := continuous_subtype_val.comp continuous_snd
  exact (hU.mul ((continuous_realDiagonal N).comp continuous_fst)).mul hU.star

theorem continuous_orbitalDiagCharacter (N : ℕ) :
    Continuous (fun p : ((Fin N→ℝ)×(Fin N→ℝ))×UN N=>
      Complex.exp (Complex.I*(realDiagonal p.1.1*orbitalDiagonal p.1.2 p.2).trace)) := by
  have hA := (continuous_realDiagonal N).comp (continuous_fst.comp continuous_fst :
    Continuous fun p : ((Fin N→ℝ)×(Fin N→ℝ))×UN N=>p.1.1)
  have hB := (continuous_orbitalDiagonal N).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd :
    Continuous fun p : ((Fin N→ℝ)×(Fin N→ℝ))×UN N=>(p.1.2,p.2))
  exact Complex.continuous_exp.comp (continuous_const.mul (hA.mul hB).matrix_trace)

set_option maxHeartbeats 800000 in
theorem continuous_hciz_diagCharacter (N : ℕ) [NeZero N] :
    Continuous (fun p : (Fin N→ℝ)×(Fin N→ℝ)=>hcizUN Complex.I (realDiagonal p.1) (realDiagonal p.2)) := by
  have he (p : (Fin N→ℝ)×(Fin N→ℝ)) :
      hcizUN Complex.I (realDiagonal p.1) (realDiagonal p.2)=
        ∫ u : UN N,Complex.exp (Complex.I*(realDiagonal p.1*orbitalDiagonal p.2 u).trace) ∂unHaar N := by
    simp [hcizUN,orbitalDiagonal,Matrix.mul_assoc]
  simp_rw [he]
  apply continuous_of_dominated (bound:=fun _=>1)
  · intro p
    exact ((continuous_orbitalDiagCharacter N).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro p
    filter_upwards [] with u
    rw [orbitalCharacter_norm _ (realDiagonal_hermitian p.1)]
  · exact integrable_const _
  · filter_upwards [] with u
    have hmap : Continuous (fun p : (Fin N→ℝ)×(Fin N→ℝ)=>(p,u)) :=
      continuous_id.prodMk continuous_const
    simpa only [Function.comp_def] using (continuous_orbitalDiagCharacter N).comp hmap

set_option maxHeartbeats 800000 in
theorem continuous_vandermondeOrbitalIntegral (N : ℕ) [NeZero N] (ν : Measure (Fin N→ℝ))
    (hν : Integrable (@vandermondeWeight N) ν) :
    Continuous (fun a : Fin N→ℝ=>∫ x : Fin N→ℝ,(vandermondeWeight x:ℂ)*
      hcizUN Complex.I (realDiagonal a) (realDiagonal x) ∂ν) := by
  apply continuous_of_dominated (bound:=vandermondeWeight)
  · intro a
    exact ((Complex.continuous_ofReal.comp (continuous_vandermondeWeight N)).mul
      ((continuous_hciz_diagCharacter N).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro a
    filter_upwards [] with x
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (vandermondeWeight_nonneg x)]
    exact mul_le_of_le_one_right (vandermondeWeight_nonneg x) (hcizUN_I_realDiagonal_norm_le a x)
  · exact hν
  · filter_upwards [] with x
    have hmap : Continuous (fun a : Fin N→ℝ=>(a,x)) := continuous_id.prodMk continuous_const
    have hc : Continuous (fun a : Fin N→ℝ=>hcizUN Complex.I (realDiagonal a) (realDiagonal x)) := by
      simpa only [Function.comp_def] using (continuous_hciz_diagCharacter N).comp hmap
    have hw : Continuous (fun _ : Fin N→ℝ=>(vandermondeWeight x:ℂ)) := continuous_const
    exact hw.mul hc

theorem continuous_orbitalSpectralIntegral (N : ℕ) [NeZero N] : Continuous (orbitalSpectralIntegral N) :=
  continuous_vandermondeOrbitalIntegral N (standardSpectralBase N) (integrable_vandermondeWeight N)

/-- Approximate arbitrary real spectral tuples by simple ones along the
linear perturbation indexed by the actual finite coordinates. -/
theorem dense_injective_spectral (N : ℕ) :
    Dense {a : Fin N→ℝ | Function.Injective a} := by
  intro a
  let path : ℝ→(Fin N→ℝ) := fun t i=>a i+t*i.val
  have hp : Continuous path := continuous_pi (fun i=>continuous_const.add (continuous_id.mul continuous_const))
  have hz : path 0=a := by funext i; simp [path]
  have hT : Tendsto path (𝓝[≠] (0:ℝ)) (𝓝 a) := hz ▸ hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),t≠0 := self_mem_nhdsWithin
  have hpair (i j : Fin N) : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),path t i=path t j → i=j := by
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (fun _ _=>hij)
    · by_cases ha : a i=a j
      · filter_upwards [hne] with t ht he
        change a i+t*i.val=a j+t*j.val at he
        rw [ha] at he
        have hmul : t*(i.val:ℝ)=t*j.val := by linarith
        have hval := mul_left_cancel₀ ht hmul
        exact Fin.ext (by exact_mod_cast hval)
      · have ho : IsOpen {t : ℝ | path t i≠path t j} :=
          isOpen_ne_fun ((continuous_apply i).comp hp) ((continuous_apply j).comp hp)
        have hm : (0:ℝ)∈{t : ℝ | path t i≠path t j} := by
          change path 0 i≠path 0 j
          simpa [hz] using ha
        exact ((ho.eventually_mem hm).filter_mono nhdsWithin_le_nhds).mono (fun t ht he=>False.elim (ht he))
  have hmem : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),path t∈{a : Fin N→ℝ | Function.Injective a} := by
    change ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),∀ i j,path t i=path t j → i=j
    exact Filter.eventually_all.2 (fun i=>Filter.eventually_all.2 (fun j=>hpair i j))
  exact mem_closure_of_tendsto hT hmem

theorem orbitalSpectralIntegral_eq (N : ℕ) [NeZero N] (a : Fin N→ℝ) :
    orbitalSpectralIntegral N a=(spectralNormalizer N:ℂ)*Complex.exp (-(∑ i : Fin N,(a i:ℂ)^2)/2) := by
  let F : (Fin N→ℝ)→ℂ := fun a=>(spectralNormalizer N:ℂ)*Complex.exp (-(∑ i : Fin N,(a i:ℂ)^2)/2)
  have hF : Continuous F := by unfold F; fun_prop
  have he : orbitalSpectralIntegral N=F :=
    Continuous.ext_on (dense_injective_spectral N) (continuous_orbitalSpectralIntegral N) hF
      (fun a ha=>orbitalSpectralIntegral_simple N a ha)
  exact congrFun he a

theorem vandermondeWeight_integral (N : ℕ) [NeZero N] :
    (∫ x,vandermondeWeight x ∂standardSpectralBase N)=spectralNormalizer N := by
  have h := orbitalSpectralIntegral_eq N (fun _=>0)
  unfold orbitalSpectralIntegral at h
  have hzero (x : Fin N→ℝ) : hcizUN Complex.I (realDiagonal (fun _=>0)) (realDiagonal x)=1 := by
    simp [hcizUN,realDiagonal]
  simp_rw [hzero,mul_one] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- The symmetric eigenvalue probability relative to independent
standard real Gaussians, with its exact Vandermonde-square density. -/
def gueEigenvalueLaw (N : ℕ) [NeZero N] : Measure (Fin N→ℝ) :=
  (standardSpectralBase N).withDensity (fun x=>ENNReal.ofReal (vandermondeWeight x/spectralNormalizer N))

theorem gueEigenvalueLaw_probability (N : ℕ) [NeZero N] : IsProbabilityMeasure (gueEigenvalueLaw N) := by
  have hi := (integrable_vandermondeWeight N).div_const (spectralNormalizer N)
  have hnonneg : ∀ᵐ x ∂standardSpectralBase N,0≤vandermondeWeight x/spectralNormalizer N :=
    Filter.Eventually.of_forall (fun x=>div_nonneg (vandermondeWeight_nonneg x) (spectralNormalizer_pos N).le)
  refine ⟨?_⟩
  rw [gueEigenvalueLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hnonneg,integral_div,vandermondeWeight_integral,
    div_self (spectralNormalizer_pos N).ne',ENNReal.ofReal_one]

theorem integral_gueEigenvalueLaw (N : ℕ) [NeZero N] (f : (Fin N→ℝ)→ℂ) :
    (∫ x,f x ∂gueEigenvalueLaw N)= (spectralNormalizer N:ℂ)⁻¹ *
      ∫ x,(vandermondeWeight x:ℂ)*f x ∂standardSpectralBase N := by
  rw [gueEigenvalueLaw,integral_withDensity_eq_integral_toReal_smul]
  · have h (x : Fin N→ℝ) : (ENNReal.ofReal (vandermondeWeight x/spectralNormalizer N)).toReal • f x=
        (spectralNormalizer N:ℂ)⁻¹*((vandermondeWeight x:ℂ)*f x) := by
      rw [ENNReal.toReal_ofReal (div_nonneg (vandermondeWeight_nonneg x) (spectralNormalizer_pos N).le),
        Complex.real_smul]
      push_cast
      ring
    simp_rw [h,integral_const_mul]
  · exact ENNReal.measurable_ofReal.comp ((continuous_vandermondeWeight N).div_const _).measurable
  · filter_upwards [] with x
    exact ENNReal.ofReal_lt_top

/-- The independent standard Gaussian coordinates have the exact
product density relative to native finite-dimensional Lebesgue measure. -/
theorem standardSpectralBase_lebesgue (N : ℕ) :
    standardSpectralBase N=(volume : Measure (Fin N→ℝ)).withDensity
      (fun x=>∏ i : Fin N,gaussianPDF 0 1 (x i)) := by
  let f : Fin N→ℝ→ℝ≥0∞ := fun _=>gaussianPDF 0 1
  have hf (i : Fin N) : Measurable (f i) := measurable_gaussianPDF 0 1
  have hs (i : Fin N) : SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := by
    change SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1))
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  simpa only [f,standardSpectralBase,standardNormal,gaussianReal_of_var_ne_zero 0 one_ne_zero,volume_pi]
    using (@finite_pi_withDensity (Fin N) ℝ inferInstance inferInstance (volume : Measure ℝ) inferInstance f hf hs)

/-- The native Lebesgue density of the unordered GUE eigenvalues,
with the usual Gaussian factor and the exact normalization constant. -/
theorem gueEigenvalueLaw_lebesgue (N : ℕ) [NeZero N] :
    gueEigenvalueLaw N=(volume : Measure (Fin N→ℝ)).withDensity (fun x=>
      ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^N *
        Real.exp (-(∑ i, (x i)^2)/2) * (vandermondeWeight x/spectralNormalizer N))) := by
  have hg : Measurable (fun x : Fin N→ℝ=>∏ i : Fin N,gaussianPDF 0 1 (x i)) :=
    Finset.measurable_prod _ (fun i _=>(measurable_gaussianPDF 0 1).comp (measurable_pi_apply i))
  have hw : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x/spectralNormalizer N)) :=
    ENNReal.measurable_ofReal.comp ((continuous_vandermondeWeight N).div_const _).measurable
  rw [gueEigenvalueLaw,standardSpectralBase_lebesgue,← withDensity_mul _ hg hw]
  congr 1
  funext x
  change (∏ i : Fin N,ENNReal.ofReal (gaussianPDFReal 0 1 (x i))) *
    ENNReal.ofReal (vandermondeWeight x/spectralNormalizer N)=_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>gaussianPDFReal_nonneg 0 1 (x i)),
    ← ENNReal.ofReal_mul (prod_nonneg fun i _=>gaussianPDFReal_nonneg 0 1 (x i))]
  congr 1
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,← Real.exp_sum]
  rw [← sum_div,sum_neg_distrib]

/-- A Vandermonde-square density has no coincident coordinates, independently
of its underlying reference measure. -/
theorem vandermondeLaw_ae_injective (N : ℕ) (ν : Measure (Fin N→ℝ)) (Z : ℝ) :
    ∀ᵐ x ∂ν.withDensity (fun x=>ENNReal.ofReal (vandermondeWeight x/Z)),Function.Injective x := by
  have hS : MeasurableSet {x : Fin N→ℝ | ¬Function.Injective x} := by
    have he : {x : Fin N→ℝ | ¬Function.Injective x}={x | vandermondeWeight x=0} := by
      ext x
      change (¬Function.Injective x) ↔ (Matrix.vandermonde x).det^2=0
      rw [← Matrix.det_vandermonde_ne_zero_iff,not_not,pow_eq_zero_iff two_ne_zero]
    rw [he]
    exact (continuous_vandermondeWeight N).measurable (measurableSet_singleton 0)
  rw [ae_iff,withDensity_apply _ hS]
  calc
    _=∫⁻ _ in {x : Fin N→ℝ | ¬Function.Injective x},(0:ℝ≥0∞) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      have hz : (Matrix.vandermonde x).det=0 := by
        by_contra hn
        exact hx (Matrix.det_vandermonde_ne_zero_iff.mp hn)
      simp [vandermondeWeight,hz]
    _=0 := lintegral_zero

end TruthMines.Core.Probability.GaussianSpectral
