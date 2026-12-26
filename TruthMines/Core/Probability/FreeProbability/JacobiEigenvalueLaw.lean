/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HermitianBetaGamma

/-! # The exact finite-dimensional complex Jacobi ensemble and Selberg integral -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal ComplexOrder MatrixOrder
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {N : ℕ}

def betaSpectralWeight (a b : ℝ) (x : Fin N→ℝ) : ℝ := by
  classical
  exact if ∀ i,0<x i ∧ x i<1 then ∏ i,(x i)^(a-1)*(1-x i)^(b-1) else 0

theorem betaSpectralWeight_measurable (a b : ℝ) : Measurable (betaSpectralWeight (N:=N) a b) := by
  classical
  have hs : MeasurableSet {x : Fin N→ℝ|∀ i,0<x i ∧ x i<1} := by
    rw [show {x : Fin N→ℝ|∀ i,0<x i ∧ x i<1}=⋂ i,{x | 0<x i ∧ x i<1} by ext x; simp]
    exact MeasurableSet.iInter (fun i=>(measurableSet_Ioo.preimage (measurable_pi_apply i)))
  unfold betaSpectralWeight
  exact Measurable.ite hs (by fun_prop) measurable_const

theorem betaSpectralWeight_nonneg (a b : ℝ) (x : Fin N→ℝ) : 0≤betaSpectralWeight a b x := by
  classical
  unfold betaSpectralWeight
  split_ifs with h
  · exact Finset.prod_nonneg (fun i _=>mul_nonneg (Real.rpow_nonneg (h i).1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr (h i).2.le) _))
  · exact le_rfl

private theorem orbitalDiagonal_one_sub (x : Fin N→ℝ) (u : UN N) :
    1-orbitalDiagonal x u=orbitalDiagonal (fun i=>1-x i) u := by
  have ho : realDiagonal (fun i=>1-x i)=(1: Matrix (Fin N) (Fin N) ℂ)-realDiagonal x := by
    ext i j
    by_cases h:i=j
    · subst j; simp [realDiagonal,Complex.ofReal_sub]
    · simp [realDiagonal,Matrix.one_apply,h]
  unfold orbitalDiagonal
  rw [ho,mul_sub,sub_mul,mul_one,← Matrix.star_eq_conjTranspose,Unitary.mul_star_self_of_mem u.prop]

theorem betaMatrixWeight_orbital (a b : ℝ) (x : Fin N→ℝ) (u : UN N) :
    betaMatrixWeight a b (orbitalDiagonal x u)=betaSpectralWeight a b x := by
  classical
  unfold betaMatrixWeight betaSpectralWeight
  rw [orbitalDiagonal_one_sub,orbitalDiagonal_posDef_iff,orbitalDiagonal_posDef_iff]
  have hp : (∀ i,0<x i) ∧ (∀ i,0<1-x i) ↔ ∀ i,0<x i ∧ x i<1 := by
    simp only [sub_pos,forall_and]
  simp only [hp]
  split_ifs with h
  · rw [det_orbitalDiagonal,det_orbitalDiagonal,Complex.ofReal_re,Complex.ofReal_re,
      ← Real.finsetProd_rpow univ _ (fun i _=>(h i).1.le),
      ← Real.finsetProd_rpow univ _ (fun i _=>sub_nonneg.mpr (h i).2.le),Finset.prod_mul_distrib]
  · rfl

/-- The beta=2 Selberg normalizer, in the unordered eigenvalue convention. -/
def jacobiNormalizer (a b : ℝ) (N : ℕ) : ℝ :=
  spectralNormalizer N *
    ((∏ j : Fin N, Real.Gamma (a+j.val)) * (∏ j : Fin N, Real.Gamma (b+j.val))) /
       (∏ j : Fin N, Real.Gamma (a+b+(N:ℝ)-1+j.val))

theorem jacobiNormalizer_eq (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    jacobiNormalizer a b N=betaMatrixNormalizer a b N/hermitianWeylFactor N := by
  have hc : 0<a+b+(N:ℝ)-1 := by
    have hN : (1:ℝ)≤N := by exact_mod_cast (NeZero.pos N)
    linarith
  have hprod (t : ℝ) (ht : 0<t) : (∏ j : Fin N,Real.Gamma (t+j.val))≠0 :=
    (Finset.prod_pos (fun j _=>Real.Gamma_pos_of_pos (by positivity))).ne'
  unfold jacobiNormalizer betaMatrixNormalizer gammaMatrixNormalizer hermitianWeylFactor
  field_simp [Real.pi_ne_zero,(spectralNormalizer_pos N).ne',hprod _ hc]

def jacobiEigenvalueLaw (a b : ℝ) (N : ℕ) : Measure (Fin N→ℝ) :=
  ENNReal.ofReal (hermitianWeylFactor N/betaMatrixNormalizer a b N) •
     (spectralVolume N).withDensity (fun x=>ENNReal.ofReal (betaSpectralWeight a b x))

private theorem betaMatrixUnnormalizedLaw_orbital [NeZero N] (a b : ℝ) :
    betaMatrixUnnormalizedLaw a b N=ENNReal.ofReal (hermitianWeylFactor N) •
      Measure.map (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2)
        (((spectralVolume N).withDensity (fun x=>ENNReal.ofReal (betaSpectralWeight a b x))).prod (unHaar N)) := by
  let f : (Fin N→ℝ)×UN N→Matrix (Fin N) (Fin N) ℂ := fun p=>orbitalDiagonal p.1 p.2
  let g : Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞ := fun H=>ENNReal.ofReal (betaMatrixWeight a b H)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (betaMatrixWeight_measurable a b)
  have hs : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (betaSpectralWeight a b x)) :=
    ENNReal.measurable_ofReal.comp (betaSpectralWeight_measurable a b)
  haveI : SigmaFinite (spectralVolume N) := by unfold spectralVolume; infer_instance
  have hp : MeasurePreserving f ((spectralVolume N).prod (unHaar N)) (orbitalVolume N) :=
    ⟨(continuous_orbitalDiagonal N).measurable,rfl⟩
  unfold betaMatrixUnnormalizedLaw
  rw [hermitianVolume_orbitalVolume,withDensity_smul_measure]
  change ENNReal.ofReal (hermitianWeylFactor N) • (orbitalVolume N).withDensity g=_
  rw [← (measurePreserving_withDensity_pullback hp hg).map_eq,prod_withDensity_left hs]
  have he : g∘f=(fun p : (Fin N→ℝ)×UN N=>ENNReal.ofReal (betaSpectralWeight a b p.1)) := by
    funext p
    simp [f,g,betaMatrixWeight_orbital]
  rw [he]

theorem betaMatrixLaw_orbital [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    betaMatrixLaw a b N=Measure.map (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2)
      ((jacobiEigenvalueLaw a b N).prod (unHaar N)) := by
  unfold betaMatrixLaw jacobiEigenvalueLaw
  rw [betaMatrixUnnormalizedLaw_orbital,smul_smul,Measure.prod_smul_left,
    Measure.map_smul _ (continuous_orbitalDiagonal N).measurable.aemeasurable,
    ENNReal.ofReal_div_of_pos (betaMatrixNormalizer_pos a b ha hb N),div_eq_mul_inv,mul_comm]

theorem jacobiEigenvalueLaw_lebesgue [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    jacobiEigenvalueLaw a b N=(volume : Measure (Fin N→ℝ)).withDensity
       (fun x=>ENNReal.ofReal (vandermondeWeight x*betaSpectralWeight a b x/jacobiNormalizer a b N)) := by
  have hw : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x)) :=
    ENNReal.measurable_ofReal.comp (continuous_vandermondeWeight N).measurable
  have hb' : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (betaSpectralWeight a b x)) :=
    ENNReal.measurable_ofReal.comp (betaSpectralWeight_measurable a b)
  unfold jacobiEigenvalueLaw spectralVolume
  rw [← withDensity_mul _ hw hb',← withDensity_smul _ (hw.mul hb')]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    ← ENNReal.ofReal_mul (vandermondeWeight_nonneg x),
    ← ENNReal.ofReal_mul (div_nonneg (hermitianWeylFactor_pos N).le (betaMatrixNormalizer_pos a b ha hb N).le)]
  congr 1
  rw [jacobiNormalizer_eq a b ha hb N]
  field_simp [(betaMatrixNormalizer_pos a b ha hb N).ne',(hermitianWeylFactor_pos N).ne']

theorem jacobiEigenvalueLaw_probability [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    IsProbabilityMeasure (jacobiEigenvalueLaw a b N) := by
  haveI := betaMatrixLaw_probability a b ha hb N
  have h := congrArg (fun m : Measure (Matrix (Fin N) (Fin N) ℂ)=>m Set.univ) (betaMatrixLaw_orbital a b ha hb (N:=N))
  rw [measure_univ (μ:=betaMatrixLaw a b N),Measure.map_apply (continuous_orbitalDiagonal N).measurable MeasurableSet.univ,
    Set.preimage_univ,← Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ:=unHaar N),mul_one] at h
  exact ⟨h.symm⟩

theorem betaMatrixLaw_spectral_law [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Measure.map spectralValues (betaMatrixLaw a b N)=Measure.map eigenvalueValues (jacobiEigenvalueLaw a b N) := by
  rw [betaMatrixLaw_orbital a b ha hb,Measure.map_map (continuous_spectralValues N).measurable (continuous_orbitalDiagonal N).measurable]
  have he : spectralValues ∘ (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2)=
      eigenvalueValues ∘ Prod.fst := funext fun p=>orbitalDiagonal_spectralValues p.1 p.2
  rw [he,← Measure.map_map (continuous_eigenvalueValues N).measurable measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]

theorem jacobiEigenvalueLaw_ae_interval [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ∀ᵐ x ∂jacobiEigenvalueLaw a b N, ∀ i,0<x i ∧ x i<1 := by
  have hs : MeasurableSet {x : Fin N→ℝ|¬∀ i,0<x i ∧ x i<1} := by
    rw [show {x : Fin N→ℝ|¬∀ i,0<x i ∧ x i<1}=(⋂ i,{x | 0<x i ∧ x i<1})ᶜ by ext x; simp]
    exact (MeasurableSet.iInter (fun i=>(measurableSet_Ioo.preimage (measurable_pi_apply i)))).compl
  rw [ae_iff,jacobiEigenvalueLaw_lebesgue a b ha hb,withDensity_apply _ hs]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hs] with x hx
  simp [betaSpectralWeight,show ¬∀ i,0<x i ∧ x i<1 from hx]

theorem jacobiEigenvalueLaw_ae_injective [NeZero N] (a b : ℝ) :
    ∀ᵐ x ∂jacobiEigenvalueLaw a b N, Function.Injective x := by
  have h : ∀ᵐ x ∂spectralVolume N,Function.Injective x := by
    simpa [spectralVolume] using vandermondeLaw_ae_injective N volume 1
  unfold jacobiEigenvalueLaw
  exact h.filter_mono (Measure.ae_mono' (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)))


theorem jacobiNormalizer_pos [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    0<jacobiNormalizer a b N := by
  rw [jacobiNormalizer_eq a b ha hb N]
  exact div_pos (betaMatrixNormalizer_pos a b ha hb N) (hermitianWeylFactor_pos N)

/-- The actual Selberg integral for the beta=2 Jacobi ensemble,
in every positive rank and for every pair of positive real shapes. -/
theorem jacobiSelberg_lintegral [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫⁻ x : Fin N→ℝ, ENNReal.ofReal (vandermondeWeight x*betaSpectralWeight a b x) ∂volume)=
      ENNReal.ofReal (jacobiNormalizer a b N) := by
  have hp := jacobiNormalizer_pos (N:=N) a b ha hb
  haveI := jacobiEigenvalueLaw_probability (N:=N) a b ha hb
  have h := measure_univ (μ:=jacobiEigenvalueLaw a b N)
  rw [jacobiEigenvalueLaw_lebesgue a b ha hb,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h
  simp_rw [ENNReal.ofReal_div_of_pos hp,div_eq_mul_inv] at h
  have hm : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x*betaSpectralWeight a b x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_vandermondeWeight N).measurable.mul (betaSpectralWeight_measurable a b))
  rw [lintegral_mul_const _ hm] at h
  calc
    _ = ((∫⁻ x : Fin N→ℝ,ENNReal.ofReal (vandermondeWeight x*betaSpectralWeight a b x) ∂volume) *
        (ENNReal.ofReal (jacobiNormalizer a b N))⁻¹)*ENNReal.ofReal (jacobiNormalizer a b N) := by
      rw [mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,mul_one]
    _ = _ := by rw [h,one_mul]

theorem jacobiSelberg_integral [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ x : Fin N→ℝ, vandermondeWeight x*betaSpectralWeight a b x ∂volume)=jacobiNormalizer a b N := by
  have hn (x : Fin N→ℝ) := mul_nonneg (vandermondeWeight_nonneg x) (betaSpectralWeight_nonneg a b x)
  have hi : Integrable (fun x : Fin N→ℝ=>vandermondeWeight x*betaSpectralWeight a b x) volume := by
    refine ⟨((continuous_vandermondeWeight N).measurable.mul (betaSpectralWeight_measurable a b)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hn _)]
    rw [jacobiSelberg_lintegral a b ha hb]
    exact ENNReal.ofReal_lt_top
  have h := jacobiSelberg_lintegral (N:=N) a b ha hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) (jacobiNormalizer_pos a b ha hb).le).mp h

theorem wishartRatio_jacobi_spectral_law [NeZero N] (α β : ℕ) :
    Measure.map (fun p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ=>spectralValues (betaCollect p).2)
      ((standardWishartLaw N (α+N)).prod (standardWishartLaw N (β+N))) =
      Measure.map eigenvalueValues (jacobiEigenvalueLaw ((α:ℝ)+1) ((β:ℝ)+1) N) := by
  haveI : IsProbabilityMeasure (standardWishartLaw N ((α+N)+(β+N))) := standardWishartLaw_probability _ _
  haveI : IsProbabilityMeasure (betaMatrixLaw ((α:ℝ)+1) ((β:ℝ)+1) N) := betaMatrixLaw_probability _ _ (by positivity) (by positivity) _
  change Measure.map ((spectralValues ∘ Prod.snd) ∘ betaCollect) _=_
  rw [← Measure.map_map ((continuous_spectralValues N).measurable.comp measurable_snd) (betaCollect_measurable N),
    matrixBetaGamma_wishart,← Measure.map_map (continuous_spectralValues N).measurable measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,betaMatrixLaw_spectral_law _ _ (by positivity) (by positivity)]
end TruthMines.Core.Probability.GaussianSpectral
