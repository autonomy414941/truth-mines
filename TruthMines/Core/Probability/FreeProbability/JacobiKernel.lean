/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.JacobiOrthogonality
public import TruthMines.Core.Probability.FreeProbability.JacobiEigenvalueLaw
public import TruthMines.Core.Probability.PointProcess.ProjectionWeighted
public import TruthMines.Core.Probability.PointProcess.ProjectionGap
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Jacobi orthogonal-projection kernel, factorial measures, and gap law -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Polynomial MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal ComplexOrder
namespace TruthMines.Core.Probability.GaussianSpectral

open TruthMines.Core.Probability.ProjectionKernel
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {N k : ℕ}

def jacobiFeatures (a b : ℝ) (N : ℕ) (i : Fin N) (x : ℝ) : ℂ :=
  (((jacobiPoly a b i.val).eval x / Real.sqrt (jacobiNorm a b i.val) : ℝ):ℂ)

def jacobiKernel (a b : ℝ) (N : ℕ) (x y : ℝ) : ℂ := featureKernel (jacobiFeatures a b N) x y

def jacobiCorrelation (a b : ℝ) (N : ℕ) (x : Fin k→ℝ) : ℂ :=
  correlationDeterminant (jacobiKernel a b N) x

theorem jacobiFeatures_star (a b : ℝ) (i : Fin N) (x : ℝ) :
    star (jacobiFeatures a b N i x)=jacobiFeatures a b N i x := by
  simp [jacobiFeatures]

theorem jacobiFeatures_pair_integrable (a b : ℝ) (ha : 0<a) (hb : 0<b) (i j : Fin N) :
    Integrable (fun x=>jacobiFeatures a b N i x*star (jacobiFeatures a b N j x)) (betaMeasure a b) := by
  have h:=betaPolynomial_integrable a b ha hb (jacobiPoly a b i.val*jacobiPoly a b j.val)
  have hh : Integrable (fun x : ℝ=>(((jacobiPoly a b i.val*jacobiPoly a b j.val).eval x:ℝ):ℂ)) (betaMeasure a b) := h.ofReal
  have hc := hh.mul_const (((Real.sqrt (jacobiNorm a b i.val)*Real.sqrt (jacobiNorm a b j.val))⁻¹:ℝ):ℂ)
  convert hc using 1
  funext x
  rw [jacobiFeatures_star]
  simp only [jacobiFeatures,eval_mul,ofReal_div,ofReal_mul,ofReal_inv]
  ring

theorem jacobiFeatures_orthonormal (a b : ℝ) (ha : 0<a) (hb : 0<b) (i j : Fin N) :
    (∫ x,jacobiFeatures a b N i x*star (jacobiFeatures a b N j x) ∂betaMeasure a b)=if i=j then 1 else 0 := by
  have he : (fun x=>jacobiFeatures a b N i x*star (jacobiFeatures a b N j x))=
      fun x=>(((jacobiPoly a b i.val*jacobiPoly a b j.val).eval x:ℝ):ℂ)*
        (((Real.sqrt (jacobiNorm a b i.val)*Real.sqrt (jacobiNorm a b j.val))⁻¹:ℝ):ℂ) := by
    funext x
    rw [jacobiFeatures_star]
    simp only [jacobiFeatures,eval_mul,ofReal_div,ofReal_mul,ofReal_inv]
    ring
  rw [he,integral_mul_const,integral_complex_ofReal]
  change ((betaExpectation a b ha hb (jacobiPoly a b i.val*jacobiPoly a b j.val):ℝ):ℂ)*_=_
  rw [jacobi_orthogonal]
  by_cases hij : i=j
  · subst j
    simp only [← pow_two,Real.sq_sqrt (jacobiNorm_pos a b ha hb i.val).le,ofReal_inv]
    exact mul_inv_cancel₀ (by exact_mod_cast (jacobiNorm_pos a b ha hb i.val).ne')
  · simp [ite_eq_right (fun h : i.val=j.val=>hij (Fin.ext h)),hij]

theorem jacobiFeatures_measurable (a b : ℝ) (i : Fin N) : Measurable (jacobiFeatures a b N i) :=
  (Complex.continuous_ofReal.comp ((jacobiPoly a b i.val).continuous.div_const _)).measurable

private theorem jacobiFeatures_det (a b : ℝ) (ha : 0<a) (hb : 0<b) (x : Fin N→ℝ) :
    (features (jacobiFeatures a b N) x).det=
      (Matrix.vandermonde (fun i=>(x i:ℂ))).det*
        ∏ j : Fin N,(Real.sqrt (jacobiNorm a b j.val):ℂ)⁻¹ := by
  let H : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j=>((jacobiPoly a b j.val).map Complex.ofRealHom).eval (x i:ℂ)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j=>(Real.sqrt (jacobiNorm a b j.val):ℂ)⁻¹
  have he : features (jacobiFeatures a b N) x=H*D := by
    ext i j
    simp [features,jacobiFeatures,H,D,Matrix.mul_diagonal,Polynomial.eval_map,div_eq_mul_inv]
    left
    exact (Polynomial.eval₂_hom (f:=Complex.ofRealHom) (p:=jacobiPoly a b j.val) (x i)).symm
  rw [he,Matrix.det_mul,Matrix.det_diagonal]
  change (Matrix.of fun i j=>((jacobiPoly a b j.val).map Complex.ofRealHom).eval (x i:ℂ)).det * _ = _
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i : Fin N=>(x i:ℂ))
    (fun j=>(jacobiPoly a b j.val).map Complex.ofRealHom)
    (fun j=>((jacobiPoly_monic a b ha hb j.val).monic.natDegree_map (f:=Complex.ofRealHom)).trans
      (jacobiPoly_monic a b ha hb j.val).natDegree_eq)
    (fun j=>(jacobiPoly_monic a b ha hb j.val).monic.map _)]

theorem jacobiCorrelation_full (a b : ℝ) (ha : 0<a) (hb : 0<b) (x : Fin N→ℝ) :
    jacobiCorrelation a b N x=(vandermondeWeight x:ℂ)/(∏ j : Fin N,(jacobiNorm a b j.val:ℂ)) := by
  have hs : (features (jacobiFeatures a b N) x)ᴴ=(features (jacobiFeatures a b N) x)ᵀ := by
    ext i j
    exact jacobiFeatures_star a b i (x j)
  change correlationDeterminant (featureKernel (jacobiFeatures a b N)) x=_
  rw [correlationDeterminant,featureKernel_gram,Matrix.det_mul,hs,Matrix.det_transpose,← pow_two,
    jacobiFeatures_det a b ha hb,mul_pow,← vandermondeWeight_complex]
  have hn (j : Fin N) : ((Real.sqrt (jacobiNorm a b j.val):ℂ)⁻¹)^2=(jacobiNorm a b j.val:ℂ)⁻¹ := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (jacobiNorm_pos a b ha hb j.val).le]
  rw [← Finset.prod_pow]
  simp_rw [hn]
  rw [Finset.prod_inv_distrib,div_eq_mul_inv]

private theorem betaProduct_lebesgue (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (Measure.pi (fun _ : Fin N=>betaMeasure a b))=(volume : Measure (Fin N→ℝ)).withDensity
      (fun x=>∏ i : Fin N,betaPDF a b (x i)) := by
  let f : Fin N→ℝ→ℝ≥0∞ := fun _=>betaPDF a b
  have hf (i : Fin N) : Measurable (f i) := betaPDF_measurable_native a b
  have hs (i : Fin N) : SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := by
    change SigmaFinite (betaMeasure a b)
    haveI := isProbabilityMeasureBeta ha hb
    infer_instance
  simpa only [f,betaMeasure,volume_pi]
    using (@finite_pi_withDensity (Fin N) ℝ inferInstance inferInstance (volume : Measure ℝ) inferInstance f hf hs)

private theorem betaProduct_density (a b : ℝ) (ha : 0<a) (hb : 0<b) (x : Fin N→ℝ) :
    (∏ i : Fin N,betaPDF a b (x i))=ENNReal.ofReal (betaSpectralWeight a b x/(beta a b)^N) := by
  classical
  have hb0 := beta_pos ha hb
  by_cases h : ∀ i,0<x i∧x i<1
  · have hn (i : Fin N) : 0≤(1/beta a b)*x i^(a-1)*(1-x i)^(b-1) := by
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (h i).1.le _))
        (Real.rpow_nonneg (sub_nonneg.mpr (h i).2.le) _)
    simp only [betaPDF_of_pos_lt_one (h _).1 (h _).2,betaSpectralWeight,ite_eq_left h]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>hn i)]
    congr 1
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow,div_eq_mul_inv]
    ring
  · have hh := h
    push Not at hh
    rcases hh with ⟨i,hi⟩
    have hz : betaPDF a b (x i)=0 := by
      by_cases hx : 0<x i
      · exact betaPDF_eq_zero_of_one_le (hi hx)
      · exact betaPDF_eq_zero_of_nonpos (le_of_not_gt hx)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    simp [betaSpectralWeight,h]

private theorem jacobiProduct_mass (a b : ℝ) (N : ℕ) (ha : 0<a) (hb : 0<b) :
    0<(beta a b)^N*((N.factorial:ℝ)*∏ j : Fin N,jacobiNorm a b j.val) := by
  exact mul_pos (pow_pos (beta_pos ha hb) _) (mul_pos (by positivity)
    (Finset.prod_pos fun i _=>jacobiNorm_pos a b ha hb i.val))

private theorem jacobiProjection_lebesgue (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    law (betaMeasure a b) (jacobiFeatures a b N)=(volume : Measure (Fin N→ℝ)).withDensity (fun x=>
      ENNReal.ofReal (vandermondeWeight x*betaSpectralWeight a b x/
        ((beta a b)^N*((N.factorial:ℝ)*∏ j : Fin N,jacobiNorm a b j.val)))) := by
  have hm : Measurable (fun x : Fin N→ℝ=>∏ i : Fin N,betaPDF a b (x i)) :=
    Finset.measurable_prod _ (fun i _=>(betaPDF_measurable_native a b).comp (measurable_pi_apply i))
  have hd : Measurable (fun z : Fin N→ℝ=>ENNReal.ofReal
      ((jacobiCorrelation a b N z).re/N.factorial)) :=
    ENNReal.measurable_ofReal.comp ((Complex.measurable_re.comp
      (measurable_featureDet (jacobiFeatures a b N) (jacobiFeatures_measurable a b))).div_const _)
  unfold jacobiCorrelation jacobiKernel at hd
  unfold law
  rw [betaProduct_lebesgue a b ha hb,← withDensity_mul _ hm hd]
  congr 1
  funext x
  change (∏ i : Fin N,betaPDF a b (x i))*ENNReal.ofReal ((jacobiCorrelation a b N x).re/N.factorial)=_
  rw [betaProduct_density a b ha hb,← ENNReal.ofReal_mul
    (div_nonneg (betaSpectralWeight_nonneg a b x) (pow_nonneg (beta_pos ha hb).le _))]
  congr 1
  rw [jacobiCorrelation_full a b ha hb,← Complex.ofReal_prod,← Complex.ofReal_div,Complex.ofReal_re]
  ring

theorem jacobiNormalizer_eq_norms (a b : ℝ) (ha : 0<a) (hb : 0<b) [NeZero N] :
    jacobiNormalizer a b N=(beta a b)^N*((N.factorial:ℝ)*∏ j : Fin N,jacobiNorm a b j.val) := by
  let d : ℝ := (beta a b)^N*((N.factorial:ℝ)*∏ j : Fin N,jacobiNorm a b j.val)
  have hp : 0<d := jacobiProduct_mass a b N ha hb
  haveI := isProbabilityMeasureBeta ha hb
  haveI := law_probability (jacobiFeatures a b N) (jacobiFeatures_pair_integrable a b ha hb)
    (jacobiFeatures_orthonormal a b ha hb)
  have h := measure_univ (μ:=law (betaMeasure a b) (jacobiFeatures a b N))
  rw [jacobiProjection_lebesgue a b ha hb,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h
  change (∫⁻ x : Fin N→ℝ,ENNReal.ofReal (vandermondeWeight x*betaSpectralWeight a b x/d) ∂volume)=1 at h
  simp_rw [ENNReal.ofReal_div_of_pos hp,div_eq_mul_inv] at h
  have hm : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x*betaSpectralWeight a b x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_vandermondeWeight N).measurable.mul (betaSpectralWeight_measurable a b))
  rw [lintegral_mul_const _ hm,jacobiSelberg_lintegral a b ha hb] at h
  have he := congrArg (fun t : ℝ≥0∞=>t*ENNReal.ofReal d) h
  rw [mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,mul_one,one_mul] at he
  simpa only [d] using (ENNReal.ofReal_eq_ofReal_iff (jacobiNormalizer_pos a b ha hb).le hp.le).mp he

theorem jacobiEigenvalueLaw_eq_projection (a b : ℝ) (ha : 0<a) (hb : 0<b) [NeZero N] :
    jacobiEigenvalueLaw a b N=law (betaMeasure a b) (jacobiFeatures a b N) := by
  rw [jacobiEigenvalueLaw_lebesgue a b ha hb,jacobiNormalizer_eq_norms a b ha hb,jacobiProjection_lebesgue a b ha hb]

def jacobiLebesgueKernel (a b : ℝ) (N : ℕ) (x y : ℝ) : ℂ :=
  weightedKernel (betaPDFReal a b) (jacobiKernel a b N) x y
def jacobiLebesgueCorrelation (a b : ℝ) (N : ℕ) (x : Fin k→ℝ) : ℂ :=
  correlationDeterminant (jacobiLebesgueKernel a b N) x

theorem jacobi_factorialMeasure_lebesgue (a b : ℝ) (ha : 0<a) (hb : 0<b) (m k : ℕ) [NeZero (m+k)] :
    factorialMeasure (jacobiEigenvalueLaw a b (m+k)) k=
      (volume : Measure (Fin k→ℝ)).withDensity (fun z=>ENNReal.ofReal (jacobiLebesgueCorrelation a b (m+k) z).re) := by
  haveI := isProbabilityMeasureBeta ha hb
  rw [jacobiEigenvalueLaw_eq_projection a b ha hb]
  exact law_factorialMeasure_weighted (betaMeasure a b) volume (betaPDFReal a b)
    (fun x=>betaPDFReal_nonneg_of_shapes a b x ha hb) (measurable_betaPDFReal _ _) rfl m k
    (jacobiFeatures a b (m+k)) (jacobiFeatures_measurable a b)
    (jacobiFeatures_pair_integrable a b ha hb) (jacobiFeatures_orthonormal a b ha hb)

theorem jacobi_factorialMeasure_zero (a b : ℝ) [NeZero N] (h : N<k) :
    factorialMeasure (jacobiEigenvalueLaw a b N) k=0 :=
  factorialMeasure_zero_of_rank_lt _ h

/-- All factorial orders, including orders exceeding the number of eigenvalues. -/
theorem jacobi_factorialMeasure_lebesgue_all (a b : ℝ) (ha : 0<a) (hb : 0<b) [NeZero N] :
    factorialMeasure (jacobiEigenvalueLaw a b N) k=
      (volume : Measure (Fin k→ℝ)).withDensity
        (fun z=>ENNReal.ofReal (jacobiLebesgueCorrelation a b N z).re) := by
  by_cases h : k≤N
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
    have he : N=m+k := by omega
    have hi : m+k≠0 := by rw [← he]; exact NeZero.ne N
    clear hm
    subst N
    haveI : NeZero (m+k) := ⟨hi⟩
    exact jacobi_factorialMeasure_lebesgue a b ha hb m k
  · rw [jacobi_factorialMeasure_zero a b (by omega : N<k)]
    have hz (x : Fin k→ℝ) : jacobiLebesgueCorrelation a b N x=0 := by
      unfold jacobiLebesgueCorrelation jacobiLebesgueKernel jacobiKernel
      rw [weightedCorrelation_eq _ (fun x=>betaPDFReal_nonneg_of_shapes a b x ha hb) _ x,
        featureDet_zero_of_rank_lt (jacobiFeatures a b N) (by omega) x,mul_zero]
    rw [show (fun z : Fin k→ℝ=>ENNReal.ofReal (jacobiLebesgueCorrelation a b N z).re)=0 by
      funext z; simp [hz]]
    simp

theorem jacobiEigenvalueLaw_gap (a b : ℝ) (ha : 0<a) (hb : 0<b) [NeZero N]
    {A : Set ℝ} (hA : MeasurableSet A) :
    ((jacobiEigenvalueLaw a b N) (gapSet (r:=N) A)).toReal=
      (Matrix.of fun i j : Fin N=>∫ x in Aᶜ,jacobiFeatures a b N i x*jacobiFeatures a b N j x
        ∂betaMeasure a b).det.re := by
  haveI := isProbabilityMeasureBeta ha hb
  rw [jacobiEigenvalueLaw_eq_projection a b ha hb,law_gap (jacobiFeatures a b N)
    (jacobiFeatures_pair_integrable a b ha hb) hA]
  simp only [jacobiFeatures_star]

theorem jacobiKernel_reproduce (a b : ℝ) (ha : 0<a) (hb : 0<b) (x y : ℝ) :
    (∫ z,jacobiKernel a b N x z*jacobiKernel a b N z y ∂betaMeasure a b)=jacobiKernel a b N x y :=
  featureKernel_reproduce (jacobiFeatures a b N) (jacobiFeatures_pair_integrable a b ha hb)
    (jacobiFeatures_orthonormal a b ha hb) x y

abbrev jacobiValue (a b : ℝ) (n : ℕ) (x : ℝ) : ℂ := ((jacobiPoly a b n).eval x:ℝ)

theorem jacobiValue_recurrence (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) (x : ℝ) :
    jacobiValue a b (n+2) x=((x:ℂ)-jacobiRecurrenceB a b ha hb (n+1))*jacobiValue a b (n+1) x-
      ((jacobiNorm a b (n+1):ℂ)/jacobiNorm a b n)*jacobiValue a b n x := by
  have h := congrArg (Polynomial.eval x) (jacobiPoly_threeTerm a b ha hb n)
  simp only [eval_mul,eval_X,eval_add,eval_C] at h
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  change (x:ℂ)*jacobiValue a b (n+1) x=jacobiValue a b (n+2) x+_+_ at hc
  linear_combination -hc

theorem jacobiKernel_sum (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) (x y : ℝ) :
    jacobiKernel a b N x y=∑ j : Fin N,jacobiValue a b j.val x*jacobiValue a b j.val y/(jacobiNorm a b j.val:ℂ) := by
  unfold jacobiKernel featureKernel
  apply sum_congr rfl
  intro j _
  rw [jacobiFeatures_star]
  simp only [jacobiFeatures,ofReal_div]
  calc
    _ = ((Real.sqrt (jacobiNorm a b j.val):ℂ)⁻¹)^2*(jacobiValue a b j.val x*jacobiValue a b j.val y) := by ring
    _ = _ := by
      rw [inv_pow,← ofReal_pow,Real.sq_sqrt (jacobiNorm_pos a b ha hb j.val).le]
      ring

private theorem jacobiKernel_succ (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) (x y : ℝ) :
    jacobiKernel a b (n+1) x y=jacobiKernel a b n x y+
      jacobiValue a b n x*jacobiValue a b n y/(jacobiNorm a b n:ℂ) := by
  rw [jacobiKernel_sum a b ha hb,jacobiKernel_sum a b ha hb,Fin.sum_univ_castSucc]
  rfl

/-- Christoffel-Darboux for every pair of points, even on the diagonal,
with the genuine shifted Jacobi polynomials and their exact norm. -/
theorem jacobiKernel_CD (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) (x y : ℝ) :
    ((x:ℂ)-(y:ℂ))*jacobiKernel a b (n+1) x y=
      (jacobiValue a b (n+1) x*jacobiValue a b n y-jacobiValue a b n x*jacobiValue a b (n+1) y)/
      (jacobiNorm a b n:ℂ) := by
  have hn (j : ℕ) : (jacobiNorm a b j:ℂ)≠0 := by exact_mod_cast (jacobiNorm_pos a b ha hb j).ne'
  induction n with
  | zero =>
    rw [jacobiKernel_sum a b ha hb]
    simp [jacobiValue,jacobiPoly,jacobiNorm,eval_sub,show a+b≠0 by positivity]
    field_simp
    ring
  | succ n ih =>
    rw [jacobiKernel_succ a b ha hb (n+1),mul_add,ih,jacobiValue_recurrence a b ha hb n x,
      jacobiValue_recurrence a b ha hb n y]
    field_simp [hn]
    ring

theorem jacobiKernel_CD_div (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) {x y : ℝ} (h : x≠y) :
    jacobiKernel a b (n+1) x y=
      (jacobiValue a b (n+1) x*jacobiValue a b n y-jacobiValue a b n x*jacobiValue a b (n+1) y)/
        ((jacobiNorm a b n:ℂ)*((x:ℂ)-(y:ℂ))) := by
  have hn : ((x:ℂ)-(y:ℂ))≠0 := sub_ne_zero.mpr (fun he=>h (Complex.ofReal_injective he))
  rw [← div_div]
  apply (eq_div_iff hn).2
  rw [mul_comm]
  exact jacobiKernel_CD a b ha hb n x y

theorem jacobiLebesgueKernel_CD (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) (x y : ℝ) :
    ((x:ℂ)-(y:ℂ))*jacobiLebesgueKernel a b (n+1) x y=
      (Real.sqrt (betaPDFReal a b x):ℂ)*
      ((jacobiValue a b (n+1) x*jacobiValue a b n y-jacobiValue a b n x*jacobiValue a b (n+1) y)/
        (jacobiNorm a b n:ℂ))*(Real.sqrt (betaPDFReal a b y):ℂ) := by
  unfold jacobiLebesgueKernel weightedKernel
  rw [← jacobiKernel_CD a b ha hb n x y]
  ring

end TruthMines.Core.Probability.GaussianSpectral
