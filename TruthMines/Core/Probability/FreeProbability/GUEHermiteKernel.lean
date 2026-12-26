/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.GaussianHermiteOrthogonality
public import TruthMines.Core.Probability.PointProcess.ProjectionLaw
public import TruthMines.Core.Probability.FreeProbability.GUEEigenvalueProbability

/-! # Actual GUE correlation kernel and exact finite spectral marginals

The probabilists' Hermite polynomials are orthonormalized in the standard
Gaussian measure. The resulting rank-N projection, and its conjugation by
the square root of the Gaussian density, are the usual Hermite kernels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Polynomial MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal ComplexOrder
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ProjectionKernel
variable {N k : ℕ}

def gueFeatures (N : ℕ) : Fin N→ℝ→ℂ := fun i=>normalizedHermite i.val

def gueKernel (N : ℕ) (x y : ℝ) : ℂ := featureKernel (gueFeatures N) x y

def gueCorrelation (N : ℕ) (x : Fin k→ℝ) : ℂ := correlationDeterminant (gueKernel N) x

theorem gueFeatures_pair_integrable (i j : Fin N) :
    Integrable (fun x=>gueFeatures N i x*star (gueFeatures N j x)) standardNormal := by
  simpa only [gueFeatures,normalizedHermite_star] using normalizedHermite_pair_integrable i.val j.val

theorem gueFeatures_orthonormal (i j : Fin N) :
    (∫ x,gueFeatures N i x*star (gueFeatures N j x) ∂standardNormal)=if i=j then 1 else 0 := by
  simpa only [gueFeatures,normalizedHermite_star,Fin.ext_iff] using normalizedHermite_orthonormal i.val j.val

theorem continuous_gueFeatures (i : Fin N) : Continuous (gueFeatures N i) := by
  unfold gueFeatures normalizedHermite
  exact (normalizedHermitePolynomial i.val).continuous.comp Complex.continuous_ofReal

theorem gueFeatures_measurable (i : Fin N) : Measurable (gueFeatures N i) :=
  (continuous_gueFeatures i).measurable

theorem gueKernel_reproduce (x y : ℝ) :
    (∫ z,gueKernel N x z*gueKernel N z y ∂standardNormal)=gueKernel N x y :=
  featureKernel_reproduce (gueFeatures N) gueFeatures_pair_integrable gueFeatures_orthonormal x y

theorem gueCorrelation_nonneg (x : Fin k→ℝ) : 0≤gueCorrelation N x :=
  featureDet_nonneg (gueFeatures N) x

theorem gueCorrelation_zero_of_rank_lt (h : N<k) (x : Fin k→ℝ) : gueCorrelation N x=0 :=
  featureDet_zero_of_rank_lt (gueFeatures N) h x

theorem complexHermite_eval_aeval (n : ℕ) (x : ℝ) :
    (complexHermite n).eval (x:ℂ)=aeval (x:ℂ) (hermite n) := by
  rw [complexHermite,eval_map]
  rfl

theorem gueFeatures_det (x : Fin N→ℝ) :
    (features (gueFeatures N) x).det=
      (Matrix.vandermonde (fun i=>(x i:ℂ))).det*
        ∏ j : Fin N,(Real.sqrt (j.val.factorial:ℝ):ℂ)⁻¹ := by
  let H : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j=>aeval (x i:ℂ) (hermite j.val)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j=>(Real.sqrt (j.val.factorial:ℝ):ℂ)⁻¹
  have he : features (gueFeatures N) x=H*D := by
    ext i j
    simp [features,gueFeatures,normalizedHermite,normalizedHermitePolynomial,H,D,
      Matrix.mul_diagonal,complexHermite_eval_aeval,mul_comm]
  rw [he,Matrix.det_mul,Matrix.det_diagonal,det_hermite_evaluation]

theorem gueCorrelation_full (x : Fin N→ℝ) :
    gueCorrelation N x=(vandermondeWeight x:ℂ)/(∏ j : Fin N,(j.val.factorial:ℂ)) := by
  have hs : (features (gueFeatures N) x)ᴴ=(features (gueFeatures N) x)ᵀ := by
    ext i j
    exact normalizedHermite_star i.val (x j)
  change correlationDeterminant (featureKernel (gueFeatures N)) x=_
  rw [correlationDeterminant,featureKernel_gram,
    Matrix.det_mul,hs,Matrix.det_transpose,← pow_two,gueFeatures_det,mul_pow,← vandermondeWeight_complex]
  have hn (j : Fin N) : ((Real.sqrt (j.val.factorial:ℝ):ℂ)⁻¹)^2=(j.val.factorial:ℂ)⁻¹ := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  rw [← Finset.prod_pow]
  simp_rw [hn]
  rw [Finset.prod_inv_distrib,div_eq_mul_inv]

/-- The actual spectral probability of #1614 is exactly the finite
orthogonal-projection determinantal ensemble. -/
theorem gueEigenvalueLaw_eq_projection (N : ℕ) [NeZero N] :
    gueEigenvalueLaw N=law standardNormal (gueFeatures N) := by
  rw [gueEigenvalueLaw,law]
  congr 1
  funext x
  congr 1
  apply Complex.ofReal_injective
  change ((vandermondeWeight x/spectralNormalizer N:ℝ):ℂ)=
    (((gueCorrelation N x).re/N.factorial:ℝ):ℂ)
  have he : ((gueCorrelation N x).re:ℂ)=gueCorrelation N x := featureDet_coe_re (gueFeatures N) x
  rw [Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_natCast,
    he,gueCorrelation_full,spectralNormalizer]
  push_cast
  ring

/-- For the actual GUE eigenvalue distribution, every coordinate
marginal is given by the corresponding Hermite-kernel determinant,
with its exact combinatorial normalizer. -/
theorem gueEigenvalueLaw_marginal (m k : ℕ) [NeZero (m+k)] :
    Measure.map (fun z : Fin (m+k)→ℝ=>z∘Fin.natAdd m) (gueEigenvalueLaw (m+k))=
      (standardSpectralBase k).withDensity (fun z=>
        ENNReal.ofReal ((m.factorial:ℝ)*(gueCorrelation (m+k) z).re/(m+k).factorial)) := by
  rw [gueEigenvalueLaw_eq_projection]
  exact law_marginal (gueFeatures (m+k)) gueFeatures_measurable
    gueFeatures_pair_integrable gueFeatures_orthonormal

/-- The actual finite GUE has a simple point configuration almost surely:
the Vandermonde density is zero at every repeated coordinate. -/
theorem gueEigenvalueLaw_ae_injective (N : ℕ) [NeZero N] :
    ∀ᵐ x ∂gueEigenvalueLaw N,Function.Injective x := by
  have hS : MeasurableSet {x : Fin N→ℝ | ¬Function.Injective x} := by
    have he : {x : Fin N→ℝ | ¬Function.Injective x}={x | vandermondeWeight x=0} := by
      ext x
      change (¬Function.Injective x) ↔ (Matrix.vandermonde x).det^2=0
      rw [← Matrix.det_vandermonde_ne_zero_iff,not_not,pow_eq_zero_iff two_ne_zero]
    rw [he]
    exact (continuous_vandermondeWeight N).measurable (measurableSet_singleton 0)
  rw [ae_iff,gueEigenvalueLaw,withDensity_apply _ hS]
  calc
    _=∫⁻ _ in {x : Fin N→ℝ | ¬Function.Injective x},(0:ℝ≥0∞) ∂standardSpectralBase N := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      have hz : (Matrix.vandermonde x).det=0 := by
        by_contra hn
        exact hx (Matrix.det_vandermonde_ne_zero_iff.mp hn)
      simp [vandermondeWeight,hz]
    _=0 := lintegral_zero

end TruthMines.Core.Probability.GaussianSpectral
