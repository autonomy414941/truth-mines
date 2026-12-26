/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.LaguerreOrthogonality
public import Mathlib.LinearAlgebra.Vandermonde
public import TruthMines.Core.Probability.PointProcess.ProjectionLaw
public import TruthMines.Core.Probability.FreeProbability.WishartEigenvalueProbability

/-! # Exact finite Laguerre projection probability -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Polynomial MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal ComplexOrder
namespace TruthMines.Core.Probability.GaussianSpectral

open TruthMines.Core.Probability.ProjectionKernel
variable {N k : ℕ}

def laguerreFeatures (α N : ℕ) : Fin N→ℝ→ℂ := fun i=>normalizedLaguerre α i.val

def laguerreKernel (α N : ℕ) (x y : ℝ) : ℂ := featureKernel (laguerreFeatures α N) x y

def laguerreCorrelation (α N : ℕ) (x : Fin k→ℝ) : ℂ := correlationDeterminant (laguerreKernel α N) x

local instance (α : ℕ) : IsProbabilityMeasure (gammaBase α) := gammaBase_probability α

theorem laguerreFeatures_pair_integrable (α : ℕ) (i j : Fin N) :
    Integrable (fun x=>laguerreFeatures α N i x*star (laguerreFeatures α N j x)) (gammaBase α) := by
  simpa only [laguerreFeatures,normalizedLaguerre_star] using normalizedLaguerre_pair_integrable α i.val j.val

theorem laguerreFeatures_orthonormal (α : ℕ) (i j : Fin N) :
    (∫ x,laguerreFeatures α N i x*star (laguerreFeatures α N j x) ∂gammaBase α)=if i=j then 1 else 0 := by
  simpa only [laguerreFeatures,normalizedLaguerre_star,Fin.ext_iff] using normalizedLaguerre_orthonormal α i.val j.val

theorem continuous_laguerreFeatures (α : ℕ) (i : Fin N) : Continuous (laguerreFeatures α N i) := by
  unfold laguerreFeatures normalizedLaguerre
  exact (normalizedLaguerrePolynomial α i.val).continuous.comp Complex.continuous_ofReal

theorem laguerreFeatures_measurable (α : ℕ) (i : Fin N) : Measurable (laguerreFeatures α N i) :=
  (continuous_laguerreFeatures α i).measurable

theorem laguerreFeatures_det (α : ℕ) (x : Fin N→ℝ) :
    (features (laguerreFeatures α N) x).det=
      (Matrix.vandermonde (fun i=>(x i:ℂ))).det*
        ∏ j : Fin N,(Real.sqrt (laguerreNormReal α j.val):ℂ)⁻¹ := by
  let H : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j=>(laguerrePoly ℂ α j.val).eval (x i:ℂ)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j=>(Real.sqrt (laguerreNormReal α j.val):ℂ)⁻¹
  have he : features (laguerreFeatures α N) x=H*D := by
    ext i j
    simp [features,laguerreFeatures,normalizedLaguerre,normalizedLaguerrePolynomial,H,D,Matrix.mul_diagonal,mul_comm]
  rw [he,Matrix.det_mul,Matrix.det_diagonal]
  change (Matrix.of fun i j=>(laguerrePoly ℂ α j.val).eval (x i:ℂ)).det * _ = _
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i : Fin N=>(x i:ℂ))
    (fun j=>laguerrePoly ℂ α j.val) (fun j=>(laguerrePoly_monic α j.val).natDegree_eq)
    (fun j=>(laguerrePoly_monic α j.val).monic)]

theorem laguerreCorrelation_full (α : ℕ) (x : Fin N→ℝ) :
    laguerreCorrelation α N x=(vandermondeWeight x:ℂ)/(∏ j : Fin N,laguerreNorm α j.val) := by
  have hs : (features (laguerreFeatures α N) x)ᴴ=(features (laguerreFeatures α N) x)ᵀ := by
    ext i j
    exact normalizedLaguerre_star α i.val (x j)
  change correlationDeterminant (featureKernel (laguerreFeatures α N)) x=_
  rw [correlationDeterminant,featureKernel_gram,
    Matrix.det_mul,hs,Matrix.det_transpose,← pow_two,laguerreFeatures_det,mul_pow,← vandermondeWeight_complex]
  have hn (j : Fin N) : ((Real.sqrt (laguerreNormReal α j.val):ℂ)⁻¹)^2=(laguerreNorm α j.val)⁻¹ := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (laguerreNormReal_pos _ _).le,laguerreNorm_ofReal]
  rw [← Finset.prod_pow]
  simp_rw [hn]
  rw [Finset.prod_inv_distrib,div_eq_mul_inv]

/-- The exact native complex Wishart spectral probability is the
finite orthogonal-projection Laguerre law. -/
theorem laguerreEigenvalueLaw_eq_projection (α N : ℕ) [NeZero N] :
    laguerreEigenvalueLaw α N=law (gammaBase α) (laguerreFeatures α N) := by
  rw [laguerreEigenvalueLaw,law]
  congr 1
  funext x
  congr 1
  apply Complex.ofReal_injective
  change ((vandermondeWeight x/laguerreNormalizer α N:ℝ):ℂ)=
    (((laguerreCorrelation α N x).re/N.factorial:ℝ):ℂ)
  have he : ((laguerreCorrelation α N x).re:ℂ)=laguerreCorrelation α N x := featureDet_coe_re (laguerreFeatures α N) x
  rw [Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_natCast,
    he,laguerreCorrelation_full,laguerreNormalizer]
  simp only [laguerreNorm,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_div,Complex.ofReal_natCast]
  ring
theorem laguerreKernel_reproduce (α : ℕ) (x y : ℝ) :
    (∫ z,laguerreKernel α N x z*laguerreKernel α N z y ∂gammaBase α)=laguerreKernel α N x y :=
  featureKernel_reproduce (laguerreFeatures α N) (laguerreFeatures_pair_integrable α)
    (laguerreFeatures_orthonormal α) x y

theorem laguerreCorrelation_nonneg (α : ℕ) (x : Fin k→ℝ) : 0≤laguerreCorrelation α N x :=
  featureDet_nonneg (laguerreFeatures α N) x

theorem laguerreCorrelation_zero_of_rank_lt (α : ℕ) (h : N<k) (x : Fin k→ℝ) :
    laguerreCorrelation α N x=0 :=
  featureDet_zero_of_rank_lt (laguerreFeatures α N) h x

end TruthMines.Core.Probability.GaussianSpectral
