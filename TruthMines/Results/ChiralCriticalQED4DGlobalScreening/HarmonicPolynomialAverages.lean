/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicGaussianLimit
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian regularization and normalized harmonic angle averages

The ordinary group algebra of the integer frequency lattice
evaluates as finite Fourier polynomials. Each angle character
has integral zero unless its complete integer frequency is zero.
The exact Gaussian regularization limit is consequently the
original normalized product angle average.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {ι : Type*} [Fintype ι]

/-- Uniform probability on the literal angle interval. -/
def fullAngleMeasure : Measure ℝ :=
  ENNReal.ofReal ((2*Real.pi)⁻¹) • volume.restrict (Set.Ico 0 (2*Real.pi))

instance fullAngleMeasure_isProbability : IsProbabilityMeasure fullAngleMeasure := by
  refine ⟨?_⟩
  rw [fullAngleMeasure,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,Real.volume_Ico,sub_zero,smul_eq_mul,← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
  rw [inv_mul_cancel₀ (by positivity : 2*Real.pi≠0),ENNReal.ofReal_one]

theorem fullAngleMeasure_integral_harmonic (n : ℤ) :
    (∫ θ, harmonicCharacter θ n ∂fullAngleMeasure) = if n=0 then 1 else 0 := by
  rw [fullAngleMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi),
    Complex.real_smul,Complex.ofReal_inv]
  exact normalized_harmonic_integral n

/-- Product angular measure and its actual integer characters. -/
def fullAngleProduct (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ fullAngleMeasure

instance fullAngleProduct_isProbability : IsProbabilityMeasure (fullAngleProduct ι) := by
  unfold fullAngleProduct
  infer_instance

theorem fullAngleProduct_integral_character (m : ι → ℤ) :
    (∫ x, boundaryCharacter (fun i ↦ (m i : ℝ)) x ∂fullAngleProduct ι) =
      if m=0 then 1 else 0 := by
  classical
  have he (x : ι → ℝ) : boundaryCharacter (fun i ↦ (m i : ℝ)) x =
      ∏ i, harmonicCharacter (x i) (m i) := by
    unfold boundaryCharacter harmonicCharacter
    push_cast
    rw [Finset.sum_mul,Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg Complex.exp (by ring)
  simp_rw [he,fullAngleProduct,integral_fintype_prod_eq_prod
    (f := fun i x ↦ harmonicCharacter x (m i)),fullAngleMeasure_integral_harmonic]
  by_cases h : m=0
  · simp [h]
  · have hi : ∃ i, m i≠0 := by
      by_contra! hh
      apply h
      funext i
      exact hh i
    obtain ⟨i,hi⟩ := hi
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Character homomorphism on the actual frequency lattice. -/
def harmonicFrequencyHom : Multiplicative (ι → ℤ) →* ((ι → ℝ) → ℂ) where
  toFun m := boundaryCharacter (fun i ↦ (m.toAdd i : ℝ))
  map_one' := by funext x; simp [boundaryCharacter]
  map_mul' m n := by
    funext x
    unfold boundaryCharacter
    simp only [Pi.mul_apply]
    rw [← Complex.exp_add]
    congr 1
    change (((∑ i, ((m.toAdd+n.toAdd) i : ℝ)*x i : ℝ) : ℂ)*Complex.I) =
      ((∑ i, (m.toAdd i : ℝ)*x i : ℝ) : ℂ)*Complex.I+
        ((∑ i, (n.toAdd i : ℝ)*x i : ℝ) : ℂ)*Complex.I
    simp only [Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib,Complex.ofReal_add]

/-- Evaluation of the ordinary additive monoid algebra. -/
def harmonicPolynomialEval :
    AddMonoidAlgebra ℂ (ι → ℤ) →ₐ[ℂ] ((ι → ℝ) → ℂ) :=
  AddMonoidAlgebra.lift ℂ ((ι → ℝ) → ℂ) (ι → ℤ) harmonicFrequencyHom

def harmonicPolynomialSpace : Subalgebra ℂ ((ι → ℝ) → ℂ) :=
  (harmonicPolynomialEval (ι := ι)).range

theorem harmonicPolynomial_constant (c : ℂ) :
    (fun _ : ι → ℝ ↦ c) ∈ harmonicPolynomialSpace (ι := ι) :=
  (harmonicPolynomialSpace (ι := ι)).algebraMap_mem c

theorem harmonicPolynomial_character (m : ι → ℤ) :
    boundaryCharacter (fun i ↦ (m i : ℝ)) ∈ harmonicPolynomialSpace (ι := ι) := by
  refine ⟨AddMonoidAlgebra.single m 1,?_⟩
  change harmonicPolynomialEval (AddMonoidAlgebra.single m 1) = _
  rw [harmonicPolynomialEval, AddMonoidAlgebra.lift_single]
  rw [one_smul]
  rfl

theorem harmonicPolynomialEval_apply (p : AddMonoidAlgebra ℂ (ι → ℤ)) (x : ι → ℝ) :
    harmonicPolynomialEval p x =
      ∑ m ∈ p.coeff.support, p.coeff m*boundaryCharacter (fun i ↦ (m i : ℝ)) x := by
  classical
  rw [harmonicPolynomialEval,AddMonoidAlgebra.lift_apply]
  unfold Finsupp.sum
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rfl

/-- For a true finite Fourier polynomial, the normalized spreading
Gaussian limit is its normalized compact angular average. -/
theorem harmonicPolynomial_gaussian_tendsto (a : ι → ℝ) (ha : ∀ i, 0<a i)
    (f : (ι → ℝ) → ℂ) (hf : f ∈ harmonicPolynomialSpace (ι := ι)) :
    Tendsto (fun n ↦ ∫ x, f x ∂spreadingModeMeasure a n) atTop
      (𝓝 (∫ x, f x ∂fullAngleProduct ι)) := by
  classical
  obtain ⟨p,rfl⟩ := hf
  change Tendsto (fun n ↦ ∫ x, harmonicPolynomialEval p x ∂spreadingModeMeasure a n) atTop
    (𝓝 (∫ x, harmonicPolynomialEval p x ∂fullAngleProduct ι))
  have he : (∫ x, harmonicPolynomialEval p x ∂fullAngleProduct ι) =
      ∑ m ∈ p.coeff.support, p.coeff m * (if m=0 then 1 else 0) := by
    simp_rw [harmonicPolynomialEval_apply]
    rw [integral_finsetSum _]
    · simp_rw [integral_const_mul,fullAngleProduct_integral_character]
    · intro m _
      have hc : Continuous (fun x : ι → ℝ ↦ p.coeff m*boundaryCharacter (fun i ↦ (m i : ℝ)) x) := by
        unfold boundaryCharacter
        fun_prop
      refine Integrable.of_bound hc.aestronglyMeasurable ‖p.coeff m‖ ?_
      exact Filter.Eventually.of_forall fun x ↦ by rw [norm_mul,boundaryCharacter_norm,mul_one]
  rw [he]
  simp_rw [harmonicPolynomialEval_apply]
  exact spreadingMode_finiteFourier_tendsto a ha p.coeff.support p.coeff id

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
