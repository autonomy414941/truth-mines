/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GaussianQuadraticCharacter
public import TruthMines.Core.Probability.FreeProbability.WishartMatrix
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-! # Exact matrix characteristic of the native complex Wishart family -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Complex Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.MeasureTheory.GaugeTheory

/-- The unscaled covariance XX* of the existing independent complex
Gaussian rectangular coordinates. -/
def standardWishart (N M : ℕ) (z : Fin N×Fin M→ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  rectangularMatrix N M z*(rectangularMatrix N M z)ᴴ

theorem standardWishart_hermitian (N M : ℕ) (z : Fin N×Fin M→ℂ) : (standardWishart N M z).IsHermitian := by
  unfold standardWishart Matrix.IsHermitian
  simp [Matrix.conjTranspose_mul]

theorem continuous_standardWishart (N M : ℕ) : Continuous (standardWishart N M) := by
  unfold standardWishart rectangularMatrix
  fun_prop

theorem wishartMatrix_standardWishart (N M : ℕ) (z : Fin N×Fin M→ℂ) :
    wishartMatrix N M z=(N:ℂ)⁻¹ • standardWishart N M z := rfl

def wishartColumns (N M : ℕ) (z : Fin N×Fin M→ℂ) : Fin M→Fin N→ℂ := fun j i=>z (i,j)

theorem columns_measurePreserving (N M : ℕ) :
    MeasurePreserving (wishartColumns N M) (iidComplexGaussian (Fin N×Fin M))
      (Measure.pi (fun _ : Fin M=>iidComplexGaussian (Fin N))) := by
  letI : IsProbabilityMeasure (cGaussian 1) := cGaussian_probability zero_lt_one
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin M×Fin N=>ℂ) (Equiv.prodComm (Fin N) (Fin M))
  let e' := MeasurableEquiv.curry (Fin M) (Fin N) ℂ
  have he := measurePreserving_piCongrLeft (fun _ : Fin M×Fin N=>cGaussian 1) (Equiv.prodComm (Fin N) (Fin M))
  have he' := measurePreserving_curry_pi (fun _ : Fin M×Fin N=>cGaussian 1)
  have h : wishartColumns N M=e'∘e := by
    funext z j i
    change z (i,j)=e z (j,i)
    symm
    exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin M×Fin N=>ℂ)
      (Equiv.prodComm (Fin N) (Fin M)) z (i,j)
  rw [h]
  exact he'.comp he

theorem standardWishart_trace (N M : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (z : Fin N×Fin M→ℂ) :
    (A*standardWishart N M z).trace=∑ j : Fin M,star (wishartColumns N M z j)⬝ᵥA *ᵥ(wishartColumns N M z j) := by
  rw [standardWishart,← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp [Matrix.trace,Matrix.mul_apply,rectangularMatrix,wishartColumns,dotProduct,Matrix.mulVec,
    Pi.star_apply,Matrix.conjTranspose_apply]

/-- The ordinary Hermitian trace characteristic for the actual
unnormalized complex rectangular Wishart matrix, at every size. -/
theorem standardWishart_character (N M : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    (∫ z,Complex.exp (I*(A*standardWishart N M z).trace) ∂iidComplexGaussian (Fin N×Fin M))=
      ∏ i : Fin N,(1-(hA.eigenvalues i:ℂ)*I)⁻¹^M := by
  let f : (Fin N→ℂ)→ℂ := fun z=>Complex.exp (I*(star z⬝ᵥA *ᵥz))
  have hF : Continuous f := by unfold f Matrix.mulVec dotProduct; fun_prop
  have hf : Continuous (fun p : Fin M→Fin N→ℂ=>∏ j,f (p j)) := by fun_prop
  calc
    _ = ∫ p : Fin M→Fin N→ℂ,∏ j,f (p j)
      ∂Measure.map (wishartColumns N M) (iidComplexGaussian (Fin N×Fin M)) := by
      rw [integral_map (columns_measurePreserving N M).measurable.aemeasurable hf.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with z
      rw [standardWishart_trace,mul_sum,Complex.exp_sum]
    _ = _ := by
      rw [(columns_measurePreserving N M).map_eq,integral_fintype_prod_eq_prod (fun _ : Fin M=>f)]
      simp_rw [f,hermitianQuadratic A hA,prod_const,card_univ,Fintype.card_fin,← Finset.prod_pow]

end TruthMines.Core.Probability.GaussianSpectral
