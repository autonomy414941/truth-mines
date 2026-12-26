/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartCharacteristic
public import TruthMines.Core.Probability.FreeProbability.WishartEigenvalueProbability
public import TruthMines.Core.Probability.FreeProbability.GUEOrbitalLaw

/-! # The genuine finite complex Wishart matrix and eigenvalue laws -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped BigOperators NNReal ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

def standardWishartLaw (N M : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  Measure.map (standardWishart N M) (iidComplexGaussian (Fin N×Fin M))

def laguerreOrbitalLaw (α N : ℕ) [NeZero N] : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  Measure.map (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2) ((laguerreEigenvalueLaw α N).prod (unHaar N))

theorem standardWishartLaw_probability (N M : ℕ) : IsProbabilityMeasure (standardWishartLaw N M) := by
  unfold standardWishartLaw
  infer_instance

theorem laguerreOrbitalLaw_probability (α N : ℕ) [NeZero N] : IsProbabilityMeasure (laguerreOrbitalLaw α N) := by
  haveI := laguerreEigenvalueLaw_probability α N
  unfold laguerreOrbitalLaw
  infer_instance

theorem standardWishartLaw_character (N M : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (∫ H,Complex.exp (((A*H).trace.re:ℂ)*Complex.I) ∂standardWishartLaw N M)=
      ∏ i : Fin N,wishartTilt ((hermitianPart_isHermitian A).eigenvalues i)^M := by
  let B := hermitianPart A
  have hB : B.IsHermitian := hermitianPart_isHermitian A
  rw [standardWishartLaw,integral_map (continuous_standardWishart N M).measurable.aemeasurable (by fun_prop)]
  have he (z : Fin N×Fin M→ℂ) :
      Complex.exp (((A*standardWishart N M z).trace.re:ℂ)*I)=
        Complex.exp (I*(B*standardWishart N M z).trace) := by
    rw [← trace_re_hermitianPart A _ (standardWishart_hermitian N M z),mul_comm]
    congr 2
    apply Complex.ext <;> simp [B,orbitalTrace_hermitian_im _ _ hB (standardWishart_hermitian N M z)]
  simp_rw [he]
  exact standardWishart_character N M B hB

theorem laguerreOrbitalLaw_character (α N : ℕ) [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) :
    (∫ H,Complex.exp (((A*H).trace.re:ℂ)*Complex.I) ∂laguerreOrbitalLaw α N)=
      ∏ i : Fin N,wishartTilt ((hermitianPart_isHermitian A).eigenvalues i)^(α+N) := by
  haveI := laguerreEigenvalueLaw_probability α N
  rw [laguerreOrbitalLaw,spectralOrbitalLaw_character N (laguerreEigenvalueLaw α N) A,
    integral_laguerreEigenvalueLaw]
  change (laguerreNormalizer α N:ℂ)⁻¹ * wishartOrbitalIntegral α N (hermitianPart_isHermitian A).eigenvalues=_
  rw [wishartOrbitalIntegral_eq,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (laguerreNormalizer_pos α N).ne'),one_mul]

/-- Exact equality of full matrix probability measures for the
complex rectangular Wishart ensemble with dimensions N by N+α. -/
theorem standardWishart_orbital_law (α N : ℕ) [NeZero N] :
    standardWishartLaw N (α+N)=laguerreOrbitalLaw α N := by
  haveI := standardWishartLaw_probability N (α+N)
  haveI := laguerreOrbitalLaw_probability α N
  apply matrixLaw_ext_character N
  intro A
  rw [standardWishartLaw_character,laguerreOrbitalLaw_character]

/-- The exact full matrix probability for any M≥N>0. -/
theorem standardWishartLaw_of_le (N M : ℕ) [NeZero N] (h : N≤M) :
    standardWishartLaw N M=laguerreOrbitalLaw (M-N) N := by
  simpa only [Nat.sub_add_cancel h] using standardWishart_orbital_law (M-N) N

/-- The symmetric density is the actual complete unordered spectrum,
using the faithful characteristic-polynomial encoding. -/
theorem standardWishartLaw_spectral_law (N M : ℕ) [NeZero N] (h : N≤M) :
    Measure.map spectralValues (standardWishartLaw N M)=
      Measure.map eigenvalueValues (laguerreEigenvalueLaw (M-N) N) := by
  haveI := laguerreEigenvalueLaw_probability (M-N) N
  rw [standardWishartLaw_of_le N M h,laguerreOrbitalLaw,
    Measure.map_map (continuous_spectralValues N).measurable (continuous_orbitalDiagonal N).measurable]
  have he : spectralValues ∘ (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2)=
      eigenvalueValues ∘ Prod.fst := funext fun p=>orbitalDiagonal_spectralValues p.1 p.2
  rw [he,← Measure.map_map (continuous_eigenvalueValues N).measurable measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]

def wishartMatrixLaw (N M : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  Measure.map (wishartMatrix N M) (iidComplexGaussian (Fin N×Fin M))

/-- The existing 1/N normalization, for every rectangular dimension. -/
theorem wishartMatrixLaw_scale (N M : ℕ) :
    wishartMatrixLaw N M=Measure.map (fun H : Matrix (Fin N) (Fin N) ℂ=>(N:ℂ)⁻¹ • H) (standardWishartLaw N M) := by
  rw [wishartMatrixLaw,standardWishartLaw,Measure.map_map (by fun_prop) (continuous_standardWishart N M).measurable]
  rfl

/-- The exact orbital law for the existing normalized matrix, at
every full-rank rectangular size. -/
theorem wishartMatrixLaw_orbital_law (N M : ℕ) [NeZero N] (h : N≤M) :
    wishartMatrixLaw N M=Measure.map (fun p : (Fin N→ℝ)×UN N=>(N:ℂ)⁻¹ • orbitalDiagonal p.1 p.2)
      ((laguerreEigenvalueLaw (M-N) N).prod (unHaar N)) := by
  rw [wishartMatrixLaw_scale,standardWishartLaw_of_le N M h,laguerreOrbitalLaw,
    Measure.map_map (by fun_prop) (continuous_orbitalDiagonal N).measurable]
  rfl

end TruthMines.Core.Probability.GaussianSpectral
