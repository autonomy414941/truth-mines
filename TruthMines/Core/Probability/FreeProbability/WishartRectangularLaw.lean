/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartOrbitalLaw
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Rectangular Wishart spectra, including all zero eigenvalues -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

theorem cGaussian_conj (v : ℝ) :
    MeasurePreserving (star : ℂ→ℂ) (cGaussian v) (cGaussian v) := by
  let f : ℂ→ℝ≥0∞ := fun z=>ENNReal.ofReal (gaussianDensity v z)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (continuous_gaussianDensity v).measurable
  have he : MeasurePreserving (star : ℂ→ℂ) volume volume := Complex.conjLIE.measurePreserving
  refine ⟨he.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply he.measurable hs,cGaussian,
    withDensity_apply _ (he.measurable hs),withDensity_apply _ hs]
  change (∫⁻ z in star ⁻¹' s,f z) = ∫⁻ z in s,f z
  have h : (fun z : ℂ=>f z)=(fun z=>f (star z)) := by
    funext z
    simp [f,gaussianDensity,Complex.star_def]
  calc
    _ = ∫⁻ z in star ⁻¹' s,f (star z) := by rw [← h]
    _ = _ := he.setLIntegral_comp_preimage hs hf

def adjointWishartCoords (N M : ℕ) (z : Fin N×Fin M→ℂ) : Fin M×Fin N→ℂ :=
  fun p=>star (z (p.2,p.1))

theorem adjointWishartCoords_measurePreserving (N M : ℕ) :
    MeasurePreserving (adjointWishartCoords N M) (iidComplexGaussian (Fin N×Fin M))
      (iidComplexGaussian (Fin M×Fin N)) := by
  letI : IsProbabilityMeasure (cGaussian 1) := cGaussian_probability zero_lt_one
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin M×Fin N=>ℂ) (Equiv.prodComm (Fin N) (Fin M))
  have he := measurePreserving_piCongrLeft (fun _ : Fin M×Fin N=>cGaussian 1) (Equiv.prodComm (Fin N) (Fin M))
  have hσ := measurePreserving_pi (fun _ : Fin M×Fin N=>cGaussian 1)
    (fun _=>cGaussian 1) (fun _=>cGaussian_conj 1)
  have h : adjointWishartCoords N M=(fun z : Fin M×Fin N→ℂ=>fun p=>star (z p))∘e := by
    funext z p
    change star (z (p.2,p.1))=star (e z p)
    rfl
  rw [h]
  exact hσ.comp he

theorem rectangularMatrix_adjointCoords (N M : ℕ) (z : Fin N×Fin M→ℂ) :
    rectangularMatrix M N (adjointWishartCoords N M z)=(rectangularMatrix N M z)ᴴ := rfl

/-- The exact extra zero factor for a genuinely short rectangular
Gaussian matrix, before any probability transformation. -/
theorem standardWishart_charpoly_of_short (N M : ℕ) (h : M≤N) (z : Fin N×Fin M→ℂ) :
    (standardWishart N M z).charpoly=Polynomial.X^(N-M)*
      (standardWishart M N (adjointWishartCoords N M z)).charpoly := by
  simp only [standardWishart,rectangularMatrix_adjointCoords,Matrix.conjTranspose_conjTranspose]
  simpa only [Fintype.card_fin] using Matrix.charpoly_mul_comm_of_le
    (rectangularMatrix N M z) (rectangularMatrix N M z)ᴴ (by simpa using h)

def paddedSpectralValues (N M : ℕ) (B : Matrix (Fin M) (Fin M) ℂ) : Fin (N+1)→ℂ :=
  fun i=>(i.val:ℂ)^(N-M)*(Matrix.scalar _ (i.val:ℂ)-B).det

def paddedEigenvalueValues (N M : ℕ) (x : Fin M→ℝ) : Fin (N+1)→ℂ :=
  fun i=>(i.val:ℂ)^(N-M)*∏ j : Fin M,((i.val:ℂ)-(x j:ℂ))

theorem continuous_paddedSpectralValues (N M : ℕ) : Continuous (paddedSpectralValues N M) := by
  apply continuous_pi
  intro i
  exact continuous_const.mul (continuous_const.sub continuous_id).matrix_det

theorem continuous_paddedEigenvalueValues (N M : ℕ) : Continuous (paddedEigenvalueValues N M) := by
  unfold paddedEigenvalueValues
  fun_prop

theorem standardWishart_spectralValues_of_short (N M : ℕ) (h : M≤N) (z : Fin N×Fin M→ℂ) :
    spectralValues (standardWishart N M z)=paddedSpectralValues N M
      (standardWishart M N (adjointWishartCoords N M z)) := by
  funext i
  simp only [spectralValues,paddedSpectralValues,← Matrix.eval_charpoly,standardWishart_charpoly_of_short N M h,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]

theorem orbitalDiagonal_paddedSpectralValues (N M : ℕ) (x : Fin M→ℝ) (u : UN M) :
    paddedSpectralValues N M (orbitalDiagonal x u)=paddedEigenvalueValues N M x := by
  funext i
  rw [paddedSpectralValues,paddedEigenvalueValues,← Matrix.eval_charpoly,orbitalDiagonal_charpoly]
  simp [Polynomial.eval_prod]

/-- Exact joint spectrum of the short complex Wishart ensemble:
N−M deterministic zeros and M positive Laguerre eigenvalues with
shape excess N−M, including N=M. -/
theorem standardWishartLaw_spectral_law_short (N M : ℕ) [NeZero M] (h : M≤N) :
    Measure.map spectralValues (standardWishartLaw N M)=
      Measure.map (paddedEigenvalueValues N M) (laguerreEigenvalueLaw (N-M) M) := by
  haveI := laguerreEigenvalueLaw_probability (N-M) M
  rw [standardWishartLaw,Measure.map_map (continuous_spectralValues N).measurable (continuous_standardWishart N M).measurable]
  have he : spectralValues ∘ standardWishart N M=paddedSpectralValues N M ∘
      (standardWishart M N ∘ adjointWishartCoords N M) :=
    funext (standardWishart_spectralValues_of_short N M h)
  rw [he,← Measure.map_map (continuous_paddedSpectralValues N M).measurable
    ((continuous_standardWishart M N).measurable.comp (adjointWishartCoords_measurePreserving N M).measurable),
    ← Measure.map_map (continuous_standardWishart M N).measurable (adjointWishartCoords_measurePreserving N M).measurable,
    (adjointWishartCoords_measurePreserving N M).map_eq]
  change Measure.map (paddedSpectralValues N M) (standardWishartLaw M N)=_
  rw [standardWishartLaw_of_le M N h,laguerreOrbitalLaw,Measure.map_map
    (continuous_paddedSpectralValues N M).measurable (continuous_orbitalDiagonal M).measurable]
  have hmap : paddedSpectralValues N M ∘ (fun p : (Fin M→ℝ)×UN M=>orbitalDiagonal p.1 p.2)=
      paddedEigenvalueValues N M ∘ Prod.fst := funext (fun p=>orbitalDiagonal_paddedSpectralValues N M p.1 p.2)
  rw [hmap,← Measure.map_map (continuous_paddedEigenvalueValues N M).measurable measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]

/-- All-zero-column degeneracy; the matrix law is a Dirac mass. -/
theorem standardWishartLaw_zero_columns (N : ℕ) :
    standardWishartLaw N 0=Measure.dirac 0 := by
  have he : standardWishart N 0 = (fun _=>0) := by
    funext z
    ext i j
    simp [standardWishart,Matrix.mul_apply]
  rw [standardWishartLaw,he,Measure.map_const,measure_univ,one_smul]

end TruthMines.Core.Probability.GaussianSpectral
