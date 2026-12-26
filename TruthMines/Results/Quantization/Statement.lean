module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Statements for Tarpey's Gaussian simplex conjecture

For N labels and dimension at least N − 1 the centered regular simplex,
scaled to the optimal radius, minimizes mean squared error for standard
Gaussian quantization. The lower bound applies to arbitrary codebooks,
even with coincident centers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

/-- Maximum coordinate of a finite real-valued array. -/
def peak {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty y

/-- Simplex variance-reduction factor `1 - 1 / |ι|`. -/
def shape (ι : Type*) [Fintype ι] : ℝ :=
  1 - (Fintype.card ι : ℝ)⁻¹

/-- Expected maximum of independent standard normal variables. -/
def price (ι : Type*) [Fintype ι] [Nonempty ι] :=
  ∫ x : EuclideanSpace ℝ ι, peak (fun i => x i) ∂stdGaussian (EuclideanSpace ℝ ι)

/-- Optimal radius scaling factor for the centered regular simplex quantizer. -/
def radiusFactor (ι : Type*) [Fintype ι] [Nonempty ι] :=
  price ι / shape ι

/-- Mean squared distance to the nearest point of the codebook. -/
def distortion {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (c : ι → E) : ℝ :=
  ∫ x, Finset.univ.inf' Finset.univ_nonempty (fun i => ‖x - c i‖ ^ 2) ∂stdGaussian E

/-- Universal lower bound on standard Gaussian quantization distortion for
arbitrary codebooks in every finite dimension. -/
def Claim.distortion_bound.{u, v} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [Nontrivial ι]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : ι → E),
    (Module.finrank ℝ E : ℝ) - price ι ^ 2 / shape ι ≤ distortion c

/-- The minimum is attained, and every centered regular simplex with the
stated edge length attains it. The comparison ranges over all N-tuples. -/
def Claim.tarpey.{u, v} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [Nontrivial ι]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    Fintype.card ι ≤ Module.finrank ℝ E + 1 →
    0 < radiusFactor ι ∧
    (∃ c : ι → E, (∑ i, c i = 0) ∧
      ∀ i j, i ≠ j → ‖c i - c j‖ ^ 2 = 2 * radiusFactor ι ^ 2) ∧
    ∀ c : ι → E, (∑ i, c i = 0) →
      (∀ i j, i ≠ j → ‖c i - c j‖ ^ 2 = 2 * radiusFactor ι ^ 2) →
      distortion c = (Module.finrank ℝ E : ℝ) - price ι ^ 2 / shape ι ∧
      ∀ b : ι → E, distortion c ≤ distortion b

end TruthMines.Results.Quantization
