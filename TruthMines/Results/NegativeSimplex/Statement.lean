module

public import TruthMines.Results.Quantization.Statement
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Statements for uniform relative approximation of the negative Standard Simplex Conjecture

Isaksson and Mossel, Conjecture 1.4(ii), asks if the regular simplex minimizes
same-label probability under negative Gaussian correlation. The claims below
establish a uniform multiplicative approximation across all alphabet sizes
`q ≥ 3`, all finite positive dimensions, and all correlations `0 ≤ t ≤ 1/107`.
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.NegativeSimplex

/-- Second component of a standard Gaussian pair with correlation `r`. -/
def second {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (p : E × E) : E :=
  r • p.1 + √(1 - r ^ 2) • p.2

/-- Integrating with two independent standard Gaussians forms a pair with correlation `r`. -/
def cross {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (r : ℝ) (f g : E → ℝ) :=
  ∫ p : E × E, f p.1 * g (second r p) ∂(stdGaussian E).prod (stdGaussian E)

structure Cell {E : Type*} [MeasurableSpace E] (f : E → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1

/-- Includes randomized labels, with no constraint on the label frequencies. -/
structure Partition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    {ι : Type*} [Fintype ι] (A : ι → E → ℝ) : Prop where
  cell : ∀ i, Cell (A i)
  total : ∀ᵐ x ∂stdGaussian E, ∑ i, A i x = 1

/-- Same-label probability for two standard Gaussian observations with correlation `r`. -/
def agreement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    {ι : Type*} [Fintype ι] (r : ℝ) (A : ι → E → ℝ) :=
  ∑ i, cross r (A i) (A i)

/-- Effective correlation rate `t / (1 - t)`. -/
def rate (t : ℝ) := t / (1 - t)

/-- Squared radius of the optimal Gaussian quantizer with one label per vertex. -/
def radiusSq (ι : Type*) [Fintype ι] [Nonempty ι] :=
  Quantization.price ι ^ 2 / Quantization.shape ι

/-- Largest coordinate among independent scores. -/
def top {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) :=
  Quantization.peak (fun i => x i)

/-- The regular simplex cones, ignoring their null common boundaries. -/
def simplex {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  if top x = x i then 1 else 0

/-- The lower side of the uniform relative estimate for every measurable partition. -/
def Claim.uniform_lower.{u, v} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [Nontrivial ι]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {A : ι → E → ℝ}, Partition A →
    3 ≤ (Fintype.card ι : ℝ) → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 107 →
    exp (-rate t * radiusSq ι - 9000 * t ^ 2) ≤ (Fintype.card ι : ℝ) * agreement (-t) A

/-- The upper side of the estimate at the regular simplex. -/
def Claim.uniform_upper.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [Nontrivial ι],
    3 ≤ (Fintype.card ι : ℝ) → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 107 →
    (Fintype.card ι : ℝ) * agreement (-t) (simplex (ι := ι)) ≤
      exp (-rate t * radiusSq ι + 9000 * t ^ 2)

/-- At correlation `-t` the simplex is optimal up to a factor `exp(18000 t²)`,
uniformly over all alphabet sizes and all finite positive dimensions.
The competing Gaussian labeling may be randomized and need not be balanced.
See Isaksson and Mossel, Conjecture 1.4(ii). -/
def Claim.negative_simplex.{u, v} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [Nontrivial ι]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {A : ι → E → ℝ}, Partition A →
    3 ≤ (Fintype.card ι : ℝ) → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 107 →
    agreement (-t) (simplex (ι := ι)) ≤ exp (18000 * t ^ 2) * agreement (-t) A

end TruthMines.Results.NegativeSimplex
