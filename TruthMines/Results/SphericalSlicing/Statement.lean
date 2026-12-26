module

public import TruthMines.Results.PhaseOverlap.Statement
public import TruthMines.Results.ReciprocalIsotropy.Statement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Statement: Sharp inverse stability for spherical sliced transport

Specification for `stabilityCost_pos`, `inverse`, `sliced_eq_zero`, and `optimal`.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

open TruthMines.PhaseOverlap.Frame TruthMines.ReciprocalIsotropy

section TransportDefs

def gap {A : Type*} [MeasurableSpace A] (μ ν : Measure A) (f : A → ℝ) :=
  (∫ x, f x ∂μ) - ∫ x, f x ∂ν

abbrev Tests (E : Type*) [NormedAddCommGroup E] :=
  {f : C(E, ℝ) // f 0 = 0 ∧ LipschitzWith 1 f}

/-- Dual W₁ between the two laws of `X`, with the norm metric. -/
def transport {E : Type*} [NormedAddCommGroup E] {A : Type*} [MeasurableSpace A]
    (μ ν : Measure A) (X : A → E) :=
  ⨆ f : Tests E, |gap μ ν (fun x => f.val (X x))|

section SphereDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

def raw (p : E × E) (x : E) : ℂ := (⟪x,p.1⟫ : ℂ) + (⟪x,p.2⟫ : ℂ) * Complex.I

def slice (p : E × E) (x : S) : ℂ := NormedSpace.normalize (raw p x)

variable [MeasurableSpace E]

/-- The one-Wasserstein distance for ambient Euclidean chord cost. -/
def chord (μ ν : Measure (S)) := transport μ ν (fun x => (x : E))

def sliceDist (μ ν : Measure (S)) (p : E × E) := transport μ ν (slice p)

variable [FiniteDimensional ℝ E] [BorelSpace E]

def sliced (μ ν : Measure (S)) := ∫ p, sliceDist μ ν p ∂law E

end SphereDefs

end TransportDefs

section StabilityConstants

def weight (k j : ℕ) (u t : ℝ) :=
  exp (-((j:ℝ) + 1 + u ^ 2) * t ^ 2) * (1 - exp (-t^2)) ^ k

def profile (k j : ℕ) (u : ℝ) := (∫ t, weight k j u t) / √π

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

def mass (n : ℕ) (ε : ℝ) :=
  ∫ w : Model n, profile n 0 (‖w‖/ε) ∂stdGaussian _

def tailConst (n : ℕ) :=
  (∫ w : Model n, ‖w‖ * profile n 0 ‖w‖) / ∫ w : Model n, bell w

def axialWeight (c : ℝ) := c ^ 2 / (1 + c ^ 2)

def axial := ∫ c, axialWeight c ∂gaussianReal 0 1

def expense : ℕ → ℕ → ℝ
  | 0, j => 5 * ((j:ℝ) + 2)
  | k+1, j => expense k j + expense k (j+1)

def moment := ∫ t, |t| ∂gaussianReal 0 1

def signCost := 2 + 4 * moment

def arcCost := 1 + 2 * (2 * signCost)

def meanRadius (n : ℕ) := J (n+1) / J n

def inverseMoment (n : ℕ) := J (n-2) / J n

def loss (n : ℕ) :=
  (expense n 0 + 14 * moment^2 * tailConst n) / (moment * axial * mass n 1)

def scaleCost (n : ℕ) := 1 + loss n * (moment + meanRadius n) / moment

def stabilityCost (n : ℕ) := (2 * scaleCost n)^n * (inverseMoment n * arcCost)

end StabilityConstants

end TruthMines.SphericalSlicing

namespace TruthMines.Results.SphericalSlicing

open Metric MeasureTheory TruthMines.SphericalSlicing

def Claim.stabilityCost_pos : Prop :=
  ∀ (n : ℕ), 0 < stabilityCost n

def Claim.inverse.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ}, Module.finrank ℝ E = n+1 → 2 ≤ n →
    chord μ ν ^ n ≤ stabilityCost n * sliced μ ν

def Claim.sliced_eq_zero.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ}, Module.finrank ℝ E = n+1 → 2 ≤ n →
    (sliced μ ν = 0 ↔ μ = ν)

def Claim.optimal.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ}, Module.finrank ℝ E = n+1 → 2 ≤ n →
    ∀ {q : ℝ}, 1 < (n:ℝ)*q → ∀ (K : ℝ),
    ∃ μ ν : Measure (sphere (0 : E) 1), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      K * sliced μ ν ^ q < chord μ ν

end TruthMines.Results.SphericalSlicing
