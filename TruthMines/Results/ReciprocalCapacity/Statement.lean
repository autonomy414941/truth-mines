module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Statement: A compact partition criterion for reciprocal integrability

Specification for the circle absolute secant and higher-dimensional spherical
reciprocal integrability equivalences with geometric capacity, countable covers,
and compact finite-entropy partitions.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalCapacity

def radius (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

def factor (d n : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n) ^ d

def inverse (t : ℝ) : ℝ≥0∞ := (ENNReal.ofReal t)⁻¹

section MetricDefs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Expected number of dyadic neighbourhoods of the set containing the point. -/
def cost (μ : Measure X) (F : Set X) : ℝ≥0∞ :=
  ∑' n : ℕ, μ (thickening (radius n) F)

/-- A criterion involving only neighbourhood masses and exceptional volumes. -/
def Capacity (μ σ : Measure X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Set X, IsClosed F ∧ σ Fᶜ < ε ∧ cost μ F < ∞

/-- The dyadic potential at the dimension of the reference measure. -/
def potential (d : ℕ) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  ∑' n : ℕ, factor d n * μ (ball x (radius n))

/-- Uniform volume bounds only at the radii used in the proof. -/
structure Regular (d : ℕ) (σ : Measure X) (c C : ℝ≥0∞) : Prop where
  pos : 0 < c
  finite : C < ∞
  lower : ∀ x n, c + c ≤ factor d n * σ (ball x (radius n))
  upper : ∀ x n, factor d n * σ (ball x (4 * radius n)) ≤ C

/-- Points still uncovered after using all balls of depth at most j. -/
def missed (u : Set (X × ℕ)) (j : ℕ) : Set X :=
  {x | ∀ p ∈ u, p.2 ≤ j → 3 * radius p.2 ≤ dist x p.1}

/-- Arbitrarily small total volume budget with finite expected covering depth. -/
def Coverable (d : ℕ) (μ : Measure X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ u : Set (X × ℕ), u.Countable ∧
    (∑' p : u, ENNReal.ofReal (radius p.val.2) ^ d) < ε ∧
    (∑' j, μ (missed u j)) < ∞

end MetricDefs

section EntropyDefs

universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X]

def entropyTerm (m : ℝ≥0∞) := m * ENNReal.ofReal (-log m.toReal)

/-- A single partition up to source null sets. The pieces are compact and
volume-null, have summable d-th powers of their diameters, and their masses
have finite Shannon entropy. -/
def Clustered (d : ℕ) (μ σ : Measure X) : Prop :=
  ∃ (ι : Type u) (_ : Countable ι) (K : ι → Set X),
    Pairwise (Function.onFun Disjoint K) ∧ (∀ i, IsCompact (K i) ∧ σ (K i) = 0) ∧
    μ (⋃ i, K i)ᶜ = 0 ∧ (∑' i, ediam (K i) ^ d) < ∞ ∧
    (∑' i, entropyTerm (μ (K i))) < ∞

end EntropyDefs

section CircleDefs

local instance : Fact (0 < π) := ⟨pi_pos⟩
local notation "Tπ" => AddCircle π

/-- The absolute secant of the difference on the projective circle. -/
def secant (φ α : Tπ) : ℝ≥0∞ :=
  inverse |sin (dist (φ - (↑(π/2) : Tπ)) α)|

end CircleDefs

section EuclideanDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "V" => (volume : Measure E)
local notation "S" => sphere (0 : E) 1

/-- Orthogonal projection onto the hyperplane perpendicular to a. -/
def project (a z : E) := z - ⟪a,z⟫ • a

def tube (a x : E) (r : ℝ) : Set E := (project a ⁻¹' ball x r) ∩ ball 0 3

variable (μ : Measure (sphere (0 : E) 1))

/-- The superposition of orthogonal projections of volume on the radius-three ball. -/
def shadow : Measure E :=
  (μ.prod ((V).restrict (ball 0 3))).map (fun p => project (p.1 : E) p.2)

/-- The gap to the incident hyperplane. -/
def gap (x : E) (a : S) : ℝ := |⟪(a : E), x⟫|

/-- The absolute reciprocal integral, assigning infinity to division by zero. -/
def reciprocal (x : E) : ℝ≥0∞ := ∫⁻ a, inverse (gap x a) ∂μ

end EuclideanDefs

end TruthMines.ReciprocalCapacity

namespace TruthMines.Results.ReciprocalCapacity

open Metric MeasureTheory Real TruthMines.ReciprocalCapacity
open scoped ENNReal

local instance : Fact (0 < π) := ⟨pi_pos⟩
local notation "Tπ" => AddCircle π

def Claim.secant_coe : Prop :=
  ∀ (φ α : ℝ), secant (φ : Tπ) (α : Tπ) = (ENNReal.ofReal |cos (φ - α)|)⁻¹

def Claim.secant_iff_capacity : Prop :=
  ∀ (μ : Measure Tπ) [IsFiniteMeasure μ],
    (∀ᵐ φ ∂volume, (∫⁻ α, secant φ α ∂μ) < ∞) ↔ Capacity μ volume

def Claim.secant_iff_coverable : Prop :=
  ∀ (μ : Measure Tπ) [IsFiniteMeasure μ],
    (∀ᵐ φ ∂volume, (∫⁻ α, secant φ α ∂μ) < ∞) ↔ Coverable 1 μ

def Claim.secant_iff_clustered : Prop :=
  ∀ (μ : Measure Tπ) [IsFiniteMeasure μ],
    (∀ᵐ φ ∂volume, (∫⁻ α, secant φ α ∂μ) < ∞) ↔ Clustered 1 μ volume

def Claim.reciprocal_iff_potential.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [Nontrivial E],
    (∀ᵐ a : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, reciprocal μ (a : E) < ∞) ↔
      (∀ᵐ x ∂(volume : Measure E), potential (Module.finrank ℝ E) (shadow μ) x < ∞)

def Claim.reciprocal_iff_capacity.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [Nontrivial E],
    (∀ᵐ a : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, reciprocal μ (a : E) < ∞) ↔
      Capacity (shadow μ) (volume : Measure E)

def Claim.reciprocal_iff_coverable.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [Nontrivial E],
    (∀ᵐ a : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, reciprocal μ (a : E) < ∞) ↔
      Coverable (Module.finrank ℝ E) (shadow μ)

def Claim.reciprocal_iff_clustered.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [Nontrivial E],
    (∀ᵐ a : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, reciprocal μ (a : E) < ∞) ↔
      Clustered (Module.finrank ℝ E) (shadow μ) (volume : Measure E)

end TruthMines.Results.ReciprocalCapacity
