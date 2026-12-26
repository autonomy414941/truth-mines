module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Statement: Sharp two-sided strong polarization and conditional fourth moments

Specification for two-sided weighted strong polarization, sharpness on two
normals, optimal universal constant (`4`), Gaussian and surface fourth-moment
variances, quantitative reciprocal stability, and matrix/scalar polarization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Finset Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy

/-- Pairwise distinct central hyperplanes with unit normals and positive
weights of total mass one. No linear independence or spanning assumption. -/
structure Arrangement (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  v : ι → E
  unit : ∀ i, ‖v i‖ = 1
  distinct : ∀ i j, i ≠ j → ∀ r : ℝ, v i ≠ r • v j
  w : ι → ℝ
  pos : ∀ i, 0 < w i
  mass : ∑ i, w i = 1

def bell {E : Type*} [NormedAddCommGroup E] (x : E) := exp (-(1 / 2) * ‖x‖ ^ 2)

/-- Ordinary surface measure, regarded as a measure on the ambient space. -/
def surface (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  (volume : Measure E).toSphere.map Subtype.val

namespace Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Arrangement ι E)

def Regular (x : E) := ∀ i, ⟪A.v i, x⟫ ≠ 0

def field (x : E) := ∑ i, (A.w i / ⟪A.v i, x⟫) • A.v i

/-- Inverse squared magnitude of the logarithmic gradient. -/
def height (x : E) := (‖A.field x‖ ^ 2)⁻¹

/-- The diagonal polarization sum, with squared masses. -/
def potential (x : E) := ∑ i, A.w i ^ 2 / ⟪A.v i, x⟫ ^ 2

/-- Normalized reciprocal coordinate along normal `i`. -/
def eta (i : ι) (x : E) := ⟪A.v i, x⟫⁻¹ / ‖A.field x‖

/-- Indexing by the span makes a plane with several normals a single object. -/
def plane (i j : ι) := span ℝ ({A.v i, A.v j} : Set E)

open Classical in
def flat (i j : ι) : Finset ι := univ.filter fun k => A.v k ∈ A.plane i j

open Classical in
def flats : Finset (Finset ι) :=
  (univ.filter fun p : ι × ι => p.1 ≠ p.2).image fun p => A.flat p.1 p.2

def weight (B : Finset ι) := ∑ i ∈ B, A.w i

def dual (i j : ι) : E :=
  (1 - ⟪A.v i, A.v j⟫ ^ 2)⁻¹ • (A.v j - ⟪A.v i, A.v j⟫ • A.v i)

section Forms

variable (Q : ι → ι → ℝ)

def edge (i j : ι) := A.w i * A.w j * Q i j

def interaction (x : E) := ∑ i, ∑ j, A.edge Q i j * (A.eta i x * A.eta j x)

def force (B : Finset ι) (i : ι) := ∑ j ∈ B, (A.w j * Q i j) • A.dual i j

def energy (B : Finset ι) := ∑ i ∈ B, A.w i * ‖A.force Q B i‖ ^ 2

def defect := ∑ B ∈ A.flats, A.energy Q B / A.weight B

/-- The reciprocal quadratic form in the coordinates √wᵢ/⟨vᵢ,x⟩. -/
def form (x : E) := ∑ i, ∑ j, Q i j * (√(A.w i) / ⟪A.v i, x⟫) * (√(A.w j) / ⟪A.v j, x⟫)

end Forms

open Classical in
def gramOff (i j : ι) := if i = j then 0 else ⟪A.v i, A.v j⟫

def imbalance := A.defect A.gramOff

def band (a : ℝ) := {x : E | ‖x‖ = 1 ∧ A.Regular x ∧ a ≤ A.height x}

def Critical (x : E) := ‖x‖ = 1 ∧ A.Regular x ∧ A.field x = x

/-- Relative factor between the unweighted and defect-weighted H moments. -/
def factor (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))

end Arrangement

def Admissible (c : ℝ) : Prop :=
  ∀ (ι E : Type) [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Arrangement ι E), ∃ x y : E, A.Critical x ∧ A.Critical y ∧
      A.potential x ≤ 1 ∧ 1 ≤ A.potential y ∧
      c * A.imbalance ≤ (1 - A.potential x) * (A.potential y - 1)

/-- The optimal product bound for the positive and negative departures
from the strong polarization threshold at logarithmic critical points. -/
def SharpCriticalPolarization : Prop := IsGreatest {c : ℝ | Admissible c} 4

end TruthMines.ReciprocalIsotropy

namespace TruthMines.Results.ReciprocalIsotropy

open MeasureTheory ProbabilityTheory Real TruthMines.ReciprocalIsotropy
open scoped RealInnerProductSpace

def Claim.strong_polarization.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement ι E) [Nonempty ι] [FiniteDimensional ℝ E],
    ∃ x y : E, A.Critical x ∧ A.Critical y ∧
      A.potential x ≤ 1 ∧ 1 ≤ A.potential y ∧
      4 * A.imbalance ≤ (1 - A.potential x) * (A.potential y - 1)

def Claim.strong_deficit.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement ι E) [Nonempty ι] [FiniteDimensional ℝ E]
    {m : ℝ}, 0 < m → (∀ i, m ≤ A.w i) →
    ∃ x : E, A.Critical x ∧ A.potential x ≤ 1 - max 0
      (2 * √A.imbalance * (m - 2 * √A.imbalance))

def Claim.strong_equality.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement ι E) [Nonempty ι] [FiniteDimensional ℝ E],
    (∀ x : E, ‖x‖ = 1 → A.Regular x → 1 ≤ A.potential x) ↔
      ∀ B ∈ A.flats, ∀ i ∈ B, A.force A.gramOff B i = 0

def Claim.sharp_two.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement Bool E),
    ⟪A.v true, A.v false⟫ ≠ 0 →
    ∀ {x y : E}, A.Critical x → A.Critical y →
      A.potential x ≤ 1 → 1 ≤ A.potential y →
      0 < A.imbalance ∧ (1 - A.potential x) * (A.potential y - 1) = 4 * A.imbalance

def Claim.sharpCriticalPolarization_proved : Prop :=
  SharpCriticalPolarization

def Claim.gaussian_variance.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement ι E) {Q : ι → ι → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nonempty ι],
    (∀ i j, Q i j = Q j i) → (∀ i, Q i i = 0) → ∀ (n : ℕ),
    (∫ x, A.interaction Q x ^ 2 * A.height x ^ n ∂stdGaussian E) =
      4 * Arrangement.factor n * A.defect Q * ∫ x, A.height x ^ n ∂stdGaussian E

def Claim.surface_variance.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement ι E) {Q : ι → ι → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nonempty ι],
    (∀ i j, Q i j = Q j i) → (∀ i, Q i i = 0) → ∀ (n : ℕ),
    (∫ x, A.interaction Q x ^ 2 * A.height x ^ n ∂surface E) =
      4 * Arrangement.factor n * A.defect Q * ∫ x, A.height x ^ n ∂surface E

def Claim.weighted_stability.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : Arrangement ι E) {μ : Measure E} [Nonempty ι],
    (μ = stdGaussian E ∨ μ = surface E) →
    ∀ {m : ℝ}, 0 < m → (∀ i, m ≤ A.w i) → ∀ (n : ℕ),
    let V := 4 * Arrangement.factor n * A.imbalance * ∫ x, A.height x ^ n ∂μ
    Integrable (fun x => (A.potential x * A.height x)⁻¹ * A.height x ^ n) μ ∧
    |(∫ x, (A.potential x * A.height x)⁻¹ * A.height x ^ n ∂μ) -
      (∫ x, A.height x ^ n ∂μ) - V| ≤ 2 * √A.imbalance / m * V

def Claim.reciprocal_stability.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : Arrangement ι E) {μ : Measure E} [Nonempty ι],
    (μ = stdGaussian E ∨ μ = surface E) →
    ∀ {m : ℝ}, 0 < m → (∀ i, m ≤ A.w i) →
    Integrable (fun x => (A.potential x)⁻¹) μ ∧
    |(∫ x, (A.potential x)⁻¹ ∂μ) - (∫ x, A.height x ∂μ) -
        3 * A.imbalance * (∫ x, A.height x ∂μ)| ≤
      2 * √A.imbalance / m * (3 * A.imbalance * (∫ x, A.height x ∂μ))

def Claim.matrix_polarization.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement ι E) (Q : ι → ι → ℝ) [Nonempty ι]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E},
    (μ = stdGaussian E ∨ μ = surface E) →
    (∑ i, Q i i = 1) → ∀ {u : E}, ‖u‖ = 1 →
    ∀ {φ : ℝ → ℝ}, Measurable φ → ∀ {J : Set ℝ}, Set.Ioi 0 ⊆ J →
    (∀ᵐ x ∂μ, A.form Q x ∈ J) → ConcaveOn ℝ J φ →
    Integrable (fun x => φ (A.form Q x)) μ →
    Integrable (fun x => φ (⟪u, x⟫ ^ 2)⁻¹) μ →
    (∫ x, φ (A.form Q x) ∂μ) ≤ ∫ x, φ (⟪u, x⟫ ^ 2)⁻¹ ∂μ ∧
      (StrictConcaveOn ℝ J φ →
        ((∫ x, φ (A.form Q x) ∂μ) = ∫ x, φ (⟪u, x⟫ ^ 2)⁻¹ ∂μ ↔
          ∀ x, A.Regular x → A.form Q x = ‖A.field x‖ ^ 2))

def Claim.polarization.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement ι E) [Nonempty ι]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E},
    (μ = stdGaussian E ∨ μ = surface E) →
    ∀ {u : E}, ‖u‖ = 1 → ∀ {φ : ℝ → ℝ}, Measurable φ →
    ConcaveOn ℝ (Set.Ioi 0) φ →
    Integrable (fun x => φ (A.potential x)) μ →
    Integrable (fun x => φ (⟪u, x⟫ ^ 2)⁻¹) μ →
    (∫ x, φ (A.potential x) ∂μ) ≤ ∫ x, φ (⟪u, x⟫ ^ 2)⁻¹ ∂μ ∧
      (StrictConcaveOn ℝ (Set.Ioi 0) φ →
        ((∫ x, φ (A.potential x) ∂μ) = ∫ x, φ (⟪u, x⟫ ^ 2)⁻¹ ∂μ ↔
          ∀ x, A.Regular x → A.potential x = ‖A.field x‖ ^ 2))

end TruthMines.Results.ReciprocalIsotropy
