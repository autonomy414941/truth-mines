module

public import TruthMines.Results.ReciprocalCapacity.Statement
public import TruthMines.Results.ReciprocalIsotropy.Statement
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Statement: A sharp overlap inequality and a Plancherel formula for projective phases

Specification for the sharp projective phase overlap inequality, phase cancellation,
Plancherel characterization and identity, sharpness via uniform spherical law,
no-cancellation / positivity theorems for projectively disjoint measures, and
sharpness for label-weighted translations on the line.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

section LabelsDefs

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable cost between zero and one per unit mass. -/
structure Label (X : Type*) [MeasurableSpace X] where
  val : X → ℝ≥0∞
  meas : Measurable val
  bound : ∀ x, val x ≤ 1

instance : CoeFun (Label X) (fun _ => X → ℝ≥0∞) := ⟨Label.val⟩

instance : Zero (Label X) := ⟨⟨fun _ => 0, measurable_const, fun _ => zero_le⟩⟩

def shortfall (l : Label X) (r : Label Y) (p : X × Y) : ℝ≥0∞ := 1 - (l p.1 + r p.2)

variable (μ : Measure X) (ν : Measure Y) (l : Label X) (r : Label Y)

def charge (P : X → ℝ) (Q : Y → ℝ) :=
  (μ.withDensity l).map P + (ν.withDensity r).map Q

/-- An upper bound for the cost of the part of the overlap not paid for by the labels. -/
def energy (K : X × Y → ℝ≥0∞) := ∫⁻ p, shortfall l r p ^ 2 * K p ∂μ.prod ν

end LabelsDefs

section SliceDefs

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

def slice (P : Ω × X → ℝ) (g : Ω) (x : X) := P (g, x)

def gap (P : Ω × X → ℝ) (Q : Ω × Y → ℝ) (p : X × Y) (g : Ω) :=
  dist (P (g, p.1)) (Q (g, p.2))

end SliceDefs

namespace Frame

def J (k : ℕ) := ∫ t : ℝ in Ioi 0, t ^ k * exp (-(1/2) * t^2)

section GramDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def perp (p : E × E) := p.2 - ⟪NormedSpace.normalize p.1,p.2⟫ • NormedSpace.normalize p.1

def gram (p : E × E) := (NormedSpace.normalize p.1, NormedSpace.normalize (perp p))

def scale (p : E × E) : ℝ := ‖p.1‖ / ‖perp p‖

def law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] := (Measure.prod (stdGaussian E) (stdGaussian E)).map gram

end GramDefs

end Frame

def dimensionalFactor (d : ℕ) := ENNReal.ofReal (((d:ℝ)-2) / ((d:ℝ)-1))

def projector (s t : ℝ) : ℝ × ℝ × ℝ :=
  (s^2 / (s^2+t^2), s*t / (s^2+t^2), t^2 / (s^2+t^2))

section SphereDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

def chart (h : E) (a : S) : E := ⟪(a : E),h⟫⁻¹ • (a : E)

def phase (h g : E) (a : S) : ℝ := ⟪(a : E),g⟫ / ⟪(a : E),h⟫

def planePhase (e f : E) (x : sphere (0 : E) 1) :=
  projector ⟪(x : E), e⟫ ⟪(x : E), f⟫

def corr (p : S × S) := ⟪(p.1 : E), (p.2 : E)⟫

def sine (p : S × S) := √(1 - corr p ^ 2)

def angularKernel (p : S × S) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (corr p * arcsin (corr p)) / ENNReal.ofReal (sine p)

variable [MeasurableSpace E] [BorelSpace E]

/-- A Borel separator depending only on the unoriented projective point. -/
def ProjectivelyDisjoint (μ ν : Measure (sphere (0 : E) 1)) : Prop :=
  ∃ D : Set E, MeasurableSet D ∧ (∀ x : E, ∀ c : ℝ, c ≠ 0 → (c • x ∈ D ↔ x ∈ D)) ∧
    (∀ᵐ a : S ∂μ, (a : E) ∉ D) ∧ (∀ᵐ a : S ∂ν, (a : E) ∈ D)

section Measures

variable [FiniteDimensional ℝ E]
variable (μ ν : Measure (sphere (0 : E) 1)) (l r : Label (sphere (0 : E) 1))

def common (p : E × E) := μ.map (phase p.1 p.2) ⊓ ν.map (phase p.1 p.2)

def paid (p : E × E) := charge μ ν l r (phase p.1 p.2) (phase p.1 p.2)

/-- Interaction with the diagonal and antidiagonal assigned infinite cost. -/
def angularEnergy :=
  dimensionalFactor (Module.finrank ℝ E) * ∫⁻ z, angularKernel z ∂μ.prod μ

def IsPhaseDensity (H : (E × E) × ℝ → ℝ≥0∞) : Prop :=
  Measurable H ∧ ∀ᵐ p ∂Frame.law E, μ.map (phase p.1 p.2) = (cauchyMeasure 0 1).withDensity (fun t => H (p,t))

end Measures

end SphereDefs

namespace Translations

def fixed (p : ℝ × ℝ) := p.2
def moving (p : ℝ × ℝ) := p.1 + p.2

def common (A B : Set ℝ) (g : ℝ) := A ∩ (fun t => t - g) ⁻¹' B

def Majorant (A B : Set ℝ) (l r : Label ℝ) (g : ℝ) (H : ℝ → ℝ≥0∞) :=
  (volume.restrict A).map (slice fixed g) ⊓ (volume.restrict B).map (slice moving g) ≤
    charge (volume.restrict A) (volume.restrict B) l r (slice fixed g) (slice moving g) +
      volume.withDensity H

def costs (l r : Label ℝ) (A B : Set ℝ) :=
  {u : ℝ≥0∞ | ∃ H : ℝ × ℝ → ℝ≥0∞, Measurable H ∧
    (∀ᵐ g ∂volume, Majorant A B l r g (fun t => H (g, t))) ∧
    (∫⁻ g, ∫⁻ t, H (g, t) ^ 2) = u}

end Translations

end TruthMines.PhaseOverlap

namespace TruthMines.Results.PhaseOverlap

open Set Metric MeasureTheory Real ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace
open TruthMines.PhaseOverlap TruthMines.ReciprocalCapacity

def Claim.phase_overlap.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    3 ≤ Module.finrank ℝ E →
    ∀ (μ ν : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (l r : Label (sphere (0 : E) 1)),
    dimensionalFactor (Module.finrank ℝ E) * energy μ ν l r angularKernel < ∞ →
    ∃ H : (E × E) × ℝ → ℝ≥0∞, Measurable H ∧
      (∫⁻ p, ∫⁻ t, H (p,t)^2 ∂cauchyMeasure 0 1 ∂Frame.law E) ≤
        dimensionalFactor (Module.finrank ℝ E) * energy μ ν l r angularKernel ∧
      ∀ᵐ p ∂Frame.law E, common μ ν p =
        (common μ ν p ⊓ paid μ ν l r p) + (cauchyMeasure 0 1).withDensity (fun t => H (p,t))

def Claim.phase_cancellation.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    3 ≤ Module.finrank ℝ E →
    ∀ (μ ν : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (l r : Label (sphere (0 : E) 1)),
    (∫⁻ p, (common μ ν p univ - ((∫⁻ x, l x ∂μ) + (∫⁻ y, r y ∂ν))) ^ 2 ∂Frame.law E) ≤
      dimensionalFactor (Module.finrank ℝ E) * energy μ ν l r angularKernel

def Claim.finite_iff_phase_l2.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    3 ≤ Module.finrank ℝ E →
    ∀ (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ],
    angularEnergy μ < ∞ ↔
      ∃ H, IsPhaseDensity μ H ∧ (∫⁻ p, ∫⁻ t, H (p,t)^2 ∂cauchyMeasure 0 1 ∂Frame.law E) < ∞

def Claim.phase_plancherel.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    3 ≤ Module.finrank ℝ E →
    ∀ (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ]
      {H : (E × E) × ℝ → ℝ≥0∞}, IsPhaseDensity μ H →
    (∫⁻ p, ∫⁻ t, H (p,t)^2 ∂cauchyMeasure 0 1 ∂Frame.law E) = angularEnergy μ

def Claim.sharp.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    3 ≤ Module.finrank ℝ E →
    ∃ μ : Measure (sphere (0 : E) 1), IsProbabilityMeasure μ ∧
      IsPhaseDensity μ (fun _ => 1) ∧ angularEnergy μ = 1

def Claim.anchored.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    ProjectivelyDisjoint μ ν →
    (∀ᵐ x ∂(volume : Measure E), reciprocal μ x < ∞) →
    ∀ {h : E}, (∀ᵐ a : sphere (0 : E) 1 ∂μ, ⟪(a : E),h⟫ ≠ 0) →
    ∀ᵐ g ∂(volume : Measure E), μ.map (phase h g) ⟂ₘ ν.map (phase h g)

def Claim.typical_phase.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [Nontrivial E],
    ProjectivelyDisjoint μ ν →
    (∀ᵐ a : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, reciprocal μ (a : E) < ∞) →
    ∀ᵐ p ∂(volume : Measure E).prod (volume : Measure E), μ.map (phase p.1 p.2) ⟂ₘ ν.map (phase p.1 p.2)

def Claim.no_cancellation.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [Nontrivial E],
    ProjectivelyDisjoint μ ν →
    (∀ᵐ a : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, reciprocal μ (a : E) < ∞) →
    ∀ᵐ p ∂(volume : Measure E).prod (volume : Measure E), ∀ e f : E,
      p.1 ∈ Submodule.span ℝ ({e,f} : Set E) →
      p.2 ∈ Submodule.span ℝ ({e,f} : Set E) →
      μ.map (planePhase e f) ⟂ₘ ν.map (planePhase e f)

def Claim.positivity.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [Nontrivial E],
    ProjectivelyDisjoint μ ν →
    (∀ᵐ a : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, reciprocal μ (a : E) < ∞) →
    (∃ᶠ p in ae ((volume : Measure E).prod (volume : Measure E)), ∃ e f : E,
      p.1 ∈ Submodule.span ℝ ({e,f} : Set E) ∧ p.2 ∈ Submodule.span ℝ ({e,f} : Set E) ∧
        μ.map (planePhase e f) ≤ ν.map (planePhase e f)) →
    μ = 0

def Claim.translations_sharp : Prop :=
  ∀ {A B : Set ℝ} (l r : Label ℝ),
    MeasurableSet A → MeasurableSet B → volume A < ∞ → volume B < ∞ →
    IsLeast (Translations.costs l r A B) (energy (volume.restrict A) (volume.restrict B) l r (fun _ => 1))

def Claim.translations_sharp_unit : Prop :=
  IsLeast (Translations.costs 0 0 (Icc 0 1) (Icc 0 1)) 1

end TruthMines.Results.PhaseOverlap
