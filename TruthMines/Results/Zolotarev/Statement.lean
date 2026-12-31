module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Results.CramerWold.Statement
public import TruthMines.Results.SlicingSharpness.Statement
public import TruthMines.Core.Analysis.TransportDual.Fourier.Basic
public import TruthMines.Results.WeightedFourier.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Statement: Sharp projection exponent for Zolotarev distances

Specification for `weighted`, `operator`, `comparison`, `sharpness`, and `order_lower`,
along with shared Zolotarev test-class and projected-budget definitions.
-/

@[expose] public section

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.Core.Analysis.SlicedTransport
open TruthMines.CramerWold (gap axis)
open TruthMines.Core.Analysis.FourierTransport TruthMines.WeightedFourier

/-- Test functions with derivative of order `p` bounded in operator norm. -/
structure Smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (p : ℕ) (L : ℝ) : Prop where
  regular : ContDiff ℝ ∞ f
  bound : ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ L

/-- The order-p partials are bounded by one, in every order of differentiation. -/
structure Coordinate {d : ℕ} (f : Space d → ℝ) (p : ℕ) : Prop where
  regular : ContDiff ℝ ∞ f
  bound : ∀ x, ∀ a : Fin p → Fin d,
    |iteratedFDeriv ℝ p f x (fun j => axis (a j))| ≤ 1

/-- A common upper bound for the one-dimensional Zolotarev distances.
The tests need no normalization at the origin. -/
structure Projected {d : ℕ} (μ ν : Measure (Space d)) (p : ℕ) (D : ℝ) : Prop where
  nn : 0 ≤ D
  test : ∀ e : Space d, ‖e‖ = 1 → ∀ g : ℝ → ℝ, ∀ L : ℝ, Smooth g p L →
    |gap μ ν (fun x => g ⟪x,e⟫)| ≤ L * D

def Moment {d : ℕ} (μ : Measure (Space d)) (q : ℝ) : Prop :=
  Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ 1

def exponent (d p : ℕ) := (1 + loss d / p)⁻¹

def Budget {d : ℕ} (W : Profile) (p : ℕ) (μ : Measure (Space d)) : Prop :=
  Integrable (W.cost p) μ ∧ ∫ x, W.cost p x ∂μ ≤ 2

def localConstant := 2 * Real.exp 32

def absolute := 40 * 2048 * localConstant

def comparisonConstant := 8 * absolute

namespace Examples

def size (p : ℕ) := 2/2^p * ((p:ℝ)⁻¹)^p

end Examples

end TruthMines.Zolotarev

namespace TruthMines.Results.Zolotarev

open MeasureTheory Real TruthMines.Core.Analysis.SlicedTransport
open TruthMines.CramerWold (gap)
open TruthMines.SlicingSharpness TruthMines.WeightedFourier TruthMines.Core.Analysis.FourierTransport
open TruthMines.Zolotarev

def Claim.weighted : Prop :=
  ∀ {d p : ℕ} [NeZero d] {W : Profile} {D L : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Space d → ℝ},
    Projected μ ν p D → 0 < p → Budget W p μ → Budget W p ν → 0 < D → Smooth f p L →
    |gap μ ν f| ≤ absolute^p * L / p.factorial *
      W.modulus (loss d / p) (p.factorial * D)

def Claim.operator : Prop :=
  ∀ {d p : ℕ} [NeZero d] {D q L : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Space d → ℝ},
    Projected μ ν p D → 0 < p → (p:ℝ) < q → Moment μ q → Moment ν q → Smooth f p L →
    |gap μ ν f| ≤ comparisonConstant^p * L / p.factorial *
      (p.factorial * D * (q/(q-p))) ^ exponent d p

def Claim.comparison : Prop :=
  ∀ {d p : ℕ} [NeZero d] {D q : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Space d → ℝ},
    Projected μ ν p D → 0 < p → (p:ℝ) < q → Moment μ q → Moment ν q → Coordinate f p →
    |gap μ ν f| ≤ (comparisonConstant * √d)^p / p.factorial *
      (p.factorial * D * (q/(q-p))) ^ (2*p / (2*p + d : ℝ))

def Claim.sharpness : Prop :=
  ∀ {d p : ℕ}, 2 ≤ d → 0 < p →
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ D : ℝ, 0 < D → D ≤ δ →
      ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ Projected μ ν p D ∧
        ∃ f, Smooth f p 1 ∧ Coordinate f p ∧
          c * D^(2*p / (2*p + d : ℝ)) ≤ gap μ ν f

def Claim.order_lower : Prop :=
  ∀ (d : ℕ) [NeZero d] {p : ℕ}, 0 < p →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Inside μ 1 ∧ Inside ν 1 ∧ Projected μ ν p (Examples.size p) ∧
      ∃ f : Space d → ℝ, Coordinate f p ∧
        ∀ q : ℝ, 2*p ≤ q → Moment μ q ∧ Moment ν q ∧
          (1 / (2 * Real.exp 1) * √d)^p / p.factorial *
            (p.factorial * Examples.size p * (q/(q-p))) ^ (2*p / (2*p + d : ℝ)) ≤
            |gap μ ν f|

end TruthMines.Results.Zolotarev
