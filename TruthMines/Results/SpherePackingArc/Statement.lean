module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup

/-!
# Statements for the Strict Unrestricted High-Dimensional Sphere-Packing Bound

Pure Mathlib statements of the strict asymptotic upper bound on the
unrestricted sphere-packing density in high dimensions, in both the
`Δ_n^{2/n}` form and the base-two rate-exponent form.
-/

@[expose] public section

namespace TruthMines.Results.SpherePackingArc

open Filter MeasureTheory

/-! ## Claims -/

/-- Exact headline in Mathlib primitives. There is no project predicate,
sequence hypothesis, finite-density assumption or restriction to periodic sets. -/
def Claim.unrestricted : Prop :=
  limsup (fun n : ℕ =>
    (sSup {d : ℝ | ∃ (r : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))),
      (0 < r ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ ‖x-y‖) ∧
      d = limsup (fun R : ℝ =>
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
          ⋃ x ∈ X, Metric.ball x (r/2)) /
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) atTop})
      ^ (2 / (n : ℝ))) atTop < Real.exp 1 / (2 * Real.pi)

/-- The strict unrestricted rate in the usual base-two convention. -/
def Claim.strict_exponent : Prop :=
  Real.logb 2 (2 * Real.pi / Real.exp 1) / 2 <
  liminf (fun n : ℕ => -Real.logb 2
    (sSup {d : ℝ | ∃ (r : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))),
      (0 < r ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ ‖x-y‖) ∧
      d = limsup (fun R : ℝ =>
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
          ⋃ x ∈ X, Metric.ball x (r/2)) /
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) atTop})
    / (n : ℝ)) atTop

end TruthMines.Results.SpherePackingArc
