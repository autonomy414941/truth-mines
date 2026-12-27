module

public import TruthMines.Results.SpherePackingArc.Density

public section
open MeasureTheory Filter
namespace SpherePackingArc

/-- Exact headline in Mathlib primitives. There is no project predicate,
sequence hypothesis, finite-density assumption or restriction to periodic sets. -/
theorem unrestricted :
    limsup (fun n : ℕ =>
      (sSup {d : ℝ | ∃ (r : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))),
        (0 < r ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ ‖x-y‖) ∧
        d = limsup (fun R : ℝ =>
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
            ⋃ x ∈ X, Metric.ball x (r/2)) /
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) atTop})
        ^ (2 / (n : ℝ))) atTop < Real.exp 1 / (2 * Real.pi) :=
  strict_density

end SpherePackingArc
