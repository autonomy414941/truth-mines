module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FinitePlacePointCharts
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightFinitePlace
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronAnalytic

/-!
# Analytic properties of the finite-place Néron function

These are the model-independent analytic results in the existing
finite-place point metric, via its previously verified comparison with the
ordinary affine compactification topology. The finite-place computation
module remains a public import to preserve the existing interface.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve LocalReduction TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open Filter
open scoped Classical Padic Topology

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion

variable (W : WeierstrassCurve v.place.Completion)
  [W.IsElliptic] [W.IsMinimal (integers v.place.Completion)]
local notation "G" => W.toAffine.Point

/-- Silverman C.18.1(i) for a minimal model at a finite place: the existing
normalized local height is continuous away from its logarithmic pole. -/
theorem finitePlaceNeronHeight_continuous :
    letI : MetricSpace G := finitePlacePointMetric v W
    Continuous (localNeronHeight (NormedField.toAbsoluteValue K) W) := by
  let C (T : TopologicalSpace G) : Prop :=
    letI : TopologicalSpace G := T
    Continuous (localNeronHeight (NormedField.toAbsoluteValue K) W)
  have h : C (nativePointAffineCompactificationTopology W) := localNeronHeight_continuous W
  rw [← finitePlacePointTopology_eq_affineCompactification v W] at h
  exact h

/-- The normalized logarithmic remainder in Silverman C.18.1(ii). The limit
is taken on the actual punctured point group, not along global points only. -/
theorem finitePlaceNeronHeight_logarithmic_remainder :
    letI : MetricSpace G := finitePlacePointMetric v W
    Tendsto (fun P : {P : G // P ≠ 0} ↦
      localNeronHeight (NormedField.toAbsoluteValue K) W P -
        (1 / 2 : ℝ) * Real.log ‖P.val.xRep 0‖)
      (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0))
      (𝓝 (-Real.log ‖W.Δ‖ / 12)) := by
  let C (T : TopologicalSpace G) : Prop :=
    letI : TopologicalSpace G := T
    Tendsto (fun P : {P : G // P ≠ 0} ↦
      localNeronHeight (NormedField.toAbsoluteValue K) W P -
        (1 / 2 : ℝ) * Real.log ‖P.val.xRep 0‖)
      (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0))
      (𝓝 (-Real.log ‖W.Δ‖ / 12))
  have h : C (nativePointAffineCompactificationTopology W) :=
    localNeronHeight_logarithmic_remainder W
  rw [← finitePlacePointTopology_eq_affineCompactification v W] at h
  exact h

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
