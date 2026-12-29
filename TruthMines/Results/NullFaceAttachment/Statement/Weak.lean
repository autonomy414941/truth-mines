module

public import TruthMines.Results.WeakNullPatchEnergy.Statement

/-! # Weak first derivatives locally in L² -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

/-- Sobolev regularity in the extension chart near the exit. The weak
derivative is tested on an entire ball about zero, in particular
through the boundary. Integrals are Bochner integrals of bilinear forms. -/
def weakNear (m : Event → Form) : Prop :=
  ∃ (r : ℝ) (D : Event → Event →L[ℝ] Form), 0 < r ∧
    MemLp m 2 (volume.restrict (ball 0 r)) ∧
    MemLp D 2 (volume.restrict (ball 0 r)) ∧
    ∀ (φ : Event → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 r → ∀ V : Event,
        (∫ y, φ y • D y V) = -(∫ y, fderiv ℝ φ y V • m y)

/-- A weaker requirement on the smooth side alone. -/
def oneSided (Y : Chart) (m : Event → Form) : Prop :=
  ∃ r : ℝ, 0 < r ∧ IntegrableOn
    (fun y => ‖fderiv ℝ m y‖ ^ 2) (Y.target ∩ ball 0 r)

end TruthMines.Results.NullFaceAttachment
