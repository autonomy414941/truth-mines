module

public import TruthMines.Results.WeakNullPatchEnergy.Statement.Chart

/-!
# Metric derivatives measured in the attached chart

The derivative energy is integrated in the *new* coordinates on the image
of the original side. This is a necessary local test for a continuous
extension with weak first derivatives locally in Lᵖ. On a smooth open
part of the extension the weak and ordinary derivatives agree.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy.Chart

abbrev Form := Event →L[ℝ] Event →L[ℝ] ℝ

/-- Abbreviations for the canonical operator norm structures. -/
abbrev formSpace : NormedSpace ℝ Form := inferInstance
abbrev formGroup : NormedAddCommGroup Form := inferInstance
attribute [local instance] formSpace formGroup

/-- Symmetric metric, nondegenerate up to the face with a uniform bound
for the inverse. The smooth isometry identity is imposed locally at
each original-side point, including the lateral cuts of the box. -/
structure Representation (g : Optical) (Y : Chart) (K : ℝ) (m : Event → Form) : Prop where
  continuous : ContinuousOn m (Y '' capped)
  symm : ∀ y V W, m y V W = m y W V
  lower : ∀ y ∈ Y '' capped, ∀ V, ‖V‖ ≤ K * ‖m y V‖
  smooth : ∀ p ∈ slab, ContDiffAt ℝ ∞ m (Y p)
  isometry : ∀ p ∈ slab, ∀ᶠ q in 𝓝 p, ∀ X Z,
    g.metric q X Z = m (Y q) (J Y q X) (J Y q Z)

/-- Finite p-th power metric derivative integral in the chart, together with
the uniform time, cone and volume comparisons of `UniformAt`. -/
def finiteMetric (g : Optical) (Y : Chart) (n : ℕ) : Prop :=
  Attached Y ∧ ∃ (K : ℝ) (m : Event → Form), 1 ≤ K ∧
    (∀ p ∈ slab, UniformAt g Y K p) ∧ Representation g Y K m ∧
    IntegrableOn (fun y => ‖fderiv ℝ m y‖ ^ n) (Y '' slab)

end TruthMines.Results.WeakNullPatchEnergy.Chart
