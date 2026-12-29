module

public import TruthMines.Results.NullFaceAttachment.Statement.Weak
public import TruthMines.Results.NullFaceAttachment.Statement.Spacetime

/-! # From one timelike crossing to local uniqueness and the patch obstruction -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup
open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

/-- In mixed coordinates one crossing forces a continuous injective
attachment on a neighborhood of the whole face label. Under the optical
energy hypotheses this needs no further longitudinal regularity.
The last clause gives an example with finite energy on every generator
and a continuous crossing with integrable first derivatives, yet no
crossing in any chart with locally square-integrable weak derivatives. -/
def Claim.null_face_attachment : Prop :=
  (∀ (g : Optical) (Y : Chart) (m : Event → Form) (C : ℝ), 1 ≤ C →
    OpticalBounds g C → Target m C → Overlap g Y m →
    (longitudinal g → attaches Y) ∧
    (g.admissible → attaches Y ∧ (oneSided Y m → g.finitePatch))) ∧
  ∃ (g : Optical) (Y : Chart) (m : Event → Form) (C : ℝ),
    1 ≤ C ∧ OpticalBounds g C ∧ Target m C ∧ Overlap g Y m ∧ g.admissible ∧
    IntegrableOn (fun y => ‖fderiv ℝ m y‖) Y.target ∧
    (∀ p ∈ slab, g.a p = 1 ∧ g.b p = 0) ∧
    (∀ u ∈ seg 1, ∀ x ∈ disc 1, IntegrableOn
      (fun v => g.size (v,x,u) ^ 2) (Ico (-1) 0)) ∧ ¬g.finitePatch ∧
    (∀ (Z : Chart) (m' : Event → Form) (D : ℝ), 1 ≤ D → Target m' D →
      Overlap g Z m' → ¬ weakNear m')

/-- Manifold version using the standard smooth timelike exit and the
maximal-atlas definition of weak first derivatives. No orientation or
field equation is imposed on the continuous extension. -/
def Claim.null_face_in_spacetime : Prop :=
  ∀ {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
    [ConnectedSpace N] {G : LorentzianMetric I₄ M} {G' : ContinuousLorentzianMetric4 N}
    {ι : M → N} {g : Optical} {Φ : OpenPartialHomeomorph Event M} {γ : ℝ → N},
    IsProperC0Extension4 G G' ι → OpticalPatch g G Φ → Reaches Φ G' ι γ →
    ((∃ C : ℝ, 1 ≤ C ∧ OpticalBounds g C) → longitudinal g → joins Φ ι (γ 1)) ∧
    (g.admissible → joins Φ ι (γ 1) ∧
      (HasWeakChartDerivativesInLpLoc4 2 G' → g.finitePatch))

end TruthMines.Results.NullFaceAttachment
