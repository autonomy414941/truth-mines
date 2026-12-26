module

public import TruthMines.Results.NullFaceAttachment.Statement.Geometry
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.Statement

/-! # Attachment in an arbitrary continuous Lorentzian extension -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]

/-- An open optical coordinate patch, written in the direction
from coordinates into the original smooth spacetime. The missing
face is not part of the chart. -/
structure OpticalPatch (g : Optical) (G : LorentzianMetric I₄ M)
    (Φ : OpenPartialHomeomorph Event M) : Prop where
  domain : Φ.source = interiorBox
  smooth : ContMDiffOn Iₑ I₄ ∞ Φ Φ.source
  inverse : ContMDiffOn I₄ Iₑ ∞ Φ.symm Φ.target
  metric : ∀ p ∈ interiorBox, ∀ V W : Event, g.metric p V W =
    G.form (Φ p) (mfderiv Iₑ I₄ Φ p V) (mfderiv Iₑ I₄ Φ p W)

/-- A single smooth timelike crossing at a prescribed label, placed at the
origin. Only the incoming tail is required to lie in the optical patch.
No hypothesis is made on the component of a punctured neighborhood. -/
structure Reaches (Φ : OpenPartialHomeomorph Event M) (G' : ContinuousLorentzianMetric4 N)
    (ι : M → N) (γ : ℝ → N) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ
  timelike : G'.form (γ 1) (curveVelocity (I := I₄) γ 1) (curveVelocity (I := I₄) γ 1) < 0
  outside : γ 1 ∉ range ι
  tail : ∃ q : ℝ → Event, Tendsto q (𝓝[<] 1) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[<] (1:ℝ), q t ∈ Φ.source ∧ ι (Φ (q t)) = γ t

/-- Injective attachment including a whole neighborhood on the null face. -/
def joins (Φ : OpenPartialHomeomorph Event M) (ι : M → N) (z : N) : Prop :=
  ∃ r ∈ Ioo (0:ℝ) 1, ∃ F : Event → N, EqOn F (ι ∘ Φ) (side r) ∧
    F 0 = z ∧ ContinuousOn F (closedSide r) ∧ InjOn F (closedSide r)

end TruthMines.Results.NullFaceAttachment
