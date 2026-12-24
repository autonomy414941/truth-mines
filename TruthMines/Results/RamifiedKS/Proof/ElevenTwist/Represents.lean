module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Bridge
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TorusData

/-!
# Rational algebraic representatives on both weight-one slots

A rational map on weight one and a reverse map on weight one act on
the two factors by pullback. The second pullback uses the transpose.
All projective and smooth maps used in the proof are constructed here.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology
open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open TruthMines.MixedRamification.Graph
open scoped TensorProduct
open Module

attribute [local instance] torusChartedSpace torus_isRealManifold
attribute [local instance] closedGroup

variable {T X : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X] [FiniteDimensional ℝ T]
variable {H G : Type} [AddCommGroup H] [Module ℚ H] [AddCommGroup G] [Module ℚ G]
  [FiniteDimensional ℚ H] [FiniteDimensional ℚ G]
  {J : End ℝ (ℝ ⊗[ℚ] H)} {K : End ℝ (ℝ ⊗[ℚ] G)}
  {I S : Type} [Fintype I] [Fintype S]


/-- Membership in the Chern span in the cohomology of X × A × B. -/
def Represents (M : Marking H J) (P : Coordinates I X) (β : S → DR T X 2)
    (u : S → End ℚ H) : Prop :=
  fullClass M.left.basis (oneClass M.left) (oneClass M.right) β u ∈
    chSpan T (Chart M.left.dim) (Chart M.right.dim) P M.P.coords M.Q.coords

variable {M : Marking H J} {P : Coordinates I X} {β : S → DR T X 2}
    {u v : S → End ℚ H}

theorem Represents.add (h : Represents M P β u) (g : Represents M P β v) :
    Represents M P β (fun i => u i + v i) := by
  unfold Represents
  rw [fullClass_add]
  exact Submodule.add_mem _ h g

set_option maxHeartbeats 550000 in
theorem Represents.map (h : Represents M P β u) (N : Marking G K)
    {p : H →ₗ[ℚ] G} {q : G →ₗ[ℚ] H} (hp : Compatible J K p) (hq : Compatible K J q) :
    Represents N P β (fun i => p ∘ₗ u i ∘ₗ q) := by
  obtain ⟨f,hf,r,hr,ha,ef⟩ := act M.left N.left hp
  obtain ⟨g,hg,s,hs,hb,eg⟩ := act M.right N.right hq.dual
  exact full_mem hf hg N.P.group.sep N.Q.group.sep M.P.group.sep M.Q.group.sep
    (ef M.P N.P) (eg M.Q N.Q) hr hs ha hb M.left.basis N.left.basis β u h

end

end TruthMines.ElevenTwist
