module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Constructions

/-! # Finite-coordinate neighbourhoods in the topology of pointwise convergence -/

@[expose] public section

namespace TruthMines.Core.Topology.PointwiseMetric

open Set

variable {A Y : Type*} [PseudoMetricSpace Y]

/-- An open set in the topology of pointwise convergence contains a basic neighbourhood of each of
its points. -/
theorem exists_finset_dist_lt {V : Set (A → Y)} (hV : IsOpen V) {f : A → Y} (hf : f ∈ V) :
    ∃ (I : Finset A) (ε : ℝ), 0 < ε ∧ ∀ f', (∀ y ∈ I, dist (f' y) (f y) < ε) → f' ∈ V := by
  classical
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hV f hf
  have h1 : ∀ y ∈ I, ∃ ε > 0, Metric.ball (f y) ε ⊆ u y := fun y hy =>
    Metric.isOpen_iff.mp (hu y hy).1 _ (hu y hy).2
  choose! ε hε hball using h1
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, 1, one_pos, fun f' _ => hIu (by simp)⟩
  · refine ⟨I, I.inf' hne ε, (Finset.lt_inf'_iff hne).mpr hε, fun f' h => hIu fun y hy => ?_⟩
    exact hball y hy (Metric.mem_ball.mpr ((h y hy).trans_le (Finset.inf'_le ε hy)))

end TruthMines.Core.Topology.PointwiseMetric
