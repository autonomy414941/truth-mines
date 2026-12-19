import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Locating-dominating codes of the king grid: definitions

The king grid is the graph on `ℤ × ℤ` in which two distinct vertices are adjacent when both
of their coordinates differ by at most one (the moves of a chess king). For `r : ℕ` the
radius-`r` ball `B_r(v)` is the set of vertices at graph distance at most `r` from `v`.

A set `C` of vertices is a radius-`r` locating-dominating code if every vertex outside `C`
has a nonempty trace `B_r(v) ∩ C`, and distinct vertices outside `C` have distinct traces.
Its (upper) density is measured in the centred square boxes `[-n, n]²`.
-/

set_option autoImplicit false

namespace TruthMines.KingLocatingDominating

open Filter

/-- The king grid on `ℤ × ℤ`. -/
def kingGrid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun p q => |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

/-- The radius-`r` ball of the king grid: vertices at graph distance at most `r` from `v`. -/
def ball (r : ℕ) (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {u | kingGrid.edist u v ≤ r}

/-- `C` is a radius-`r` locating-dominating code of the king grid: every vertex outside `C`
has a nonempty trace `B_r(v) ∩ C`, and distinct vertices outside `C` have distinct traces. -/
def IsLocatingDominating (r : ℕ) (C : Set (ℤ × ℤ)) : Prop :=
  (∀ v, v ∉ C → (ball r v ∩ C).Nonempty) ∧
    ∀ u v, u ∉ C → v ∉ C → ball r u ∩ C = ball r v ∩ C → u = v

/-- The centred box `[-n, n]²`. -/
def box (n : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n

/-- Upper density of a vertex set, measured in the boxes `[-n, n]²`. -/
noncomputable def upperDensity (C : Set (ℤ × ℤ)) : ℝ :=
  limsup (fun n : ℕ => ((C ∩ box n).ncard : ℝ) / (2 * n + 1) ^ 2) atTop

end TruthMines.KingLocatingDominating
