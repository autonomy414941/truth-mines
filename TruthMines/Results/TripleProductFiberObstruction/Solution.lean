/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement
import TruthMines.Results.TripleProductFiberObstruction.Specialization
import TruthMines.Results.TripleProductFiberObstruction.Recovery
import TruthMines.Results.TripleProductFiberObstruction.Existence
import TruthMines.Results.TripleProductFiberObstruction.Hankel
import TruthMines.Results.TripleProductFiberObstruction.Attainment

/-!
# Finite recovery on circles and nullity in the Plancherel class

Use the actual ramified Tate factors to obtain an invariant closed
subspace. Specialize its continuous observations at any two points on
the same circle. The readout is common, so the comparison of the two
Artin Euler ratios survives unrelated exceptional factors. Locate one
of their common roots, then integrate the resulting fiber bound.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory

public theorem fiberRecovery : Claim.fiberRecovery := by
  refine ⟨inducing_exists, ?_⟩
  intro D
  have hH := hankel_exists D
  refine ⟨hH,attainment D hH,?_⟩
  intro Y ι _ μ ν hμ h ho k w β rule S
  have bound (x : Circle) (s : Side) (hx : (x,s) ∈ S) :
      {y | (y,s) ∈ S} ⊆ (candidates x s.1 (w s) (β s) : Set Circle) := by
    intro y hy
    have he : (fun j => h j (y,s)) = fun j => h j (x,s) := by
      funext j
      obtain ⟨v,b,hv,hb,ht⟩ := ho j
      exact coefficient_eq hμ (stable_orbit D hμ hv hb) ht x y s
    simp only [S, successes, Set.mem_ofPred_eq, twists] at hx hy
    rw [information_eq D x y s, he] at hy
    exact recovered hx hy
  refine ⟨fun x s hx => ⟨bound x s hx,candidates_card _ _ _ _⟩, null_of_finite_fibers hμ ?_⟩
  intro s
  rcases ({y | (y,s) ∈ S} : Set Circle).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he]
    exact Set.finite_empty
  · exact (Finset.finite_toSet _).subset (bound x s hx)

end TruthMines.Results.TripleProductFiberObstruction
