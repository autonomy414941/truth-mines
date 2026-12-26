module

public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Statement: No additive bound for ample completions of partial cubes

Specification for `partial_cube_gap`, answering Chepoi, Knauer and Philibert's
question on additive bounds for ample completions of partial cubes.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap

open Finset
open scoped symmDiff

/-- The subgraph induced by C in the Hamming cube is isometric. -/
def Isometric {X : Type} [DecidableEq X] (C : Finset (Finset X)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ w : ℕ → Finset X,
    w 0 = x ∧ w (x ∆ y).card = y ∧
    (∀ i ≤ (x ∆ y).card, w i ∈ C) ∧
    ∀ i < (x ∆ y).card, (w i ∆ w (i + 1)).card = 1

/-- Finite isometric subgraphs of Hamming cubes, using all coordinates,
with an unbounded additive gap to every ample superclass. -/
def Claim.partial_cube_gap : Prop :=
  ∀ n : ℕ,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C : Finset (Finset V)),
      ∅ ∈ C ∧ (∀ i, ∃ t ∈ C, i ∈ t) ∧ Isometric C ∧ C.vcDim = 3 * n ∧
        ∀ D : Finset (Finset V), C ⊆ D → D.card = D.shatterer.card → 4 * n ≤ D.vcDim

end TruthMines.Results.PartialCubeGap
