module

public import TruthMines.Core.Combinatorics.GraphConstructions
public import TruthMines.Core.Combinatorics.FractionalHaemers.Definitions

/-!
# Statements for the fractional Haemers bound of a generalized Mycielskian

Uses the canonical Mycielski graph and fractional Haemers parameter in the headline theorem
`Claim.csonka`, proving Csonka's conjecture (arXiv:2507.09811, p. 6).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.MycielskiHaemers

open TruthMines.Core.Combinatorics TruthMines.Core.Combinatorics.FractionalHaemers

/-- Csonka's conjecture for every nonempty finite graph, every field,
and every positive number of layers. Here the number of layers is r+1. -/
def Claim.csonka.{u_1} : Prop :=
  ∀ {V : Type} [Nonempty V] [Fintype V] (G : SimpleGraph V) (K : Type u_1) [Field K] (r : ℕ),
    bound (mycielski G r) K =
      bound G K + 1 / ∑ i ∈ range (r + 1), (bound G K - 1) ^ i

end TruthMines.Results.MycielskiHaemers
