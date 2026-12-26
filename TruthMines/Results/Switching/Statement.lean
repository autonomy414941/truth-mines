module

public import TruthMines.Core.Combinatorics.StrongProductCapacity
public import TruthMines.Results.HaemersProduct.Statement

/-!
# Statements for failure of the Shannon OR-capacity product rule at exactly six

Declares `orCapacity` and `Claim.threshold_six`, settling the case six in
Section 6 of Zeiss (arXiv:2610.41977).
-/

@[expose] public noncomputable section

open scoped Classical
open SimpleGraph TruthMines.Core.Combinatorics TruthMines.Results.HaemersProduct

namespace TruthMines.Results.Switching

def orCapacity {V : Type} [Fintype V] (G : SimpleGraph V) := shannonCapacity Gᶜ

/-- A counterexample at smaller factor capacity exactly six, even with
a complete factor. Both inputs are finite simple graphs. -/
def Claim.threshold_six : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    6 < orCapacity G ∧ orCapacity (completeGraph (Fin 6)) = 6 ∧
      orCapacity (categorical G (completeGraph (Fin 6))) < 6

end TruthMines.Results.Switching
