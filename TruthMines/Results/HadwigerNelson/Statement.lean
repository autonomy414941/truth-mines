module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card

/-!
# Statement: Six-Colouring Unit-Distance Graphs of at Most 348,200 Edges
-/

@[expose] public section

namespace TruthMines.Results.HadwigerNelson

/-- The real Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Every family of at most 348,200 unit segments in the real Euclidean plane
admits a six-colouring separating the endpoints of every segment. -/
def Claim.six_colours_of_card_le : Prop :=
  ∀ {E : Finset (Plane × Plane)},
    (∀ e ∈ E, dist e.1 e.2 = 1) → E.card ≤ 348200 →
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2

end TruthMines.Results.HadwigerNelson
