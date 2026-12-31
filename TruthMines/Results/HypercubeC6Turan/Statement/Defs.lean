module

public import TruthMines.Core.Combinatorics.Hypercube.Basic

/-! The C₆-free predicate over the shared native finite hypercube graph. -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC6Turan

export TruthMines.Core.Combinatorics.Hypercube (QVert hypercubeGraph edgeDensity)

/-- A graph `G` on `Qₙ` contains a 6-cycle `C₆`. -/
def HasC6 {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  ∃ f : Fin 6 ↪ QVert n, ∀ k : Fin 6, G.Adj (f k) (f (k + 1))

/-- A subgraph `G ≤ Qₙ` is `C₆`-free. -/
def IsC6Free {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  G ≤ hypercubeGraph n ∧ ¬ HasC6 G

end TruthMines.Results.HypercubeC6Turan
