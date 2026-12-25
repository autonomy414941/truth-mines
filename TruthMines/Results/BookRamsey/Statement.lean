module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Statement: Book Ramsey numbers with a gap of four

States `Claim.gap_four` (`R(B_a, B_{a+4}) ≤ 4a + 9` for all `a ≠ 66`) and
`Claim.gap_four_iff` (avoiding colourings on `4a + 9` vertices are precisely
strongly regular graphs `SRG(273, 136, 65, 70)` at `a = 66`).
-/

@[expose] public section

namespace TruthMines.Results.BookRamsey

open Finset SimpleGraph

universe u

/-- Edges coloured true are red. The diagonal is unused. -/
structure Colouring (V : Type*) where
  edge : V → V → Bool
  sym : ∀ i j, edge i j = edge j i

namespace Colouring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Colouring V)

/-- The pages of a monochromatic book with spine `ij`. -/
def pages (i j : V) := univ.filter fun k => k ≠ i ∧ k ≠ j ∧
  G.edge i k = G.edge i j ∧ G.edge j k = G.edge i j

/-- No red book of size `a` and no blue book of size `a + 4`. -/
def Avoids (a : ℕ) : Prop :=
  ∀ i j, i ≠ j → (G.pages i j).card < if G.edge i j then a else a + 4

end Colouring

/-- Colour the edges of `G` red and the remaining pairs blue. -/
def colour {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : Colouring V where
  edge i j := decide (G.Adj i j)
  sym i j := by simp [adj_comm]

/-- The upper bound `R(B_a, B_{a+4}) ≤ 4a + 9` away from `a = 66`. -/
def Claim.gap_four : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : Colouring V) {a : ℕ},
    Fintype.card V = 4 * a + 9 → a ≠ 66 →
    ∃ i j, i ≠ j ∧ (if G.edge i j then a else a + 4) ≤ (G.pages i j).card

/-- The sole exceptional parameter is equivalent to a specific strongly
regular graph existence question. This is a pointwise equivalence. -/
def Claim.gap_four_iff : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {a : ℕ},
    Fintype.card V = 4 * a + 9 →
    ((colour G).Avoids a ↔ a = 66 ∧ G.IsSRGWith 273 136 65 70)

end TruthMines.Results.BookRamsey
