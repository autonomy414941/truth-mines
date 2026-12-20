import TruthMines.CirculantBases.Circulants
import TruthMines.FixedOrderBases.Limit
import TruthMines.FixedOrderBases.Quiet

/-! # The undirected degree–diameter constant and a relaxation with holes -/

open Finset CirculantBases TruthMines.FixedOrderBases TruthMines.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.UndirectedCirculants

/-- Largest possible order with exact degree and diameter, optionally requiring
the order to be a multiple of L. The empty supremum in ℕ is zero. -/
noncomputable def extremum (h L d : ℕ) : ℕ :=
  sSup {n : ℕ | 0 < n ∧ L ∣ n ∧ Circulant h 2 d n}

/-- A symmetric list of at most d jumps that covers all but E targets.
Zero is free for padding, and repetitions are allowed. -/
def Almost (h d E n : ℕ) : Prop :=
  ∃ (A H : Finset (ZMod n)), 0 ∈ A ∧ A.card ≤ d+1 ∧ (∀ x ∈ A, -x ∈ A) ∧ H.card ≤ E ∧
    ∀ x ∉ H, ∃ f : Fin h → ZMod n, (∀ i, f i ∈ A) ∧ ∑ i, f i = x

noncomputable def relaxed (h d E : ℕ) : ℕ :=
  sSup {n : ℕ | 0 < n ∧ Almost h d E n}

/-- The candidates for the constant. Every target, including zero, must
admit h signed summands with distinct indices of the list a. -/
def rates (h : ℕ) : Set ℝ :=
  {x | ∃ t w : ℕ, 0 < t ∧ 0 < w ∧ (∃ a : Fin t → ZMod w, Restricted h 2 w a) ∧
    x = (w : ℝ) / (2 * t : ℝ) ^ h}

noncomputable def coefficient (h : ℕ) := sSup (rates h)

end TruthMines.UndirectedCirculants
