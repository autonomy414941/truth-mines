module

public import TruthMines.Results.StanleyDeficit.Statement
import TruthMines.Results.StanleyDeficit.Lines
import TruthMines.Results.StanleyDeficit.Sizes
import TruthMines.Results.StanleyDeficit.Support
import TruthMines.Results.NonpartitionableBall.Solution

/-!
# A linear Stanley depth deficit in tensor powers

For the quotient side of Katthän's *Betti Posets and the Stanley Depth*,
Remark 2.5(3) and Theorem 3.1. We bound every Stanley decomposition in
the standard exponent model of a face ring. The base complex is pure
and constructible, so its rank is the ordinary depth by the classical
Cohen–Macaulay theorem.
-/

namespace TruthMines.Results.StanleyDeficit

open Finset Core.Combinatorics NonpartitionableBall

/-- For each nonpartitionable pure complex, at least one summand has
deficit at least the number of copies divided by the number of faces.
The summands may couple different factors arbitrarily. -/
public theorem power_bound : Claim.power_bound := by
  intro V I _ _ _ _ K r P _ hc hr hn h
  classical
  let : Nonempty K := ⟨⟨∅, hc.1⟩⟩
  let bad (w : I → K) (i : I) := ¬Facet K (Space.top (h.owner w) i)
  have he (i) (w : I → K) : ∃ x, bad (Function.update w i x) i := by
    by_contra hb
    exact hn (h.line w i (fun x => by_contra fun hx => hb ⟨x, hx⟩))
  obtain ⟨w, hw⟩ := many_bad bad he
  refine ⟨h.owner w, (h.owned w).1, ?_⟩
  apply (Nat.add_le_add_left hw _).trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Space.cost _ (h.owned w).1 h hr)

/-- One fixed nonempty pure constructible complex gives a linear gap
under tensor powers. The number of faces is a fixed positive denominator.
The quantified decompositions exist for every number of copies. -/
public theorem linear_deficit : Claim.linear_deficit := by
  classical
  obtain ⟨V, _, K, d, hc, hr, hcon, _, hn⟩ := exists_nonpartitionable
  let := Fintype.ofFinite K
  let : Nonempty K := ⟨⟨∅, hc.1⟩⟩
  refine ⟨V, inferInstance, K, inferInstance, d + 1, Nat.succ_pos _, Fintype.card_pos, hc, hr,
    hcon, fun n => ⟨exists_decomposition (Fin n) K, ?_⟩⟩
  intro P h
  simpa only [Fintype.card_fin] using power_bound hc hr hn h

end TruthMines.Results.StanleyDeficit
