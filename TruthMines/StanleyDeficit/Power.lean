module

public import TruthMines.StanleyDeficit.Lines
public import TruthMines.StanleyDeficit.Sizes
public import TruthMines.StanleyDeficit.Support
public import TruthMines.NonpartitionableBall.Counterexample

/-!
# A linear Stanley depth deficit in tensor powers

For the quotient side of Katthän's *Betti Posets and the Stanley Depth*,
Remark 2.5(3) and Theorem 3.1. We bound every Stanley decomposition in
the standard exponent model of a face ring. The base complex is pure
and constructible, so its rank is the ordinary depth by the classical
Cohen–Macaulay theorem.
-/

@[expose] public section

namespace TruthMines.StanleyDeficit

open Finset

open Core.Combinatorics NonpartitionableBall

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {K : Set (Finset V)} {r : ℕ} {P : Finset (Space (I × V))}

/-- For each nonpartitionable pure complex, at least one summand has
deficit at least the number of copies divided by the number of faces.
The summands may couple different factors arbitrarily. -/
theorem power_bound [Fintype K] (hc : Complex K) (hr : ∀ f, Facet K f → f.card = r)
    (hn : ¬Partitionable K) (h : Decomposition K P) :
    ∃ p ∈ P, Fintype.card K * p.free.card + Fintype.card I ≤
      Fintype.card K * (Fintype.card I * r) := by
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
theorem linear_deficit :
    ∃ (V : Type) (_ : Fintype V) (K : Set (Finset V)) (_ : Fintype K) (r : ℕ),
      0 < r ∧ 0 < Fintype.card K ∧ Complex K ∧ (∀ f, Facet K f → f.card = r) ∧
      Constructible r K ∧ ∀ n : ℕ,
        (∃ P : Finset (Space (Fin n × V)), Decomposition K P) ∧
        ∀ P : Finset (Space (Fin n × V)), Decomposition K P →
          ∃ p ∈ P, Fintype.card K * p.free.card + n ≤ Fintype.card K * (n * r) := by
  classical
  obtain ⟨V, _, K, d, hc, hr, hcon, _, hn⟩ := exists_nonpartitionable
  let := Fintype.ofFinite K
  let : Nonempty K := ⟨⟨∅, hc.1⟩⟩
  refine ⟨V, inferInstance, K, inferInstance, d + 1, Nat.succ_pos _, Fintype.card_pos, hc, hr,
    hcon, fun n => ⟨exists_decomposition (Fin n) K, ?_⟩⟩
  intro P h
  simpa only [Fintype.card_fin] using power_bound hc hr hn h

end TruthMines.StanleyDeficit
