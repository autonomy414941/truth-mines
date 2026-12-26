module

public import TruthMines.Core.Combinatorics.SimplicialComplex
public import TruthMines.Core.Combinatorics.StanleyDecomposition
public import Mathlib.Data.Fintype.Prod

/-!
# Statement: A linear Stanley depth deficit in tensor powers

Specification for `power_bound` and `linear_deficit` on the quotient side of
Katthän's *Betti Posets and the Stanley Depth*, Remark 2.5(3) and Theorem 3.1.
-/

@[expose] public section

namespace TruthMines.Results.StanleyDeficit

open Finset Core.Combinatorics

export TruthMines.Core.Combinatorics (Space)

/-- Standard monomials of the join, or equivalently of the tensor power
on disjoint sets of variables. -/
def Standard {I V : Type} [Fintype V] (K : Set (Finset V)) (a : I × V → ℕ) : Prop :=
  ∀ i, (univ.filter fun v => 0 < a (i, v)) ∈ K

/-- Finitely many free Stanley spaces whose monomial sets partition
the set of standard monomials. -/
structure Decomposition {I V : Type} [Fintype V]
    (K : Set (Finset V)) (P : Finset (Space (I × V))) : Prop where
  free : ∀ p ∈ P, ∀ a, p.contains a → Standard K a
  partition : ∀ a, Standard K a → ∃! p, p ∈ P ∧ p.contains a

/-- For each nonpartitionable pure complex, at least one summand has
deficit at least the number of copies divided by the number of faces.
The summands may couple different factors arbitrarily. -/
def Claim.power_bound : Prop :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {K : Set (Finset V)} {r : ℕ} {P : Finset (Space (I × V))} [Fintype K],
    Complex K → (∀ f, Facet K f → f.card = r) → ¬Partitionable K → Decomposition K P →
      ∃ p ∈ P, Fintype.card K * p.free.card + Fintype.card I ≤
        Fintype.card K * (Fintype.card I * r)

/-- One fixed nonempty pure constructible complex gives a linear gap
under tensor powers. The number of faces is a fixed positive denominator.
The quantified decompositions exist for every number of copies. -/
def Claim.linear_deficit : Prop :=
  ∃ (V : Type) (_ : Fintype V) (K : Set (Finset V)) (_ : Fintype K) (r : ℕ),
    0 < r ∧ 0 < Fintype.card K ∧ Complex K ∧ (∀ f, Facet K f → f.card = r) ∧
    Constructible r K ∧ ∀ n : ℕ,
      (∃ P : Finset (Space (Fin n × V)), Decomposition K P) ∧
      ∀ P : Finset (Space (Fin n × V)), Decomposition K P →
        ∃ p ∈ P, Fintype.card K * p.free.card + n ≤ Fintype.card K * (n * r)

end TruthMines.Results.StanleyDeficit
