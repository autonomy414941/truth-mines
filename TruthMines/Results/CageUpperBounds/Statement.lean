module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card

/-!
# Statements for Cage Order Upper Bounds (`n(7, 10) ≤ 15,062` and `n(8, 9) ≤ 34,453`)

Canonical `(k, g)`-graph and cage order upper-bound definitions over Mathlib's `SimpleGraph`,
together with the two headline cage-order upper-bound claims:
* `n(7, 10) ≤ 15,062` (`Claim.cageOrderBound7_10_proved`),
* `n(8, 9) ≤ 34,453` (`Claim.cageOrderBound8_9_proved`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CageUpperBounds

/-- A finite simple graph `Γ` is a connected `(k, g)`-graph if it is connected, `k`-regular
(`∀ v, Γ.degree v = k`), and has exact girth `Γ.girth = g`. -/
def IsRegularGirthGraph {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (k g : ℕ) : Prop :=
  Γ.Connected ∧ Γ.IsRegularOfDegree k ∧ Γ.girth = g

/-- Upper bound `n(k, g) ≤ n` on the `(k, g)`-cage order: there exists a finite connected
`k`-regular simple graph of exact girth `g` on at most `n` vertices. -/
def CageOrderUpperBound (k g n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Γ : SimpleGraph V) (_ : DecidableRel Γ.Adj),
    Fintype.card V ≤ n ∧ IsRegularGirthGraph Γ k g

/-- Improved upper bound `n(7, 10) ≤ 15,062`. -/
def Claim.cageOrderBound7_10_proved : Prop :=
  CageOrderUpperBound 7 10 15062

/-- Improved upper bound `n(8, 9) ≤ 34,453`. -/
def Claim.cageOrderBound8_9_proved : Prop :=
  CageOrderUpperBound 8 9 34453

end TruthMines.Results.CageUpperBounds
