module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for the abelian Cayley counterexample to Sidorenko's inequality

Declares the 35-vertex, 66-edge bipartite incidence graph `H` (from `faces`),
`homCount`, `homDensity`, `edgeDensity` (adapted from `openai/math`, Lean family 161,
Apache-2.0), and the headline theorems `Claim.exists_abelian_cayley_counterexample`
and `Claim.exists_simple_graph`.
-/

@[expose] public section

namespace OAI

namespace SidorenkoCounterexample

def faces : Fin 22 → Finset (Fin 13) := ![
  {0,1,3}, {0,1,9}, {0,2,3}, {0,2,9}, {1,3,10}, {1,7,10},
  {1,7,12}, {1,9,12}, {2,3,4}, {2,4,9}, {3,4,11}, {3,10,11},
  {4,8,9}, {4,8,11}, {5,6,7}, {5,6,11}, {5,7,10}, {5,10,11},
  {6,7,12}, {6,8,11}, {6,8,12}, {8,9,12}]

abbrev PatternVertex := Fin 13 ⊕ Fin 22

def incidence : PatternVertex → PatternVertex → Prop
  | .inl i, .inr j => i ∈ faces j
  | .inr j, .inl i => i ∈ faces j
  | _, _ => False

def H : SimpleGraph PatternVertex where
  Adj := incidence
  symm.symm := by intro u v; cases u <;> cases v <;> simp [incidence]
  loopless.irrefl := by intro u; cases u <;> simp [incidence]

noncomputable def homCount {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card {f : V → W // ∀ u v, F.Adj u v → G.Adj (f u) (f v)}

noncomputable def homDensity {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (homCount F G : ℝ) / (Nat.card W : ℝ) ^ Nat.card V

noncomputable def edgeDensity {W : Type*} (G : SimpleGraph W) : ℝ :=
  2 * (Nat.card G.edgeSet : ℝ) / (Nat.card W : ℝ) ^ 2

end SidorenkoCounterexample

end OAI

namespace TruthMines.Results.AbelianSidorenko

open OAI.SidorenkoCounterexample Finset

/-- There is a finite abelian group and a symmetric subset excluding zero
whose simple Cayley graph violates the Sidorenko bound. The sum counts all
maps from the incidence graph, allowing repeated vertex labels. -/
def Claim.exists_abelian_cayley_counterexample : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (S : Finset G),
    0 ∉ S ∧ (∀ x, -x ∈ S ↔ x ∈ S) ∧
    (∑ x : Fin 13 → G, ∑ y : Fin 22 → G, ∏ j : Fin 22, ∏ i ∈ faces j,
      if x i - y j ∈ S then (1:ℝ) else 0) <
        (Fintype.card G : ℝ)^35 * ((S.card : ℝ) / Fintype.card G)^66

/-- A simple Cayley graph over a finite abelian group with strictly fewer
homomorphisms from the bipartite graph H than the Sidorenko bound.
The two summands of `PatternVertex` give the bipartition. By definition
`incidence` is false on pairs from the same summand. -/
def Claim.exists_simple_graph : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Finset G) (C : SimpleGraph G),
    0 ∉ S ∧ (∀ x, -x ∈ S ↔ x ∈ S) ∧ (∀ x y, C.Adj x y ↔ x-y ∈ S) ∧
    homDensity H C < (edgeDensity C) ^ Nat.card H.edgeSet

end TruthMines.Results.AbelianSidorenko
