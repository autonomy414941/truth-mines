module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators

/-!
# Metric distortion with aggregate pairwise comparisons and individual ballot prefixes

The prefix lower bound uses ten voters. The metric definitions allow any finite electorate.
Candidate names carry no restrictions on the rule. In particular we make no
neutrality or anonymity assumption.
See Charikar and Ramakrishnan, *Metric Distortion Bounds for Randomized Social Choice*
(SODA 2022), §7, for the pairwise matrix plus plurality question.
-/

@[expose] public section

namespace TruthMines.MetricVoting

abbrev Voter := Fin 5 × Bool
abbrev Candidate (k n : ℕ) := (Fin 5 × Fin k) ⊕ Fin n
abbrev Profile (C : Type) := Voter → C → ℕ

variable {V C : Type} [Fintype C]

/-- Each rank map is a permutation of the integers from zero to the candidate count minus one.
Lower ranks are preferred. -/
def Valid (P : V → C → ℕ) : Prop :=
  ∀ v, Function.Injective (P v) ∧ ∀ c, P v c < Fintype.card C

/-- Number of voters placing the first named candidate ahead of the second. -/
def votes (P : Profile C) (a b : C) : ℕ :=
  ∑ v, if P v a < P v b then 1 else 0

/-- The same ordered top k for each named voter and the same counts for all ordered pairs. -/
def Agree (k : ℕ) (P Q : Profile C) : Prop :=
  (∀ v c, min k (P v c) = min k (Q v c)) ∧ ∀ a b, votes P a b = votes Q a b

structure Lottery (C : Type) [Fintype C] where
  prob : C → ℝ
  nonneg : ∀ c, 0 ≤ prob c
  total : ∑ c, prob c = 1

/-- Rankings must be realized strictly on the disjoint union of voters and candidates.
A metric (as opposed to a pseudometric) separates all the labels. -/
def Realizes (P : V → C → ℕ) (d : MetricSpace (V ⊕ C)) : Prop :=
  ∀ v a b, P v a < P v b →
    d.dist (.inl v) (.inr a) < d.dist (.inl v) (.inr b)

def cost [Fintype V] (d : MetricSpace (V ⊕ C)) (c : C) : ℝ :=
  ∑ v : V, d.dist (.inl v) (.inr c)

/-- A positive minimum cost and expected cost strictly larger than D times that minimum. -/
def Beats [Fintype V] (P : V → C → ℕ) (p : Lottery C) (D : ℝ) : Prop :=
  ∃ (d : MetricSpace (V ⊕ C)) (a : C), Realizes P d ∧
    0 < cost d a ∧ (∀ b, cost d a ≤ cost d b) ∧
    D * cost d a < ∑ b, p.prob b * cost d b

end TruthMines.MetricVoting
