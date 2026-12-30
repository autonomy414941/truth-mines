module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# A sharp logarithmic bound for the squared Hadamard Poincaré constant

A permutation gives one undirected edge from every vertex, with multiplicity.
We use the union of 26 such layers. Thus every vertex has degree 52, counting
loops twice. Uniform sampling of the listed edges gives the same distance
average as uniform sampling of oriented edges. The expansion condition counts
distinct neighbours and even uses just the listed forward directions.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-- Squared diagonals of a quadrilateral are bounded by the squared sides.
Every CAT(0) space satisfies this inequality. -/
def Quadrilateral (X : Type) [PseudoMetricSpace X] : Prop :=
  ∀ a b c d : X, dist a c ^ 2 + dist b d ^ 2 ≤
    dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2

/-- Mean square over a pair of independently sampled vertices. -/
def pair {I X : Type} [Fintype I] [PseudoMetricSpace X] (f : I → X) : ℝ :=
  𝔼 i, 𝔼 j, dist (f i) (f j) ^ 2

/-- Mean square along a uniform edge. -/
def step {I X : Type} [Fintype I] [PseudoMetricSpace X]
    (P : Fin 26 → Equiv.Perm I) (f : I → X) : ℝ :=
  𝔼 t, 𝔼 i, dist (f i) (f (P t i)) ^ 2

/-- Forward images alone have size at least 3/2 times the size of each
set on at most half the vertices. -/
def Expands {I : Type} [Fintype I] (P : Fin 26 → Equiv.Perm I) : Prop :=
  ∀ S : Finset I, 2 * S.card ≤ Fintype.card I →
    3 * S.card ≤ 2 * (univ.biUnion fun t => S.image (P t)).card

/-- The general existence question in Tomar, Question 8.1 (version 2).
The same bounded-degree expander works for every quadrilateral target.
The constant is uniform in the order of the graph. -/
def Claim.optimal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
    ∃ (I : Type) (_ : Fintype I) (P : Fin 26 → Equiv.Perm I),
      M + 2 ≤ Fintype.card I ∧ Expands P ∧
        ∀ (X : Type) [PseudoMetricSpace X], Quadrilateral X →
          ∀ f : I → X, pair f ≤ C * Real.log (Fintype.card I) * step P f

end TruthMines.Results.HadamardCeiling
