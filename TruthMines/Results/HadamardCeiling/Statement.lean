module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Analysis.Real.Sqrt

/-!
# Hadamard Poincaré constants and a sharp ceiling on wire tests

In the squared-distance assertion, a permutation gives one undirected edge from every vertex, with multiplicity.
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

/-- Midpoint comparison, also known as the CN inequality. For complete
metric spaces this is the midpoint characterization of CAT(0). -/
def CN (X : Type) [MetricSpace X] : Prop :=
  ∀ a b : X, ∃ z : X, ∀ x : X,
    dist x z ^ 2 ≤ (dist x a ^ 2 + dist x b ^ 2) / 2 - dist a b ^ 2 / 4

/-- One branch of the trivalent graph. Start with a vertical matching
from the roots to time 0. For each t<L connect time 2t to time 2t+1
by both the identity and permutation matchings, then connect time 2t+1
to time 2t+2 by the identity matching. Costs are per label. -/
def branchCost {I X : Type} [Fintype I] [MetricSpace X]
    (L : ℕ) (P : ℕ → Equiv.Perm I) (r : I → X) (g : ℕ → I → X) : ℝ :=
  (𝔼 x, dist (r x) (g 0 x)) + ∑ t ∈ range L, 𝔼 x,
    (dist (g (2*t) x) (g (2*t+1) x) +
      dist (g (2*t) x) (g (2*t+1) (P t x)) +
      dist (g (2*t+1) x) (g (2*t+2) x))

/-- A universal wire test with unit coefficient. For each N≥2 choose
between N and 2N labels. Join two copies of the branch to the same roots.
Give each root in any selected set S a pendant exterior edge. For every
placement there is a hub among the vertices whose total distance to
the exterior leaves is at most the total length of all the edges.
In particular one can choose |S| = N. The edge count is
|S| + 2(1+3L)|I| = O(N √log N). -/
def Claim.wire : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
    ∃ (I : Type) (_ : Fintype I) (L : ℕ) (P : ℕ → Equiv.Perm I),
      N ≤ Fintype.card I ∧ Fintype.card I ≤ 2*N ∧
      (L : ℝ) ≤ K * Real.sqrt (Real.log N) ∧
      ∀ (S : Finset I) (X : Type) [MetricSpace X] [CompleteSpace X], CN X →
        ∀ (f r : I → X) (g : Bool → ℕ → I → X),
          ∃ (b : Bool) (t : ℕ) (y : I), t ≤ 2*L ∧
            (∑ x ∈ S, dist (f x) (g b t y)) ≤
              (∑ x ∈ S, dist (f x) (r x)) +
                Fintype.card I * (branchCost L P r (g false) + branchCost L P r (g true))

end TruthMines.Results.HadamardCeiling
