module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Finitely many sites for cuts of bounded size

Represent a graph by a family of matchings. A matching swaps the endpoints
of each edge and fixes unmatched vertices. Parallel edges can occur in
different matchings. All quantities count individual edges.
-/

@[expose] public section

namespace TruthMines.Results.LocalCarving

open Finset
open scoped BigOperators Classical

variable {V L C : Type}

/-- The ordinary edge boundary. Exactly one endpoint of each crossing
edge is counted. -/
noncomputable def boundary [Fintype L] (s : L → V → V) (U : Finset V) : ℕ :=
  ∑ i, #(U.filter fun u => s i u ∉ U)

/-- Ordered colour counts at one matching. -/
noncomputable def traffic (g : V → V) (τ : V → C) (U : Finset V) (a b : C) : ℕ :=
  #(U.filter fun u => τ u = a ∧ τ (g u) = b)

/-- Total positive discrepancy. Each unordered pair of different colours
contributes the absolute difference of its forward and backward counts. -/
noncomputable def imbalance [Fintype L] [Fintype C] (s : L → V → V) (τ : V → C)
    (U : Finset V) : ℕ :=
  ∑ i, ∑ a, ∑ b, (traffic (s i) τ U a b - traffic (s i) τ U b a)

/-- One finite palette, chosen before the graph, can resolve every small
test into actual cuts whose total cardinality is preserved. The cuts
may overlap or coincide. They need not lie within the original test. -/
def Claim.resolution : Prop :=
  ∀ (L : Type) [Fintype L] (k : ℕ), ∃ (C : Type) (_ : Fintype C),
    ∀ (V : Type) [Fintype V] (s : L → V → V), (∀ i, Function.Involutive (s i)) →
      ∃ τ : V → C, (∀ i v, τ (s i v) = τ v → s i v = v) ∧
        ∀ U : Finset V, #U ≤ k → ∃ W : ℕ → Finset V,
          (∑ j ∈ range #U, #(W j)) = #U ∧
          (∑ j ∈ range #U, boundary s (W j)) ≤ imbalance s τ U

/-- A width-bounded hierarchy. With strict set to false, an element may
occur at multiple leaves and child supports may overlap. -/
inductive Layout (f : Finset V → ℕ) (K : ℕ) (strict : Bool) : Finset V → Prop where
  | empty (h : f ∅ ≤ K) : Layout f K strict ∅
  | one (x : V) (h : f {x} ≤ K) : Layout f K strict {x}
  | join {A B} (L : Layout f K strict A) (R : Layout f K strict B)
      (h : f (A ∪ B) ≤ K) (hd : strict = true → Disjoint A B) :
      Layout f K strict (A ∪ B)

/-- Uncrossing for a nonnegative integer submodular and posimodular
function vanishing at the empty set. Allowing repeated leaves cannot
decrease the optimum. -/
def Claim.uncrossing : Prop :=
  ∀ (V : Type) (f : Finset V → ℕ) (K : ℕ), f ∅ = 0 →
    (∀ A B, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) →
    (∀ A B, f (A \ B) + f (B \ A) ≤ f A + f B) →
    ∀ A, Layout f K false A → Layout f K true A

/-- Number of records for radius r when the graph is the union of D
matchings. For logarithmic radius the logarithm of this bound is polynomial
in the test size for fixed D. -/
def recordCount (D r : ℕ) : ℕ :=
  (((D+1)^(r+1))^2+1)^((D+1)^r)

/-- One may reduce the required radius to logarithmic by allowing a
small fraction of the vertices to be discarded. A lost vertex is charged
at most one boundary edge per matching in addition to the original
imbalance. The same palette works simultaneously for every test. -/
def Claim.approximation : Prop :=
  ∀ (L : Type) [Fintype L] (k r m : ℕ), 0 < m → k * m^r < (m+1)^r →
    ∃ (C : Type) (_ : Fintype C), Fintype.card C ≤ recordCount (Fintype.card L) r ∧
      ∀ (V : Type) [Fintype V] (s : L → V → V), (∀ i, Function.Involutive (s i)) →
        ∃ τ : V → C, (∀ i v, τ (s i v) = τ v → s i v = v) ∧
          ∀ U : Finset V, #U ≤ k → ∃ W : ℕ → Finset V,
            let n := ∑ j ∈ range #U, #(W j)
            n ≤ #U ∧ m * (#U - n) ≤ #U ∧
              (∑ j ∈ range #U, boundary s (W j)) ≤
                imbalance s τ U + Fintype.card L * (#U - n)


end TruthMines.Results.LocalCarving
