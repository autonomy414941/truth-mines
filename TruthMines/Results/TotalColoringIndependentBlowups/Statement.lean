module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Parity
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Sym.Sym2

/-!
# Statements for Total Coloring and One-Factorizations of Independent Blowups

Defines independent graph blowups `indepBlowup`, `uniformBlowup`, weighted degree bounds,
block-list edge colorability, prescribed-base total coloring extension, perfect matchings,
one-factorizations, and the five headline claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TotalColoringIndependentBlowups

open SimpleGraph Finset

section BlowupDefs

variable {V : Type*}

/-- Vertex type of the independent blowup `G[b]`: pairs `⟨v, i⟩` with `v : V` and `i : Fin (b v)`. -/
abbrev BlowupVert (b : V → ℕ) : Type _ :=
  Σ v : V, Fin (b v)

/-- The independent blowup `G[b]` of a simple graph `G` with fiber multiplicities `b : V → ℕ`:
two fiber vertices `p, q` are adjacent iff their base vertices `p.1, q.1` are adjacent in `G`. -/
def indepBlowup (G : SimpleGraph V) (b : V → ℕ) : SimpleGraph (BlowupVert b) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => G.loopless.irrefl p.1 h⟩

instance instDecidableRelIndepBlowupAdj (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ) :
    DecidableRel (indepBlowup G b).Adj :=
  fun p q => inferInstanceAs (Decidable (G.Adj p.1 q.1))

/-- The uniform independent blowup `G(t)` where every base vertex is replaced by an independent set
of size `t`. -/
abbrev uniformBlowup (G : SimpleGraph V) (t : ℕ) : SimpleGraph (BlowupVert (fun _ : V => t)) :=
  indepBlowup G (fun _ => t)

/-- The weighted degree `d_v = ∑_{u ~ v} b_u` of a base vertex `v` in `G[b]`. -/
def weightedDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ) (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, b u

/-- The maximum weighted degree `D = max_v d_v` (`0` when `V` is empty). -/
def maxWeightedDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ) : ℕ :=
  Finset.univ.sup (weightedDeg G b)

end BlowupDefs

section ColoringsAndFactorizations

variable {V W α : Type*}

/-- `c : H.edgeSet → α` is a proper edge coloring of `H` when distinct edges of `H` sharing an
endpoint receive distinct colors. -/
def IsProperEdgeColoring (H : SimpleGraph W) (c : H.edgeSet → α) : Prop :=
  ∀ ⦃e₁ e₂ : H.edgeSet⦄, e₁ ≠ e₂ →
    ∀ w : W, w ∈ (e₁ : Sym2 W) → w ∈ (e₂ : Sym2 W) → c e₁ ≠ c e₂

/-- `indepBlowup G b` admits a proper edge coloring from every block-list assignment of size at
least `k` (all edges in the complete bipartite block over a base edge `uv` receive the same
permitted color set `L s(u, v)`). -/
def HasBlockListEdgeColoring (G : SimpleGraph V) (b : V → ℕ) (k : ℕ) : Prop :=
  ∀ (C : Type) (L : Sym2 V → Finset C),
    (∀ e ∈ G.edgeSet, k ≤ (L e).card) →
    ∃ c : (indepBlowup G b).edgeSet → C,
      (∀ e : (indepBlowup G b).edgeSet, c e ∈ L (Sym2.map Sigma.fst (e : Sym2 (BlowupVert b)))) ∧
      IsProperEdgeColoring (indepBlowup G b) c

/-- `(cv, ce)` is a proper total coloring of `H` when adjacent vertices receive distinct colors,
adjacent edges receive distinct colors, and every edge differs in color from both endpoints. -/
def IsProperTotalColoring (H : SimpleGraph W) (cv : W → α) (ce : H.edgeSet → α) : Prop :=
  (∀ ⦃u v : W⦄, H.Adj u v → cv u ≠ cv v) ∧
  IsProperEdgeColoring H ce ∧
  (∀ ⦃u v : W⦄ (h : H.Adj u v),
    cv u ≠ ce ⟨s(u, v), (SimpleGraph.mem_edgeSet H).mpr h⟩ ∧
    cv v ≠ ce ⟨s(u, v), (SimpleGraph.mem_edgeSet H).mpr h⟩)

/-- Every proper base vertex precoloring of `G` from a palette `P` of size at least `k` extends to a
proper total coloring of `indepBlowup G b` using `P`, with each fiber retaining its base vertex's
color. -/
def HasPrescribedBaseTotalExtension (G : SimpleGraph V) (b : V → ℕ) (k : ℕ) : Prop :=
  ∀ (C : Type) [DecidableEq C] (P : Finset C) (cv₀ : V → C),
    k ≤ P.card →
    (∀ v : V, cv₀ v ∈ P) →
    (∀ ⦃u v : V⦄, G.Adj u v → cv₀ u ≠ cv₀ v) →
    ∃ ce : (indepBlowup G b).edgeSet → C,
      (∀ e : (indepBlowup G b).edgeSet, ce e ∈ P) ∧
      IsProperTotalColoring (indepBlowup G b) (fun p => cv₀ p.1) ce

/-- `M ⊆ H.edgeSet` is a perfect matching (`1`-factor) of `H` when every vertex of `H` lies on a
unique edge in `M`. -/
def IsPerfectMatching (H : SimpleGraph W) (M : Set (Sym2 W)) : Prop :=
  M ⊆ H.edgeSet ∧ ∀ w : W, ∃! e : Sym2 W, e ∈ M ∧ w ∈ e

/-- `H` admits a `1`-factorization when its edge set partitions into pairwise disjoint perfect
matchings (`1`-factors). -/
def HasOneFactorization (H : SimpleGraph W) : Prop :=
  ∃ (k : ℕ) (F : Fin k → Set (Sym2 W)),
    (∀ i : Fin k, IsPerfectMatching H (F i)) ∧
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧
    (⋃ i : Fin k, F i) = H.edgeSet

end ColoringsAndFactorizations

/-- **Even-Multiplicity Independent Blowup Block-List and Prescribed-Base Total Coloring**
(Theorem 1). -/
def EvenBlowupBlockListAndPrescribedTotalColoring : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℕ),
    (∀ v : V, 0 < b v) → (∀ v : V, Even (b v)) →
    HasBlockListEdgeColoring G b (maxWeightedDeg G b) ∧
    HasPrescribedBaseTotalExtension G b (maxWeightedDeg G b + 2)

def Claim.evenBlowupBlockListAndPrescribedTotalColoring_proved : Prop :=
  EvenBlowupBlockListAndPrescribedTotalColoring

/-- **Sharp Regular Uniform-Blowup Factorization and Block-List Threshold** (Theorem 2). -/
def RegularUniformBlowupFactorizationThreshold : Prop :=
  ∀ (r t : ℕ), 0 < r → 0 < t →
    ((∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasBlockListEdgeColoring G (fun _ => t) (r * t)) ↔
      (Even t ∨ r ≤ t * Nat.gcd r 2)) ∧
    ((∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasOneFactorization (uniformBlowup G t)) ↔
      (Even t ∨ r ≤ t * Nat.gcd r 2))

def Claim.regularUniformBlowupFactorizationThreshold_proved : Prop :=
  RegularUniformBlowupFactorizationThreshold

/-- **Truszczyński's Cubic Blowup Question** (*Demonstratio Math.* 16 (1983), p. 759). -/
def TruszczynskiCubicBlowupOneFactorizationQuestion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ),
    G.IsRegularOfDegree 3 → 2 ≤ t → HasOneFactorization (uniformBlowup G t)

def Claim.truszczynskiCubicBlowupOneFactorizationQuestion_proved : Prop :=
  TruszczynskiCubicBlowupOneFactorizationQuestion

/-- **Truszczyński's Converse Factorization Question** (*Demonstratio Math.* 16 (1983), p. 759). -/
def TruszczynskiPerfectMatchingImpliesOneFactorizationQuestion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ),
    0 < r → 2 ≤ t → G.Connected → G.IsRegularOfDegree r →
    (∃ M, IsPerfectMatching (uniformBlowup G t) M) →
    HasOneFactorization (uniformBlowup G t)

def Claim.truszczynskiPerfectMatchingImpliesOneFactorizationQuestion_disproved : Prop :=
  ¬ TruszczynskiPerfectMatchingImpliesOneFactorizationQuestion

/-- **Irregular Connected Uniform-Blowup Extension**. -/
def IrregularConnectedUniformBlowupColoring : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ),
    G.Connected → 0 < r → 0 < t →
    (∀ v : V, G.degree v ≤ r) → (∃ v₀ : V, G.degree v₀ < r) →
    (Even t ∨ r ≤ t * Nat.gcd r 2) →
    HasBlockListEdgeColoring G (fun _ => t) (r * t) ∧
    HasPrescribedBaseTotalExtension G (fun _ => t) (r * t + 2)

def Claim.irregularConnectedUniformBlowupColoring_proved : Prop :=
  IrregularConnectedUniformBlowupColoring

end TruthMines.Results.TotalColoringIndependentBlowups
