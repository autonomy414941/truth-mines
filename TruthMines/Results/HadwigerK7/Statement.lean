module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card

/-!
# Statements for Contraction-Critical Kempe Obstructions and Sharp Degree-9 Neighborhood Classification (`K_7`-Minor-Free Graphs)

Declares the graph-minor and contraction-criticality vocabulary (`CliqueMinorModel`,
`HasCliqueMinor`, `bagQuotient`, `IsMinorCritical`), the `9`-vertex planar tripartite
obstruction `planarTripartiteNineGraph`, `apexJoin`, `standaloneKempeStarGraph`,
`HasIndepTripleKempeSixMinor`, and the six settled headline claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HadwigerK7

open SimpleGraph

/-- A clique minor model of order `t` in a simple graph `G`: `t` pairwise-disjoint
nonempty connected branch sets with an edge of `G` between every distinct pair. -/
structure CliqueMinorModel {V : Type*} (G : SimpleGraph V) (t : ℕ) where
  branch : Fin t → Set V
  connected : ∀ i : Fin t, (G.induce (branch i)).Connected
  disjoint : Pairwise (fun i j => Disjoint (branch i) (branch j))
  adjacent : ∀ i j : Fin t, i ≠ j → ∃ u ∈ branch i, ∃ v ∈ branch j, G.Adj u v

/-- `HasCliqueMinor G t` means `G` contains `K_t` as a minor. -/
def HasCliqueMinor {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  Nonempty (CliqueMinorModel G t)

/-- The simple graph obtained by contracting/selecting a family of vertex bags
`P : W → Set V`: distinct indices `i ≠ j` are adjacent iff an edge of `G` joins
some vertex of `P i` to some vertex of `P j`. -/
def bagQuotient {V W : Type*} (G : SimpleGraph V) (P : W → Set V) : SimpleGraph W where
  Adj i j := i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ => ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A finite graph `G` is `k`-minor-critical if `G` is not `(k - 1)`-colorable, every
proper spanning subgraph `G' < G` is `(k - 1)`-colorable, and every connected-bag
quotient on `m < |V|` pairwise-disjoint connected bags is `(k - 1)`-colorable. -/
structure IsMinorCritical {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop where
  not_colorable : ¬ G.Colorable (k - 1)
  edge_critical : ∀ G' : SimpleGraph V, G' < G → G'.Colorable (k - 1)
  quotient_critical :
    ∀ {m : ℕ}, m < Fintype.card V →
      ∀ (P : Fin m → Set V),
        (∀ i : Fin m, (G.induce (P i)).Connected) →
        Pairwise (fun i j => Disjoint (P i) (P j)) →
        (bagQuotient G P).Colorable (k - 1)

namespace DeltaFourCert

inductive V9
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8
  deriving DecidableEq

structure Row9 where
  (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool)

def Row9.empty : Row9 := ⟨false, false, false, false, false, false, false, false, false⟩

def Row9.get (r : Row9) : V9 → Bool
  | .v0 => r.b0 | .v1 => r.b1 | .v2 => r.b2 | .v3 => r.b3 | .v4 => r.b4
  | .v5 => r.b5 | .v6 => r.b6 | .v7 => r.b7 | .v8 => r.b8

def Row9.setTrue (r : Row9) : V9 → Row9
  | .v0 => { r with b0 := true } | .v1 => { r with b1 := true } | .v2 => { r with b2 := true }
  | .v3 => { r with b3 := true } | .v4 => { r with b4 := true } | .v5 => { r with b5 := true }
  | .v6 => { r with b6 := true } | .v7 => { r with b7 := true } | .v8 => { r with b8 := true }

structure Mat9 where
  (r0 r1 r2 r3 r4 r5 r6 r7 r8 : Row9)

def Mat9.empty : Mat9 := ⟨.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty⟩

def Mat9.getRow (m : Mat9) : V9 → Row9
  | .v0 => m.r0 | .v1 => m.r1 | .v2 => m.r2 | .v3 => m.r3 | .v4 => m.r4
  | .v5 => m.r5 | .v6 => m.r6 | .v7 => m.r7 | .v8 => m.r8

def Mat9.get (m : Mat9) (u v : V9) : Bool := (m.getRow u).get v

def Mat9.setDir (m : Mat9) (u v : V9) : Mat9 :=
  match u with
  | .v0 => { m with r0 := m.r0.setTrue v } | .v1 => { m with r1 := m.r1.setTrue v }
  | .v2 => { m with r2 := m.r2.setTrue v } | .v3 => { m with r3 := m.r3.setTrue v }
  | .v4 => { m with r4 := m.r4.setTrue v } | .v5 => { m with r5 := m.r5.setTrue v }
  | .v6 => { m with r6 := m.r6.setTrue v } | .v7 => { m with r7 := m.r7.setTrue v }
  | .v8 => { m with r8 := m.r8.setTrue v }

def Mat9.setSym (m : Mat9) (u v : V9) : Mat9 := (m.setDir u v).setDir v u

def Mat9.setList : Mat9 → List (V9 × V9) → Mat9
  | m, [] => m
  | m, (u, v) :: rest => (m.setSym u v).setList rest

def h919Edges : List (V9 × V9) := [
  (.v0, .v1), (.v0, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v2), (.v1, .v3), (.v1, .v7),
  (.v2, .v4), (.v2, .v7), (.v3, .v5), (.v3, .v7), (.v3, .v8), (.v4, .v6), (.v4, .v8),
  (.v5, .v6), (.v5, .v7), (.v5, .v8), (.v6, .v7), (.v6, .v8)]

def h919Mat : Mat9 := Mat9.empty.setList h919Edges

end DeltaFourCert

open DeltaFourCert

/-- Explicit index map from `DeltaFourCert.V9` to `Fin 9`. -/
def v9ToFin9 : V9 → Fin 9
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4
  | .v5 => 5 | .v6 => 6 | .v7 => 7 | .v8 => 8

/-- Explicit inverse map from `Fin 9` to `DeltaFourCert.V9`. -/
def fin9ToV9 : Fin 9 → V9
  | ⟨0, _⟩ => .v0 | ⟨1, _⟩ => .v1 | ⟨2, _⟩ => .v2 | ⟨3, _⟩ => .v3 | ⟨4, _⟩ => .v4
  | ⟨5, _⟩ => .v5 | ⟨6, _⟩ => .v6 | ⟨7, _⟩ => .v7 | ⟨8, _⟩ => .v8

/-- The unique `9`-vertex, `19`-edge planar `3`-partite `δ = 4` neighborhood obstruction `H_{9,19}`
on `Fin 9`, with `3`-partition `{0, 7, 8} ⊔ {1, 4, 5} ⊔ {2, 3, 6}`, two adjacent degree-`5`
vertices (`3` and `7`), and seven degree-`4` vertices (`0, 1, 2, 4, 5, 6, 8`). -/
def planarTripartiteNineGraph : SimpleGraph (Fin 9) where
  Adj i j := h919Mat.get (fin9ToV9 i) (fin9ToV9 j) = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

instance : DecidableRel planarTripartiteNineGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (h919Mat.get (fin9ToV9 i) (fin9ToV9 j) = true))

/-- The graph join `K_k + H` (`apexJoin k H`) obtained by adding `k` universal apex vertices to `H`. -/
def apexJoin (k : ℕ) {W : Type*} (H : SimpleGraph W) : SimpleGraph (Fin k ⊕ W) where
  Adj a b :=
    a ≠ b ∧
      match a, b with
      | .inr u, .inr v => H.Adj u v
      | _, _ => True
  symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
    cases a <;> cases b
    · trivial
    · trivial
    · trivial
    · exact h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The standalone Kempe star-forest augmented graph on a simple graph `H : SimpleGraph W`
associated to a vertex subset `I : Finset W` and a hub map `π : W → W` on `W \ I`, obtained by
adding edges between each `w ∉ I` and its hub `π w` whenever `w ≠ π w`. -/
def standaloneKempeStarGraph {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) (I : Finset W) (π : W → W) : SimpleGraph W where
  Adj w₁ w₂ :=
    w₁ ≠ w₂ ∧ (H.Adj w₁ w₂ ∨ (w₁ ∉ I ∧ π w₁ = w₂) ∨ (w₂ ∉ I ∧ π w₂ = w₁))
  symm := ⟨fun _ _ ⟨hne, h⟩ => by
    rcases h with hadj | h₁ | h₂
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h₁)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h₂)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A simple graph `H : SimpleGraph W` admits an independent-triple Kempe star-forest `K_6`
minor if there exist a `3`-element independent set `I : Finset W` and an idempotent hub map
`π : W → W` preserving `Iᶜ` such that `standaloneKempeStarGraph H I π` contains a `K_6`
minor. -/
def HasIndepTripleKempeSixMinor {W : Type*} [DecidableEq W] (H : SimpleGraph W) : Prop :=
  ∃ (I : Finset W) (π : W → W),
    I.card = 3 ∧
    H.IsIndepSet (I : Set W) ∧
    (∀ z : W, z ∉ I → π z ∉ I ∧ π (π z) = π z) ∧
    HasCliqueMinor (standaloneKempeStarGraph H I π) 6

/-- Every nine-vertex graph with no four-clique, independence number at most three
and exact minimum degree four either admits an independent-triple Kempe star-forest
`K_6` minor or is isomorphic to `planarTripartiteNineGraph`. -/
def Claim.nineVertexExactMinDegreeFourClassification : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W = 9 →
    (∀ K : Finset W, ¬ H.IsNClique 4 K) →
    (∀ J : Finset W, H.IsIndepSet (J : Set W) → J.card ≤ 3) →
    (∀ v : W, 4 ≤ H.degree v) →
    (∃ v₀ : W, H.degree v₀ = 4) →
      HasIndepTripleKempeSixMinor H ∨ Nonempty (planarTripartiteNineGraph ≃g H)

/-- Kempe star-forest `K_6`-minor obstruction for all `12` types of `9`-vertex
`4`-regular `K_4`-free simple graphs with independence number `3`. -/
def Claim.fourRegularNineVertexIndepThreeKempeObstruction : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W = 9 →
    (∀ v : W, H.degree v = 4) →
    (∀ K : Finset W, ¬ H.IsNClique 4 K) →
    (∀ J : Finset W, H.IsIndepSet (J : Set W) → J.card ≤ 3) →
      (∃ I : Finset W, I.card = 3 ∧ H.IsIndepSet (I : Set W)) ∧
      HasIndepTripleKempeSixMinor H

/-- Sharp Mader-free degree-9 neighborhood classification in `8`-minor-critical
`K_7`-minor-free graphs. -/
def Claim.degreeNineSharpNeighborhoodClassification : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMinorCritical G 8 → ¬ HasCliqueMinor G 7 →
    ∀ u : V, G.degree u = 9 →
      (∃ K ⊆ insert u (G.neighborFinset u), u ∈ K ∧ G.IsNClique 4 K) ∧
      ((∃ L ⊆ insert u (G.neighborFinset u), u ∈ L ∧ G.IsNClique 5 L) ∨
        ((∀ J ⊆ G.neighborFinset u, G.IsIndepSet (J : Set V) → J.card ≤ 3) ∧
          (∃ I ⊆ G.neighborFinset u, I.card = 3 ∧ G.IsIndepSet (I : Set V)) ∧
          (∀ v ∈ G.neighborFinset u,
            1 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card) ∧
          ((∃ v ∈ G.neighborFinset u,
              ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 3) ∨
            Nonempty (planarTripartiteNineGraph ≃g G.induce (G.neighborFinset u : Set V)))))

/-- Exclusion of all `4`-regular `K_4`-free degree-9 open neighborhoods in
`8`-minor-critical `K_7`-minor-free graphs. -/
def Claim.degreeNineNoFourRegularNeighborhood : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMinorCritical G 8 → ¬ HasCliqueMinor G 7 →
    ∀ u : V, G.degree u = 9 →
      (∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W) →
      ¬ ∀ v ∈ G.neighborFinset u,
        ((G.neighborFinset u).filter (fun w => G.Adj v w)).card = 4

/-- Local exterior-contraction sharpness of `planarTripartiteNineGraph` (`K_2 + H_{9,19}`). -/
def Claim.planarTripartiteTwoApexJoinNoK7Minor : Prop :=
  ¬ HasCliqueMinor (apexJoin 2 planarTripartiteNineGraph) 7

/-- Consolidated Mader-free `8`-minor-critical `K_7`-minor-free obstruction package. -/
def Claim.minorCritical_eight_obstruction_summary.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj],
    IsMinorCritical G 8 → ¬ HasCliqueMinor G 7 →
    (∀ u : V, 8 ≤ G.degree u) ∧
    (∀ Q : Finset V, ¬ G.IsNClique 6 Q) ∧
    (∀ u : V, ∀ K : Finset V, K ⊆ G.neighborFinset u → ¬ G.IsNClique 5 K) ∧
    (∀ u : V, G.degree u = 8 →
      ∃ K₁ K₂ : Finset V, Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = G.neighborFinset u ∧
        G.IsNClique 4 K₁ ∧ G.IsNClique 4 K₂) ∧
    (∀ u : V, G.degree u = 9 → ∀ I ⊆ G.neighborFinset u,
      I.card = 3 → G.IsIndepSet (I : Set V) →
      ((G.neighborFinset u).filter (fun z => ∀ a ∈ I, G.Adj a z)).card ≤ 4) ∧
    (∀ u : V, G.degree u = 9 →
      (∃ K ⊆ insert u (G.neighborFinset u), u ∈ K ∧ G.IsNClique 4 K) ∧
      ((∃ L ⊆ insert u (G.neighborFinset u), u ∈ L ∧ G.IsNClique 5 L) ∨
        ((∀ J ⊆ G.neighborFinset u, G.IsIndepSet (J : Set V) → J.card ≤ 3) ∧
          (∃ I ⊆ G.neighborFinset u, I.card = 3 ∧ G.IsIndepSet (I : Set V)) ∧
          (∀ v ∈ G.neighborFinset u,
            1 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card) ∧
          ((∃ v ∈ G.neighborFinset u,
              ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 3) ∨
            Nonempty (planarTripartiteNineGraph ≃g G.induce (G.neighborFinset u : Set V))))))

end TruthMines.Results.HadwigerK7
