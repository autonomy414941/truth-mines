module

public import TruthMines.Results.TutteFiveFlowUnitVectors.Statement
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation

/-!
# Statements for 5-Flows on Cyclically 6-Edge-Connected Cubic Graphs of Weak Oddness at Most Four
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-- Outgoing cut edges leaving `S` (`src ∈ S` and `dst ∉ S`). -/
def outCutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.src e ∈ S ∧ G.dst e ∉ S)

/-- Incoming cut edges entering `S` (`src ∉ S` and `dst ∈ S`). -/
def inCutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.src e ∉ S ∧ G.dst e ∈ S)

/-- Undirected cut boundary `∂_G(S)` consisting of all edges with one endpoint in `S` and one
outside `S`. -/
def cutEdges {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) : Finset E :=
  outCutEdges G S ∪ inCutEdges G S

/-- Set of edges incident to vertex `v` in `G`. -/
def incidentEdges {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (v : V) : Finset E :=
  Finset.univ.filter (fun e => G.dst e = v ∨ G.src e = v)

/-- `F ⊆ E` is an **even factor** of `G`: every vertex has degree `0` or `2` in `F`. -/
def IsEvenFactor {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) : Prop :=
  ∀ v : V, (incidentEdges G v ∩ F).card = 0 ∨ (incidentEdges G v ∩ F).card = 2

/-- `F ⊆ E` is a **2-factor** of `G`: every vertex has degree `2` in `F`. -/
def IsTwoFactor {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (F : Finset E) : Prop :=
  ∀ v : V, (incidentEdges G v ∩ F).card = 2

/-- Undirected adjacency along an edge subset `F ⊆ E`. -/
def AdjIn {V E : Type} (G : OrientedGraph V E) (F : Finset E) (u v : V) : Prop :=
  ∃ e ∈ F, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

/-- Connected component of vertex `v` in the spanning subgraph `(V, F)`. -/
noncomputable def compOf {V E : Type} [Fintype V]
    (G : OrientedGraph V E) (F : Finset E) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => Relation.ReflTransGen (AdjIn G F) v w)

/-- Set of all connected components (as vertex subsets) of `(V, F)`. -/
noncomputable def factorComponents {V E : Type} [Fintype V] [DecidableEq V]
    (G : OrientedGraph V E) (F : Finset E) : Finset (Finset V) :=
  Finset.univ.image (compOf G F)

/-- Number of connected components of `(V, F)` having odd vertex cardinality. -/
noncomputable def oddComponentCount {V E : Type} [Fintype V] [DecidableEq V]
    (G : OrientedGraph V E) (F : Finset E) : ℕ :=
  ((factorComponents G F).filter (fun C => Odd C.card)).card

/-- `f : E → ℤ` is a (not necessarily nowhere-zero) **integer 4-flow** on `G`: a `ℤ`-circulation
satisfying `|f e| < 4` on every edge. -/
def IsIntFourFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (f : E → ℤ) : Prop :=
  IsCirculation G f ∧ ∀ e : E, |f e| < 4

/-- Zero-edge set `{e ∈ E : f e = 0}` of an edge valuation `f`. -/
def zeroEdges {E α : Type} [Fintype E] [Zero α] [DecidableEq α] (f : E → α) : Finset E :=
  Finset.univ.filter (fun e => f e = 0)

/-- `G` has **flow resistance at most `k`** (`r_f(G) ≤ k`, Fiol–Mazzuoccolo–Steffen 2018): `G`
admits an integer `4`-flow with at most `k` zero edges. -/
def HasFlowResistanceLe {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∃ f : E → ℤ, IsIntFourFlow G f ∧ (zeroEdges f).card ≤ k

lemma exists_hasFlowResistanceLe {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) : ∃ k : ℕ, HasFlowResistanceLe G k := by
  refine ⟨Fintype.card E, 0, ⟨fun v => by simp, fun _ => by simp⟩, ?_⟩
  exact Finset.card_le_univ _

/-- Exact **flow resistance** `r_f(G)` of a finite oriented multigraph `G`: the minimum number of
zero-valued edges across all integer `4`-flows on `G`. -/
noncomputable def flowResistance {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) : ℕ := by
  classical
  exact Nat.find (exists_hasFlowResistanceLe G)

/-- `G` has **weak oddness at most `k`** (`ω'(G) ≤ k`, Huck–Kochol 1995): `G` admits an even factor
with at most `k` odd connected components. -/
def HasWeakOddnessLe {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∃ F : Finset E, IsEvenFactor G F ∧ oddComponentCount G F ≤ k

lemma exists_hasWeakOddnessLe {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : ∃ k : ℕ, HasWeakOddnessLe G k := by
  refine ⟨(factorComponents G ∅).card, ∅, fun v => Or.inl (by simp), ?_⟩
  exact Finset.card_filter_le _ _

/-- Exact **weak oddness** `ω'(G)` of `G`. -/
noncomputable def weakOddness {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : ℕ := by
  classical
  exact Nat.find (exists_hasWeakOddnessLe G)

/-- `G` has **oddness at most `k`** (`ω(G) ≤ k`, Huck–Kochol 1995): `G` admits a `2`-factor with at
most `k` odd connected components. -/
def HasOddnessLe {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∃ F : Finset E, IsTwoFactor G F ∧ oddComponentCount G F ≤ k

/-- Exact **oddness** `ω(G)` of a graph `G` (equals `0` when `G` admits a `2`-factor with zero odd
components; defined via `Nat.find` whenever `G` admits at least one `2`-factor, and `0` otherwise). -/
noncomputable def oddness {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, HasOddnessLe G k then Nat.find h else 0

/-- The induced subgraph `G[S]` on `S ⊆ V` contains a cycle (a closed distinct-edge trail of length
`m ≥ 1` whose vertices all belong to `S`). -/
def ContainsCycleIn {V E : Type} (G : OrientedGraph V E) (S : Finset V) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (v : ZMod m → V) (cEdge : ZMod m → E),
    1 ≤ m ∧
    (∀ j : ZMod m, v j ∈ S) ∧
    Function.Injective cEdge ∧
    ∀ j : ZMod m,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)

/-- `G` is **cyclically `k`-edge-connected**: every cycle-separating cut `(S, V \ S)` (where both
`G[S]` and `G[V \ S]` contain cycles) satisfies `k ≤ (cutEdges G S).card`. -/
def IsCyclicallyKEdgeConnected {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∀ S : Finset V,
    ContainsCycleIn G S → ContainsCycleIn G (Finset.univ \ S) →
    k ≤ (cutEdges G S).card

/-- **Weak oddness at most four**: a finite loopless cyclically 6-edge-connected cubic multigraph
with an even factor having at most four odd components (isolated vertices included) has a
nowhere-zero integer 5-flow. -/
def Claim.hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hasWeakOddnessLe_four : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E},
    IsLooplessCubic G → IsCyclicallyKEdgeConnected G 6 → HasWeakOddnessLe G 4 →
    HasNowhereZeroIntFlow G 5

/-- **Hub-claw 4-flow theorem**: a finite loopless cyclically 6-edge-connected cubic multigraph
admitting an integer 4-flow whose zero edges are all incident to one vertex has a nowhere-zero
integer 5-flow. -/
def Claim.hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}, IsLooplessCubic G → IsCyclicallyKEdgeConnected G 6 →
    ∀ {f : E → ℤ}, IsIntFourFlow G f → ∀ {h : V}, zeroEdges f ⊆ incidentEdges G h →
    HasNowhereZeroIntFlow G 5

/-- **Separating cyclically 6-edge-connected snark family**: at every prescribed oddness threshold
there is a cyclically 6-edge-connected cubic graph of weak oddness 4 and flow resistance 3 whose
minimal 4-flow vanishes on precisely the three edges at a single hub vertex, with arbitrarily
large oddness and a nowhere-zero integer 5-flow. -/
def Claim.exists_cyclicallySixConnected_hubClaw_flowResistance_three_oddness_ge : Prop :=
  ∀ B : ℕ,
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (G : OrientedGraph V E) (h : V),
      IsLooplessCubic G ∧
      IsBridgeless G ∧
      IsCyclicallyKEdgeConnected G 6 ∧
      flowResistance G = 3 ∧
      (∃ f : E → ℤ,
        IsIntFourFlow G f ∧
        (zeroEdges f).card = flowResistance G ∧
        zeroEdges f = incidentEdges G h) ∧
      weakOddness G = 4 ∧
      max B 6 ≤ oddness G ∧
      HasNowhereZeroIntFlow G 5

end TruthMines.Results.TutteFiveFlowConjecture
