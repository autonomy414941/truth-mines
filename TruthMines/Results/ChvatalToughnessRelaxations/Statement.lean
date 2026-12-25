module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Statements for Chvátal Toughness Relaxations: `13 / 8` Chordal Non-RN Threshold and Ceiling

Core definitions of partition-based toughness `IsTough`, edge weights `EdgeWeight`, fractional
Hamiltonian cycles `IsFractionalHamiltonianCycle`, chordality `IsChordalGraph`, Edmonds'
spanning-tree base polytope `IsSpanningTreeBasePoint`, resistance-nonnegative witnesses
`IsResistanceNonnegativeWitness`, and the multi-port / twin-leaf chordal sun-join graphs
`multiPortSunJoinGraph` and `twinSunJoinGraph`, together with the two proved headline claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ChvatalToughnessRelaxations

noncomputable section

section ToughnessAndChordalDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A separation of `V \ S` into nonempty, pairwise-disjoint vertex subsets `parts` with no edges
of `G` crossing between distinct members of `parts`. -/
structure ComponentPartition (G : SimpleGraph V) (S : Finset V)
    (parts : Finset (Finset V)) : Prop where
  nonempty_of_mem : ∀ P ∈ parts, P.Nonempty
  pairwise_disjoint : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q
  cover_compl : parts.biUnion id = Finset.univ \ S
  no_cross_edges : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → ∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v

/-- A finite simple graph `G` is `t`-tough (`IsTough t G`) if every vertex cutset `S` admitting a
separation of `V \ S` into `k ≥ 2` edge-disconnected nonempty parts satisfies `t * k ≤ |S|`. -/
def IsTough (t : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (parts : Finset (Finset V)),
    ComponentPartition G S parts → 2 ≤ parts.card → t * (parts.card : ℝ) ≤ (S.card : ℝ)

/-- Next index `(i + 1) mod n` along `Fin n` for `n > 0`. -/
def finSuccMod {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- Symmetric nonnegative edge weights supported on the edges of `G : SimpleGraph V`. -/
structure EdgeWeight (G : SimpleGraph V) where
  val : V → V → ℝ
  symm : ∀ u v : V, val u v = val v u
  nonneg : ∀ u v : V, 0 ≤ val u v
  supp : ∀ u v : V, ¬ G.Adj u v → val u v = 0

/-- Total undirected edge weight `(1 / 2) ∑_{u, v} w(u, v)`. -/
def totalEdgeWeight {G : SimpleGraph V} (w : EdgeWeight G) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, w.val u v

/-- Incident weight load `∑_v w(u, v)` at a vertex `u : V`. -/
def vertexLoad {G : SimpleGraph V} (w : EdgeWeight G) (u : V) : ℝ :=
  ∑ v : V, w.val u v

/-- Boundary cut load `w(∂(S)) = ∑_{u ∈ S} ∑_{v ∈ V \ S} w(u, v)` across shore `S`. -/
def cutLoad {G : SimpleGraph V} (w : EdgeWeight G) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, w.val u v

/-- Twice the internal edge weight `∑_{u ∈ S} ∑_{v ∈ S} w(u, v)` induced on `S`. -/
def internalDoubleWeight {G : SimpleGraph V} (w : EdgeWeight G) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ S, w.val u v

/-- A shore `S ⊆ V` is nontrivial if `S ≠ ∅` and `S ≠ V`. -/
def IsNontrivialShore (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ

/-- Subtour-LP feasibility (`x ≥ 0`, `x(∂(S)) ≥ 2` for all nontrivial shores `S`), without imposing
upper capacity bounds `x_e ≤ 1`. -/
def IsSubtourLPFeasible {G : SimpleGraph V} (w : EdgeWeight G) : Prop :=
  ∀ S : Finset V, IsNontrivialShore S → 2 ≤ cutLoad w S

/-- Fractional Hamiltonian cycle (`0 ≤ f_e ≤ 1`, `totalEdgeWeight f = |V|`, and `f(∂(S)) ≥ 2` for
all nontrivial shores `S`). -/
structure IsFractionalHamiltonianCycle {G : SimpleGraph V} (w : EdgeWeight G) : Prop where
  le_one : ∀ u v : V, w.val u v ≤ 1
  total_eq_card : totalEdgeWeight w = (Fintype.card V : ℝ)
  subtour_feasible : IsSubtourLPFeasible w

/-- Two indices `i, j : Fin k` (`k ≥ 4`) are consecutive around the `k`-cycle. -/
def IsCycleNeighborIdx {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) : Prop :=
  let h0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 4) hk
  j = finSuccMod h0 i ∨ i = finSuccMod h0 j

/-- An embedding `v : Fin k → V` (`k ≥ 4`, injective) is an induced (chordless) `k`-cycle in
`H : SimpleGraph V` if `H.Adj (v i) (v j)` holds for `i ≠ j` if and only if `i` and `j` are
consecutive along `Fin k`. -/
structure InducedCycleWitness (H : SimpleGraph V) (k : ℕ) where
  four_le : 4 ≤ k
  verts : Fin k → V
  injective : Function.Injective verts
  adj_iff : ∀ i j : Fin k, i ≠ j → (H.Adj (verts i) (verts j) ↔ IsCycleNeighborIdx four_le i j)

/-- A graph `H : SimpleGraph V` is chordal (`IsChordalGraph H`) if it contains no induced
(chordless) cycle of any length `k ≥ 4`. -/
def IsChordalGraph (H : SimpleGraph V) : Prop :=
  ∀ k : ℕ, IsEmpty (InducedCycleWitness H k)

end ToughnessAndChordalDefs

section ResistanceDefs

variable {V : Type*} [Fintype V]

/-- Undirected internal edge weight `(1 / 2) ∑_{u ∈ S} ∑_{v ∈ S} w(u, v)` induced on `S`. -/
def internalEdgeWeight {G : SimpleGraph V} (w : EdgeWeight G) (S : Finset V) : ℝ :=
  (1 / 2 : ℝ) * internalDoubleWeight w S

/-- Edmonds' (`1970`) spanning-tree base-polytope inequalities on `G`:
`x ≥ 0` supported on `G`, `x(E) = |V| - 1`, and `x(E[S]) ≤ |S| - 1` for every nonempty `S ⊆ V`. -/
structure IsSpanningTreeBasePoint {G : SimpleGraph V} (x : EdgeWeight G) : Prop where
  total_eq_pred : totalEdgeWeight x = (Fintype.card V : ℝ) - 1
  subset_cap : ∀ S : Finset V, S.Nonempty → internalEdgeWeight x S ≤ (S.card : ℝ) - 1

/-- Degree-`≤ 2` spanning-tree base-polytope relaxation corresponding to resistance
nonnegativity (RN). -/
structure IsResistanceNonnegativeWitness {G : SimpleGraph V} (x : EdgeWeight G) : Prop where
  base_point : IsSpanningTreeBasePoint x
  vertexLoad_le_two : ∀ u : V, vertexLoad x u ≤ 2

end ResistanceDefs

section SunJoinDefs

/-- Vertex type of the `(p, r)` multi-port sun-join graph on `ℓ + m (p + 2 r)` vertices:
- `apex u` (`u : Fin l`): universal apex clique `K_ℓ`,
- `port i a` (`i : Fin m`, `a : Fin p`): `p` external ports of copy `i`, forming a global `K_{m p}`,
- `hub i j` (`i : Fin m`, `j : Fin r`): `r` internal clique hubs of copy `i`,
- `leaf i j` (`i : Fin m`, `j : Fin r`): `r` simplicial leaves of copy `i`. -/
inductive SunJoinVertex (p r l m : ℕ) where
  | apex (u : Fin l)
  | port (i : Fin m) (a : Fin p)
  | hub (i : Fin m) (j : Fin r)
  | leaf (i : Fin m) (j : Fin r)
  deriving DecidableEq

/-- Equivalence equipping `SunJoinVertex p r l m` with `Fintype`. -/
def sunJoinVertexEquiv (p r l m : ℕ) :
    SunJoinVertex p r l m ≃
      (Fin l ⊕ (Fin m × Fin p) ⊕ (Fin m × Fin r) ⊕ (Fin m × Fin r)) where
  toFun
    | .apex u => Sum.inl u
    | .port i a => Sum.inr (Sum.inl (i, a))
    | .hub i j => Sum.inr (Sum.inr (Sum.inl (i, j)))
    | .leaf i j => Sum.inr (Sum.inr (Sum.inr (i, j)))
  invFun
    | Sum.inl u => .apex u
    | Sum.inr (Sum.inl (i, a)) => .port i a
    | Sum.inr (Sum.inr (Sum.inl (i, j))) => .hub i j
    | Sum.inr (Sum.inr (Sum.inr (i, j))) => .leaf i j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with u | ⟨i, a⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

instance instFintypeSunJoinVertex (p r l m : ℕ) : Fintype (SunJoinVertex p r l m) :=
  Fintype.ofEquiv _ (sunJoinVertexEquiv p r l m).symm

/-- Symmetric boolean core adjacency predicate for `multiPortSunJoinGraph p r sp l m`:
- `apex _` is adjacent to every other vertex,
- all `port _ _` vertices across all copies form a clique,
- inside copy `i`, `{port i a} ∪ {hub i j}` forms a clique `K_{p + r}`,
- inside copy `i`, `leaf i j` is adjacent to `hub i j` and to the `sp` shared ports
  `port i a` satisfying `1 ≤ a.1 ∧ a.1 ≤ sp` (leaving `port i 0` unattached to leaves). -/
def sunJoinCoreBool {p r l m : ℕ} (sp : ℕ) (u v : SunJoinVertex p r l m) : Bool :=
  match u, v with
  | .apex _, _ => true
  | _, .apex _ => true
  | .port _ _, .port _ _ => true
  | .port i1 _, .hub i2 _ => decide (i1 = i2)
  | .hub i1 _, .port i2 _ => decide (i1 = i2)
  | .hub i1 _, .hub i2 _ => decide (i1 = i2)
  | .hub i1 j1, .leaf i2 j2 => decide (i1 = i2 ∧ j1 = j2)
  | .leaf i1 j1, .hub i2 j2 => decide (i1 = i2 ∧ j1 = j2)
  | .port i1 a, .leaf i2 _ => decide (i1 = i2 ∧ 1 ≤ a.1 ∧ a.1 ≤ sp)
  | .leaf i1 _, .port i2 a => decide (i1 = i2 ∧ 1 ≤ a.1 ∧ a.1 ≤ sp)
  | .leaf _ _, .leaf _ _ => false

theorem sunJoinCoreBool_symm {p r l m : ℕ} (sp : ℕ) (u v : SunJoinVertex p r l m) :
    sunJoinCoreBool sp u v = sunJoinCoreBool sp v u := by
  cases u <;> cases v <;> simp [sunJoinCoreBool, eq_comm, and_comm]

/-- The `(p, r, sp)` multi-port chordal sun-join graph on `ℓ + m (p + 2 r)` vertices. -/
def multiPortSunJoinGraph (p r sp l m : ℕ) : SimpleGraph (SunJoinVertex p r l m) where
  Adj u v := u ≠ v ∧ sunJoinCoreBool sp u v = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [sunJoinCoreBool_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelMultiPortSunJoin (p r sp l m : ℕ) :
    DecidableRel (multiPortSunJoinGraph p r sp l m).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ sunJoinCoreBool sp u v = true))

/-- The `6`-vertex twin-leaf chordal sun-join family `twinSunJoinGraph l m` (`p = 2, r = 2, sp = 1`,
order `ℓ + 6 m`), attaining the new `13 / 8` non-RN toughness threshold. -/
abbrev twinSunJoinGraph (l m : ℕ) : SimpleGraph (SunJoinVertex 2 2 l m) :=
  multiPortSunJoinGraph 2 2 1 l m

end SunJoinDefs

/-- **New Chordal `(13 / 8 - ε)`-Tough Non-Resistance-Nonnegative Threshold Advance**:
for every `ε > 0`, there exists `ℓ ≥ 2` such that `twinSunJoinGraph ℓ (4 ℓ + 5)` is chordal,
`(13 / 8 - ε)`-tough, and admits neither an `IsResistanceNonnegativeWitness` nor an
`IsFractionalHamiltonianCycle`. -/
def Claim.chordal13Over8MinusEpsToughNonRNTheorem_proved : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ l : ℕ, 2 ≤ l ∧
      IsChordalGraph (twinSunJoinGraph l (4 * l + 5)) ∧
      IsTough ((13 : ℝ) / 8 - ε) (twinSunJoinGraph l (4 * l + 5)) ∧
      (∀ x : EdgeWeight (twinSunJoinGraph l (4 * l + 5)),
        ¬ IsResistanceNonnegativeWitness x) ∧
      (∀ f : EdgeWeight (twinSunJoinGraph l (4 * l + 5)),
        ¬ IsFractionalHamiltonianCycle f)

/-- **Sharp `3 / 2 + 1 / (8 s_p) ≤ 13 / 8` Multi-Port Chordal Sun-Join Method Ceiling**:
for every `(p, r, s_p, ℓ, m)` in the positive `(4, 2, 1, 0)` forest-saving regime,
`multiPortSunJoinGraph p r s_p ℓ m` is chordal yet fails to be `(3 / 2 + 1 / (8 s_p))`-tough
and is never `(13 / 8)`-tough. -/
def Claim.multiPortSunJoin13Over8CeilingObstruction_proved : Prop :=
  ∀ p r sp l m : ℕ,
    1 ≤ sp → sp < p → p + sp ≤ r + 1 → 1 ≤ m →
      4 * l + (p + sp) * m ≤ (r + 2) * m →
      IsChordalGraph (multiPortSunJoinGraph p r sp l m) ∧
        ¬ IsTough ((3 : ℝ) / 2 + 1 / (8 * (sp : ℝ))) (multiPortSunJoinGraph p r sp l m) ∧
        ¬ IsTough ((13 : ℝ) / 8) (multiPortSunJoinGraph p r sp l m)

end

end TruthMines.Results.ChvatalToughnessRelaxations
