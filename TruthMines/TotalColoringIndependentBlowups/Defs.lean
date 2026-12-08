module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Parity
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Sym.Sym2

/-!
# Independent Graph Blowups, Block-List Edge Colorings, Total Colorings, and One-Factorizations

Definitions and foundational structural equivalences for independent blowups `G[b]` and `G(t)` of a
finite simple graph `G`:
* `BlowupVert`, `indepBlowup`, `uniformBlowup`: replacing each base vertex `v` by an independent
  fiber `Fin (b v)` and each base edge `uv` by the complete bipartite block `K_{b u, b v}`.
* `weightedDeg`, `maxWeightedDeg`: exact degree formulas for `indepBlowup G b`.
* `IsProperEdgeColoring`, `HasBlockListEdgeColoring`: proper edge colorings `H.edgeSet → α` and
  block-list edge choosability where all edges in the block over `uv` share the permitted list
  `L s(u, v)`.
* `IsProperTotalColoring`, `IsTotalColorable`, `HasPrescribedBaseTotalExtension`: proper total
  colorings and extension of prescribed proper base vertex colorings to `G[b]` with fiber color
  retention.
* `IsPerfectMatching`, `HasOneFactorization`: `1`-factors, `1`-factorizations, their exact
  equivalence with proper `d`-edge-colorings on `d`-regular graphs, lifting base `1`-factors to
  uniform blowups, and the odd-shore cut bound for `1`-factorable regular graphs.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TotalColoringIndependentBlowups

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

@[simp]
lemma indepBlowup_adj (G : SimpleGraph V) (b : V → ℕ) (p q : BlowupVert b) :
    (indepBlowup G b).Adj p q ↔ G.Adj p.1 q.1 :=
  Iff.rfl

/-- The uniform independent blowup `G(t)` where every base vertex is replaced by an independent set
of size `t`. -/
abbrev uniformBlowup (G : SimpleGraph V) (t : ℕ) : SimpleGraph (BlowupVert (fun _ : V => t)) :=
  indepBlowup G (fun _ => t)

lemma card_blowupVert [Fintype V] (b : V → ℕ) :
    Fintype.card (BlowupVert b) = ∑ v : V, b v := by
  simp [BlowupVert]

lemma card_blowupVert_const [Fintype V] (t : ℕ) :
    Fintype.card (BlowupVert (fun _ : V => t)) = Fintype.card V * t := by
  simp [BlowupVert]

/-- The weighted degree `d_v = ∑_{u ~ v} b_u` of a base vertex `v` in `G[b]`. -/
def weightedDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ) (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, b u

/-- The maximum weighted degree `D = max_v d_v` (`0` when `V` is empty). -/
def maxWeightedDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ) : ℕ :=
  Finset.univ.sup (weightedDeg G b)

lemma weightedDeg_le_maxWeightedDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℕ) (v : V) :
    weightedDeg G b v ≤ maxWeightedDeg G b :=
  Finset.le_sup (Finset.mem_univ v)

lemma neighborFinset_indepBlowup [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℕ) (p : BlowupVert b) :
    (indepBlowup G b).neighborFinset p =
      (G.neighborFinset p.1).sigma (fun u => (Finset.univ : Finset (Fin (b u)))) := by
  ext ⟨u, j⟩
  simp [SimpleGraph.mem_neighborFinset]

lemma degree_indepBlowup [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℕ) (p : BlowupVert b) :
    (indepBlowup G b).degree p = weightedDeg G b p.1 := by
  rw [← (indepBlowup G b).card_neighborFinset_eq_degree, neighborFinset_indepBlowup,
    Finset.card_sigma]
  simp [weightedDeg]

lemma maxDegree_indepBlowup [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ)
    (hb : ∀ v : V, 0 < b v) :
    (indepBlowup G b).maxDegree = maxWeightedDeg G b := by
  classical
  apply le_antisymm
  · rcases isEmpty_or_nonempty (BlowupVert b) with hE | hNE
    · simp [SimpleGraph.maxDegree]
    · obtain ⟨p, hmax⟩ := (indepBlowup G b).exists_maximal_degree_vertex
      rw [hmax, degree_indepBlowup]
      exact weightedDeg_le_maxWeightedDeg G b p.1
  · refine Finset.sup_le fun v _ => ?_
    let p : BlowupVert b := ⟨v, ⟨0, hb v⟩⟩
    have hp : weightedDeg G b v = (indepBlowup G b).degree p := (degree_indepBlowup G b p).symm
    rw [hp]
    exact SimpleGraph.degree_le_maxDegree (indepBlowup G b) p

lemma maxWeightedDeg_const [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    maxWeightedDeg G (fun _ => t) = G.maxDegree * t := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun v _ => ?_
    simp only [weightedDeg, Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
    exact Nat.mul_le_mul_right t (SimpleGraph.degree_le_maxDegree G v)
  · rcases isEmpty_or_nonempty V with hE | hNE
    · simp [maxWeightedDeg, SimpleGraph.maxDegree]
    · obtain ⟨v, hmax⟩ := G.exists_maximal_degree_vertex
      rw [hmax]
      calc G.degree v * t = weightedDeg G (fun _ => t) v := by
            simp [weightedDeg, G.card_neighborFinset_eq_degree]
        _ ≤ maxWeightedDeg G (fun _ => t) := weightedDeg_le_maxWeightedDeg G (fun _ => t) v

lemma degree_le_weightedDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℕ) (hb : ∀ v : V, 0 < b v) (v : V) :
    G.degree v ≤ weightedDeg G b v := by
  rw [← G.card_neighborFinset_eq_degree, weightedDeg]
  calc (G.neighborFinset v).card = ∑ _u ∈ G.neighborFinset v, 1 := by simp
    _ ≤ ∑ u ∈ G.neighborFinset v, b u :=
        Finset.sum_le_sum fun u _ => hb u

lemma maxDegree_le_maxWeightedDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℕ) (hb : ∀ v : V, 0 < b v) :
    G.maxDegree ≤ maxWeightedDeg G b := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [maxWeightedDeg, SimpleGraph.maxDegree]
  · obtain ⟨v, hmax⟩ := G.exists_maximal_degree_vertex
    rw [hmax]
    exact (degree_le_weightedDeg G b hb v).trans (weightedDeg_le_maxWeightedDeg G b v)

lemma uniformBlowup_isRegularOfDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (t : ℕ) :
    (uniformBlowup G t).IsRegularOfDegree (r * t) := by
  classical
  intro p
  rw [degree_indepBlowup]
  simp [weightedDeg, G.card_neighborFinset_eq_degree, hreg p.1]

lemma map_fst_mem_edgeSet {G : SimpleGraph V} {b : V → ℕ} {e : Sym2 (BlowupVert b)}
    (he : e ∈ (indepBlowup G b).edgeSet) :
    Sym2.map Sigma.fst e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ p q =>
    simpa [SimpleGraph.mem_edgeSet] using he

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

/-- `H` admits a proper total coloring with `k` colors. -/
def IsTotalColorable (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ (cv : W → Fin k) (ce : H.edgeSet → Fin k), IsProperTotalColoring H cv ce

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

/-- Greedy extension of any partial proper vertex precoloring on `S : Finset V` to all of `V` from
any palette `P : Finset α` of size at least `G.maxDegree + 1`. -/
lemma exists_greedy_vertex_precoloring_extension [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset α)
    (hP : G.maxDegree + 1 ≤ P.card) (S : Finset V) (cv₀ : V → α)
    (hmem : ∀ v ∈ S, cv₀ v ∈ P)
    (hprop : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.Adj u v → cv₀ u ≠ cv₀ v) :
    ∃ cv : V → α,
      (∀ v ∈ S, cv v = cv₀ v) ∧
      (∀ v : V, cv v ∈ P) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → cv u ≠ cv v) := by
  classical
  have step : ∀ (k : ℕ) (T : Finset V) (hk : Fintype.card V - T.card = k) (f : V → α),
      (∀ v ∈ T, f v ∈ P) →
      (∀ ⦃u v : V⦄, u ∈ T → v ∈ T → G.Adj u v → f u ≠ f v) →
      ∃ cv : V → α,
        (∀ v ∈ T, cv v = f v) ∧
        (∀ v : V, cv v ∈ P) ∧
        (∀ ⦃u v : V⦄, G.Adj u v → cv u ≠ cv v) := by
    intro k
    induction k with
    | zero =>
      intro T hk f hfmem hfprop
      have hT : T = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle : T.card ≤ Fintype.card V := Finset.card_le_univ T
        omega
      refine ⟨f, fun _ _ => rfl, fun v => hfmem v (hT ▸ Finset.mem_univ v), ?_⟩
      intro u v hadj
      exact hfprop (hT ▸ Finset.mem_univ u) (hT ▸ Finset.mem_univ v) hadj
    | succ k ih =>
      intro T hk f hfmem hfprop
      have hnotuniv : T ≠ Finset.univ := by
        intro hEq
        rw [hEq, Finset.card_univ] at hk
        omega
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ T := by
        by_contra h
        push Not at h
        exact hnotuniv (Finset.eq_univ_iff_forall.mpr h)
      let used : Finset α := ((G.neighborFinset w) ∩ T).image f
      have hused_card : used.card ≤ G.maxDegree := by
        calc used.card ≤ ((G.neighborFinset w) ∩ T).card := Finset.card_image_le
          _ ≤ (G.neighborFinset w).card := Finset.card_le_card Finset.inter_subset_left
          _ = G.degree w := G.card_neighborFinset_eq_degree w
          _ ≤ G.maxDegree := SimpleGraph.degree_le_maxDegree G w
      have havail : (P \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : P ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨c, hc⟩ := havail
      rcases Finset.mem_sdiff.mp hc with ⟨hcP, hcUsed⟩
      let f' : V → α := Function.update f w c
      have hcard' : Fintype.card V - (insert w T).card = k := by
        rw [Finset.card_insert_of_notMem hw]
        omega
      have hf'mem : ∀ v ∈ insert w T, f' v ∈ P := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvT
        · simpa [f'] using hcP
        · have hvw : v ≠ w := fun hEq => hw (hEq ▸ hvT)
          simpa [f', Function.update_of_ne hvw] using hfmem v hvT
      have hf'prop : ∀ ⦃u v : V⦄, u ∈ insert w T → v ∈ insert w T → G.Adj u v → f' u ≠ f' v := by
        intro u v hu hv hadj
        rcases Finset.mem_insert.mp hu with huw | huT
        · rcases Finset.mem_insert.mp hv with hvw | hvT
          · rw [huw, hvw] at hadj
            exact (G.loopless.irrefl w hadj).elim
          · have hvw' : v ≠ w := fun hEq => hw (hEq ▸ hvT)
            rw [huw]
            rw [huw] at hadj
            simp only [f', Function.update_self, Function.update_of_ne hvw']
            intro hEq
            apply hcUsed
            exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G w v).mpr hadj, hvT⟩, hEq.symm⟩
        · rcases Finset.mem_insert.mp hv with hvw | hvT
          · have huw' : u ≠ w := fun hEq => hw (hEq ▸ huT)
            rw [hvw]
            rw [hvw] at hadj
            simp only [f', Function.update_self, Function.update_of_ne huw']
            intro hEq
            apply hcUsed
            exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G w u).mpr hadj.symm, huT⟩, hEq⟩
          · have huw' : u ≠ w := fun hEq => hw (hEq ▸ huT)
            have hvw' : v ≠ w := fun hEq => hw (hEq ▸ hvT)
            simp only [f', Function.update_of_ne huw', Function.update_of_ne hvw']
            exact hfprop huT hvT hadj
      obtain ⟨cv, hcv_eq, hcv_mem, hcv_prop⟩ := ih (insert w T) hcard' f' hf'mem hf'prop
      refine ⟨cv, fun v hv => ?_, hcv_mem, hcv_prop⟩
      rw [hcv_eq v (Finset.mem_insert_of_mem hv)]
      have hvw : v ≠ w := fun hEq => hw (hEq ▸ hv)
      simp [f', Function.update_of_ne hvw]
  exact step (Fintype.card V - S.card) S rfl cv₀ hmem hprop

/-- Block-list edge choosability at threshold `D` directly implies prescribed-base-color total
extension from any palette of size at least `D + 2`. -/
lemma hasPrescribedBaseTotalExtension_of_hasBlockListEdgeColoring (G : SimpleGraph V)
    (b : V → ℕ) (D : ℕ) (hBL : HasBlockListEdgeColoring G b D) :
    HasPrescribedBaseTotalExtension G b (D + 2) := by
  classical
  intro C _ P cv₀ hP hcv_mem hcv_prop
  let L : Sym2 V → Finset C := fun e =>
    P.filter (fun c => ∀ v : V, v ∈ e → c ≠ cv₀ v)
  have hL : ∀ e ∈ G.edgeSet, D ≤ (L e).card := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have heq : L s(u, v) = (P.erase (cv₀ u)).erase (cv₀ v) := by
        ext c
        simp only [L, Finset.mem_filter, Sym2.mem_iff, Finset.mem_erase]
        constructor
        · rintro ⟨hcP, hne⟩
          exact ⟨hne v (Or.inr rfl), hne u (Or.inl rfl), hcP⟩
        · rintro ⟨hcv, hcu, hcP⟩
          refine ⟨hcP, ?_⟩
          rintro w (rfl | rfl)
          · exact hcu
          · exact hcv
      rw [heq]
      have h1 : P.card - 1 ≤ (P.erase (cv₀ u)).card := Finset.pred_card_le_card_erase
      have h2 : (P.erase (cv₀ u)).card - 1 ≤ ((P.erase (cv₀ u)).erase (cv₀ v)).card :=
        Finset.pred_card_le_card_erase
      omega
  obtain ⟨ce, hceL, hceProp⟩ := hBL C L hL
  refine ⟨ce, ?_, ?_, hceProp, ?_⟩
  · intro e
    exact (Finset.mem_filter.mp (hceL e)).1
  · intro p q hadj
    exact hcv_prop hadj
  · intro p q hadj
    let e : (indepBlowup G b).edgeSet := ⟨s(p, q), (SimpleGraph.mem_edgeSet _).mpr hadj⟩
    have hm := hceL e
    have hmap : Sym2.map Sigma.fst (e : Sym2 (BlowupVert b)) = s(p.1, q.1) := rfl
    rw [hmap] at hm
    have hmem := (Finset.mem_filter.mp hm).2
    exact ⟨(hmem p.1 (Sym2.mem_mk_left p.1 q.1)).symm,
      (hmem q.1 (Sym2.mem_mk_right p.1 q.1)).symm⟩

/-- Prescribed-base-color total extension at `D + 2` implies `IsTotalColorable (indepBlowup G b)
(D + 2)` whenever `G.maxDegree ≤ D + 1`. -/
lemma isTotalColorable_of_hasPrescribedBaseTotalExtension [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ) (D : ℕ)
    (hdeg : G.maxDegree ≤ D + 1)
    (hTot : HasPrescribedBaseTotalExtension G b (D + 2)) :
    IsTotalColorable (indepBlowup G b) (D + 2) := by
  let P : Finset (Fin (D + 2)) := Finset.univ
  have hPcard : G.maxDegree + 1 ≤ P.card := by
    simp only [P, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨cv₀, _, hcv_mem, hcv_prop⟩ :=
    exists_greedy_vertex_precoloring_extension G P hPcard ∅ (fun _ => ⟨0, by omega⟩)
      (by simp) (by simp)
  have hP2 : D + 2 ≤ P.card := by simp [P]
  obtain ⟨ce, _, hproper⟩ := hTot (Fin (D + 2)) P cv₀ hP2 hcv_mem hcv_prop
  exact ⟨fun p => cv₀ p.1, ce, hproper⟩

/-- `M` is a perfect matching (`1`-factor) of `H` when `M` is a set of edges of `H` covering every
vertex of `W` exactly once. -/
def IsPerfectMatching (H : SimpleGraph W) (M : Set (Sym2 W)) : Prop :=
  M ⊆ H.edgeSet ∧ ∀ w : W, ∃! e : Sym2 W, e ∈ M ∧ w ∈ e

/-- `H` admits a `1`-factorization when its edge set partitions into pairwise disjoint perfect
matchings (`1`-factors). -/
def HasOneFactorization (H : SimpleGraph W) : Prop :=
  ∃ (k : ℕ) (F : Fin k → Set (Sym2 W)),
    (∀ i : Fin k, IsPerfectMatching H (F i)) ∧
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧
    (⋃ i : Fin k, F i) = H.edgeSet

/-- A base perfect matching of `G` lifts directly to a perfect matching of `uniformBlowup G t` by
matching equal fiber indices. -/
lemma isPerfectMatching_uniformBlowup_of_base {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsPerfectMatching G M) (t : ℕ) :
    ∃ M' : Set (Sym2 (BlowupVert (fun _ : V => t))),
      IsPerfectMatching (uniformBlowup G t) M' := by
  let liftEdge : Sym2 V → Fin t → Sym2 (BlowupVert (fun _ : V => t)) :=
    fun e i => Sym2.map (fun v : V => (⟨v, i⟩ : BlowupVert (fun _ : V => t))) e
  let M' : Set (Sym2 (BlowupVert (fun _ : V => t))) :=
    { e' | ∃ e ∈ M, ∃ i : Fin t, e' = liftEdge e i }
  refine ⟨M', ?_, ?_⟩
  · rintro e' ⟨e, heM, i, rfl⟩
    have heG : e ∈ G.edgeSet := hM.1 heM
    induction e using Sym2.ind with
    | _ u v =>
      simpa [liftEdge, SimpleGraph.mem_edgeSet] using heG
  · rintro ⟨v, i⟩
    obtain ⟨e, ⟨heM, hve⟩, heUniq⟩ := hM.2 v
    refine ⟨liftEdge e i, ⟨⟨e, heM, i, rfl⟩, ?_⟩, ?_⟩
    · induction e using Sym2.ind with
      | _ u w =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl <;> simp [liftEdge]
    · rintro e' ⟨⟨e₁, he₁M, j, rfl⟩, hmem⟩
      induction e₁ using Sym2.ind with
      | _ u w =>
        have hpair : liftEdge s(u, w) j =
            s((⟨u, j⟩ : BlowupVert (fun _ : V => t)), ⟨w, j⟩) := rfl
        rw [hpair, Sym2.mem_iff] at hmem
        rcases hmem with h1 | h2
        · cases h1
          have hEq : s(v, w) = e := heUniq s(v, w) ⟨he₁M, Sym2.mem_mk_left v w⟩
          subst hEq
          rfl
        · cases h2
          have hEq : s(u, v) = e := heUniq s(u, v) ⟨he₁M, Sym2.mem_mk_right u v⟩
          subst hEq
          rfl

/-- Exact equivalence between `1`-factorability and proper `d`-edge-colorability on any nonempty
`d`-regular finite simple graph. -/
lemma hasOneFactorization_iff_exists_properEdgeColoring [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) :
    HasOneFactorization H ↔ ∃ c : H.edgeSet → Fin d, IsProperEdgeColoring H c := by
  classical
  constructor
  · rintro ⟨k, F, hPM, hDisj, hUnion⟩
    let w₀ : W := Classical.arbitrary W
    let incSet : Finset (Sym2 W) := (H.neighborFinset w₀).image (fun u => s(w₀, u))
    have hinc_card : incSet.card = d := by
      rw [Finset.card_image_of_injective]
      · simpa [H.card_neighborFinset_eq_degree w₀] using hreg w₀
      · intro u₁ u₂ hEq
        rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
    have hinc_mem : ∀ e : Sym2 W, e ∈ incSet ↔ e ∈ H.edgeSet ∧ w₀ ∈ e := by
      intro e
      constructor
      · intro he
        rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
        exact ⟨(SimpleGraph.mem_edgeSet H).mpr ((SimpleGraph.mem_neighborFinset H w₀ u).mp hu),
          Sym2.mem_mk_left w₀ u⟩
      · rintro ⟨heH, hw₀⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : H.Adj u v := (SimpleGraph.mem_edgeSet H).mp heH
          rcases Sym2.mem_iff.mp hw₀ with hwu | hwv
          · subst hwu
            exact Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset H w₀ v).mpr hadj, rfl⟩
          · subst hwv
            rw [Sym2.eq_swap]
            exact Finset.mem_image.mpr
              ⟨u, (SimpleGraph.mem_neighborFinset H w₀ u).mpr hadj.symm, rfl⟩
    let pickEdge : Fin k → Sym2 W := fun i => Classical.choose ((hPM i).2 w₀).exists
    have hpick : ∀ i : Fin k, pickEdge i ∈ F i ∧ w₀ ∈ pickEdge i :=
      fun i => Classical.choose_spec ((hPM i).2 w₀).exists
    have hpick_inj : Function.Injective pickEdge := by
      intro i j hij
      by_contra hne
      have hdis := Set.disjoint_left.mp (hDisj hne) (hpick i).1
      rw [hij] at hdis
      exact hdis (hpick j).1
    have hpick_img : Finset.univ.image pickEdge = incSet := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hinc_mem]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(hPM i).1 (hpick i).1, (hpick i).2⟩
      · rintro ⟨heH, hw₀⟩
        have heU : e ∈ ⋃ i : Fin k, F i := hUnion.symm ▸ heH
        rcases Set.mem_iUnion.mp heU with ⟨i, hei⟩
        refine ⟨i, ?_⟩
        exact ((hPM i).2 w₀).unique ⟨(hpick i).1, (hpick i).2⟩ ⟨hei, hw₀⟩
    have hkd : k = d := by
      have hc := congrArg Finset.card hpick_img
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin,
        hinc_card] at hc
      exact hc
    subst hkd
    have hex : ∀ e : H.edgeSet, ∃ i : Fin k, (e : Sym2 W) ∈ F i := by
      intro e
      exact Set.mem_iUnion.mp (hUnion.symm ▸ e.2)
    let c : H.edgeSet → Fin k := fun e => Classical.choose (hex e)
    refine ⟨c, ?_⟩
    intro e₁ e₂ hne w hw₁ hw₂ hEq
    have h1 : (e₁ : Sym2 W) ∈ F (c e₁) := Classical.choose_spec (hex e₁)
    have h2 : (e₂ : Sym2 W) ∈ F (c e₂) := Classical.choose_spec (hex e₂)
    rw [hEq] at h1
    exact hne (Subtype.ext (((hPM (c e₂)).2 w).unique ⟨h1, hw₁⟩ ⟨h2, hw₂⟩))
  · rintro ⟨c, hc⟩
    let F : Fin d → Set (Sym2 W) := fun i => { e | ∃ he : e ∈ H.edgeSet, c ⟨e, he⟩ = i }
    refine ⟨d, F, ?_, ?_, ?_⟩
    · intro i
      refine ⟨fun e ⟨he, _⟩ => he, fun w => ?_⟩
      let edgeOf : { u // u ∈ H.neighborFinset w } → H.edgeSet := fun u =>
        ⟨s(w, u.1), (SimpleGraph.mem_edgeSet H).mpr ((SimpleGraph.mem_neighborFinset H w u.1).mp u.2)⟩
      have hedgeOf_mem : ∀ u, w ∈ (edgeOf u : Sym2 W) :=
        fun u => Sym2.mem_mk_left w u.1
      have hedgeOf_inj : Function.Injective edgeOf := by
        intro u₁ u₂ hEq
        ext
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      let colorAt : { u // u ∈ H.neighborFinset w } → Fin d := fun u => c (edgeOf u)
      have hcolorAt_inj : Function.Injective colorAt := by
        intro u₁ u₂ hEq
        by_contra hne
        exact hc (fun h => hne (hedgeOf_inj h)) w (hedgeOf_mem u₁) (hedgeOf_mem u₂) hEq
      have hcard_eq : Fintype.card { u // u ∈ H.neighborFinset w } = Fintype.card (Fin d) := by
        rw [Fintype.card_coe, H.card_neighborFinset_eq_degree w, hreg w, Fintype.card_fin]
      have hsurj : Function.Surjective colorAt :=
        ((Fintype.bijective_iff_injective_and_card colorAt).mpr ⟨hcolorAt_inj, hcard_eq⟩).2
      obtain ⟨u, hu⟩ := hsurj i
      refine ⟨(edgeOf u : Sym2 W), ⟨⟨(edgeOf u).2, hu⟩, hedgeOf_mem u⟩, ?_⟩
      rintro e ⟨⟨heH, hce⟩, hwe⟩
      by_contra hne
      have hne_sub : (⟨e, heH⟩ : H.edgeSet) ≠ edgeOf u := fun h => hne (congrArg Subtype.val h)
      exact hc hne_sub w hwe (hedgeOf_mem u) (hce.trans hu.symm)
    · intro i j hij
      rw [Set.disjoint_left]
      rintro e ⟨he₁, rfl⟩ ⟨_, hEq⟩
      exact hij hEq
    · ext e
      simp only [Set.mem_iUnion, F]
      exact ⟨fun ⟨_, he, _⟩ => he, fun he => ⟨c ⟨e, he⟩, he, rfl⟩⟩

/-- Every `d`-regular `1`-factorable finite simple graph satisfies `d ≤ |E(S, Sᶜ)|` for every odd
vertex subset `S` (since every `1`-factor must send at least one edge across `(S, Sᶜ)`). -/
lemma le_cut_of_hasOneFactorization_odd_shore [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (hfac : HasOneFactorization H)
    (S : Finset W) (hodd : Odd S.card) :
    d ≤ (H.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∉ S, e = s(u, v))).card := by
  classical
  have hSpos : 0 < S.card := hodd.pos
  obtain ⟨w₀, _⟩ := Finset.card_pos.mp hSpos
  have hNE : Nonempty W := ⟨w₀⟩
  obtain ⟨c, hc⟩ := (hasOneFactorization_iff_exists_properEdgeColoring H hreg).mp hfac
  let cut : Finset (Sym2 W) := H.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∉ S, e = s(u, v))
  let cutSub : Finset H.edgeSet := Finset.univ.filter (fun e : H.edgeSet => (e : Sym2 W) ∈ cut)
  have hcut_card : cutSub.card = cut.card := by
    let emb : H.edgeSet ↪ Sym2 W := ⟨Subtype.val, Subtype.coe_injective⟩
    have heq : cutSub.map emb = cut := by
      ext e
      simp only [Finset.mem_map, cutSub, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro ha
        have heH : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp ha).1
        exact ⟨⟨e, heH⟩, ha, rfl⟩
    rw [← heq, Finset.card_map]
  have hsurj : Finset.univ ⊆ cutSub.image c := by
    intro i _
    by_contra hmiss
    have hpartner : ∀ u ∈ S, ∃ (v : W) (hadj : H.Adj u v),
        v ∈ S ∧ v ≠ u ∧ c ⟨s(u, v), (SimpleGraph.mem_edgeSet H).mpr hadj⟩ = i := by
      intro u huS
      let edgeOf : { v // v ∈ H.neighborFinset u } → H.edgeSet := fun v =>
        ⟨s(u, v.1), (SimpleGraph.mem_edgeSet H).mpr ((SimpleGraph.mem_neighborFinset H u v.1).mp v.2)⟩
      have hedge_inj : Function.Injective edgeOf := by
        intro v₁ v₂ hEq
        ext
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      let colAt : { v // v ∈ H.neighborFinset u } → Fin d := fun v => c (edgeOf v)
      have hcol_inj : Function.Injective colAt := by
        intro v₁ v₂ hEq
        by_contra hne
        exact hc (fun h => hne (hedge_inj h)) u (Sym2.mem_mk_left u v₁.1)
          (Sym2.mem_mk_left u v₂.1) hEq
      have hcard : Fintype.card { v // v ∈ H.neighborFinset u } = Fintype.card (Fin d) := by
        rw [Fintype.card_coe, H.card_neighborFinset_eq_degree u, hreg u, Fintype.card_fin]
      obtain ⟨v, hv⟩ :=
        ((Fintype.bijective_iff_injective_and_card colAt).mpr ⟨hcol_inj, hcard⟩).2 i
      have hadj : H.Adj u v.1 := (SimpleGraph.mem_neighborFinset H u v.1).mp v.2
      have hvS : v.1 ∈ S := by
        by_contra hvNotS
        apply hmiss
        have hmem_cut : s(u, v.1) ∈ cut := Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet H).mpr hadj),
           u, huS, v.1, hvNotS, rfl⟩
        exact Finset.mem_image.mpr
          ⟨edgeOf v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_cut⟩, hv⟩
      exact ⟨v.1, hadj, hvS, (H.ne_of_adj hadj).symm, hv⟩
    let mate : { u // u ∈ S } → { u // u ∈ S } := fun u =>
      ⟨Classical.choose (hpartner u.1 u.2),
       (Classical.choose_spec (Classical.choose_spec (hpartner u.1 u.2))).1⟩
    have hmate_adj : ∀ u : { u // u ∈ S }, H.Adj u.1 (mate u).1 :=
      fun u => Classical.choose (Classical.choose_spec (hpartner u.1 u.2))
    have hmate_spec : ∀ u : { u // u ∈ S },
        (mate u).1 ≠ u.1 ∧
        c ⟨s(u.1, (mate u).1), (SimpleGraph.mem_edgeSet H).mpr (hmate_adj u)⟩ = i := by
      intro u
      have hs := Classical.choose_spec (Classical.choose_spec (hpartner u.1 u.2))
      exact ⟨hs.2.1, hs.2.2⟩
    have hmate_inv : ∀ u : { u // u ∈ S }, mate (mate u) = u := by
      intro u
      ext
      by_contra hne
      have h1 := hmate_spec u
      have h2 := hmate_spec (mate u)
      let e1 : H.edgeSet := ⟨s(u.1, (mate u).1), (SimpleGraph.mem_edgeSet H).mpr (hmate_adj u)⟩
      let e2 : H.edgeSet :=
        ⟨s((mate u).1, (mate (mate u)).1), (SimpleGraph.mem_edgeSet H).mpr (hmate_adj (mate u))⟩
      have heNe : e2 ≠ e1 := by
        intro hEq
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact h1.1 ha
        · exact hne hb
      exact hc heNe (mate u).1
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        (h2.2.trans h1.2.symm)
    have heven : Even (Fintype.card { u // u ∈ S }) := by
      let pairOf : { u // u ∈ S } → Finset { u // u ∈ S } := fun u => {u, mate u}
      let orbits : Finset (Finset { u // u ∈ S }) := Finset.univ.image pairOf
      have hsum : (Finset.univ : Finset { u // u ∈ S }).card = ∑ B ∈ orbits, B.card := by
        have hdisj : (orbits : Set (Finset { u // u ∈ S })).PairwiseDisjoint id := by
          intro B₁ hB₁ B₂ hB₂ hne
          rcases Finset.mem_image.mp hB₁ with ⟨u₁, _, rfl⟩
          rcases Finset.mem_image.mp hB₂ with ⟨u₂, _, rfl⟩
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          apply hne
          have hEq1 : pairOf x = pairOf u₁ := by
            rcases Finset.mem_insert.mp hx₁ with rfl | hxm
            · rfl
            · rw [Finset.mem_singleton.mp hxm]
              dsimp [pairOf]
              rw [hmate_inv, Finset.pair_comm]
          have hEq2 : pairOf x = pairOf u₂ := by
            rcases Finset.mem_insert.mp hx₂ with rfl | hxm
            · rfl
            · rw [Finset.mem_singleton.mp hxm]
              dsimp [pairOf]
              rw [hmate_inv, Finset.pair_comm]
          exact hEq1.symm.trans hEq2
        have hbiU : orbits.biUnion id = Finset.univ := by
          ext x
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
          exact ⟨pairOf x, Finset.mem_image_of_mem _ (Finset.mem_univ x), Finset.mem_insert_self _ _⟩
        rw [← hbiU, Finset.card_biUnion hdisj]
        rfl
      have horb2 : ∀ B ∈ orbits, B.card = 2 := by
        intro B hB
        rcases Finset.mem_image.mp hB with ⟨u, _, rfl⟩
        have hne_sub : u ≠ mate u := fun h => (hmate_spec u).1 (congrArg Subtype.val h.symm)
        exact Finset.card_pair hne_sub
      have hcard2 : Fintype.card { u // u ∈ S } = orbits.card * 2 := by
        rw [← Finset.card_univ, hsum, Finset.sum_congr rfl horb2, Finset.sum_const, smul_eq_mul]
      exact ⟨orbits.card, by omega⟩
    rw [Fintype.card_coe] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  calc d = (Finset.univ : Finset (Fin d)).card := by simp
    _ ≤ (cutSub.image c).card := Finset.card_le_card hsurj
    _ ≤ cutSub.card := Finset.card_image_le
    _ = cut.card := hcut_card

end ColoringsAndFactorizations

end TruthMines.TotalColoringIndependentBlowups
