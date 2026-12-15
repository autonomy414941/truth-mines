import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TruthMines.ShapleyNetworkDesignPoS.Defs

/-!
# Pairwise Acyclicity (Properness) of Pure Nash Equilibria

In any undirected Shapley network design game with strictly positive edge costs on `G.graph`,
every pure Nash equilibrium `σ` is *pairwise proper* (Bilò, Caragiannis, Fanelli, and Monaco,
*Theory of Computing Systems* 52(4):668–686, 2013, Section 2): for any two players `i, j`, the
union of the edges of `σ i` and `σ j` contains no cycle (`IsAcyclic`), and hence any two vertices
`u, v` visited by both `σ i` and `σ j` are joined by the exact same set of edges along `σ i` and
`σ j`.

The proof combines symmetric-difference degree parity (`E(σ_i) ∆ E(C)`) and the Handshaking Lemma
(`exists_ne_odd_degree_of_exists_odd_degree`) with the strict cost inequality `c / (m + 1) < c / m`
on `E(C) \ E(σ_i)` and `E(C) \ E(σ_j)`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph

section Parity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex degree in `SimpleGraph.fromEdgeSet (F : Set (Sym2 V))` written explicitly as a finite
neighbor count. -/
def edgeSetDeg (F : Finset (Sym2 V)) (x : V) : ℕ :=
  (univ.filter fun y : V ↦ s(x, y) ∈ F ∧ x ≠ y).card

lemma fromEdgeSet_degree_eq (F : Finset (Sym2 V)) (x : V)
    [DecidableRel (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj] :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree x = edgeSetDeg F x := by
  unfold edgeSetDeg
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [mem_neighborFinset, fromEdgeSet_adj]

lemma edgeSetDeg_empty (x : V) : edgeSetDeg (∅ : Finset (Sym2 V)) x = 0 := by
  simp [edgeSetDeg]

lemma edgeSetDeg_insert {F : Finset (Sym2 V)} {u w : V}
    (huw : u ≠ w) (hnot : s(u, w) ∉ F) (x : V) :
    edgeSetDeg (insert s(u, w) F) x =
      edgeSetDeg F x + (if x = u ∨ x = w then 1 else 0) := by
  unfold edgeSetDeg
  by_cases hxu : x = u
  · subst hxu
    have hnotw : w ∉ univ.filter (fun y : V ↦ s(x, y) ∈ F ∧ x ≠ y) := by
      simp [hnot]
    have heq :
        univ.filter (fun y : V ↦ s(x, y) ∈ insert s(x, w) F ∧ x ≠ y) =
          insert w (univ.filter (fun y : V ↦ s(x, y) ∈ F ∧ x ≠ y)) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      rw [Sym2.eq_iff]
      constructor
      · rintro ⟨(⟨_, h2⟩ | ⟨_, h2⟩) | hF, hxy⟩
        · exact Or.inl h2
        · exact absurd h2.symm hxy
        · exact Or.inr ⟨hF, hxy⟩
      · rintro (rfl | ⟨hF, hxy⟩)
        · exact ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), huw⟩
        · exact ⟨Or.inr hF, hxy⟩
    rw [heq, card_insert_of_notMem hnotw]
    simp
  · by_cases hxw : x = w
    · subst hxw
      have hnotu : u ∉ univ.filter (fun y : V ↦ s(x, y) ∈ F ∧ x ≠ y) := by
        rw [mem_filter]
        rintro ⟨_, hF, _⟩
        rw [Sym2.eq_swap] at hF
        exact hnot hF
      have heq :
          univ.filter (fun y : V ↦ s(x, y) ∈ insert s(u, x) F ∧ x ≠ y) =
            insert u (univ.filter (fun y : V ↦ s(x, y) ∈ F ∧ x ≠ y)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        rw [Sym2.eq_iff]
        constructor
        · rintro ⟨(⟨_, h2⟩ | ⟨_, h2⟩) | hF, hxy⟩
          · exact absurd h2.symm hxy
          · exact Or.inl h2
          · exact Or.inr ⟨hF, hxy⟩
        · rintro (rfl | ⟨hF, hxy⟩)
          · exact ⟨Or.inl (Or.inr ⟨rfl, rfl⟩), huw.symm⟩
          · exact ⟨Or.inr hF, hxy⟩
      rw [heq, card_insert_of_notMem hnotu]
      simp [hxu]
    · have heq :
          univ.filter (fun y : V ↦ s(x, y) ∈ insert s(u, w) F ∧ x ≠ y) =
            univ.filter (fun y : V ↦ s(x, y) ∈ F ∧ x ≠ y) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, Sym2.eq_iff]
        constructor
        · rintro ⟨(⟨h1, _⟩ | ⟨h1, _⟩) | hF, hxy⟩
          · exact absurd h1 hxu
          · exact absurd h1 hxw
          · exact ⟨hF, hxy⟩
        · rintro ⟨hF, hxy⟩
          exact ⟨Or.inr hF, hxy⟩
      rw [heq]
      simp [hxu, hxw]

/-- Along any duplicate-free edge walk (trail) from `a` to `b`, `edgeSetDeg` is odd at `x`
if and only if `(x = a) ↔ (x ≠ b)`. -/
lemma odd_edgeSetDeg_trail {H : SimpleGraph V} {a b : V} (p : H.Walk a b)
    (hp : p.IsTrail) (x : V) :
    Odd (edgeSetDeg p.edges.toFinset x) ↔ ((x = a) ↔ (x ≠ b)) := by
  induction p with
  | nil =>
    simp [edgeSetDeg_empty, Nat.not_odd_zero]
  | @cons u w b hadj rest ih =>
    have hnodup : (s(u, w) :: rest.edges).Nodup := by
      simpa using hp.edges_nodup
    have hnot : s(u, w) ∉ rest.edges.toFinset := by
      rw [List.mem_toFinset]
      exact (List.nodup_cons.mp hnodup).1
    have hrest : rest.IsTrail := ⟨(List.nodup_cons.mp hnodup).2⟩
    have heq : (Walk.cons hadj rest).edges.toFinset = insert s(u, w) rest.edges.toFinset := by
      simp
    rw [heq, edgeSetDeg_insert hadj.ne hnot x]
    have ihx := ih hrest
    by_cases hxu : x = u
    · subst hxu
      have hne : x ≠ w := hadj.ne
      simp only [true_or, ↓reduceIte, Nat.odd_add_one, ihx, hne, false_iff, Decidable.not_not,
        true_iff]
    · by_cases hxw : x = w
      · subst hxw
        simp only [or_true, ↓reduceIte, Nat.odd_add_one, ihx, true_iff, Decidable.not_not, hxu,
          false_iff]
      · simp only [hxu, hxw, or_self, ↓reduceIte, add_zero, ihx]

/-- Symmetric difference with an even-degree edge set preserves degree parity at every vertex. -/
lemma odd_edgeSetDeg_symmDiff_of_even {F₁ F₂ : Finset (Sym2 V)}
    (heven : ∀ x : V, ¬ Odd (edgeSetDeg F₂ x)) (x : V) :
    Odd (edgeSetDeg (symmDiff F₁ F₂) x) ↔ Odd (edgeSetDeg F₁ x) := by
  unfold edgeSetDeg at heven ⊢
  set S₁ := univ.filter (fun y : V ↦ s(x, y) ∈ F₁ ∧ x ≠ y)
  set S₂ := univ.filter (fun y : V ↦ s(x, y) ∈ F₂ ∧ x ≠ y)
  have hsd :
      univ.filter (fun y : V ↦ s(x, y) ∈ symmDiff F₁ F₂ ∧ x ≠ y) = symmDiff S₁ S₂ := by
    ext y
    simp only [S₁, S₂, mem_symmDiff, mem_filter, mem_univ, true_and]
    tauto
  rw [hsd]
  have hcard : (symmDiff S₁ S₂).card + 2 * (S₁ ∩ S₂).card = S₁.card + S₂.card := by
    have h1 : symmDiff S₁ S₂ = (S₁ \ S₂) ∪ (S₂ \ S₁) := rfl
    have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (mem_sdiff.mp hz2).2 (mem_sdiff.mp hz1).1
    rw [h1, card_union_of_disjoint hdisj]
    have hc1 := card_sdiff_add_card_inter S₁ S₂
    have hc2 := card_sdiff_add_card_inter S₂ S₁
    rw [inter_comm S₂ S₁] at hc2
    omega
  have hev2 : Even S₂.card := Nat.not_odd_iff_even.mp (heven x)
  rcases hev2 with ⟨k, hk⟩
  constructor <;> rintro ⟨m, hm⟩
  · refine ⟨m + (S₁ ∩ S₂).card - k, ?_⟩
    omega
  · refine ⟨m + k - (S₁ ∩ S₂).card, ?_⟩
    omega

/-- If `s` and `t` are the only possible odd-degree vertices of `K := fromEdgeSet ↑F` and `s` has
odd degree, then `K.Reachable s t` (automatic when `s = t`, and by the Handshaking Lemma on the
connected component of `s` when `s ≠ t`). -/
lemma reachable_of_unique_odd_pair {F : Finset (Sym2 V)} {s t : V}
    (hodd : ∀ x : V, Odd (edgeSetDeg F x) ↔ (x = s ∨ x = t)) :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable s t := by
  classical
  let K := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let c := K.connectedComponentMk s
  let Kc := K.induce c.supp
  have hdeg_eq : ∀ v : c.supp, Kc.degree v = K.degree v.1 := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun (w : c.supp) _ ↦ w.1)
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro y hy
      rw [mem_neighborFinset] at hy
      have hy_supp : y ∈ c.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        have hv : K.connectedComponentMk v.1 = c :=
          (ConnectedComponent.mem_supp_iff c v.1).mp v.2
        exact (ConnectedComponent.sound ⟨hy.symm.toWalk⟩).trans hv
      refine ⟨⟨y, hy_supp⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hy
  let s_c : c.supp := ⟨s, by simp [c, ConnectedComponent.mem_supp_iff]⟩
  have hs_odd : Odd (Kc.degree s_c) := by
    rw [hdeg_eq s_c, fromEdgeSet_degree_eq]
    exact (hodd s).mpr (Or.inl rfl)
  obtain ⟨w_c, hw_ne, hw_odd⟩ := Kc.exists_ne_odd_degree_of_exists_odd_degree s_c hs_odd
  have hw_odd' : Odd (edgeSetDeg F w_c.1) := by
    rw [← fromEdgeSet_degree_eq, ← hdeg_eq w_c]
    exact hw_odd
  have hw_or : w_c.1 = s ∨ w_c.1 = t := (hodd w_c.1).mp hw_odd'
  have hw_ne_s : w_c.1 ≠ s := fun h ↦ hw_ne (Subtype.ext h)
  have hwt : w_c.1 = t := hw_or.resolve_left hw_ne_s
  have ht_supp : t ∈ c.supp := hwt ▸ w_c.2
  have ht_mk : K.connectedComponentMk t = c := by
    simpa [ConnectedComponent.mem_supp_iff] using ht_supp
  exact ConnectedComponent.exact ht_mk.symm

end Parity

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- If a player `i` deviates to a path `p'` whose edges are contained in `(E_i \ A_i) ∪ A_j`
with `A_i ⊆ E_i` and `Disjoint E_i A_j`, the pure Nash inequality yields
`∑_{e ∈ A_i} cost(e) / load(e) ≤ ∑_{e ∈ A_j} cost(e) / (load(e) + 1)`. -/
private lemma nash_symmDiff_cost_bound {σ : G.Profile} (hNash : G.IsPureNash σ)
    (i : Player) (p' : G.graph.Path (G.src i) (G.dst i))
    {A_i A_j : Finset (Sym2 V)}
    (hAi_sub : A_i ⊆ G.pathEdgeFinset (σ i))
    (hdisj : Disjoint (G.pathEdgeFinset (σ i)) A_j)
    (hp'_sub : G.pathEdgeFinset p' ⊆ (G.pathEdgeFinset (σ i) \ A_i) ∪ A_j) :
    ∑ e ∈ A_i, G.cost e / (G.edgeLoad σ e : ℝ) ≤
      ∑ e ∈ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
  let E_i := G.pathEdgeFinset (σ i)
  let σ' := Function.update σ i p'
  have hσ'i : σ' i = p' := Function.update_self i p' σ
  have hle : G.playerCost σ i ≤ G.playerCost σ' i := hNash i p'
  unfold playerCost at hle
  rw [hσ'i] at hle
  -- Split `G.pathEdgeFinset p'` into `P₁ := p' ∩ (E_i \ A_i)` and `P₂ := p' ∩ A_j`.
  have hdisj_split : Disjoint (E_i \ A_i) A_j := hdisj.mono_left sdiff_le
  have hp'_eq :
      G.pathEdgeFinset p' =
        (G.pathEdgeFinset p' ∩ (E_i \ A_i)) ∪ (G.pathEdgeFinset p' ∩ A_j) := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hp'_sub]
  have hp'_disj :
      Disjoint (G.pathEdgeFinset p' ∩ (E_i \ A_i)) (G.pathEdgeFinset p' ∩ A_j) :=
    hdisj_split.mono inter_subset_right inter_subset_right
  rw [hp'_eq, sum_union hp'_disj] at hle
  -- On `P₁ ⊆ E_i \ A_i`, `edgeLoad σ' e = edgeLoad σ e`.
  have hP₁_eq :
      ∑ e ∈ G.pathEdgeFinset p' ∩ (E_i \ A_i), G.cost e / (G.edgeLoad σ' e : ℝ) =
        ∑ e ∈ G.pathEdgeFinset p' ∩ (E_i \ A_i), G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_congr rfl
    intro e he
    have he_p' : e ∈ G.pathEdgeFinset (σ' i) := by
      rw [hσ'i]; exact (mem_inter.mp he).1
    have he_σ : e ∈ G.pathEdgeFinset (σ i) := (mem_sdiff.mp (mem_inter.mp he).2).1
    have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
    have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
    rw [G.edgeLoadOther_update σ i p' e] at h1
    simp only [he_p', he_σ, ↓reduceIte] at h1 h2
    rw [h1, h2]
  have hP₁_le :
      ∑ e ∈ G.pathEdgeFinset p' ∩ (E_i \ A_i), G.cost e / (G.edgeLoad σ e : ℝ) ≤
        ∑ e ∈ E_i \ A_i, G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro e _ _
    exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
  -- On `P₂ ⊆ A_j` (disjoint from `E_i`), `edgeLoad σ' e = edgeLoad σ e + 1`.
  have hP₂_eq :
      ∑ e ∈ G.pathEdgeFinset p' ∩ A_j, G.cost e / (G.edgeLoad σ' e : ℝ) =
        ∑ e ∈ G.pathEdgeFinset p' ∩ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    apply sum_congr rfl
    intro e he
    have he_p' : e ∈ G.pathEdgeFinset (σ' i) := by
      rw [hσ'i]; exact (mem_inter.mp he).1
    have he_not_σ : e ∉ G.pathEdgeFinset (σ i) :=
      Finset.disjoint_right.mp hdisj (mem_inter.mp he).2
    have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
    have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
    rw [G.edgeLoadOther_update σ i p' e] at h1
    simp only [he_p', he_not_σ, ↓reduceIte, add_zero] at h1 h2
    rw [h1, ← h2]
    push_cast
    rfl
  have hP₂_le :
      ∑ e ∈ G.pathEdgeFinset p' ∩ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) ≤
        ∑ e ∈ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro e _ _
    exact div_nonneg (G.cost_nonneg e) (by positivity)
  -- Split `E_i = (E_i \ A_i) ∪ A_i`.
  have hEi_split :
      ∑ e ∈ E_i, G.cost e / (G.edgeLoad σ e : ℝ) =
        (∑ e ∈ E_i \ A_i, G.cost e / (G.edgeLoad σ e : ℝ)) +
          ∑ e ∈ A_i, G.cost e / (G.edgeLoad σ e : ℝ) := by
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hAi_sub]
  rw [hEi_split, hP₁_eq, hP₂_eq] at hle
  linarith

/-- **Pairwise Acyclicity Theorem (Properness of Pure Nash Equilibria)**:
If all edges of `G.graph` have strictly positive cost, then in every pure Nash equilibrium `σ`,
for any two players `i, j`, the union subgraph `fromEdgeSet ↑(E(σ_i) ∪ E(σ_j))` is acyclic. -/
theorem nash_pair_isAcyclic
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {σ : G.Profile} (hNash : G.IsPureNash σ) (i j : Player) :
    (SimpleGraph.fromEdgeSet
      (((G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j) : Finset (Sym2 V)) :
        Set (Sym2 V)))).IsAcyclic := by
  classical
  let E_i := G.pathEdgeFinset (σ i)
  let E_j := G.pathEdgeFinset (σ j)
  let H := SimpleGraph.fromEdgeSet (((E_i ∪ E_j : Finset (Sym2 V)) : Set (Sym2 V)))
  have hH_le : H ≤ G.graph := by
    intro u w hadj
    rw [fromEdgeSet_adj] at hadj
    rcases Finset.mem_coe.mp hadj.1 |> mem_union.mp with h1 | h2
    · exact (G.graph.mem_edgeSet).mp (Walk.edges_subset_edgeSet (σ i).1 ((G.mem_pathEdgeFinset _ _).mp h1))
    · exact (G.graph.mem_edgeSet).mp (Walk.edges_subset_edgeSet (σ j).1 ((G.mem_pathEdgeFinset _ _).mp h2))
  intro v₀ C hC
  -- `E_C` is the edge set of the cycle `C` inside `H ≤ G.graph`.
  let E_C : Finset (Sym2 V) := C.edges.toFinset
  have hEC_sub : E_C ⊆ E_i ∪ E_j := by
    intro e he
    have heH : e ∈ H.edgeSet := Walk.edges_subset_edgeSet C (List.mem_toFinset.mp he)
    rw [edgeSet_fromEdgeSet] at heH
    exact heH.1
  -- Neither `E_i` nor `E_j` alone can contain all edges of a cycle `C`, because `σ i` and `σ j` are paths!
  have hnot_sub_single : ∀ k : Player, ¬ (E_C ⊆ G.pathEdgeFinset (σ k)) := by
    intro k hsub
    let Hk := SimpleGraph.fromEdgeSet ((G.pathEdgeFinset (σ k) : Set (Sym2 V)))
    -- Every vertex of `C` has degree ≥ 2 in `E_C`, whereas `G.src k = G.dst k` has `E_k = ∅`,
    -- and more directly: `(σ k)` transferred into `Hk` is the unique path? Wait: why is `Hk` acyclic?!
    -- Let's prove `Hk` is acyclic directly: `(σ k).1` is a simple path whose support has `k_edges + 1` vertices!
    -- Even simpler: `C` is a cycle in `Hk` (`C.transfer Hk`), and in `C` every vertex in `C.support` has
    -- `Hk`-degree ≥ 2 (or `C` has no degree-1 vertices), whereas the first vertex along `(σ k).1` that belongs
    -- to `C.support`? No — `Walk.IsPath` has `Hk ≤ pathGraph` which is isomorphic to a subgraph of `SimpleGraph.pathGraph n`,
    -- OR 5-line induction on any `p : G.Walk u w` (`p.IsPath`): `fromEdgeSet ↑p.edges.toFinset` is `IsAcyclic`
    -- via `isAcyclic_sup_fromEdgeSet_iff` (`u` is NOT reachable in `rest.edges` because `u ∉ rest.support`!!)!
    have hpath_acyc :
        ∀ {a b : V} (p : G.graph.Walk a b), p.IsPath →
          (SimpleGraph.fromEdgeSet ((p.edges.toFinset : Set (Sym2 V)))).IsAcyclic := by
      intro a b p hp
      induction p with
      | nil =>
        simp [fromEdgeSet_empty, isAcyclic_bot]
      | @cons u w b hadj rest ih =>
        have hnodup := List.nodup_cons.mp hp.support_nodup
        have hu_not_sup : u ∉ rest.support := hnodup.1
        have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
        have ih_rest := ih hrest_path
        let Hr := SimpleGraph.fromEdgeSet ((rest.edges.toFinset : Set (Sym2 V)))
        have hnot_reach : ¬ Hr.Reachable u w := by
          intro hr
          obtain ⟨q, hq⟩ := hr.exists_isPath
          cases q with
          | nil => exact hadj.ne rfl
          | @cons _ z _ hadj_uz _ =>
            rw [fromEdgeSet_adj] at hadj_uz
            have he_rest : s(u, z) ∈ rest.edges := List.mem_toFinset.mp hadj_uz.1
            exact hu_not_sup (Walk.fst_mem_support_of_mem_edges rest he_rest)
        have hsup_eq :
            SimpleGraph.fromEdgeSet (((Walk.cons hadj rest).edges.toFinset : Set (Sym2 V))) =
              Hr ⊔ SimpleGraph.fromEdgeSet {s(u, w)} := by
          ext x y
          simp only [Hr, sup_adj, fromEdgeSet_adj, Walk.edges_cons, List.toFinset_cons,
            coe_insert, Set.mem_insert_iff, Set.mem_singleton_iff, mem_coe, List.mem_toFinset]
          tauto
        rw [hsup_eq]
        exact ih_rest.sup_edge_of_not_reachable hnot_reach
    have hHk_acyc : Hk.IsAcyclic := hpath_acyc (σ k).1 (σ k).2
    have hC_Hk : ∀ e ∈ C.edges, e ∈ Hk.edgeSet := by
      intro e he
      have he_k : e ∈ G.pathEdgeFinset (σ k) := hsub (List.mem_toFinset.mpr he)
      have he_G : e ∈ G.graph.edgeSet := Walk.edges_subset_edgeSet (σ k).1 ((G.mem_pathEdgeFinset _ _).mp he_k)
      rw [edgeSet_fromEdgeSet]
      exact ⟨he_k, G.graph.not_isDiag_of_mem_edgeSet he_G⟩
    exact hHk_acyc (C.transfer Hk hC_Hk) (hC.transfer hC_Hk)
  -- Therefore both `A_j := E_C \ E_i` and `A_i := E_C \ E_j` are nonempty, with `A_i ⊆ E_i` and `A_j ⊆ E_j`!
  let A_j : Finset (Sym2 V) := E_C \ E_i
  let A_i : Finset (Sym2 V) := E_C \ E_j
  have hAj_nonempty : A_j.Nonempty := sdiff_nonempty.mpr (hnot_sub_single i)
  have hAi_nonempty : A_i.Nonempty := sdiff_nonempty.mpr (hnot_sub_single j)
  have hAj_sub_Ej : A_j ⊆ E_j := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heC, hnotEi⟩
    exact (mem_union.mp (hEC_sub heC)).resolve_left hnotEi
  have hAi_sub_Ei : A_i ⊆ E_i := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heC, hnotEj⟩
    exact (mem_union.mp (hEC_sub heC)).resolve_right hnotEj
  -- Note `G.src i ≠ G.dst i` and `G.src j ≠ G.dst j` because `E_i` and `E_j` are nonempty!
  have hwalk_ne : ∀ {a b : V} (w : G.graph.Walk a b), w.IsPath → w.edges ≠ [] → a ≠ b := by
    intro a b w hp hne h_eq
    subst h_eq
    cases w with
    | nil => exact hne rfl
    | cons _ rest =>
      exact (List.nodup_cons.mp hp.support_nodup).1 (Walk.end_mem_support rest)
  have hsrc_ne : ∀ k : Player, (G.pathEdgeFinset (σ k)).Nonempty → G.src k ≠ G.dst k := by
    intro k hne
    apply hwalk_ne (σ k).1 (σ k).2
    intro hempty
    simp [pathEdgeFinset, hempty] at hne
  have hsi_ne : G.src i ≠ G.dst i := hsrc_ne i (hAi_nonempty.mono hAi_sub_Ei)
  have hsj_ne : G.src j ≠ G.dst j := hsrc_ne j (hAj_nonempty.mono hAj_sub_Ej)
  -- Every vertex has even degree in `E_C` (closed trail `C.isTrail`).
  have hEC_even : ∀ x : V, ¬ Odd (edgeSetDeg E_C x) := by
    intro x
    rw [odd_edgeSetDeg_trail C hC.isTrail x]
    simp
  -- Construct a symmetric-difference deviation path in `symmDiff E_k E_C ⊆ (E_k \ (E_C \ F)) ∪ (E_C \ E_k)`.
  have hex_dev :
      ∀ (k : Player) (F : Finset (Sym2 V)), G.src k ≠ G.dst k →
        ∃ p' : G.graph.Path (G.src k) (G.dst k),
          G.pathEdgeFinset p' ⊆
            (G.pathEdgeFinset (σ k) \ (E_C \ F)) ∪ (E_C \ G.pathEdgeFinset (σ k)) := by
    intro k F hsk
    let E_k := G.pathEdgeFinset (σ k)
    have hodd_k : ∀ x : V, Odd (edgeSetDeg (symmDiff E_k E_C) x) ↔ (x = G.src k ∨ x = G.dst k) := by
      intro x
      rw [odd_edgeSetDeg_symmDiff_of_even hEC_even x]
      dsimp only [E_k, pathEdgeFinset]
      rw [odd_edgeSetDeg_trail (σ k).1 (σ k).2.isTrail x]
      constructor
      · intro hiff
        by_cases hx : x = G.src k
        · exact Or.inl hx
        · by_cases hxd : x = G.dst k
          · exact Or.inr hxd
          · exact absurd (hiff.mpr hxd) hx
      · rintro (rfl | rfl)
        · exact ⟨fun _ ↦ hsk, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ absurd h.symm hsk, fun h ↦ absurd rfl h⟩
    have hreach := reachable_of_unique_odd_pair hodd_k
    obtain ⟨pk, hpk⟩ := hreach.exists_isPath
    have hK_le :
        SimpleGraph.fromEdgeSet (((symmDiff E_k E_C : Finset (Sym2 V)) : Set (Sym2 V))) ≤ G.graph := by
      intro u w hadj
      rw [fromEdgeSet_adj] at hadj
      rcases mem_symmDiff.mp (Finset.mem_coe.mp hadj.1) with ⟨hk, _⟩ | ⟨hc, _⟩
      · exact (G.graph.mem_edgeSet).mp (Walk.edges_subset_edgeSet (σ k).1 ((G.mem_pathEdgeFinset _ _).mp hk))
      · have heH := Walk.edges_subset_edgeSet C (List.mem_toFinset.mp hc)
        exact hH_le ((H.mem_edgeSet).mp heH)
    let p' : G.graph.Path (G.src k) (G.dst k) := ⟨pk.mapLe hK_le, hpk.mapLe hK_le⟩
    refine ⟨p', fun e he ↦ ?_⟩
    have he_pk : e ∈ pk.edges := by
      have : e ∈ (pk.mapLe hK_le).edges := (G.mem_pathEdgeFinset p' e).mp he
      simpa using this
    have he_sd : e ∈ symmDiff E_k E_C :=
      (edgeSet_fromEdgeSet _ ▸ Walk.edges_subset_edgeSet pk he_pk).1
    rcases mem_symmDiff.mp he_sd with ⟨hek, hnotC⟩ | ⟨heC, hnotk⟩
    · apply mem_union_left
      rw [mem_sdiff]
      exact ⟨hek, fun h ↦ hnotC (mem_sdiff.mp h).1⟩
    · apply mem_union_right
      exact mem_sdiff.mpr ⟨heC, hnotk⟩
  obtain ⟨pi', hpi'_sub⟩ := hex_dev i E_j hsi_ne
  have hij_bound := G.nash_symmDiff_cost_bound hNash i pi' hAi_sub_Ei disjoint_sdiff_self_right hpi'_sub
  obtain ⟨pj', hpj'_sub⟩ := hex_dev j E_i hsj_ne
  have hji_bound := G.nash_symmDiff_cost_bound hNash j pj' hAj_sub_Ej disjoint_sdiff_self_right hpj'_sub
  -- Strict inequality on `A_j ≠ ∅` and `A_i ≠ ∅` gives the contradiction!
  have hAj_strict :
      ∑ e ∈ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) <
        ∑ e ∈ A_j, G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_lt_sum
    · intro e he
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAj_sub_Ej he))
      exact div_le_div_of_nonneg_left (G.cost_nonneg e) hm_pos (by linarith)
    · obtain ⟨e₀, he₀⟩ := hAj_nonempty
      refine ⟨e₀, he₀, ?_⟩
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e₀ : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAj_sub_Ej he₀))
      have hc_pos : 0 < G.cost e₀ :=
        hpos e₀ (Walk.edges_subset_edgeSet (σ j).1 ((G.mem_pathEdgeFinset _ _).mp (hAj_sub_Ej he₀)))
      exact div_lt_div_of_pos_left hc_pos hm_pos (by linarith)
  have hAi_strict :
      ∑ e ∈ A_i, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) <
        ∑ e ∈ A_i, G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_lt_sum
    · intro e he
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAi_sub_Ei he))
      exact div_le_div_of_nonneg_left (G.cost_nonneg e) hm_pos (by linarith)
    · obtain ⟨e₀, he₀⟩ := hAi_nonempty
      refine ⟨e₀, he₀, ?_⟩
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e₀ : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAi_sub_Ei he₀))
      have hc_pos : 0 < G.cost e₀ :=
        hpos e₀ (Walk.edges_subset_edgeSet (σ i).1 ((G.mem_pathEdgeFinset _ _).mp (hAi_sub_Ei he₀)))
      exact div_lt_div_of_pos_left hc_pos hm_pos (by linarith)
  linarith

/-- Sub-path Uniqueness Corollary: in any pure Nash equilibrium with positive edge costs, if
`Q₁, Q₂ : G.graph.Path u v` use only edges of `σ i` and `σ j` respectively (for instance, sub-paths
of `σ i` and `σ j` between two common vertices `u` and `v`), then `Q₁ = Q₂`. -/
theorem nash_subpath_eq
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {σ : G.Profile} (hNash : G.IsPureNash σ) {i j : Player} {u v : V}
    (Q₁ Q₂ : G.graph.Path u v)
    (hQ₁ : G.pathEdgeFinset Q₁ ⊆ G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j))
    (hQ₂ : G.pathEdgeFinset Q₂ ⊆ G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j)) :
    Q₁ = Q₂ := by
  let U := G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j)
  let H := SimpleGraph.fromEdgeSet ((U : Set (Sym2 V)))
  have hAcyc : H.IsAcyclic := G.nash_pair_isAcyclic hpos hNash i j
  have htr₁ : ∀ e ∈ Q₁.1.edges, e ∈ H.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨hQ₁ (List.mem_toFinset.mpr he),
      G.graph.not_isDiag_of_mem_edgeSet (Walk.edges_subset_edgeSet Q₁.1 he)⟩
  have htr₂ : ∀ e ∈ Q₂.1.edges, e ∈ H.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨hQ₂ (List.mem_toFinset.mpr he),
      G.graph.not_isDiag_of_mem_edgeSet (Walk.edges_subset_edgeSet Q₂.1 he)⟩
  let P₁ : H.Path u v := ⟨Q₁.1.transfer H htr₁, Q₁.2.transfer htr₁⟩
  let P₂ : H.Path u v := ⟨Q₂.1.transfer H htr₂, Q₂.2.transfer htr₂⟩
  have heq : P₁ = P₂ := @Subsingleton.elim _ (hAcyc.subsingleton_path u v) P₁ P₂
  have hH_le : H ≤ G.graph := by
    intro x y hadj
    rw [fromEdgeSet_adj] at hadj
    rcases mem_union.mp (Finset.mem_coe.mp hadj.1) with h1 | h2
    · exact (G.graph.mem_edgeSet).mp (Walk.edges_subset_edgeSet (σ i).1 ((G.mem_pathEdgeFinset _ _).mp h1))
    · exact (G.graph.mem_edgeSet).mp (Walk.edges_subset_edgeSet (σ j).1 ((G.mem_pathEdgeFinset _ _).mp h2))
  have hmap_tr : ∀ {a b : V} (w : G.graph.Walk a b) (htr : ∀ e ∈ w.edges, e ∈ H.edgeSet),
      (w.transfer H htr).mapLe hH_le = w := by
    intro a b w htr
    induction w with
    | nil => rfl
    | cons _ _ ih =>
      dsimp only [Walk.transfer, Walk.mapLe, Walk.map]
      exact congrArg _ (ih _)
  have hw₁ : P₁.1.mapLe hH_le = Q₁.1 := hmap_tr Q₁.1 htr₁
  have hw₂ : P₂.1.mapLe hH_le = Q₂.1 := hmap_tr Q₂.1 htr₂
  apply Subtype.ext
  rw [← hw₁, ← hw₂, heq]

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
