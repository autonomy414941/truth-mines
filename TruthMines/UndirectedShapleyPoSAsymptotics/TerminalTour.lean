import TruthMines.UndirectedShapleyPoSAsymptotics.TourAndJoinCharging

/-!
# Double-Tree Euler Walk and Terminal-Shortcut Tour Extraction for General Multicast Games

In a general undirected multicast Shapley network design game `G` (`∀ i : Player, G.dst i = r`), an
optimal strategy profile `σ_opt` (`G.socialCost σ_opt = G.optSocialCost`) need not be a spanning
tree of the terminal set `U` — its active edge set `E_opt` may contain arbitrary Steiner
nonterminals (subdividing paths between terminals) as well as zero-cost cycles.

This module constructs the exact **Terminal-Shortcut Euler Tour** of `E_opt` in full generality:

1. **Growing-Tree Double-Edge Closed Walk (`exists_closed_double_tree_walk`,
   `exists_multicast_opt_euler_walk`)**:
   By growing a connected vertex set `T_vis` from `{r}` via boundary-edge extraction along active
   `E_opt`-walks and splicing `u → v → u` excursions (`Walk.takeUntil` / `Walk.dropUntil`), we
   construct a single closed walk `W_tour : G.graph.Walk r r` supported entirely in `E_opt` that
   visits every terminal `G.src i` and has total walk cost
   `G.walkCost W_tour ≤ 2 * G.socialCost σ_opt` (`= 2 * OPT`).

2. **Exact Walk Slicing and Sorted Terminal-Shortcut Tour (`walkTake`, `walkDrop`, `walkSlice`,
   `exists_multicast_terminal_shortcut_tour`)**:
   Sorting all players `a_0, ..., a_{n-1}` by their first-visit step index along `W_tour`
   (`List.mergeSort`) and slicing `W_tour` into edge-disjoint consecutive segments yields:
   - An explicit enumeration `L : List Player` (`L.Nodup`, `L.length = Fintype.card Player`,
     `∀ p : Player, p ∈ L`),
   - Consecutive terminal-to-terminal `E_opt`-walks `Q_h : G.graph.Walk (G.src L[h]) (G.src L[h+1])`
     plus boundary walks `Q_left : r → G.src L[0]` and `Q_right : G.src L[n-1] → r`,
   - Total shortcut walk cost `walkCost Q_left + (∑ h, walkCost Q_h) + walkCost Q_right =
     walkCost W_tour ≤ 2 * G.socialCost σ_opt`, eliminating Steiner-spine vertices of `T★` while
     feeding directly into `homogenization_dyadic_class_budget_le` and
     `priceOfStability_le_of_tree_distance_multiscale_decomposition`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-! ## 1. Growing-Tree Double-Edge Closed Walk Construction -/

omit [Fintype V] in
/-- Any walk `P : H.Walk x y` inside edge set `E₀` from `x ∈ T_vis` to `y ∉ T_vis` traverses at
least one boundary edge `s(u, v) ∈ E₀` with `u ∈ T_vis` and `v ∉ T_vis`. -/
lemma exists_boundary_edge_of_walk {H : SimpleGraph V} {E₀ : Finset (Sym2 V)}
    {T_vis : Finset V} {x y : V} (P : H.Walk x y)
    (hP : ∀ e ∈ P.edges, e ∈ E₀) (hx : x ∈ T_vis) (hy : y ∉ T_vis) :
    ∃ (u v : V) (_hadj : H.Adj u v), u ∈ T_vis ∧ v ∉ T_vis ∧ s(u, v) ∈ E₀ := by
  induction P with
  | nil => exact False.elim (hy hx)
  | @cons a b c hadj q ih =>
    by_cases hb : b ∈ T_vis
    · exact ih (fun e he ↦ hP e (List.mem_cons_of_mem _ he)) hb hy
    · exact ⟨a, b, hadj, hx, hb, hP s(a, b) (by simp)⟩

/-- Given any finite edge set `E₀` of `G.graph` and root `r : V`, there exists a closed walk
`W : G.graph.Walk r r` using only edges in `E₀`, visiting every vertex `z` reachable from `r` via
`E₀`-walks, and having total `walkCost W ≤ 2 * ∑ e ∈ E₀, G.cost e`. -/
theorem exists_closed_double_tree_walk
    (G : ShapleyNetworkGame V Player) (E₀ : Finset (Sym2 V)) (r : V) :
    ∃ W : G.graph.Walk r r,
      (∀ e ∈ W.edges, e ∈ E₀) ∧
      (∀ (z : V) (P : G.graph.Walk r z), (∀ e ∈ P.edges, e ∈ E₀) → z ∈ W.support) ∧
      G.walkCost W ≤ 2 * ∑ e ∈ E₀, G.cost e := by
  let R_set : Finset V :=
    univ.filter fun z : V ↦ ∃ P : G.graph.Walk r z, ∀ e ∈ P.edges, e ∈ E₀
  -- Induction on `rem = R_set.card - T_vis.card`
  suffices hstep :
      ∀ (rem : ℕ) (T_vis : Finset V) (T_edges : Finset (Sym2 V)) (W : G.graph.Walk r r),
        T_vis ⊆ R_set →
        R_set.card - T_vis.card ≤ rem →
        r ∈ T_vis →
        T_edges ⊆ E₀ →
        (∀ e ∈ T_edges, ∀ w ∈ e, w ∈ T_vis) →
        (∀ x ∈ T_vis, x ∈ W.support) →
        (∀ e ∈ W.edges, e ∈ T_edges) →
        G.walkCost W ≤ 2 * (∑ e ∈ T_edges, G.cost e) →
        ∃ W_final : G.graph.Walk r r,
          (∀ e ∈ W_final.edges, e ∈ E₀) ∧
          (∀ x ∈ R_set, x ∈ W_final.support) ∧
          G.walkCost W_final ≤ 2 * ∑ e ∈ E₀, G.cost e by
    have hrR : r ∈ R_set := by
      rw [mem_filter]
      exact ⟨mem_univ r, Walk.nil, by simp⟩
    obtain ⟨W_f, hWf_edges, hWf_sup, hWf_cost⟩ :=
      hstep R_set.card {r} ∅ Walk.nil
        (singleton_subset_iff.mpr hrR) (Nat.sub_le _ _) (mem_singleton_self r)
        (empty_subset _) (by simp) (by simp) (by simp) (by simp [G.walkCost_nil])
    refine ⟨W_f, hWf_edges, ?_, hWf_cost⟩
    intro z P hP
    exact hWf_sup z (mem_filter.mpr ⟨mem_univ z, P, hP⟩)
  intro rem
  induction rem with
  | zero =>
    intro T_vis T_edges W hsub hrem _ hTe hTe_end hW_sup hW_edges hW_cost
    have hcard_le : T_vis.card ≤ R_set.card := card_le_card hsub
    have hcard_eq : T_vis.card = R_set.card := by omega
    have hTR : T_vis = R_set := eq_of_subset_of_card_le hsub (by omega)
    refine ⟨W, fun e he ↦ hTe (hW_edges e he), ?_, ?_⟩
    · intro x hx
      rw [← hTR] at hx
      exact hW_sup x hx
    · have hsum_le : (∑ e ∈ T_edges, G.cost e) ≤ ∑ e ∈ E₀, G.cost e :=
        sum_le_sum_of_subset_of_nonneg hTe (fun e _ _ ↦ G.cost_nonneg e)
      linarith
  | succ k ih =>
    intro T_vis T_edges W hsub hrem hrT hTe hTe_end hW_sup hW_edges hW_cost
    by_cases hfull : R_set ⊆ T_vis
    · refine ⟨W, fun e he ↦ hTe (hW_edges e he), fun x hx ↦ hW_sup x (hfull hx), ?_⟩
      have hsum_le : (∑ e ∈ T_edges, G.cost e) ≤ ∑ e ∈ E₀, G.cost e :=
        sum_le_sum_of_subset_of_nonneg hTe (fun e _ _ ↦ G.cost_nonneg e)
      linarith
    · obtain ⟨target, htarget_R, htarget_not_T⟩ := not_subset.mp hfull
      obtain ⟨P_t, hP_t⟩ := (mem_filter.mp htarget_R).2
      obtain ⟨u, v, hadj, huT, hv_not_T, huv_E₀⟩ :=
        exists_boundary_edge_of_walk P_t hP_t hrT htarget_not_T
      -- Show `v ∈ R_set` via an `E₀`-walk from `r` to `u` followed by `hadj`
      obtain ⟨P_u, hP_u⟩ := (mem_filter.mp (hsub huT)).2
      have hvR : v ∈ R_set := by
        rw [mem_filter]
        refine ⟨mem_univ v, P_u.append (Walk.cons hadj Walk.nil), ?_⟩
        intro e he
        rw [Walk.edges_append, List.mem_append] at he
        rcases he with he1 | he2
        · exact hP_u e he1
        · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he2
          rwa [he2]
      -- `s(u, v) ∉ T_edges` since `v ∈ s(u, v)` and `v ∉ T_vis`
      have huv_not_Te : s(u, v) ∉ T_edges := by
        intro hmem
        exact hv_not_T (hTe_end s(u, v) hmem v (Sym2.mem_iff.mpr (Or.inr rfl)))
      let T_vis' := insert v T_vis
      let T_edges' := insert s(u, v) T_edges
      have huW : u ∈ W.support := hW_sup u huT
      let W_exc : G.graph.Walk u u := Walk.cons hadj (Walk.cons hadj.symm Walk.nil)
      let W' : G.graph.Walk r r :=
        (W.takeUntil u huW).append (W_exc.append (W.dropUntil u huW))
      have hsub' : T_vis' ⊆ R_set := insert_subset_iff.mpr ⟨hvR, hsub⟩
      have hcard_T' : T_vis'.card = T_vis.card + 1 := card_insert_of_notMem hv_not_T
      have hcard_lt : T_vis.card < R_set.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hv_not_T (h ▸ hvR)⟩)
      have hrem' : R_set.card - T_vis'.card ≤ k := by omega
      have hrT' : r ∈ T_vis' := mem_insert_of_mem hrT
      have hTe' : T_edges' ⊆ E₀ := insert_subset_iff.mpr ⟨huv_E₀, hTe⟩
      have hTe_end' : ∀ e ∈ T_edges', ∀ w ∈ e, w ∈ T_vis' := by
        intro e he w hw
        rcases mem_insert.mp he with rfl | he_old
        · rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact mem_insert_of_mem huT
          · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hTe_end e he_old w hw)
      have hW'_sup : ∀ x ∈ T_vis', x ∈ W'.support := by
        intro x hx
        rcases mem_insert.mp hx with hxv | hx_old
        · rw [hxv]
          have he_in : s(v, u) ∈ W'.edges := by
            dsimp only [W', W_exc]
            rw [Walk.edges_append, Walk.edges_append]
            simp
          exact Walk.fst_mem_support_of_mem_edges W' he_in
        · have hxW : x ∈ W.support := hW_sup x hx_old
          rw [← Walk.take_spec W huW] at hxW
          -- Every vertex of `(takeUntil.append dropUntil).support` lies in `W'.support`
          have hsup_eq :
              ∀ {a b c : V} (p₁ : G.graph.Walk a b) (p₂ : G.graph.Walk b c) {z : V},
                z ∈ (p₁.append p₂).support → z ∈ p₁.support ∨ z ∈ p₂.support := by
            intro a b c p₁ p₂ z hz
            rw [Walk.support_append] at hz
            rcases List.mem_append.mp hz with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.tail_subset _ h2)
          have hmem_append_left :
              ∀ {a b c : V} (p₁ : G.graph.Walk a b) (p₂ : G.graph.Walk b c) {z : V},
                z ∈ p₁.support → z ∈ (p₁.append p₂).support := by
            intro a b c p₁ p₂ z hz
            rw [Walk.support_append]
            exact List.mem_append_left _ hz
          have hmem_append_right :
              ∀ {a b c : V} (p₁ : G.graph.Walk a b) (p₂ : G.graph.Walk b c) {z : V},
                z ∈ p₂.support → z ∈ (p₁.append p₂).support := by
            intro a b c p₁ p₂ z hz
            rw [Walk.support_append]
            cases p₂ with
            | nil =>
              simp only [Walk.support_nil, List.mem_singleton] at hz
              subst hz
              exact List.mem_append_left _ (Walk.end_mem_support p₁)
            | cons _ _ =>
              simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hz ⊢
              rcases hz with rfl | htl
              · exact List.mem_append_left _ (Walk.end_mem_support p₁)
              · exact List.mem_append_right _ htl
          rcases hsup_eq _ _ hxW with h1 | h2
          · exact hmem_append_left _ _ h1
          · exact hmem_append_right _ _ (hmem_append_right _ _ h2)
      have hW'_edges : ∀ e ∈ W'.edges, e ∈ T_edges' := by
        intro e he
        dsimp only [W', W_exc] at he
        rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at he
        rcases he with he_take | he_exc | he_drop
        · have heW : e ∈ W.edges := by
            rw [← Walk.take_spec W huW, Walk.edges_append]
            exact List.mem_append_left _ he_take
          exact mem_insert_of_mem (hW_edges e heW)
        · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
            or_false] at he_exc
          rcases he_exc with rfl | rfl
          · exact mem_insert_self _ _
          · rw [Sym2.eq_swap]
            exact mem_insert_self _ _
        · have heW : e ∈ W.edges := by
            rw [← Walk.take_spec W huW, Walk.edges_append]
            exact List.mem_append_right _ he_drop
          exact mem_insert_of_mem (hW_edges e heW)
      have hW'_cost : G.walkCost W' ≤ 2 * ∑ e ∈ T_edges', G.cost e := by
        have hcost_W :
            G.walkCost W =
              G.walkCost (W.takeUntil u huW) + G.walkCost (W.dropUntil u huW) := by
          conv_lhs => rw [← Walk.take_spec W huW]
          exact G.walkCost_append _ _
        have hcost_exc : G.walkCost W_exc = 2 * G.cost s(u, v) := by
          dsimp only [W_exc]
          have hcons :
              Walk.cons hadj (Walk.cons hadj.symm Walk.nil) =
                (Walk.cons hadj Walk.nil).append (Walk.cons hadj.symm Walk.nil) := rfl
          rw [hcons, G.walkCost_append]
          unfold walkCost
          simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, Sym2.eq_swap]
          ring
        have hcost_W' :
            G.walkCost W' =
              G.walkCost (W.takeUntil u huW) + G.walkCost W_exc +
                G.walkCost (W.dropUntil u huW) := by
          dsimp only [W']
          rw [G.walkCost_append, G.walkCost_append]
          ring
        have hsum_ins :
            (∑ e ∈ T_edges', G.cost e) = G.cost s(u, v) + ∑ e ∈ T_edges, G.cost e :=
          sum_insert huv_not_Te
        linarith
      exact ih T_vis' T_edges' W' hsub' hrem' hrT' hTe' hTe_end' hW'_sup hW'_edges hW'_cost

/-- **Optimal Multicast Double-Tree Euler Walk**:
For any multicast strategy profile `σ₀` (`∀ i, G.dst i = r`), there exists a closed walk
`W : G.graph.Walk r r` supported in `E_opt = {e | 0 < G.edgeLoad σ₀ e}` visiting every player's
source `G.src i` with `G.walkCost W ≤ 2 * G.socialCost σ₀`. -/
theorem exists_multicast_opt_euler_walk
    (G : ShapleyNetworkGame V Player) (σ₀ : G.Profile) (r : V)
    (hmulticast : ∀ i : Player, G.dst i = r) :
    let E_opt := G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ₀ e)
    ∃ W : G.graph.Walk r r,
      (∀ e ∈ W.edges, e ∈ E_opt) ∧
      (∀ i : Player, G.src i ∈ W.support) ∧
      G.walkCost W ≤ 2 * G.socialCost σ₀ := by
  intro E_opt
  obtain ⟨W, hW_edges, hW_reach, hW_cost⟩ := G.exists_closed_double_tree_walk E_opt r
  refine ⟨W, hW_edges, ?_, hW_cost⟩
  intro i
  let P_i : G.graph.Walk r (G.src i) := (G.castDstWalk (hmulticast i) (σ₀ i).1).reverse
  apply hW_reach (G.src i) P_i
  intro e he
  dsimp only [P_i] at he
  rw [Walk.edges_reverse, List.mem_reverse, G.castDstWalk_edges] at he
  have hmem : e ∈ G.pathEdgeFinset (σ₀ i) := (G.mem_pathEdgeFinset (σ₀ i) e).mpr he
  exact mem_filter.mpr
    ⟨G.pathEdgeFinset_subset_edgeFinset (σ₀ i) hmem, G.edgeLoad_pos_of_mem hmem⟩

/-! ## 2. Exact Walk Slicing and Sorted Terminal-Shortcut Tour Extraction -/

omit [Fintype V] [DecidableEq V] in
/-- Prefix of the first `k` steps of a walk `w`, ending at `w.getVert k`. -/
def walkTake {H : SimpleGraph V} : ∀ {u v : V} (w : H.Walk u v) (k : ℕ), H.Walk u (w.getVert k)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h q, k + 1 => .cons h (walkTake q k)

omit [Fintype V] [DecidableEq V] in
/-- Suffix of a walk `w` after its first `k` steps, starting at `w.getVert k`. -/
def walkDrop {H : SimpleGraph V} : ∀ {u v : V} (w : H.Walk u v) (k : ℕ), H.Walk (w.getVert k) v
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, 0 => .cons h q
  | _, _, .cons _ q, k + 1 => walkDrop q k

omit [Fintype V] [DecidableEq V] in
lemma walkTake_append_walkDrop {H : SimpleGraph V} :
    ∀ {u v : V} (w : H.Walk u v) (k : ℕ), (walkTake w k).append (walkDrop w k) = w
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _, 0 => rfl
  | _, _, .cons h q, k + 1 => by
    change Walk.cons h ((walkTake q k).append (walkDrop q k)) = Walk.cons h q
    rw [walkTake_append_walkDrop q k]

omit [Fintype V] [DecidableEq V] in
lemma getVert_walkDrop {H : SimpleGraph V} :
    ∀ {u v : V} (w : H.Walk u v) {a b : ℕ} (_hab : a ≤ b),
      (walkDrop w a).getVert (b - a) = w.getVert b
  | _, _, .nil, _, _, _ => by simp [walkDrop]
  | _, _, .cons _ _, 0, _, _ => rfl
  | _, _, .cons _ q, a + 1, b + 1, hab => by
    simp only [walkDrop, Nat.succ_sub_succ_eq_sub, Walk.getVert_cons_succ]
    exact getVert_walkDrop q (Nat.le_of_succ_le_succ hab)

/-- Subwalk of `w : G.graph.Walk u v` from step index `a` to step index `b` (`a ≤ b`). -/
def walkSlice (G : ShapleyNetworkGame V Player) {u v : V} (w : G.graph.Walk u v)
    (a b : ℕ) (hab : a ≤ b) : G.graph.Walk (w.getVert a) (w.getVert b) :=
  G.castDstWalk (getVert_walkDrop w hab) (walkTake (walkDrop w a) (b - a))

lemma walkSlice_edges_subset (G : ShapleyNetworkGame V Player) {u v : V}
    (w : G.graph.Walk u v) (a b : ℕ) (hab : a ≤ b) {e : Sym2 V}
    (he : e ∈ (G.walkSlice w a b hab).edges) : e ∈ w.edges := by
  unfold walkSlice at he
  rw [G.castDstWalk_edges] at he
  have h1 : e ∈ (walkDrop w a).edges := by
    rw [← walkTake_append_walkDrop (walkDrop w a) (b - a), Walk.edges_append]
    exact List.mem_append_left _ he
  rw [← walkTake_append_walkDrop w a, Walk.edges_append]
  exact List.mem_append_right _ h1

lemma walkCost_walkDrop_split (G : ShapleyNetworkGame V Player) {u v : V}
    (w : G.graph.Walk u v) {a b : ℕ} (hab : a ≤ b) :
    G.walkCost (walkDrop w a) =
      G.walkCost (G.walkSlice w a b hab) + G.walkCost (walkDrop w b) := by
  have hdrop_drop :
      ∀ {x y : V} (p : G.graph.Walk x y) (m d : ℕ),
        G.walkCost (walkDrop (walkDrop p m) d) = G.walkCost (walkDrop p (m + d)) := by
    intro x y p
    induction p with
    | nil => intro m d; simp [walkDrop]
    | cons h q ih =>
      intro m d
      cases m with
      | zero =>
        rw [Nat.zero_add]
        rfl
      | succ m' =>
        have hadd : m' + 1 + d = (m' + d) + 1 := by omega
        rw [hadd]
        exact ih m' d
  have h1 :
      G.walkCost (walkDrop w a) =
        G.walkCost (walkTake (walkDrop w a) (b - a)) +
          G.walkCost (walkDrop (walkDrop w a) (b - a)) := by
    conv_lhs => rw [← walkTake_append_walkDrop (walkDrop w a) (b - a)]
    exact G.walkCost_append _ _
  have hcast_cost :
      G.walkCost (G.walkSlice w a b hab) = G.walkCost (walkTake (walkDrop w a) (b - a)) := by
    unfold walkSlice walkCost
    rw [G.castDstWalk_edges]
  have h2 := hdrop_drop w a (b - a)
  rw [Nat.add_sub_of_le hab] at h2
  linarith

private lemma pairwise_getElem_succ {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} (_hpw : List.Pairwise R l) {h : ℕ} (_hh : h + 1 < l.length),
      R l[h] l[h + 1]
  | [], _, _, hh => by simp at hh
  | [_], _, _, hh => by simp at hh
  | x :: y :: tl, hpw, 0, _ => by
    rw [List.pairwise_cons] at hpw
    exact hpw.1 y List.mem_cons_self
  | _ :: y :: tl, hpw, h + 1, hh => by
    rw [List.pairwise_cons] at hpw
    exact pairwise_getElem_succ hpw.2 (Nat.lt_of_succ_lt_succ hh)

/-- **General Multicast Terminal-Shortcut Tour Theorem (`≤ 2 * OPT`, Zero Steiner Spine Nodes)**:
For every nonempty multicast game (`0 < Fintype.card Player`, `∀ i, G.dst i = r`) and every optimal
profile `σ_opt` (`G.socialCost σ_opt = G.optSocialCost`), there exist:
- A complete duplicate-free player enumeration `a : ℕ → Player` (`0 ≤ j < n`, where
  `n = Fintype.card Player`),
- Consecutive terminal-to-terminal `E_opt`-walks `Q : ∀ h, G.graph.Walk (G.src (a h)) (G.src (a (h + 1)))`
  together with `Q_left : G.graph.Walk r (G.src (a 0))` and
  `Q_right : G.graph.Walk (G.src (a (n - 1))) r`,
all using only edges of `E_opt = {e | 0 < G.edgeLoad σ_opt e}` and satisfying
`walkCost Q_left + (∑ h ∈ range (n - 1), walkCost (Q h)) + walkCost Q_right ≤ 2 * G.optSocialCost`. -/
theorem exists_multicast_terminal_shortcut_tour
    (G : ShapleyNetworkGame V Player) (σ_opt : G.Profile) (r : V)
    (hopt : G.socialCost σ_opt = G.optSocialCost)
    (hmulticast : ∀ i : Player, G.dst i = r)
    (hn_pos : 0 < Fintype.card Player) :
    let n := Fintype.card Player
    let E_opt := G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_opt e)
    ∃ (a : ℕ → Player)
      (Q_left : G.graph.Walk r (G.src (a 0)))
      (Q : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
      (Q_right : G.graph.Walk (G.src (a (n - 1))) r),
      (∀ ⦃i j : ℕ⦄, i < n → j < n → a i = a j → i = j) ∧
      (∀ p : Player, ∃ j < n, a j = p) ∧
      (∀ e ∈ Q_left.edges, e ∈ E_opt) ∧
      (∀ h < n - 1, ∀ e ∈ (Q h).edges, e ∈ E_opt) ∧
      (∀ e ∈ Q_right.edges, e ∈ E_opt) ∧
      G.walkCost Q_left + (∑ h ∈ range (n - 1), G.walkCost (Q h)) + G.walkCost Q_right ≤
        2 * G.optSocialCost := by
  intro n E_opt
  obtain ⟨W, hW_edges, hW_sup, hW_cost⟩ :=
    G.exists_multicast_opt_euler_walk σ_opt r hmulticast
  -- For each player `p`, pick a visit index `pos p ≤ W.length` with `W.getVert (pos p) = G.src p`
  have hex_pos : ∀ p : Player, ∃ k : ℕ, W.getVert k = G.src p ∧ k ≤ W.length :=
    fun p ↦ Walk.mem_support_iff_exists_getVert.mp (hW_sup p)
  let pos : Player → ℕ := fun p ↦ (hex_pos p).choose
  have hpos_vert : ∀ p : Player, W.getVert (pos p) = G.src p := fun p ↦ (hex_pos p).choose_spec.1
  have hpos_le : ∀ p : Player, pos p ≤ W.length := fun p ↦ (hex_pos p).choose_spec.2
  -- Sort `(univ : Finset Player).toList` by `pos`
  let le_pos : Player → Player → Bool := fun p q ↦ decide (pos p ≤ pos q)
  let L : List Player := (univ : Finset Player).toList.mergeSort le_pos
  have hperm : L.Perm (univ : Finset Player).toList := List.mergeSort_perm _ le_pos
  have hL_len : L.length = n := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hL_nodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hL_mem : ∀ p : Player, p ∈ L := fun p ↦ hperm.mem_iff.mpr (Finset.mem_toList.mpr (mem_univ p))
  have htrans : ∀ x y z : Player, le_pos x y = true → le_pos y z = true → le_pos x z = true := by
    intro x y z hxy hyz
    simp only [le_pos, decide_eq_true_eq] at hxy hyz ⊢
    exact le_trans hxy hyz
  have htotal : ∀ x y : Player, (le_pos x y || le_pos y x) = true := by
    intro x y
    simp only [le_pos, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total (pos x) (pos y)
  have hL_pw : List.Pairwise (fun x y ↦ le_pos x y = true) L :=
    List.pairwise_mergeSort htrans htotal _
  have hp₀ : Nonempty Player := Fintype.card_pos_iff.mp hn_pos
  let p_def : Player := Classical.arbitrary Player
  let a : ℕ → Player := fun j ↦ if hj : j < L.length then L[j] else p_def
  have ha_inj : ∀ ⦃i j : ℕ⦄, i < n → j < n → a i = a j → i = j := by
    intro i j hi hj haij
    have hiL : i < L.length := hL_len ▸ hi
    have hjL : j < L.length := hL_len ▸ hj
    have hget : L[i] = L[j] := by
      dsimp only [a] at haij
      simpa [hiL, hjL] using haij
    exact (List.Nodup.getElem_inj_iff hL_nodup).mp hget
  have ha_surj : ∀ p : Player, ∃ j < n, a j = p := by
    intro p
    obtain ⟨⟨j, hjL⟩, hget⟩ := List.mem_iff_get.mp (hL_mem p)
    refine ⟨j, hL_len ▸ hjL, ?_⟩
    dsimp only [a]
    simpa [hjL] using hget
  have ha_mono : ∀ h : ℕ, h + 1 < n → pos (a h) ≤ pos (a (h + 1)) := by
    intro h hh
    have hhL : h + 1 < L.length := hL_len ▸ hh
    have hh0 : h < L.length := Nat.lt_of_succ_lt hhL
    have hrel : le_pos L[h] L[h + 1] = true := pairwise_getElem_succ hL_pw hhL
    dsimp only [a]
    simp only [hh0, hhL, ↓reduceDIte]
    simpa [le_pos] using hrel
  -- Define step index chain `idx : ℕ → ℕ` of length `n + 1`:
  -- `idx 0 = 0`, `idx (j + 1) = pos (a j)` for `j < n`, `idx (n + 1) = W.length`
  let idx : ℕ → ℕ := fun k ↦
    if k = 0 then 0
    else if k ≤ n then pos (a (k - 1))
    else W.length
  have hidx_zero : idx 0 = 0 := rfl
  have hidx_mid : ∀ j < n, idx (j + 1) = pos (a j) := by
    intro j hj
    dsimp only [idx]
    have hle : j + 1 ≤ n := Nat.succ_le_of_lt hj
    simp [hle]
  have hidx_end : idx (n + 1) = W.length := by
    dsimp only [idx]
    have hnot_le : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
    simp [hnot_le]
  have hidx_mono : ∀ k < n + 1, idx k ≤ idx (k + 1) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [hidx_zero, hidx_mid 0 hn_pos]
      exact Nat.zero_le _
    · by_cases hkn : k < n
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [hidx_mid j (Nat.lt_trans (Nat.lt_succ_self j) hkn),
          hidx_mid (j + 1) hkn]
        exact ha_mono j hkn
      · have hkeq : k = n := by omega
        subst hkeq
        have hne_n : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn_pos
        have h1 : idx n = pos (a (n - 1)) := by
          dsimp only [idx]
          simp [hne_n]
        rw [h1, hidx_end]
        exact hpos_le (a (n - 1))
  -- Construct `Q_left`, `Q`, `Q_right` via `walkSlice`!
  have h0_vert : W.getVert 0 = r := Walk.getVert_zero W
  have hend_vert : W.getVert W.length = r := Walk.getVert_length W
  let Q_left : G.graph.Walk r (G.src (a 0)) :=
    h0_vert ▸ G.castDstWalk (hpos_vert (a 0)) (G.walkSlice W 0 (pos (a 0)) (Nat.zero_le _))
  let Q : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))) := fun h ↦
    if hh : h + 1 < n then
      (hpos_vert (a h)) ▸
        G.castDstWalk (hpos_vert (a (h + 1))) (G.walkSlice W (pos (a h)) (pos (a (h + 1))) (ha_mono h hh))
    else
      -- Unused dummy walk for `h ≥ n - 1` via optimal profile paths through `r`
      ((G.castDstWalk (hmulticast (a h)) (σ_opt (a h)).1).append
        (G.castDstWalk (hmulticast (a (h + 1))) (σ_opt (a (h + 1))).1).reverse)
  let Q_right : G.graph.Walk (G.src (a (n - 1))) r :=
    (hpos_vert (a (n - 1))) ▸
      G.castDstWalk hend_vert
        (G.walkSlice W (pos (a (n - 1))) W.length (hpos_le (a (n - 1))))
  -- Helper: casting endpoints preserves `.edges` and `walkCost`
  have hcast_start_edges :
      ∀ {x x' y : V} (hx : x = x') (w : G.graph.Walk x y),
        (hx ▸ w : G.graph.Walk x' y).edges = w.edges := by
    intro x x' y hx w
    subst hx
    rfl
  have hcast_start_cost :
      ∀ {x x' y : V} (hx : x = x') (w : G.graph.Walk x y),
        G.walkCost (hx ▸ w : G.graph.Walk x' y) = G.walkCost w := by
    intro x x' y hx w
    subst hx
    rfl
  have hcast_dst_cost :
      ∀ {x y y' : V} (hy : y = y') (w : G.graph.Walk x y),
        G.walkCost (G.castDstWalk hy w) = G.walkCost w := by
    intro x y y' hy w
    unfold walkCost
    rw [G.castDstWalk_edges]
  refine ⟨a, Q_left, Q, Q_right, ha_inj, ha_surj, ?_, ?_, ?_, ?_⟩
  · intro e he
    dsimp only [Q_left] at he
    rw [hcast_start_edges, G.castDstWalk_edges] at he
    exact hW_edges e (G.walkSlice_edges_subset W 0 (pos (a 0)) _ he)
  · intro h hh e he
    have hh' : h + 1 < n := by omega
    dsimp only [Q] at he
    simp only [hh', ↓reduceDIte] at he
    rw [hcast_start_edges, G.castDstWalk_edges] at he
    exact hW_edges e (G.walkSlice_edges_subset W (pos (a h)) (pos (a (h + 1))) _ he)
  · intro e he
    dsimp only [Q_right] at he
    rw [hcast_start_edges, G.castDstWalk_edges] at he
    exact hW_edges e (G.walkSlice_edges_subset W (pos (a (n - 1))) W.length _ he)
  · -- Total walkCost equals `G.walkCost W ≤ 2 * G.socialCost σ_opt = 2 * G.optSocialCost`!
    let segCost : ℕ → ℝ := fun k ↦
      if hk : k < n + 1 then
        G.walkCost (G.walkSlice W (idx k) (idx (k + 1)) (hidx_mono k hk))
      else 0
    -- Compute `∑ k ∈ range (n + 1), segCost k = G.walkCost W`
    have hdrop_zero : G.walkCost (walkDrop W 0) = G.walkCost W := by
      cases W <;> rfl
    have hdrop_len : G.walkCost (walkDrop W W.length) = 0 := by
      have hnil : ∀ {x y : V} (p : G.graph.Walk x y), G.walkCost (walkDrop p p.length) = 0 := by
        intro x y p
        induction p with
        | nil => simp [walkDrop, G.walkCost_nil]
        | cons _ q ih => simpa [walkDrop] using ih
      exact hnil W
    -- Direct induction showing `(∑ k ∈ range r, segCost k) + walkCost(walkDrop W (idx r)) = walkCost W`
    have htel :
        ∀ r ≤ n + 1,
          (∑ k ∈ range r, segCost k) + G.walkCost (walkDrop W (idx r)) = G.walkCost W := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [range_zero, sum_empty, zero_add]
        rw [hidx_zero, hdrop_zero]
      | succ s ih =>
        intro hs
        have hslt : s < n + 1 := Nat.lt_of_succ_le hs
        have hprev := ih (Nat.le_of_lt hslt)
        have hsp := G.walkCost_walkDrop_split W (hidx_mono s hslt)
        rw [sum_range_succ]
        have hseg_s : segCost s =
            G.walkCost (G.walkSlice W (idx s) (idx (s + 1)) (hidx_mono s hslt)) := by
          dsimp only [segCost]
          simp [hslt]
        linarith
    have htot_seg : (∑ k ∈ range (n + 1), segCost k) = G.walkCost W := by
      have h1 := htel (n + 1) le_rfl
      rw [hidx_end, hdrop_len, add_zero] at h1
      exact h1
    -- Split `range (n + 1)` into `k = 0`, `k = 1 .. n - 1`, and `k = n`!
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
    have hslice_congr :
        ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂),
          G.walkCost (G.walkSlice W a₁ b₁ h₁) = G.walkCost (G.walkSlice W a₂ b₂ h₂) := by
      intro a₁ a₂ b₁ b₂ ha hb h₁ h₂
      subst ha; subst hb; rfl
    have hseg0 : segCost 0 = G.walkCost Q_left := by
      have h0lt : 0 < n + 1 := Nat.succ_pos n
      dsimp only [segCost, Q_left]
      simp only [h0lt, ↓reduceDIte]
      rw [hcast_start_cost, hcast_dst_cost]
      have hi1 : idx 1 = pos (a 0) := hidx_mid 0 hn_pos
      exact hslice_congr hidx_zero hi1 _ _
    have hsegn : segCost n = G.walkCost Q_right := by
      have hnlt : n < n + 1 := Nat.lt_succ_self n
      dsimp only [segCost, Q_right]
      simp only [hnlt, ↓reduceDIte]
      rw [hcast_start_cost, hcast_dst_cost]
      have hne_n : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn_pos
      have hin : idx n = pos (a (n - 1)) := by
        dsimp only [idx]
        simp [hne_n]
      exact hslice_congr hin hidx_end _ _
    have hseg_mid :
        ∀ h ∈ range (n - 1), segCost (h + 1) = G.walkCost (Q h) := by
      intro h hh
      have hh_lt : h < n - 1 := mem_range.mp hh
      have hh1 : h + 1 < n := by omega
      have hh2 : h + 1 < n + 1 := by omega
      dsimp only [segCost, Q]
      simp only [hh2, hh1, ↓reduceDIte]
      rw [hcast_start_cost, hcast_dst_cost]
      exact hslice_congr (hidx_mid h (by omega)) (hidx_mid (h + 1) hh1) _ _
    have hsum_split :
        (∑ k ∈ range (n + 1), segCost k) =
          segCost 0 + (∑ h ∈ range (n - 1), segCost (h + 1)) + segCost n := by
      rw [sum_range_succ']
      have hinner :
          (∑ k ∈ range n, segCost (k + 1)) =
            (∑ h ∈ range (n - 1), segCost (h + 1)) + segCost n := by
        conv_lhs => rw [hn_eq, sum_range_succ]
        rw [← hn_eq]
      rw [hinner]
      ring
    have hmid_eq :
        (∑ h ∈ range (n - 1), segCost (h + 1)) = ∑ h ∈ range (n - 1), G.walkCost (Q h) :=
      sum_congr rfl hseg_mid
    rw [← hopt]
    linarith
  -- Close namespaces

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
