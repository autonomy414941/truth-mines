import TruthMines.UndirectedShapleyPoSAsymptotics.SteinerBranchAbsorptionAndCoalescing
import TruthMines.UndirectedShapleyPoSAsymptotics.MaximalRootAntichainAndScheduledTrajectory

/-!
# LCA-Trimmed Full-Prefix Two-Wing Edge Deletion, Arborescence Subtree-Ear Cascade, and Hybrid Scheduled Equilibrium Trajectory

This module upgrades `MaximalRootAntichainAndScheduledTrajectory.lean` and
`SteinerBranchAbsorptionAndCoalescing.lean` with three foundational structural results for general
undirected multicast Shapley network design games:

1. **Arborescence Canonicalization of Critical Ears & Concrete Subtree-Ear Cascade
   (`isEoptLocalMin_activeSimplePath_to_root_eq_dropUntil`,
   `isEoptLocalMin_subtreeEar_cascade_step`)**:
   At any `IsEoptLocalMin E_opt σ` state of a strictly positive-cost multicast game, any simple
   path `Q : x → r` consisting of active edges of `σ` coincides identically with the unique
   arborescence suffix `((σ q).1).dropUntil x hxq`. Consequently, the post-ear active walk `P₃` in
   `exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash` loop-erases to the exact
   arborescence suffix `((σ q_w).1).dropUntil w hqw`, `p_u'` decomposes without cross-loop
   interference as `takeUntil_u(z) ++ E_ear ++ dropUntil_{q_w}(w)`, and simultaneously rerouting
   all `L = |visitors_σ(z)|` visitors of `z` via `rosenthalPotential_subtreeEarReroute_sub_le`
   strictly drops Rosenthal's potential by more than `(L - H_L) * walkEdgeCost E_ear`.

2. **LCA-Trimmed Full-Prefix Two-Wing Absorption
   (`lcaBridgeWalk`, `rosenthalPotential_generalTwoWingAbsorb_sub_le`,
   `scheduled_lcaTrimmed_fullPrefix_abandon_or_absorb`)**:
   Trims each absorbed visitor `p ∈ D t`'s tree connector `(P_in t p) ++ (P_br_pre t).reverse` at
   the first shared vertex (lowest common arborescence merge) `v_lca(t, p)` of `σ_fr p` and
   `σ_fr (q t)` and assigns each non-anchor root visitor to the anchor sharing the earliest merge
   along `σ_fr p`. Preserving the full `-(11 / 64) * M * C₀` potential drop across all scales
   `1 ≤ K_L + K_R < n`, this deletes **every** outgoing arborescence edge
   `e_y ∉ Q_step ∪ σ_act(i)` at **every** vertex `y ≠ r` with prefix shared payment `≤ (1 / 32) C₀`
   across all `K` anchors simultaneously to load `0`.

3. **Hybrid Scheduled Equilibrium Trajectory with Four Paid Buckets
   (`hybrid_lcaTrimmed_macro_step`, `exists_hybrid_lcaTrimmed_trajectory_equilibrium`)**:
   Combines high-load departure subtree-ear cascades (`L_z ≥ max 5 ⌈2 H_n⌉`, cumulative external
   cost `≤ 1 * OPT`), full-game wrap-around truncations (`K_L + K_R ≥ n`, cumulative external cost
   `≤ (128 / 11) * OPT`), high-multiplicity two-wing absorptions (`M_t ≥ H_n`, cumulative external
   cost `≤ (64 / 11) * OPT`), and small activations (`C_t < 256^2`, cumulative edge cost `≤ OPT`)
   into a finite potential-decreasing trajectory to a pure Nash equilibrium `σ T`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section ArborescenceCanonicalEarAndSubtreeCascade

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma castDstWalk_isPath_lca {x y z : V} (hyz : y = z) {w : G.graph.Walk x y}
    (hw : w.IsPath) : (G.castDstWalk hyz w).IsPath := by
  subst hyz; exact hw

private lemma castDstWalk_support_lca {x y z : V} (hyz : y = z) (w : G.graph.Walk x y) :
    (G.castDstWalk hyz w).support = w.support := by
  subst hyz; rfl

private lemma castDstWalk_trans_lca {x y z w₀ : V} (hyz : y = z) (hzw : z = w₀)
    (p : G.graph.Walk x y) :
    G.castDstWalk hzw (G.castDstWalk hyz p) = G.castDstWalk (hyz.trans hzw) p := by
  subst hyz; subst hzw; rfl

private lemma castDstWalk_cons_lca {x w y z : V} (hyz : y = z)
    (h : G.graph.Adj x w) (p : G.graph.Walk w y) :
    G.castDstWalk hyz (Walk.cons h p) = Walk.cons h (G.castDstWalk hyz p) := by
  subst hyz; rfl

omit [Fintype V] in
private lemma dropUntil_self_start_lca {H : SimpleGraph V} {x y : V} (p : H.Walk x y) :
    p.dropUntil x (Walk.start_mem_support p) = p := by
  cases p <;> simp [Walk.dropUntil]

omit [Fintype V] in
private lemma takeUntil_self_start_lca {H : SimpleGraph V} {x y : V} (p : H.Walk x y) :
    p.takeUntil x (Walk.start_mem_support p) = Walk.nil := by
  cases p <;> simp [Walk.takeUntil]

omit [Fintype V] [DecidableEq V] in
private lemma walk_append_left_cancel_lca {H : SimpleGraph V}
    {a b c : V} (w₁ : H.Walk a b) {w₂ w₃ : H.Walk b c}
    (h : w₁.append w₂ = w₁.append w₃) : w₂ = w₃ := by
  induction w₁ with
  | nil => exact h
  | cons _ rest ih =>
    simp only [Walk.cons_append, Walk.cons.injEq] at h
    exact ih (eq_of_heq h.2)

omit [Fintype V] [DecidableEq V] in
private lemma walk_getVert_zero_lca {H : SimpleGraph V} {a b : V} (w : H.Walk a b) :
    w.getVert 0 = a := by
  cases w <;> rfl

omit [Fintype V] in
private lemma isPath_takeUntil_disjoint_dropUntil_lca {H : SimpleGraph V}
    {x y v : V} {p : H.Walk x y} (hp : p.IsPath) (hv : v ∈ p.support) :
    Disjoint (p.takeUntil v hv).edges.toFinset (p.dropUntil v hv).edges.toFinset := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hnd : p.edges.Nodup := hp.edges_nodup
  rw [← Walk.take_spec p hv, Walk.edges_append, List.nodup_append] at hnd
  exact hnd.2.2 e (List.mem_toFinset.mp he₁) e (List.mem_toFinset.mp he₂) rfl

omit [Fintype V] in
private lemma isPath_dropUntil_edge_dichotomy_lca {H : SimpleGraph V}
    {s t a b : V} {p : H.Walk s t} (hp : p.IsPath)
    (he : s(a, b) ∈ p.edges) :
    ∃ (ha : a ∈ p.support) (hb : b ∈ p.support) (hadj : H.Adj a b),
      p.dropUntil a ha = Walk.cons hadj (p.dropUntil b hb) ∨
        p.dropUntil b hb = Walk.cons hadj.symm (p.dropUntil a ha) := by
  induction p with
  | nil => simp at he
  | @cons x y z hadj rest ih =>
    have hrest_p : rest.IsPath := hp.of_cons
    have hx_not : x ∉ rest.support := (Walk.cons_isPath_iff hadj rest).mp hp |>.2
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem_rest
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ (Walk.start_mem_support _),
          hadj, Or.inl ?_⟩
        have h1 : (Walk.cons hadj rest).dropUntil a (Walk.start_mem_support _) =
            Walk.cons hadj rest := dropUntil_self_start_lca _
        have hne : b ≠ a := fun hba ↦ hx_not (hba ▸ Walk.start_mem_support rest)
        have h2 : (Walk.cons hadj rest).dropUntil b
            (List.mem_cons_of_mem _ (Walk.start_mem_support _)) = rest := by
          simp only [Walk.dropUntil, hne.symm, ↓reduceDIte]
          exact dropUntil_self_start_lca rest
        rw [h1, h2]
      · refine ⟨List.mem_cons_of_mem _ (Walk.start_mem_support _), Walk.start_mem_support _,
          hadj.symm, Or.inr ?_⟩
        have h1 : (Walk.cons hadj rest).dropUntil b (Walk.start_mem_support _) =
            Walk.cons hadj rest := dropUntil_self_start_lca _
        have hne : a ≠ b := fun hab ↦ hx_not (hab ▸ Walk.start_mem_support rest)
        have h2 : (Walk.cons hadj rest).dropUntil a
            (List.mem_cons_of_mem _ (Walk.start_mem_support _)) = rest := by
          simp only [Walk.dropUntil, hne.symm, ↓reduceDIte]
          exact dropUntil_self_start_lca rest
        rw [h1, h2]
    · obtain ⟨ha0, hb0, hadj0, hdic⟩ := ih hrest_p hmem_rest
      have ha : a ∈ (Walk.cons hadj rest).support := List.mem_cons_of_mem _ ha0
      have hb : b ∈ (Walk.cons hadj rest).support := List.mem_cons_of_mem _ hb0
      have hxa : a ≠ x := fun hax ↦ hx_not (hax ▸ ha0)
      have hxb : b ≠ x := fun hbx ↦ hx_not (hbx ▸ hb0)
      have hda : (Walk.cons hadj rest).dropUntil a ha = rest.dropUntil a ha0 := by
        simp [Walk.dropUntil, hxa.symm]
      have hdb : (Walk.cons hadj rest).dropUntil b hb = rest.dropUntil b hb0 := by
        simp [Walk.dropUntil, hxb.symm]
      refine ⟨ha, hb, hadj0, ?_⟩
      rw [hda, hdb]
      exact hdic

private lemma activeEdge_potential_step_dichotomy_lca
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    {a b : V} {p : Player} (hep : s(a, b) ∈ G.pathEdgeFinset (σ p)) :
    ∃ (ha : a ∈ (σ p).1.support) (hb : b ∈ (σ p).1.support) (hadj : G.graph.Adj a b),
      (((σ p).1.dropUntil a ha = Walk.cons hadj ((σ p).1.dropUntil b hb) ∧
          G.activeVertexPotential σ b < G.activeVertexPotential σ a) ∨
        ((σ p).1.dropUntil b hb = Walk.cons hadj.symm ((σ p).1.dropUntil a ha) ∧
          G.activeVertexPotential σ a < G.activeVertexPotential σ b)) := by
  have hmult2 : ∀ i j : Player, G.dst i = G.dst j :=
    fun i j ↦ (hmulticast i).trans (hmulticast j).symm
  have hedg : s(a, b) ∈ (σ p).1.edges := (G.mem_pathEdgeFinset (σ p) _).mp hep
  obtain ⟨ha, hb, hadj, hdic⟩ := isPath_dropUntil_edge_dichotomy_lca (σ p).2 hedg
  have hπa := G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 p ha
  have hπb := G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 p hb
  have hc_pos : 0 < G.cost s(a, b) := hpos s(a, b) ((σ p).1.edges_subset_edgeSet hedg)
  have hl_pos : 0 < G.edgeLoad σ s(a, b) := G.edgeLoad_pos_of_mem hep
  have hshare_pos : 0 < G.cost s(a, b) / (G.edgeLoad σ s(a, b) : ℝ) :=
    div_pos hc_pos (by exact_mod_cast hl_pos)
  refine ⟨ha, hb, hadj, ?_⟩
  rcases hdic with hfwd | hbwd
  · refine Or.inl ⟨hfwd, ?_⟩
    have hpath_du : ((σ p).1.dropUntil a ha).IsPath := (σ p).2.dropUntil ha
    rw [hfwd] at hπa hpath_du
    rw [G.walkSharedPay_cons_of_isPath σ hadj _ hpath_du, ← hπb] at hπa
    linarith
  · refine Or.inr ⟨hbwd, ?_⟩
    have hpath_du : ((σ p).1.dropUntil b hb).IsPath := (σ p).2.dropUntil hb
    rw [hbwd] at hπb hpath_du
    have hsym : G.cost s(b, a) / (G.edgeLoad σ s(b, a) : ℝ) =
        G.cost s(a, b) / (G.edgeLoad σ s(a, b) : ℝ) := by
      rw [Sym2.eq_swap]
    rw [G.walkSharedPay_cons_of_isPath σ hadj.symm _ hpath_du, hsym, ← hπa] at hπb
    linarith

/-- Any simple path `Q : x → y` (`y = r`) consisting exclusively of active edges of an
`IsEoptLocalMin E_opt σ` profile in a strictly positive-cost multicast game coincides identically
with the unique arborescence suffix `((σ q).1).dropUntil x hxq`. -/
theorem isEoptLocalMin_activeSimplePath_to_root_eq_dropUntil
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    {x y : V} (hy : y = r) (Q : G.graph.Walk x y) (hQ_path : Q.IsPath)
    (hQ_act : ∀ e ∈ Q.edges, ∃ p : Player, e ∈ G.pathEdgeFinset (σ p))
    {q : Player} (hxq : x ∈ (σ q).1.support) :
    Q = G.castDstWalk ((hmulticast q).trans hy.symm) (((σ q).1).dropUntil x hxq) := by
  have hmult2 : ∀ a b : Player, G.dst a = G.dst b :=
    fun a b ↦ (hmulticast a).trans (hmulticast b).symm
  have hπ_root : G.activeVertexPotential σ r = 0 := by
    have hrq : r ∈ (σ q).1.support := hmulticast q ▸ Walk.end_mem_support (σ q).1
    rw [G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 q hrq]
    have hdu_nil : G.castDstWalk (hmulticast q) (((σ q).1).dropUntil r hrq) = Walk.nil := by
      have hp_r : (G.castDstWalk (hmulticast q) (((σ q).1).dropUntil r hrq)).IsPath :=
        G.castDstWalk_isPath_lca (hmulticast q) ((σ q).2.dropUntil hrq)
      cases hw : G.castDstWalk (hmulticast q) (((σ q).1).dropUntil r hrq) with
      | nil => rfl
      | cons hadj rest =>
        rw [hw, Walk.cons_isPath_iff] at hp_r
        exact False.elim (hp_r.2 (Walk.end_mem_support rest))
    have hedg_empty : (((σ q).1).dropUntil r hrq).edges = [] := by
      rw [← G.castDstWalk_edges (hmulticast q), hdu_nil]; rfl
    unfold walkSharedPay
    simp [hedg_empty]
  have hπ_nonneg : ∀ {v : V} (p : Player) (hv : v ∈ (σ p).1.support),
      0 ≤ G.activeVertexPotential σ v := by
    intro v p hv
    rw [G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 p hv]
    unfold walkSharedPay
    exact sum_nonneg fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
  induction Q generalizing q with
  | @nil u =>
    subst hy
    have hdu_nil : G.castDstWalk (hmulticast q) (((σ q).1).dropUntil u hxq) = Walk.nil := by
      have hp_r : (G.castDstWalk (hmulticast q) (((σ q).1).dropUntil u hxq)).IsPath :=
        G.castDstWalk_isPath_lca (hmulticast q) ((σ q).2.dropUntil hxq)
      cases hw : G.castDstWalk (hmulticast q) (((σ q).1).dropUntil u hxq) with
      | nil => rfl
      | cons hadj rest =>
        rw [hw, Walk.cons_isPath_iff] at hp_r
        exact False.elim (hp_r.2 (Walk.end_mem_support rest))
    exact hdu_nil.symm
  | @cons a b c hadj_ab rest ih =>
    obtain ⟨p_ab, hep_ab⟩ := hQ_act s(a, b) List.mem_cons_self
    obtain ⟨ha_p, hb_p, hadj', hstep_dic⟩ :=
      G.activeEdge_potential_step_dichotomy_lca hpos hmulticast hmin hep_ab
    have hrest_path : rest.IsPath := hQ_path.of_cons
    have ha_not_rest : a ∉ rest.support := (Walk.cons_isPath_iff hadj_ab rest).mp hQ_path |>.2
    have hrest_act : ∀ e ∈ rest.edges, ∃ p : Player, e ∈ G.pathEdgeFinset (σ p) :=
      fun e he ↦ hQ_act e (List.mem_cons_of_mem _ he)
    rcases hstep_dic with ⟨hfwd_p, _⟩ | ⟨_, hlt_rev⟩
    · have hih := ih hy hrest_path hrest_act hb_p
      have hdu_eq := G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin hxq ha_p
      rw [hih, hdu_eq, hfwd_p,
        G.castDstWalk_cons_lca ((hmulticast p_ab).trans (hmulticast q).symm) hadj',
        G.castDstWalk_cons_lca ((hmulticast q).trans hy.symm) hadj',
        G.castDstWalk_trans_lca]
    · exfalso
      let S_rest : Finset V := rest.support.toFinset
      have hS_ne : S_rest.Nonempty := ⟨b, List.mem_toFinset.mpr (Walk.start_mem_support rest)⟩
      obtain ⟨v_m, hvm_S, hvm_max⟩ := exists_max_image S_rest (G.activeVertexPotential σ) hS_ne
      have hvm_rest : v_m ∈ rest.support := List.mem_toFinset.mp hvm_S
      have hπb_le : G.activeVertexPotential σ b ≤ G.activeVertexPotential σ v_m :=
        hvm_max b (List.mem_toFinset.mpr (Walk.start_mem_support rest))
      have hπa_nn : 0 ≤ G.activeVertexPotential σ a := hπ_nonneg q hxq
      have hπvm_pos : 0 < G.activeVertexPotential σ v_m := by linarith
      have hvm_ne_c : v_m ≠ c := by
        intro hvc
        rw [hvc, hy, hπ_root] at hπvm_pos
        exact lt_irrefl 0 hπvm_pos
      have hvm_ne_a : v_m ≠ a := fun hva ↦ ha_not_rest (hva ▸ hvm_rest)
      let Q_full : G.graph.Walk a c := Walk.cons hadj_ab rest
      have hvm_Q : v_m ∈ Q_full.support := List.mem_cons_of_mem _ hvm_rest
      have hex_adj :
          ∀ {s t : V} (W : G.graph.Walk s t), s ≠ t →
            ∃ (u : V) (hadj : G.graph.Adj s u) (W' : G.graph.Walk u t),
              W = Walk.cons hadj W' := by
        intro s t W hne
        cases W with
        | nil => exact False.elim (hne rfl)
        | cons h W' => exact ⟨_, h, W', rfl⟩
      obtain ⟨u₁, hadj₁, W₁', hrev_eq⟩ :=
        hex_adj ((Q_full.takeUntil v_m hvm_Q).reverse) hvm_ne_a
      obtain ⟨u₂, hadj₂, W₂', hdrop_eq⟩ :=
        hex_adj (Q_full.dropUntil v_m hvm_Q) hvm_ne_c
      have he₁_in_take : s(v_m, u₁) ∈ (Q_full.takeUntil v_m hvm_Q).edges := by
        have h1 : s(v_m, u₁) ∈ ((Q_full.takeUntil v_m hvm_Q).reverse).edges := by
          rw [hrev_eq]; exact List.mem_cons_self
        rwa [Walk.edges_reverse, List.mem_reverse] at h1
      have he₂_in_drop : s(v_m, u₂) ∈ (Q_full.dropUntil v_m hvm_Q).edges := by
        rw [hdrop_eq]; exact List.mem_cons_self
      have hu₁_ne_u₂ : u₁ ≠ u₂ := by
        intro heq_u
        subst heq_u
        have hnd : Q_full.edges.Nodup := hQ_path.edges_nodup
        rw [← Walk.take_spec Q_full hvm_Q, Walk.edges_append, List.nodup_append] at hnd
        exact hnd.2.2 _ he₁_in_take _ he₂_in_drop rfl
      have hu₁_sup : u₁ ∈ Q_full.support := by
        have h1 : u₁ ∈ ((Q_full.takeUntil v_m hvm_Q).reverse).support := by
          rw [hrev_eq]; exact List.mem_cons_of_mem _ (Walk.start_mem_support W₁')
        rw [Walk.support_reverse, List.mem_reverse] at h1
        exact Walk.support_takeUntil_subset_support Q_full hvm_Q h1
      have hu₂_sup : u₂ ∈ Q_full.support := by
        have h1 : u₂ ∈ (Q_full.dropUntil v_m hvm_Q).support := by
          rw [hdrop_eq]; exact List.mem_cons_of_mem _ (Walk.start_mem_support W₂')
        exact Walk.support_dropUntil_subset_support Q_full hvm_Q h1
      have hπ_lt_of_mem : ∀ u₀ ∈ Q_full.support, u₀ ≠ v_m →
          G.activeVertexPotential σ u₀ ≤ G.activeVertexPotential σ v_m := by
        intro u₀ hu₀ _
        simp only [Q_full, Walk.support_cons, List.mem_cons] at hu₀
        rcases hu₀ with rfl | hu₀_rest
        · linarith
        · exact hvm_max u₀ (List.mem_toFinset.mpr hu₀_rest)
      have he₁_Q : s(v_m, u₁) ∈ Q_full.edges := by
        rw [← Walk.take_spec Q_full hvm_Q, Walk.edges_append, List.mem_append]
        exact Or.inl he₁_in_take
      have he₂_Q : s(v_m, u₂) ∈ Q_full.edges := by
        rw [← Walk.take_spec Q_full hvm_Q, Walk.edges_append, List.mem_append]
        exact Or.inr he₂_in_drop
      obtain ⟨p₁, hp₁⟩ := hQ_act _ he₁_Q
      obtain ⟨p₂, hp₂⟩ := hQ_act _ he₂_Q
      obtain ⟨hvm_p₁, hu₁_p₁, hadj_p₁, hdic₁⟩ :=
        G.activeEdge_potential_step_dichotomy_lca hpos hmulticast hmin hp₁
      obtain ⟨hvm_p₂, hu₂_p₂, hadj_p₂, hdic₂⟩ :=
        G.activeEdge_potential_step_dichotomy_lca hpos hmulticast hmin hp₂
      have hle₁ := hπ_lt_of_mem u₁ hu₁_sup hadj₁.ne.symm
      have hle₂ := hπ_lt_of_mem u₂ hu₂_sup hadj₂.ne.symm
      have hfwd₁ : (σ p₁).1.dropUntil v_m hvm_p₁ =
          Walk.cons hadj_p₁ ((σ p₁).1.dropUntil u₁ hu₁_p₁) := by
        rcases hdic₁ with ⟨hf, _⟩ | ⟨_, hgt⟩
        · exact hf
        · exfalso; linarith
      have hfwd₂ : (σ p₂).1.dropUntil v_m hvm_p₂ =
          Walk.cons hadj_p₂ ((σ p₂).1.dropUntil u₂ hu₂_p₂) := by
        rcases hdic₂ with ⟨hf, _⟩ | ⟨_, hgt⟩
        · exact hf
        · exfalso; linarith
      have hdu₁₂ := G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin hvm_p₁ hvm_p₂
      rw [hfwd₁, hfwd₂,
        G.castDstWalk_cons_lca ((hmulticast p₂).trans (hmulticast p₁).symm) hadj_p₂] at hdu₁₂
      have hvert :
          (Walk.cons hadj_p₁ ((σ p₁).1.dropUntil u₁ hu₁_p₁)).getVert 1 =
            (Walk.cons hadj_p₂
              (G.castDstWalk ((hmulticast p₂).trans (hmulticast p₁).symm)
                ((σ p₂).1.dropUntil u₂ hu₂_p₂))).getVert 1 :=
        congrArg (fun w ↦ w.getVert 1) hdu₁₂
      simp only [Walk.getVert_cons_succ, walk_getVert_zero_lca] at hvert
      exact hu₁_ne_u₂ hvert

omit [Fintype V] in
private lemma bypass_append_edges_subset_lca {H : SimpleGraph V} {c : V} :
    ∀ {a b : V} (W₁ : H.Walk a b) (W₂ : H.Walk b c),
      ∀ e ∈ (W₁.append W₂).bypass.edges, e ∈ W₁.edges ∨ e ∈ W₂.bypass.edges := by
  intro a b W₁
  induction W₁ with
  | nil => intro W₂ e he; exact Or.inr he
  | @cons x y _ hadj rest ih =>
    intro W₂ e he
    change e ∈ (if hx : x ∈ (rest.append W₂).bypass.support then
        ((rest.append W₂).bypass).dropUntil x hx
      else Walk.cons hadj (rest.append W₂).bypass).edges at he
    split_ifs at he with hx
    · rcases ih W₂ e (Walk.edges_dropUntil_subset_edges _ hx he) with hl | hr
      · exact Or.inl (List.mem_cons_of_mem _ hl)
      · exact Or.inr hr
    · simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih W₂ e hrest with hl | hr
        · exact Or.inl (List.mem_cons_of_mem _ hl)
        · exact Or.inr hr

omit [Fintype V] in
private lemma bypass_append_of_surviving_edges_lca {H : SimpleGraph V} {c : V} :
    ∀ {a b : V} (W₁ : H.Walk a b), W₁.IsPath → ∀ (W₂ : H.Walk b c),
      (∀ e ∈ W₁.edges, e ∈ (W₁.append W₂).bypass.edges) →
      (∀ e ∈ W₁.edges, e ∉ W₂.edges) →
      (W₁.append W₂).bypass = W₁.append W₂.bypass ∧
        ∀ v ∈ W₁.support, v ∈ W₂.bypass.support → v = b := by
  intro a b W₁
  induction W₁ with
  | nil =>
    intro _ W₂ _ _
    refine ⟨rfl, fun v hv _ ↦ ?_⟩
    simpa using hv
  | @cons x y z₀ hadj rest ih =>
    intro hW₁ W₂ hsurv hdisj
    have hrest_p : rest.IsPath := hW₁.of_cons
    have hx_not_rest : x ∉ rest.support := (Walk.cons_isPath_iff hadj rest).mp hW₁ |>.2
    have he0_not_rest : s(x, y) ∉ rest.edges :=
      fun hm ↦ hx_not_rest (Walk.fst_mem_support_of_mem_edges rest hm)
    have he0_not_W₂ : s(x, y) ∉ W₂.edges := hdisj s(x, y) List.mem_cons_self
    have he0_not_byp : s(x, y) ∉ (rest.append W₂).bypass.edges := by
      intro hm
      have hsub := Walk.edges_bypass_subset_edges (rest.append W₂) hm
      rw [Walk.edges_append, List.mem_append] at hsub
      rcases hsub with hr | hw₂
      · exact he0_not_rest hr
      · exact he0_not_W₂ hw₂
    have he0_surv : s(x, y) ∈ ((Walk.cons hadj rest).append W₂).bypass.edges :=
      hsurv s(x, y) List.mem_cons_self
    have hx_not_byp : x ∉ (rest.append W₂).bypass.support := by
      intro hx
      change s(x, y) ∈ (if hx' : x ∈ (rest.append W₂).bypass.support then
          ((rest.append W₂).bypass).dropUntil x hx'
        else Walk.cons hadj (rest.append W₂).bypass).edges at he0_surv
      rw [dite_eq_left_of_eq_true (eq_true hx)] at he0_surv
      exact he0_not_byp (Walk.edges_dropUntil_subset_edges _ hx he0_surv)
    have hbyp_cons :
        ((Walk.cons hadj rest).append W₂).bypass =
          Walk.cons hadj (rest.append W₂).bypass := by
      change (if hx' : x ∈ (rest.append W₂).bypass.support then
          ((rest.append W₂).bypass).dropUntil x hx'
        else Walk.cons hadj (rest.append W₂).bypass) = _
      exact dite_eq_right_of_eq_false (eq_false hx_not_byp)
    have hsurv_rest : ∀ e ∈ rest.edges, e ∈ (rest.append W₂).bypass.edges := by
      intro e he
      have hm := hsurv e (List.mem_cons_of_mem _ he)
      rw [hbyp_cons] at hm
      simp only [Walk.edges_cons, List.mem_cons] at hm
      rcases hm with rfl | hmr
      · exact False.elim (he0_not_rest he)
      · exact hmr
    have hdisj_rest : ∀ e ∈ rest.edges, e ∉ W₂.edges :=
      fun e he ↦ hdisj e (List.mem_cons_of_mem _ he)
    obtain ⟨hih_eq, hih_sup⟩ := ih hrest_p W₂ hsurv_rest hdisj_rest
    refine ⟨by rw [hbyp_cons, hih_eq, Walk.cons_append], ?_⟩
    intro v hv₁ hv₂
    simp only [Walk.support_cons, List.mem_cons] at hv₁
    rcases hv₁ with rfl | hvr
    · exfalso
      apply hx_not_byp
      rw [hih_eq]
      rw [Walk.support_append, List.mem_append]
      cases hW2b : W₂.bypass with
      | nil =>
        rw [hW2b, Walk.support_nil, List.mem_singleton] at hv₂
        subst hv₂
        exact Or.inl (Walk.end_mem_support rest)
      | cons hadj2 rest2 =>
        rw [hW2b, Walk.support_cons, List.mem_cons] at hv₂
        rcases hv₂ with rfl | htl
        · exact Or.inl (Walk.end_mem_support rest)
        · simp only [Walk.support_cons, List.tail_cons]
          exact Or.inr htl
    · exact hih_sup v hvr hv₂

omit [Fintype V] in
private lemma bypass_append_eq_of_disjoint_support_lca {H : SimpleGraph V} {c : V} :
    ∀ {a b : V} (W₁ : H.Walk a b), W₁.IsPath → ∀ (W₂ : H.Walk b c),
      (∀ v ∈ W₁.support, v ∈ W₂.bypass.support → v = b) →
      (W₁.append W₂).bypass = W₁.append W₂.bypass := by
  intro a b W₁
  induction W₁ with
  | nil => intro _ _ _; rfl
  | @cons x y z₀ hadj rest ih =>
    intro hW₁ W₂ hinter
    have hrest_p : rest.IsPath := hW₁.of_cons
    have hx_not_rest : x ∉ rest.support := (Walk.cons_isPath_iff hadj rest).mp hW₁ |>.2
    have hx_ne_z : x ≠ z₀ := fun hxz ↦ hx_not_rest (hxz ▸ Walk.end_mem_support rest)
    have hx_not_W₂ : x ∉ W₂.bypass.support :=
      fun hx₂ ↦ hx_ne_z (hinter x (Walk.start_mem_support _) hx₂)
    have hinter_rest : ∀ v ∈ rest.support, v ∈ W₂.bypass.support → v = z₀ :=
      fun v hv₁ hv₂ ↦ hinter v (List.mem_cons_of_mem _ hv₁) hv₂
    have hih := ih hrest_p W₂ hinter_rest
    have hx_not_app : x ∉ (rest.append W₂).bypass.support := by
      rw [hih]
      intro hmem
      rw [Walk.support_append, List.mem_append] at hmem
      rcases hmem with hr | hw₂
      · exact hx_not_rest hr
      · exact hx_not_W₂ (List.mem_of_mem_tail hw₂)
    change (if hx' : x ∈ (rest.append W₂).bypass.support then
        ((rest.append W₂).bypass).dropUntil x hx'
      else Walk.cons hadj (rest.append W₂).bypass) = _
    rw [dite_eq_right_of_eq_false (eq_false hx_not_app), hih, Walk.cons_append]

omit [Fintype V] in
private lemma exists_first_shared_vertex_on_walk_lca {H : SimpleGraph V}
    {a b c : V} (W₁ : H.Walk a c) (W₂ : H.Walk b c) :
    ∃ (v_m : V) (hm₁ : v_m ∈ W₁.support) (_ : v_m ∈ W₂.support),
      ∀ x ∈ (W₁.takeUntil v_m hm₁).support, x ∈ W₂.support → x = v_m := by
  induction W₁ with
  | @nil u =>
    refine ⟨u, Walk.start_mem_support _, Walk.end_mem_support W₂, ?_⟩
    intro x hx _
    rw [takeUntil_self_start_lca] at hx
    simpa using hx
  | @cons x y z hadj rest ih =>
    by_cases hx₂ : x ∈ W₂.support
    · refine ⟨x, Walk.start_mem_support _, hx₂, ?_⟩
      intro u₀ hu₀ _
      rw [takeUntil_self_start_lca] at hu₀
      simpa using hu₀
    · obtain ⟨v_m, hm_r, hm₂, hfirst⟩ := ih W₂
      have hne_vx : v_m ≠ x := fun hvx ↦ hx₂ (hvx ▸ hm₂)
      have hm₁ : v_m ∈ (Walk.cons hadj rest).support := List.mem_cons_of_mem _ hm_r
      refine ⟨v_m, hm₁, hm₂, ?_⟩
      intro u₀ hu₀ hu₂
      have htk : (Walk.cons hadj rest).takeUntil v_m hm₁ =
          Walk.cons hadj (rest.takeUntil v_m hm_r) := by
        simp [Walk.takeUntil, hne_vx.symm]
      rw [htk, Walk.support_cons, List.mem_cons] at hu₀
      rcases hu₀ with rfl | hu_rest
      · exact False.elim (hx₂ hu₂)
      · exact hfirst u₀ hu_rest hu₂

/-- **Concrete Arborescence Subtree-Ear Cascade Step (`isEoptLocalMin_subtreeEar_cascade_step`)**:
At any non-Nash `IsEoptLocalMin E_opt σ` profile of a strictly positive-cost multicast game,
extracts a critical departure vertex `z` (`Vis = {p | z ∈ (σ p).1.support}`, `1 ≤ Vis.card`),
a simple zero-load external ear `E_ear : z → w` (`∃ e ∈ E_ear.edges, e ∉ E_opt`), its single-player
activator `u ∈ Vis` (`σ_act = update σ u p_u'`, `Φ(σ_act) < Φ(σ)`), **and** a simultaneous
`Vis`-subtree rerouting profile `τ_sub` supported in `supp(σ) ∪ E_ear` satisfying
`Φ(τ_sub) - Φ(σ) < -(Vis.card - H_{Vis.card}) * walkEdgeCost E_ear`. -/
theorem isEoptLocalMin_subtreeEar_cascade_step
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ) (hnot_nash : ¬ G.IsPureNash σ) :
    ∃ (u : Player) (z w : V) (_ : z ∈ (σ u).1.support)
      (E_ear : G.graph.Walk z w) (p_u' : G.graph.Path (G.src u) (G.dst u))
      (τ_sub : G.Profile),
      let Vis : Finset Player := univ.filter fun p : Player ↦ z ∈ (σ p).1.support
      u ∈ Vis ∧
      1 ≤ Vis.card ∧
      E_ear.IsPath ∧
      (∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0) ∧
      (∃ e ∈ E_ear.edges, e ∉ E_opt) ∧
      E_ear.edges.toFinset ⊆ G.pathEdgeFinset p_u' ∧
      (∀ e ∈ G.pathEdgeFinset p_u',
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_ear.edges.toFinset) ∧
      G.rosenthalPotential (Function.update σ u p_u') < G.rosenthalPotential σ ∧
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_sub p),
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_ear.edges.toFinset) ∧
      G.rosenthalPotential τ_sub - G.rosenthalPotential σ <
        -((Vis.card : ℝ) - harmonicSum Vis.card) * G.walkEdgeCost E_ear := by
  obtain ⟨u, z, w, hu, hw_act, E_ear, P₃, hEar_path, hEar_zero, hex_not_opt,
    hEar_int, hP₃_act, hEar_sub_pu, _, hpc_u_lt, hpot_u_lt⟩ :=
    G.exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash hmulticast hmin hnot_nash
  let A_u := (σ u).1.takeUntil z hu
  let p_u' : G.graph.Path (G.src u) (G.dst u) := (A_u.append (E_ear.append P₃)).toPath
  let Vis : Finset Player := univ.filter fun p : Player ↦ z ∈ (σ p).1.support
  have hu_Vis : u ∈ Vis := mem_filter.mpr ⟨mem_univ u, hu⟩
  have hVis_pos : 1 ≤ Vis.card := card_pos.mpr ⟨u, hu_Vis⟩
  have hpu_supp :
      ∀ e ∈ G.pathEdgeFinset p_u',
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_ear.edges.toFinset := by
    intro e he
    have h1 := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_u' e).mp he)
    rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at h1
    rcases h1 with hA | (hE | hP)
    · refine Or.inl ⟨u, ?_⟩
      rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ u).1 hu, Walk.edges_append, List.mem_append]
      exact Or.inl hA
    · exact Or.inr (List.mem_toFinset.mpr hE)
    · exact Or.inl (hP₃_act e hP)
  have hEar_not_Au : ∀ e ∈ E_ear.edges, e ∉ A_u.edges := by
    intro e he hA
    have he_u : e ∈ G.pathEdgeFinset (σ u) := by
      rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ u).1 hu, Walk.edges_append, List.mem_append]
      exact Or.inl hA
    have hl := G.edgeLoad_pos_of_mem he_u
    have hz0 := hEar_zero e he
    omega
  have hEar_not_P₃ : ∀ e ∈ E_ear.edges, e ∉ P₃.edges := by
    intro e he hP
    obtain ⟨q, hq⟩ := hP₃_act e hP
    have hl := G.edgeLoad_pos_of_mem hq
    have hz0 := hEar_zero e he
    omega
  have hEar_surv_EP : ∀ e ∈ E_ear.edges, e ∈ (E_ear.append P₃).bypass.edges := by
    intro e he
    have hin_pu : e ∈ (A_u.append (E_ear.append P₃)).bypass.edges :=
      (G.mem_pathEdgeFinset p_u' e).mp (hEar_sub_pu (List.mem_toFinset.mpr he))
    rcases bypass_append_edges_subset_lca A_u (E_ear.append P₃) e hin_pu with hA | hEP
    · exact False.elim (hEar_not_Au e he hA)
    · exact hEP
  obtain ⟨hEP_byp, hEar_inter_P₃⟩ :=
    bypass_append_of_surviving_edges_lca E_ear hEar_path P₃ hEar_surv_EP hEar_not_P₃
  let P₃_clean : G.graph.Walk w (G.dst u) := P₃.bypass
  have hP₃_clean_path : P₃_clean.IsPath := Walk.bypass_isPath P₃
  have hP₃_clean_act : ∀ e ∈ P₃_clean.edges, ∃ q : Player, e ∈ G.pathEdgeFinset (σ q) :=
    fun e he ↦ hP₃_act e (Walk.edges_bypass_subset_edges P₃ he)
  obtain ⟨q_w, hqw⟩ := hw_act
  have hP₃_eq_drop :
      P₃_clean =
        G.castDstWalk ((hmulticast q_w).trans (hmulticast u).symm) (((σ q_w).1).dropUntil w hqw) :=
    G.isEoptLocalMin_activeSimplePath_to_root_eq_dropUntil hpos hmulticast hmin
      (hmulticast u) P₃_clean hP₃_clean_path hP₃_clean_act hqw
  have hz_ne_w : z ≠ w := by
    intro hzw
    subst hzw
    rcases hex_not_opt with ⟨e₀, he₀, _⟩
    cases E_ear with
    | nil => simp at he₀
    | cons hadj rest =>
      have hnd := (Walk.cons_isPath_iff hadj rest).mp hEar_path |>.2
      exact hnd (Walk.end_mem_support rest)
  have hz_not_P₃ : z ∉ P₃_clean.support :=
    fun hzP ↦ hz_ne_w (hEar_inter_P₃ z (Walk.start_mem_support E_ear) hzP)
  have hz_mem_drop_of_take :
      ∀ (p : Player) (hp : z ∈ (σ p).1.support) {x : V}
        (hx_tk : x ∈ (((σ p).1).takeUntil z hp).support)
        (hx_p : x ∈ (σ p).1.support),
        z ∈ (((σ p).1).dropUntil x hx_p).support := by
    intro p hp x hx_tk hx_p
    let tk_z := ((σ p).1).takeUntil z hp
    have hfull :
        (σ p).1 =
          (tk_z.takeUntil x hx_tk).append
            ((tk_z.dropUntil x hx_tk).append (((σ p).1).dropUntil z hp)) := by
      have h1 := (Walk.take_spec (σ p).1 hp).symm
      change (σ p).1 = tk_z.append (((σ p).1).dropUntil z hp) at h1
      have h2 := (Walk.take_spec tk_z hx_tk).symm
      rw [h2] at h1
      simpa only [Walk.append_assoc] using h1
    have htk_eq :=
      takeUntil_eq_left_of_isPath_append
        (tk_z.takeUntil x hx_tk)
        ((tk_z.dropUntil x hx_tk).append (((σ p).1).dropUntil z hp))
        (σ p).2 hfull hx_p
    have hdu_eq :
        ((σ p).1).dropUntil x hx_p =
          (tk_z.dropUntil x hx_tk).append (((σ p).1).dropUntil z hp) := by
      have hs2 := (Walk.take_spec (σ p).1 hx_p).symm
      rw [htk_eq] at hs2
      exact (walk_append_left_cancel_lca _ (hfull.symm.trans hs2)).symm
    rw [hdu_eq, Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support _)
  have htake_inter_EP :
      ∀ (p : Player) (hp : z ∈ (σ p).1.support),
        ∀ v ∈ (((σ p).1).takeUntil z hp).support,
          v ∈ (E_ear.append P₃_clean).support → v = z := by
    intro p hp v hv_tk hv_EP
    rw [Walk.support_append, List.mem_append] at hv_EP
    rcases hv_EP with hv_Ear | hv_P
    · rcases hEar_int v hv_Ear with h_eq_z | h_eq_w | hinact
      · exact h_eq_z
      · exfalso
        have hw_tk : w ∈ (((σ p).1).takeUntil z hp).support := h_eq_w ▸ hv_tk
        have hw_p : w ∈ (σ p).1.support := Walk.support_takeUntil_subset_support (σ p).1 hp hw_tk
        have hz_in_duw : z ∈ (((σ p).1).dropUntil w hw_p).support :=
          hz_mem_drop_of_take p hp hw_tk hw_p
        have hdu_pw := G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin hw_p hqw
        have hz_in_qw : z ∈ (((σ q_w).1).dropUntil w hqw).support := by
          have h1 : z ∈ (G.castDstWalk ((hmulticast q_w).trans (hmulticast p).symm)
              (((σ q_w).1).dropUntil w hqw)).support := by
            rw [← hdu_pw]; exact hz_in_duw
          rwa [G.castDstWalk_support_lca] at h1
        apply hz_not_P₃
        rw [hP₃_eq_drop, G.castDstWalk_support_lca]
        exact hz_in_qw
      · exact False.elim (hinact ⟨p, Walk.support_takeUntil_subset_support (σ p).1 hp hv_tk⟩)
    · exfalso
      have hv_P' : v ∈ P₃_clean.support := List.mem_of_mem_tail hv_P
      have hv_q : v ∈ (((σ q_w).1).dropUntil w hqw).support := by
        rw [hP₃_eq_drop, G.castDstWalk_support_lca] at hv_P'
        exact hv_P'
      have hv_qw : v ∈ (σ q_w).1.support := Walk.support_dropUntil_subset_support (σ q_w).1 hqw hv_q
      have hv_p : v ∈ (σ p).1.support := Walk.support_takeUntil_subset_support (σ p).1 hp hv_tk
      have hz_in_duv : z ∈ (((σ p).1).dropUntil v hv_p).support :=
        hz_mem_drop_of_take p hp hv_tk hv_p
      have hdu_pv := G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin hv_p hv_qw
      have hv_sub :
          ∀ x ∈ (((σ q_w).1).dropUntil v hv_qw).support,
            x ∈ (((σ q_w).1).dropUntil w hqw).support := by
        let du_w := ((σ q_w).1).dropUntil w hqw
        have hfull_q :
            (σ q_w).1 =
              (((σ q_w).1.takeUntil w hqw).append (du_w.takeUntil v hv_q)).append
                (du_w.dropUntil v hv_q) := by
          have h1 := (Walk.take_spec (σ q_w).1 hqw).symm
          change (σ q_w).1 = ((σ q_w).1.takeUntil w hqw).append du_w at h1
          have h2 := (Walk.take_spec du_w hv_q).symm
          rw [h2] at h1
          simpa only [Walk.append_assoc] using h1
        have htk_q :=
          takeUntil_eq_left_of_isPath_append
            (((σ q_w).1.takeUntil w hqw).append (du_w.takeUntil v hv_q))
            (du_w.dropUntil v hv_q)
            (σ q_w).2 hfull_q hv_qw
        have hdu_q :
            ((σ q_w).1).dropUntil v hv_qw = du_w.dropUntil v hv_q := by
          have hs2 := (Walk.take_spec (σ q_w).1 hv_qw).symm
          rw [htk_q] at hs2
          exact (walk_append_left_cancel_lca _ (hfull_q.symm.trans hs2)).symm
        intro x hx
        rw [hdu_q] at hx
        exact Walk.support_dropUntil_subset_support du_w hv_q hx
      have hz_in_qw : z ∈ (((σ q_w).1).dropUntil w hqw).support := by
        apply hv_sub z
        have h1 : z ∈ (G.castDstWalk ((hmulticast q_w).trans (hmulticast p).symm)
            (((σ q_w).1).dropUntil v hv_qw)).support := by
          rw [← hdu_pv]; exact hz_in_duv
        rwa [G.castDstWalk_support_lca] at h1
      apply hz_not_P₃
      rw [hP₃_eq_drop, G.castDstWalk_support_lca]
      exact hz_in_qw
  have hpu_walk_eq : p_u'.1 = A_u.append (E_ear.append P₃_clean) := by
    change (A_u.append (E_ear.append P₃)).bypass = _
    rw [bypass_append_eq_of_disjoint_support_lca A_u ((σ u).2.takeUntil hu) (E_ear.append P₃)
        (by rw [hEP_byp]; exact htake_inter_EP u hu),
      hEP_byp]
  let D_z : G.graph.Walk z (G.dst u) := ((σ u).1).dropUntil z hu
  obtain ⟨v_m, hvm_D, hvm_P, hfirst_DP⟩ := exists_first_shared_vertex_on_walk_lca D_z P₃_clean
  let P_ab : G.graph.Walk z v_m := D_z.takeUntil v_m hvm_D
  let P_gain : G.graph.Walk w v_m := P₃_clean.takeUntil v_m hvm_P
  let P_tail_u : G.graph.Walk v_m (G.dst u) := D_z.dropUntil v_m hvm_D
  have hP₃_drop_eq : P₃_clean.dropUntil v_m hvm_P = P_tail_u := by
    have hvm_u : v_m ∈ (σ u).1.support := Walk.support_dropUntil_subset_support (σ u).1 hu hvm_D
    have h1 := G.isEoptLocalMin_activeSimplePath_to_root_eq_dropUntil hpos hmulticast hmin
      (hmulticast u) (P₃_clean.dropUntil v_m hvm_P) (hP₃_clean_path.dropUntil hvm_P)
      (fun e he ↦ hP₃_clean_act e (Walk.edges_dropUntil_subset_edges P₃_clean hvm_P he)) hvm_u
    have h2 := G.isEoptLocalMin_activeSimplePath_to_root_eq_dropUntil hpos hmulticast hmin
      (hmulticast u) P_tail_u (((σ u).2.dropUntil hu).dropUntil hvm_D)
      (fun e he ↦ ⟨u, (G.mem_pathEdgeFinset (σ u) e).mpr
        (Walk.edges_dropUntil_subset_edges (σ u).1 hu
          (Walk.edges_dropUntil_subset_edges D_z hvm_D he))⟩)
      hvm_u
    exact h1.trans h2.symm
  have hdisj_ab_gain : Disjoint P_ab.edges.toFinset P_gain.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hm₁ : e ∈ P_ab.edges := List.mem_toFinset.mp he₁
    have hm₂ : e ∈ P_gain.edges := List.mem_toFinset.mp he₂
    induction e using Sym2.ind with
    | _ a b =>
      have ha₁ : a ∈ P_ab.support := Walk.fst_mem_support_of_mem_edges P_ab hm₁
      have hb₁ : b ∈ P_ab.support := Walk.snd_mem_support_of_mem_edges P_ab hm₁
      have ha₂ : a ∈ P₃_clean.support :=
        Walk.support_takeUntil_subset_support P₃_clean hvm_P
          (Walk.fst_mem_support_of_mem_edges P_gain hm₂)
      have hb₂ : b ∈ P₃_clean.support :=
        Walk.support_takeUntil_subset_support P₃_clean hvm_P
          (Walk.snd_mem_support_of_mem_edges P_gain hm₂)
      have ha_eq : a = v_m := hfirst_DP a ha₁ ha₂
      have hb_eq : b = v_m := hfirst_DP b hb₁ hb₂
      exact (P_ab.edges_subset_edgeSet hm₁).ne (ha_eq.trans hb_eq.symm)
  have hdisj_ear_gain : Disjoint E_ear.edges.toFinset P_gain.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hm₁ : e ∈ E_ear.edges := List.mem_toFinset.mp he₁
    have hm₂ : e ∈ P₃.edges :=
      Walk.edges_bypass_subset_edges P₃
        (Walk.edges_takeUntil_subset_edges P₃_clean hvm_P (List.mem_toFinset.mp he₂))
    exact hEar_not_P₃ e hm₁ hm₂
  let P_in_z : ∀ p ∈ Vis, G.graph.Walk (G.src p) z :=
    fun p hp ↦ ((σ p).1).takeUntil z (mem_filter.mp hp).2
  let P_tail : ∀ p ∈ Vis, G.graph.Walk v_m (G.dst p) :=
    fun p _ ↦ G.castDstWalk ((hmulticast u).trans (hmulticast p).symm) P_tail_u
  have hDz_eq_all :
      ∀ (p : Player) (hp : p ∈ Vis),
        ((σ p).1).dropUntil z (mem_filter.mp hp).2 =
          G.castDstWalk ((hmulticast u).trans (hmulticast p).symm) D_z := by
    intro p hp
    exact G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin (mem_filter.mp hp).2 hu
  have hin_sub : ∀ p (hp : p ∈ Vis), (P_in_z p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p) := by
    intro p hp e he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 (mem_filter.mp hp).2,
      Walk.edges_append, List.mem_append]
    exact Or.inl (List.mem_toFinset.mp he)
  have hDz_decomp : D_z = P_ab.append P_tail_u := (Walk.take_spec D_z hvm_D).symm
  have htail_sub : ∀ p (hp : p ∈ Vis), (P_tail p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p) := by
    intro p hp e he
    have hm : e ∈ P_tail_u.edges := by
      have h1 := List.mem_toFinset.mp he
      dsimp only [P_tail] at h1
      rwa [G.castDstWalk_edges] at h1
    have hmD : e ∈ (((σ p).1).dropUntil z (mem_filter.mp hp).2).edges := by
      rw [hDz_eq_all p hp, G.castDstWalk_edges, hDz_decomp, Walk.edges_append, List.mem_append]
      exact Or.inr hm
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 (mem_filter.mp hp).2,
      Walk.edges_append, List.mem_append]
    exact Or.inr hmD
  have hab_sub : ∀ p ∈ Vis, P_ab.edges.toFinset ⊆ G.pathEdgeFinset (σ p) := by
    intro p hp e he
    have hmD : e ∈ (((σ p).1).dropUntil z (mem_filter.mp hp).2).edges := by
      rw [hDz_eq_all p hp, G.castDstWalk_edges, hDz_decomp, Walk.edges_append, List.mem_append]
      exact Or.inl (List.mem_toFinset.mp he)
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 (mem_filter.mp hp).2,
      Walk.edges_append, List.mem_append]
    exact Or.inr hmD
  have hdisj_ab_in :
      ∀ p (hp : p ∈ Vis), Disjoint P_ab.edges.toFinset (P_in_z p hp).edges.toFinset := by
    intro p hp
    have hd0 := isPath_takeUntil_disjoint_dropUntil_lca (σ p).2 (mem_filter.mp hp).2
    refine hd0.symm.mono_left fun e he ↦ ?_
    apply List.mem_toFinset.mpr
    rw [hDz_eq_all p hp, G.castDstWalk_edges, hDz_decomp, Walk.edges_append, List.mem_append]
    exact Or.inl (List.mem_toFinset.mp he)
  have hdisj_ab_tail :
      ∀ p (hp : p ∈ Vis), Disjoint P_ab.edges.toFinset (P_tail p hp).edges.toFinset := by
    intro p hp
    have hd0 := isPath_takeUntil_disjoint_dropUntil_lca ((σ u).2.dropUntil hu) hvm_D
    refine hd0.mono_right fun e he ↦ ?_
    have h1 := List.mem_toFinset.mp he
    dsimp only [P_tail] at h1
    rw [G.castDstWalk_edges] at h1
    exact List.mem_toFinset.mpr h1
  let τ_sub := G.subtreeEarRerouteProfile σ Vis P_in_z E_ear P_gain P_tail
  have hτ_sub_supp :
      ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_sub p),
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_ear.edges.toFinset := by
    intro p e he
    by_cases hp : p ∈ Vis
    · dsimp only [τ_sub, subtreeEarRerouteProfile, upstreamSuperEdgeShortcutProfile] at he
      rw [dite_eq_left_of_eq_true (eq_true hp)] at he
      have hm := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset _ e).mp he)
      rw [Walk.edges_append, Walk.edges_append, Walk.edges_append] at hm
      simp only [List.mem_append] at hm
      rcases hm with hIn | ((hEar | hGain) | hTail)
      · exact Or.inl ⟨p, hin_sub p hp (List.mem_toFinset.mpr hIn)⟩
      · exact Or.inr (List.mem_toFinset.mpr hEar)
      · exact Or.inl (hP₃_clean_act e (Walk.edges_takeUntil_subset_edges P₃_clean hvm_P hGain))
      · exact Or.inl ⟨p, htail_sub p hp (List.mem_toFinset.mpr hTail)⟩
    · dsimp only [τ_sub, subtreeEarRerouteProfile, upstreamSuperEdgeShortcutProfile] at he
      rw [dite_eq_right_of_eq_false (eq_false hp)] at he
      exact Or.inl ⟨p, he⟩
  have hpot_sub :=
    G.rosenthalPotential_subtreeEarReroute_sub_le σ Vis hVis_pos P_in_z E_ear P_ab ∅ P_gain P_tail
      hin_sub htail_sub hab_sub (empty_subset _)
      (fun e he ↦ False.elim (notMem_empty e he))
      (fun e he ↦ hEar_zero e (List.mem_toFinset.mp he))
      hdisj_ear_gain hdisj_ab_gain hdisj_ab_in hdisj_ab_tail
  have hσu_edges :
      G.pathEdgeFinset (σ u) =
        (A_u.edges.toFinset ∪ P_tail_u.edges.toFinset) ∪ P_ab.edges.toFinset := by
    ext e
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ u).1 hu]
    change e ∈ (A_u.append D_z).edges ↔ _
    rw [hDz_decomp, Walk.edges_append, Walk.edges_append]
    simp only [List.mem_append, mem_union, List.mem_toFinset]
    tauto
  have hP₃_decomp : P₃_clean = P_gain.append P_tail_u := by
    rw [← hP₃_drop_eq]; exact (Walk.take_spec P₃_clean hvm_P).symm
  have hpu_edges :
      G.pathEdgeFinset p_u' =
        (A_u.edges.toFinset ∪ P_tail_u.edges.toFinset) ∪
          (E_ear.edges.toFinset ∪ P_gain.edges.toFinset) := by
    ext e
    rw [G.mem_pathEdgeFinset, hpu_walk_eq, hP₃_decomp,
      Walk.edges_append, Walk.edges_append, Walk.edges_append]
    simp only [List.mem_append, mem_union, List.mem_toFinset]
    tauto
  let E_keep : Finset (Sym2 V) := A_u.edges.toFinset ∪ P_tail_u.edges.toFinset
  have hdisj_keep_ab : Disjoint E_keep P_ab.edges.toFinset := by
    rw [disjoint_union_left]
    exact ⟨(hdisj_ab_in u hu_Vis).symm,
      (isPath_takeUntil_disjoint_dropUntil_lca ((σ u).2.dropUntil hu) hvm_D).symm⟩
  have hdisj_keep_new : Disjoint E_keep (E_ear.edges.toFinset ∪ P_gain.edges.toFinset) := by
    have hnd_pu : p_u'.1.edges.Nodup := p_u'.2.edges_nodup
    rw [hpu_walk_eq, hP₃_decomp, Walk.edges_append, Walk.edges_append, Walk.edges_append] at hnd_pu
    rcases List.nodup_append.mp hnd_pu with ⟨_, hnd2, hd_A⟩
    rcases List.nodup_append.mp hnd2 with ⟨_, hnd3, hd_Ear⟩
    rcases List.nodup_append.mp hnd3 with ⟨_, _, hd_Gain⟩
    rw [Finset.disjoint_left]
    intro e heK heN
    rcases mem_union.mp heK with heA | heT
    · rcases mem_union.mp heN with heE | heG
      · exact hd_A e (List.mem_toFinset.mp heA) e
          (List.mem_append_left _ (List.mem_toFinset.mp heE)) rfl
      · exact hd_A e (List.mem_toFinset.mp heA) e
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_toFinset.mp heG))) rfl
    · rcases mem_union.mp heN with heE | heG
      · exact hd_Ear e (List.mem_toFinset.mp heE) e
          (List.mem_append_right _ (List.mem_toFinset.mp heT)) rfl
      · exact hd_Gain e (List.mem_toFinset.mp heG) e (List.mem_toFinset.mp heT) rfl
  have hΔ₁_eq :
      G.walkEdgeCost E_ear +
          (∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ)) -
          (∑ e ∈ P_ab.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
        G.playerCost (Function.update σ u p_u') u - G.playerCost σ u := by
    rw [G.playerCost_update_eq_sum_marginalPrice σ u p_u']
    unfold playerCost
    rw [hpu_edges, hσu_edges,
      sum_union hdisj_keep_new, sum_union hdisj_ear_gain, sum_union hdisj_keep_ab]
    have hkeep_eq :
        (∑ e ∈ E_keep, G.marginalPrice σ u e) =
          ∑ e ∈ E_keep, G.cost e / (G.edgeLoad σ e : ℝ) := by
      refine sum_congr rfl fun e he ↦ ?_
      have he_u : e ∈ G.pathEdgeFinset (σ u) := by
        rw [hσu_edges]; exact mem_union_left _ he
      unfold marginalPrice; simp [he_u]
    have hear_eq :
        (∑ e ∈ E_ear.edges.toFinset, G.marginalPrice σ u e) = G.walkEdgeCost E_ear := by
      unfold walkEdgeCost
      refine sum_congr rfl fun e he ↦ ?_
      have hz0 := hEar_zero e (List.mem_toFinset.mp he)
      have hnot_u : e ∉ G.pathEdgeFinset (σ u) := by
        intro hu_m
        have hl := G.edgeLoad_pos_of_mem hu_m
        omega
      unfold marginalPrice
      simp [hnot_u, hz0]
    have hgain_eq :
        (∑ e ∈ P_gain.edges.toFinset, G.marginalPrice σ u e) =
          ∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) := by
      refine sum_congr rfl fun e he ↦ ?_
      have hnot_u : e ∉ G.pathEdgeFinset (σ u) := by
        rw [hσu_edges, mem_union]
        rintro (hK | hAb)
        · exact Finset.disjoint_left.mp hdisj_keep_new hK (mem_union_right _ he)
        · exact Finset.disjoint_left.mp hdisj_ab_gain hAb he
      unfold marginalPrice
      simp [hnot_u]
    rw [hkeep_eq, hear_eq, hgain_eq]
    ring
  have hL_pos_r : (0 : ℝ) < (Vis.card : ℝ) := by exact_mod_cast hVis_pos
  have hΔ₁_neg :
      (Vis.card : ℝ) *
        (G.walkEdgeCost E_ear +
          (∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ)) -
          (∑ e ∈ P_ab.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) < 0 := by
    rw [hΔ₁_eq]
    exact mul_neg_of_pos_of_neg hL_pos_r (by linarith)
  simp only [sum_empty, mul_zero, sub_zero] at hpot_sub
  exact ⟨u, z, w, hu, E_ear, p_u', τ_sub, hu_Vis, hVis_pos, hEar_path, hEar_zero, hex_not_opt,
    hEar_sub_pu, hpu_supp, hpot_u_lt, hτ_sub_supp, by linarith⟩

end ArborescenceCanonicalEarAndSubtreeCascade

section LCATrimmedFullPrefixTwoWingAbsorption

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma mem_backChainWalk_of_lt_lca
    {u_chain : ℕ → V} (Q_W : ∀ h : ℕ, G.graph.Walk (u_chain (h + 1)) (u_chain h)) :
    ∀ (m : ℕ) {h : ℕ}, h < m → ∀ {e : Sym2 V}, e ∈ (backChainWalk Q_W m).edges ∨ False → True := by
  intro _ _ _ _ _; trivial

private lemma mem_backChainWalk_step_lca
    {u_chain : ℕ → V} (Q_W : ∀ h : ℕ, G.graph.Walk (u_chain (h + 1)) (u_chain h)) :
    ∀ (m : ℕ) {h : ℕ}, h < m → ∀ {e : Sym2 V}, e ∈ (Q_W h).edges →
      e ∈ (backChainWalk Q_W m).edges
  | 0, _, hh, _, _ => False.elim (by omega)
  | m + 1, h, hh, e, he => by
    simp only [backChainWalk, Walk.edges_append, List.mem_append]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hh) with rfl | hlt
    · exact Or.inl he
    · exact Or.inr (mem_backChainWalk_step_lca Q_W m hlt he)

private lemma harmonicSum_wingChain_le_lca
    {u_chain : ℕ → V} (K_W : ℕ)
    (Q_W : ∀ h : ℕ, G.graph.Walk (u_chain (h + 1)) (u_chain h))
    (D_W : ℕ → Finset Player)
    (hDW_disj : ∀ ⦃u₁ u₂ : ℕ⦄, u₁ < K_W → u₂ < K_W → u₁ ≠ u₂ → Disjoint (D_W u₁) (D_W u₂))
    (e : Sym2 V) :
    let S_W : Finset Player :=
      (range K_W).biUnion fun u ↦
        if e ∈ (backChainWalk Q_W (u + 1)).edges.toFinset then D_W u else ∅
    harmonicSum S_W.card ≤
      ∑ h ∈ range K_W,
        harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
          (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0) := by
  intro S_W
  have hQW_nn :
      0 ≤ ∑ h ∈ range K_W,
        harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
          (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0) := by
    apply sum_nonneg; intro h _
    apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
  by_cases hs0 : S_W.card = 0
  · rw [hs0, show harmonicSum 0 = 0 from rfl]; exact hQW_nn
  · obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hs0)
    have hex_h : ∃ h < K_W, e ∈ (Q_W h).edges.toFinset := by
      rcases mem_biUnion.mp hp₀ with ⟨u, hu_r, hpu⟩
      have hu : u < K_W := mem_range.mp hu_r
      by_cases heC : e ∈ (backChainWalk Q_W (u + 1)).edges.toFinset
      · obtain ⟨h, hlt, hm⟩ :=
          mem_edges_backChainWalk Q_W (u + 1) (List.mem_toFinset.mp heC)
        exact ⟨h, by omega, List.mem_toFinset.mpr hm⟩
      · simp [heC] at hpu
    let h₀ := Nat.find hex_h
    have hh₀_lt : h₀ < K_W := (Nat.find_spec hex_h).1
    have hh₀_mem : e ∈ (Q_W h₀).edges.toFinset := (Nat.find_spec hex_h).2
    have hSW_sub : S_W ⊆ (Ico h₀ K_W).biUnion D_W := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨u, hu_r, hpu⟩
      have hu : u < K_W := mem_range.mp hu_r
      by_cases heC : e ∈ (backChainWalk Q_W (u + 1)).edges.toFinset
      · simp only [heC, ↓reduceIte] at hpu
        obtain ⟨h, _, hm⟩ :=
          mem_edges_backChainWalk Q_W (u + 1) (List.mem_toFinset.mp heC)
        have hh_ge : h₀ ≤ h :=
          Nat.find_min' hex_h ⟨by omega, List.mem_toFinset.mpr hm⟩
        exact mem_biUnion.mpr ⟨u, mem_Ico.mpr ⟨by omega, hu⟩, hpu⟩
      · simp [heC] at hpu
    have hpw_ico : (↑(Ico h₀ K_W) : Set ℕ).PairwiseDisjoint D_W := by
      intro u₁ hu₁ u₂ hu₂ hne
      exact hDW_disj (mem_Ico.mp (mem_coe.mp hu₁)).2 (mem_Ico.mp (mem_coe.mp hu₂)).2 hne
    have hs_le_ico : S_W.card ≤ ∑ u ∈ Ico h₀ K_W, (D_W u).card :=
      (card_le_card hSW_sub).trans_eq (card_biUnion hpw_ico)
    have hterm_le :
        harmonicSum (∑ u ∈ Ico h₀ K_W, (D_W u).card) ≤
          ∑ h ∈ range K_W,
            harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
              (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0) := by
      have hval_h₀ :
          harmonicSum (∑ u ∈ Ico h₀ K_W, (D_W u).card) =
            harmonicSum (∑ u ∈ Ico h₀ K_W, (D_W u).card) *
              (if e ∈ (Q_W h₀).edges.toFinset then (1 : ℝ) else 0) := by
        simp [hh₀_mem]
      rw [hval_h₀]
      exact single_le_sum
        (f := fun h ↦ harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
          (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0))
        (fun h _ ↦ by apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity)
        (mem_range.mpr hh₀_lt)
    exact (harmonicSum_mono hs_le_ico).trans hterm_le

/-- **General Edge-Subset Prefix-Free Two-Wing Absorption Potential Bound**:
Holds for *any* profile `σ'` leaving players outside `⋃_{t < K} D t` unchanged and routing every
`p ∈ D t` inside `(P_in t p) ∪ (P_br_pre t) ∪ twoWingBackWalk t ∪ (σ i)` (including LCA-trimmed
two-wing absorption profiles). -/
theorem rosenthalPotential_generalTwoWingAbsorb_sub_le
    (σ σ' : G.Profile) {i : Player}
    (E_ext : Finset (Sym2 V))
    (hExt_sub : E_ext ⊆ G.pathEdgeFinset (σ i))
    (hExt_load1 : ∀ e ∈ E_ext, G.edgeLoad σ e = 1)
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (E_br_suf : ℕ → Finset (Sym2 V))
    (D : ℕ → Finset Player)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    (hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K_L + K_R → t₂ < K_L + K_R → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂))
    (hi_not_D : ∀ t < K_L + K_R, i ∉ D t)
    (hbr_pre_sub : ∀ t < K_L + K_R,
      (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)))
    (hqt_decomp : ∀ t < K_L + K_R,
      G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)) ⊆
        (P_br_pre t).edges.toFinset ∪ E_br_suf t)
    (hin_sub : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hsuf_sub : ∀ (t : ℕ) (_ : t < K_L + K_R) (p : Player) (_ : p ∈ D t),
      E_br_suf t ⊆ G.pathEdgeFinset (σ p))
    (hin_disj : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t))
    (hσ'_out : ∀ p : Player, (¬ ∃ t < K_L + K_R, p ∈ D t) → σ' p = σ p)
    (hσ'_in : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      G.pathEdgeFinset (σ' p) ⊆
        (P_in t ht p hp).edges.toFinset ∪ (P_br_pre t).edges.toFinset ∪
          (G.twoWingBackWalk K_L Q_L Q_R t).edges.toFinset ∪ G.pathEdgeFinset (σ i)) :
    let K := K_L + K_R
    let M := ∑ t ∈ range K, (D t).card
    G.rosenthalPotential σ' - G.rosenthalPotential σ ≤
      -((M : ℝ) + 1 - harmonicSum (M + 1)) * (∑ e ∈ E_ext, G.cost e) +
        (∑ t ∈ range K,
          ((D t).card : ℝ) *
            (G.playerCost σ i - G.playerCost σ (twoWingAnchor q_L q_R K_L t))) +
        (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
        (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) := by
  intro K M
  let q : ℕ → Player := twoWingAnchor q_L q_R K_L
  let S_all : Finset Player := (range K).biUnion D
  have hpw_disj : (↑(range K) : Set ℕ).PairwiseDisjoint D := by
    intro t₁ ht₁ t₂ ht₂ hne
    exact hD_disj (mem_range.mp (mem_coe.mp ht₁)) (mem_range.mp (mem_coe.mp ht₂)) hne
  have hS_all_card : S_all.card = M := card_biUnion hpw_disj
  have hi_not_S : i ∉ S_all := by
    intro hmem
    rcases mem_biUnion.mp hmem with ⟨t, ht, hpt⟩
    exact hi_not_D t (mem_range.mp ht) hpt
  let isInEdge : Sym2 V → Player → Prop := fun e p ↦
    ∃ (t : ℕ) (ht : t < K) (hp : p ∈ D t), e ∈ (P_in t ht p hp).edges.toFinset
  let B_out : Sym2 V → Finset Player := fun e ↦
    (univ \ S_all).filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)
  let B_in : Sym2 V → Finset Player := fun e ↦ S_all.filter (isInEdge e)
  let B_stay : Sym2 V → Finset Player := fun e ↦ B_out e ∪ B_in e
  let R_tail : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ E_br_suf t then D t else ∅
  let S_rev : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ (P_br_pre t).edges.toFinset then D t else ∅
  let S_QL : Sym2 V → Finset Player := fun e ↦
    (range K_L).biUnion fun t ↦
      if e ∈ (backChainWalk Q_L (t + 1)).edges.toFinset then D t else ∅
  let S_QR : Sym2 V → Finset Player := fun e ↦
    (range K_R).biUnion fun u ↦
      if e ∈ (backChainWalk Q_R (u + 1)).edges.toFinset then D (K_L + u) else ∅
  let B_new_edges : ℕ → Finset (Sym2 V) := fun t ↦
    (P_br_pre t).edges.toFinset ∪ (G.twoWingBackWalk K_L Q_L Q_R t).edges.toFinset ∪
      G.pathEdgeFinset (σ i)
  let S_new : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ B_new_edges t then D t else ∅
  let b : Sym2 V → ℕ := fun e ↦ (B_stay e).card
  let r : Sym2 V → ℕ := fun e ↦ (R_tail e).card
  let s : Sym2 V → ℕ := fun e ↦ (S_new e).card
  let s_rev : Sym2 V → ℕ := fun e ↦ (S_rev e).card
  have hR_sub_S : ∀ e : Sym2 V, R_tail e ⊆ S_all := by
    intro e p hp
    rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
    by_cases heq : e ∈ E_br_suf t
    · simp only [heq, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
    · simp [heq] at hpt
  have hs_le_M : ∀ e : Sym2 V, s e ≤ M := by
    intro e
    have hsub : S_new e ⊆ S_all := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
      by_cases hec : e ∈ B_new_edges t
      · simp only [hec, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
      · simp [hec] at hpt
    exact (card_le_card hsub).trans_eq hS_all_card
  have hr_eq_sum :
      ∀ e : Sym2 V,
        r e = ∑ t ∈ range K, if e ∈ E_br_suf t then (D t).card else 0 := by
    intro e
    dsimp only [r, R_tail]
    have hpw_r :
        (↑(range K) : Set ℕ).PairwiseDisjoint
          (fun t ↦ if e ∈ E_br_suf t then D t else ∅) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
    rw [card_biUnion hpw_r]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases hmem : e ∈ E_br_suf t <;> simp [hmem]
  have hs_rev_eq_sum :
      ∀ e : Sym2 V,
        s_rev e = ∑ t ∈ range K, if e ∈ (P_br_pre t).edges.toFinset then (D t).card else 0 := by
    intro e
    dsimp only [s_rev, S_rev]
    have hpw_rev :
        (↑(range K) : Set ℕ).PairwiseDisjoint
          (fun t ↦ if e ∈ (P_br_pre t).edges.toFinset then D t else ∅) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
    rw [card_biUnion hpw_rev]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases hmem : e ∈ (P_br_pre t).edges.toFinset <;> simp [hmem]
  have hbr_le_load : ∀ e : Sym2 V, b e + r e ≤ G.edgeLoad σ e := by
    intro e
    have hdisj_br : Disjoint (B_stay e) (R_tail e) := by
      rw [disjoint_union_left]
      refine ⟨disjoint_sdiff_self_left.mono (filter_subset _ _) (hR_sub_S e), ?_⟩
      rw [Finset.disjoint_left]
      intro p hp_bi hp_rt
      rcases (mem_filter.mp hp_bi).2 with ⟨t₁, ht₁, hp₁, he_in⟩
      rcases mem_biUnion.mp hp_rt with ⟨t₂, ht₂_r, hp_ite⟩
      have ht₂ : t₂ < K := mem_range.mp ht₂_r
      by_cases he_br : e ∈ E_br_suf t₂
      · simp only [he_br, ↓reduceIte] at hp_ite
        have hteq : t₁ = t₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hD_disj ht₁ ht₂ hne) hp₁ hp_ite
        subst hteq
        exact Finset.disjoint_left.mp (hin_disj t₁ ht₁ p hp₁) he_in he_br
      · simp [he_br] at hp_ite
    have hsub_load :
        B_stay e ∪ R_tail e ⊆ univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) := by
      intro p hp
      rw [mem_filter]
      refine ⟨mem_univ p, ?_⟩
      rcases mem_union.mp hp with hp_bs | hp_rt
      · rcases mem_union.mp hp_bs with hp_out | hp_bi
        · exact (mem_filter.mp hp_out).2
        · rcases (mem_filter.mp hp_bi).2 with ⟨t, ht, hpt, he_in⟩
          exact hin_sub t ht p hpt he_in
      · rcases mem_biUnion.mp hp_rt with ⟨t, ht_r, hp_ite⟩
        have ht : t < K := mem_range.mp ht_r
        by_cases he_br : e ∈ E_br_suf t
        · simp only [he_br, ↓reduceIte] at hp_ite
          exact hsuf_sub t ht p hp_ite he_br
        · simp [he_br] at hp_ite
    unfold ShapleyNetworkGame.edgeLoad
    rw [← card_union_of_disjoint hdisj_br]
    exact card_le_card hsub_load
  have hload_σ'_le : ∀ e : Sym2 V, G.edgeLoad σ' e ≤ b e + s e := by
    intro e
    have hsub_new :
        univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆ B_stay e ∪ S_new e := by
      intro p hp
      have hep : e ∈ G.pathEdgeFinset (σ' p) := (mem_filter.mp hp).2
      by_cases hps : p ∈ S_all
      · rcases mem_biUnion.mp hps with ⟨t₀, ht₀_r, hp₀⟩
        have ht₀ : t₀ < K := mem_range.mp ht₀_r
        have hsub_p := hσ'_in t₀ ht₀ p hp₀ hep
        rcases mem_union.mp hsub_p with h123 | hSuf
        · rcases mem_union.mp h123 with h12 | hBack
          · rcases mem_union.mp h12 with hIn | hBr
            · exact mem_union_left _ (mem_union_right _
                (mem_filter.mpr ⟨hps, t₀, ht₀, hp₀, hIn⟩))
            · have heB : e ∈ B_new_edges t₀ := mem_union_left _ (mem_union_left _ hBr)
              exact mem_union_right _ (mem_biUnion.mpr ⟨t₀, ht₀_r, by simp [heB, hp₀]⟩)
          · have heB : e ∈ B_new_edges t₀ := mem_union_left _ (mem_union_right _ hBack)
            exact mem_union_right _ (mem_biUnion.mpr ⟨t₀, ht₀_r, by simp [heB, hp₀]⟩)
        · have heB : e ∈ B_new_edges t₀ := mem_union_right _ hSuf
          exact mem_union_right _ (mem_biUnion.mpr ⟨t₀, ht₀_r, by simp [heB, hp₀]⟩)
      · have hnot : ¬ ∃ t < K, p ∈ D t := by
          rintro ⟨t, ht, hpt⟩
          exact hps (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hpt⟩)
        rw [hσ'_out p hnot] at hep
        exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p, hps⟩, hep⟩))
    unfold ShapleyNetworkGame.edgeLoad
    exact (card_le_card hsub_new).trans (card_union_le _ _)
  have hDR_disj :
      ∀ ⦃u₁ u₂ : ℕ⦄, u₁ < K_R → u₂ < K_R → u₁ ≠ u₂ → Disjoint (D (K_L + u₁)) (D (K_L + u₂)) := by
    intro u₁ u₂ hu₁ hu₂ hne
    exact hD_disj (by omega) (by omega) (by omega)
  have hedge_bound :
      ∀ e ∈ G.graph.edgeFinset,
        G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) ≤
          G.cost e *
            ((((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) +
              (harmonicSum (M + 1) - 1) *
                (if e ∈ E_ext then (1 : ℝ) else 0) +
              (∑ h ∈ range K_L,
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                  (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)) +
              (∑ h ∈ range K_R,
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                  (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0))) := by
    intro e _
    apply mul_le_mul_of_nonneg_left _ (G.cost_nonneg e)
    have hQL_nn :
        0 ≤ ∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
            (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    have hQR_nn :
        0 ≤ ∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
            (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    have hs_rev_div_nn : 0 ≤ (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hExt : e ∈ E_ext
    · have hi_mem : e ∈ G.pathEdgeFinset (σ i) := hExt_sub hExt
      have hnot_stay : e ∉ G.pathEdgeFinset (σ i) \ E_ext := by simp [hExt]
      have hi_out : i ∈ B_out e :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hi_mem⟩
      have hb_pos : 1 ≤ b e := card_pos.mpr ⟨i, mem_union_left _ hi_out⟩
      have hload1 : G.edgeLoad σ e = 1 := hExt_load1 e hExt
      have hbr1 : b e + r e ≤ 1 := by rw [← hload1]; exact hbr_le_load e
      have hr_eq0 : r e = 0 := by omega
      have hσ'_le : G.edgeLoad σ' e ≤ M + 1 := by
        have h1 := hload_σ'_le e
        have h2 := hs_le_M e
        omega
      have hH_le : harmonicSum (G.edgeLoad σ' e) ≤ harmonicSum (M + 1) :=
        harmonicSum_mono hσ'_le
      have hH1 : harmonicSum 1 = 1 := by simp [harmonicSum]
      have hs_rev_nn : (0 : ℝ) ≤ (s_rev e : ℝ) := Nat.cast_nonneg _
      simp only [hnot_stay, hExt, hr_eq0, hload1, hH1, ↓reduceIte, mul_one, Nat.cast_zero,
        Nat.cast_one, sub_zero, div_one]
      linarith
    · by_cases hi_mem : e ∈ G.pathEdgeFinset (σ i)
      · have hstay : e ∈ G.pathEdgeFinset (σ i) \ E_ext :=
          mem_sdiff.mpr ⟨hi_mem, hExt⟩
        have hi_out : i ∈ B_out e :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hi_mem⟩
        have hb_pos : 1 ≤ b e := card_pos.mpr ⟨i, mem_union_left _ hi_out⟩
        have hload_pos : 0 < G.edgeLoad σ e := lt_of_lt_of_le (by omega) (hbr_le_load e)
        have h1 : G.edgeLoad σ' e ≤ b e + M :=
          (hload_σ'_le e).trans (Nat.add_le_add_left (hs_le_M e) _)
        have hconc := harmonicSum_concavity_ineq h1 (hbr_le_load e) hload_pos
        have hdiv_add :
            ((M : ℝ) + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
              ((M : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) +
                (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) := by ring
        simp only [hstay, hExt, ↓reduceIte, mul_zero]
        linarith
      · have hnot_stay : e ∉ G.pathEdgeFinset (σ i) \ E_ext := by simp [hi_mem]
        have hs_sub_union : S_new e ⊆ (S_rev e ∪ S_QL e) ∪ S_QR e := by
          intro p hp
          rcases mem_biUnion.mp hp with ⟨t, ht_r, hpt⟩
          have ht : t < K := mem_range.mp ht_r
          by_cases hec : e ∈ B_new_edges t
          · simp only [hec, ↓reduceIte] at hpt
            dsimp only [B_new_edges] at hec
            rcases mem_union.mp hec with he12 | heSuf
            · rcases mem_union.mp he12 with heBr | heBack
              · exact mem_union_left _ (mem_union_left _
                  (mem_biUnion.mpr ⟨t, ht_r, by simp [heBr, hpt]⟩))
              · rcases G.mem_edges_twoWingBackWalk K_L Q_L Q_R t (List.mem_toFinset.mp heBack) with
                  ⟨htL, h, hle_t, hm_h⟩ | ⟨hgeL, h, hle_u, hm_h⟩
                · have hmL : e ∈ (backChainWalk Q_L (t + 1)).edges :=
                    G.mem_backChainWalk_step_lca Q_L (t + 1) (by omega) hm_h
                  exact mem_union_left _ (mem_union_right _
                    (mem_biUnion.mpr ⟨t, mem_range.mpr htL, by
                      split_ifs with hif
                      · exact hpt
                      · exact absurd (List.mem_toFinset.mpr hmL) hif⟩))
                · let u := t - K_L
                  have hu_lt : u < K_R := by omega
                  have htu : K_L + u = t := by omega
                  have hpu : p ∈ D (K_L + u) := by rwa [htu]
                  have hmu : e ∈ (backChainWalk Q_R (u + 1)).edges :=
                    G.mem_backChainWalk_step_lca Q_R (u + 1) (by omega) hm_h
                  exact mem_union_right _
                    (mem_biUnion.mpr ⟨u, mem_range.mpr hu_lt, by
                      split_ifs with hif
                      · exact hpu
                      · exact absurd (List.mem_toFinset.mpr hmu) hif⟩)
            · exact absurd heSuf hi_mem
          · simp [hec] at hpt
        have hload_split :
            G.edgeLoad σ' e ≤ ((b e + s_rev e) + (S_QL e).card) + (S_QR e).card := by
          have hc1 : s e ≤ (S_rev e ∪ S_QL e).card + (S_QR e).card :=
            (card_le_card hs_sub_union).trans (card_union_le _ _)
          have hc2 : (S_rev e ∪ S_QL e).card ≤ s_rev e + (S_QL e).card :=
            card_union_le _ _
          have h0 := hload_σ'_le e
          omega
        have hH1 :
            harmonicSum (G.edgeLoad σ' e) ≤
              harmonicSum (b e + s_rev e) + harmonicSum (S_QL e).card +
                harmonicSum (S_QR e).card := by
          have hm1 := harmonicSum_mono hload_split
          have ha1 := harmonicSum_add_sub_le ((b e + s_rev e) + (S_QL e).card) (S_QR e).card
          have ha2 := harmonicSum_add_sub_le (b e + s_rev e) (S_QL e).card
          linarith
        have hH_brev :
            harmonicSum (b e + s_rev e) - harmonicSum (G.edgeLoad σ e) ≤
              ((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) := by
          by_cases hL0 : G.edgeLoad σ e = 0
          · have hbr0 : b e + r e = 0 := by have := hbr_le_load e; omega
            have hb0 : b e = 0 := by omega
            have hs_rev0 : s_rev e = 0 := by
              by_contra hne0
              obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hne0)
              rcases mem_biUnion.mp hp₀ with ⟨t, ht_r, hpt⟩
              have ht : t < K := mem_range.mp ht_r
              by_cases heB : e ∈ (P_br_pre t).edges.toFinset
              · have he_qt : e ∈ G.pathEdgeFinset (σ (q t)) := hbr_pre_sub t ht heB
                have hpos_L : 0 < G.edgeLoad σ e :=
                  card_pos.mpr ⟨q t, mem_filter.mpr ⟨mem_univ _, he_qt⟩⟩
                omega
              · simp [heB] at hpt
            simp [hL0, hb0, hs_rev0]
          · exact harmonicSum_concavity_ineq le_rfl (hbr_le_load e) (Nat.pos_of_ne_zero hL0)
        have hH_QL := G.harmonicSum_wingChain_le_lca K_L Q_L D
          (fun t₁ t₂ ht₁ ht₂ hne ↦ hD_disj (by omega) (by omega) hne) e
        have hH_QR := G.harmonicSum_wingChain_le_lca K_R Q_R (fun u ↦ D (K_L + u)) hDR_disj e
        have hdiv_add :
            (0 + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
              ((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) := by ring
        simp only [hnot_stay, hExt, ↓reduceIte, mul_zero]
        linarith
  have hpot_diff :
      G.rosenthalPotential σ' - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    ring
  have hsum_le := sum_le_sum hedge_bound
  rw [← hpot_diff] at hsum_le
  have hpath_sub_edge :
      ∀ p : Player, G.pathEdgeFinset (σ p) ⊆ G.graph.edgeFinset := by
    intro p e he
    exact G.graph.mem_edgeFinset.mpr ((σ p).1.edges_subset_edgeSet ((G.mem_pathEdgeFinset _ e).mp he))
  have hwalk_sub_edge :
      ∀ {x y : V} (w : G.graph.Walk x y), w.edges.toFinset ⊆ G.graph.edgeFinset := by
    intro x y w e he
    exact G.graph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hExt_edge : E_ext ⊆ G.graph.edgeFinset := hExt_sub.trans (hpath_sub_edge i)
  have hsum_ext :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((harmonicSum (M + 1) - 1) * (if e ∈ E_ext then (1 : ℝ) else 0))) =
        (harmonicSum (M + 1) - 1) * (∑ e ∈ E_ext, G.cost e) := by
    calc (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              ((harmonicSum (M + 1) - 1) * (if e ∈ E_ext then (1 : ℝ) else 0)))
        = ∑ e ∈ G.graph.edgeFinset,
            if e ∈ E_ext then (harmonicSum (M + 1) - 1) * G.cost e else 0 := by
          refine sum_congr rfl fun e _ ↦ ?_
          by_cases hmem : e ∈ E_ext <;> simp [hmem, mul_comm]
      _ = ∑ e ∈ G.graph.edgeFinset.filter (· ∈ E_ext),
            (harmonicSum (M + 1) - 1) * G.cost e := by rw [← sum_filter]
      _ = ∑ e ∈ E_ext, (harmonicSum (M + 1) - 1) * G.cost e := by
          rw [filter_mem_eq_inter, inter_eq_right.mpr hExt_edge]
      _ = (harmonicSum (M + 1) - 1) * (∑ e ∈ E_ext, G.cost e) := by rw [← mul_sum]
  have hsum_QL :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K_L,
              harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h) := by
    calc (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (∑ h ∈ range K_L,
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                  (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)))
        = ∑ e ∈ G.graph.edgeFinset,
            ∑ h ∈ range K_L,
              if e ∈ (Q_L h).edges.toFinset then
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.cost e
              else 0 := by
          refine sum_congr rfl fun e _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun h _ ↦ ?_
          by_cases hmem : e ∈ (Q_L h).edges.toFinset
          · simp only [hmem, ↓reduceIte]; ring
          · simp only [hmem, ↓reduceIte, mul_zero]
      _ = ∑ h ∈ range K_L,
            ∑ e ∈ G.graph.edgeFinset,
              if e ∈ (Q_L h).edges.toFinset then
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.cost e
              else 0 := sum_comm
      _ = ∑ h ∈ range K_L,
            harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h) := by
          refine sum_congr rfl fun h _ ↦ ?_
          rw [← sum_filter, filter_mem_eq_inter,
              inter_eq_right.mpr (hwalk_sub_edge (Q_L h)), ← mul_sum]
          rfl
  have hsum_QR :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K_R,
              harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h) := by
    calc (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (∑ h ∈ range K_R,
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                  (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0)))
        = ∑ e ∈ G.graph.edgeFinset,
            ∑ h ∈ range K_R,
              if e ∈ (Q_R h).edges.toFinset then
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.cost e
              else 0 := by
          refine sum_congr rfl fun e _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun h _ ↦ ?_
          by_cases hmem : e ∈ (Q_R h).edges.toFinset
          · simp only [hmem, ↓reduceIte]; ring
          · simp only [hmem, ↓reduceIte, mul_zero]
      _ = ∑ h ∈ range K_R,
            ∑ e ∈ G.graph.edgeFinset,
              if e ∈ (Q_R h).edges.toFinset then
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.cost e
              else 0 := sum_comm
      _ = ∑ h ∈ range K_R,
            harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h) := by
          refine sum_congr rfl fun h _ ↦ ?_
          rw [← sum_filter, filter_mem_eq_inter,
              inter_eq_right.mpr (hwalk_sub_edge (Q_R h)), ← mul_sum]
          rfl
  have hstay_sum :
      (∑ e ∈ G.pathEdgeFinset (σ i) \ E_ext, G.cost e / (G.edgeLoad σ e : ℝ)) =
        G.playerCost σ i - ∑ e ∈ E_ext, G.cost e := by
    have hun : (G.pathEdgeFinset (σ i) \ E_ext) ∪ E_ext = G.pathEdgeFinset (σ i) :=
      sdiff_union_of_subset hExt_sub
    have hdisj : Disjoint (G.pathEdgeFinset (σ i) \ E_ext) E_ext := disjoint_sdiff_self_left
    have hExt_eq :
        (∑ e ∈ E_ext, G.cost e / (G.edgeLoad σ e : ℝ)) = ∑ e ∈ E_ext, G.cost e := by
      refine sum_congr rfl fun e he ↦ ?_
      rw [hExt_load1 e he, Nat.cast_one, div_one]
    have hpc_split :
        G.playerCost σ i =
          (∑ e ∈ G.pathEdgeFinset (σ i) \ E_ext, G.cost e / (G.edgeLoad σ e : ℝ)) +
            ∑ e ∈ E_ext, G.cost e := by
      unfold ShapleyNetworkGame.playerCost
      conv_lhs => rw [← hun]
      rw [sum_union hdisj, hExt_eq]
    linarith
  have hsum_stay_rev :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ))) ≤
        -((M : ℝ)) * (∑ e ∈ E_ext, G.cost e) +
          (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (q t))) +
          (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) := by
    have hsplit :
        (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                  (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ))) =
          (∑ e ∈ G.graph.edgeFinset,
              if e ∈ G.pathEdgeFinset (σ i) \ E_ext then
                (M : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
              else 0) +
            (∑ e ∈ G.graph.edgeFinset,
              (s_rev e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))) -
            (∑ e ∈ G.graph.edgeFinset,
              (r e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      by_cases hm : e ∈ G.pathEdgeFinset (σ i) \ E_ext <;>
        (simp only [hm, ↓reduceIte]; ring)
    have h1 :
        (∑ e ∈ G.graph.edgeFinset,
            if e ∈ G.pathEdgeFinset (σ i) \ E_ext then
              (M : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
            else 0) =
          (M : ℝ) * (G.playerCost σ i - ∑ e ∈ E_ext, G.cost e) := by
      have hsub_st : G.pathEdgeFinset (σ i) \ E_ext ⊆ G.graph.edgeFinset :=
        sdiff_subset.trans (hpath_sub_edge i)
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub_st, ← mul_sum, hstay_sum]
    have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
      Nat.cast_sum (range K) (fun t ↦ (D t).card)
    have h2 :
        (∑ e ∈ G.graph.edgeFinset, (s_rev e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))) =
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
      calc (∑ e ∈ G.graph.edgeFinset, (s_rev e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ)))
          = ∑ e ∈ G.graph.edgeFinset,
              ∑ t ∈ range K,
                if e ∈ (P_br_pre t).edges.toFinset then
                  ((D t).card : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
                else 0 := by
            refine sum_congr rfl fun e _ ↦ ?_
            rw [hs_rev_eq_sum e, Nat.cast_sum, sum_mul]
            refine sum_congr rfl fun t _ ↦ ?_
            by_cases hmem : e ∈ (P_br_pre t).edges.toFinset <;> simp [hmem]
        _ = ∑ t ∈ range K,
              ∑ e ∈ G.graph.edgeFinset,
                if e ∈ (P_br_pre t).edges.toFinset then
                  ((D t).card : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
                else 0 := sum_comm
        _ = ∑ t ∈ range K,
              ((D t).card : ℝ) *
                (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
            refine sum_congr rfl fun t _ ↦ ?_
            rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (hwalk_sub_edge (P_br_pre t)), ← mul_sum]
    have h3 :
        (∑ t ∈ range K,
            ((D t).card : ℝ) *
              (G.playerCost σ (q t) -
                ∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) ≤
          ∑ e ∈ G.graph.edgeFinset, (r e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ)) := by
      have hr_swap :
          (∑ e ∈ G.graph.edgeFinset, (r e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))) =
            ∑ t ∈ range K,
              ((D t).card : ℝ) *
                (∑ e ∈ G.graph.edgeFinset.filter (· ∈ E_br_suf t),
                  G.cost e / (G.edgeLoad σ e : ℝ)) := by
        calc (∑ e ∈ G.graph.edgeFinset, (r e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ)))
            = ∑ e ∈ G.graph.edgeFinset,
                ∑ t ∈ range K,
                  if e ∈ E_br_suf t then
                    ((D t).card : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
                  else 0 := by
              refine sum_congr rfl fun e _ ↦ ?_
              rw [hr_eq_sum e, Nat.cast_sum, sum_mul]
              refine sum_congr rfl fun t _ ↦ ?_
              by_cases hmem : e ∈ E_br_suf t <;> simp [hmem]
          _ = ∑ t ∈ range K,
                ∑ e ∈ G.graph.edgeFinset,
                  if e ∈ E_br_suf t then
                    ((D t).card : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
                  else 0 := sum_comm
          _ = ∑ t ∈ range K,
                ((D t).card : ℝ) *
                  (∑ e ∈ G.graph.edgeFinset.filter (· ∈ E_br_suf t),
                    G.cost e / (G.edgeLoad σ e : ℝ)) := by
              refine sum_congr rfl fun t _ ↦ ?_
              rw [← sum_filter, ← mul_sum]
      rw [hr_swap]
      refine sum_le_sum fun t ht ↦ ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hlt : t < K := mem_range.mp ht
      have hsub_qt :
          G.pathEdgeFinset (σ (q t)) \ (P_br_pre t).edges.toFinset ⊆
            G.graph.edgeFinset.filter (· ∈ E_br_suf t) := by
        intro e he
        rcases mem_sdiff.mp he with ⟨heq, hnP⟩
        have he_fin : e ∈ G.graph.edgeFinset := hpath_sub_edge (q t) heq
        rcases mem_union.mp (hqt_decomp t hlt heq) with hP | hS
        · exact absurd hP hnP
        · exact mem_filter.mpr ⟨he_fin, hS⟩
      have hun_qt :
          (G.pathEdgeFinset (σ (q t)) \ (P_br_pre t).edges.toFinset) ∪
            (P_br_pre t).edges.toFinset = G.pathEdgeFinset (σ (q t)) :=
        sdiff_union_of_subset (hbr_pre_sub t hlt)
      have hpc_qt :
          G.playerCost σ (q t) =
            (∑ e ∈ G.pathEdgeFinset (σ (q t)) \ (P_br_pre t).edges.toFinset,
              G.cost e / (G.edgeLoad σ e : ℝ)) +
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
        unfold ShapleyNetworkGame.playerCost
        conv_lhs => rw [← hun_qt]
        exact sum_union disjoint_sdiff_self_left
      have hsuf_ge :
          (∑ e ∈ G.pathEdgeFinset (σ (q t)) \ (P_br_pre t).edges.toFinset,
            G.cost e / (G.edgeLoad σ e : ℝ)) ≤
            ∑ e ∈ G.graph.edgeFinset.filter (· ∈ E_br_suf t),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub_qt
          (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      linarith
    have hdiff_sum :
        (M : ℝ) * G.playerCost σ i -
          (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t)) =
          ∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (q t)) := by
      rw [hM_cast, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      ring
    have h2_two :
        (∑ t ∈ range K,
            ((D t).card : ℝ) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
          (∑ t ∈ range K,
            ((D t).card : ℝ) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) =
          ∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      ring
    have h3_split :
        (∑ t ∈ range K,
            ((D t).card : ℝ) *
              (G.playerCost σ (q t) -
                ∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) =
          (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t)) -
            (∑ t ∈ range K,
              ((D t).card : ℝ) *
                (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      ring
    linarith
  have hrhs_split :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) +
              (harmonicSum (M + 1) - 1) * (if e ∈ E_ext then (1 : ℝ) else 0) +
              (∑ h ∈ range K_L,
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                  (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)) +
              (∑ h ∈ range K_R,
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                  (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0)))) =
        (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ))) +
        (∑ e ∈ G.graph.edgeFinset,
          G.cost e * ((harmonicSum (M + 1) - 1) * (if e ∈ E_ext then (1 : ℝ) else 0))) +
        (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K_L,
              harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0))) +
        (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K_R,
              harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0))) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hrhs_split, hsum_ext, hsum_QL, hsum_QR] at hsum_le
  linarith

/-- LCA-trimmed tree bridge walk between `a` (`W₁ : a → w`) and `b` (`W₂ : b → w`), stopping at
the first vertex of `W₁.support` that lies on `W₂.support` without traversing their common suffix
downstream to `w`. -/
noncomputable def lcaBridgeWalk {a b w : V}
    (W₁ : G.graph.Walk a w) (W₂ : G.graph.Walk b w) : G.graph.Walk a b :=
  let hex := exists_first_shared_vertex_on_walk_lca W₁ W₂
  (W₁.takeUntil hex.choose hex.choose_spec.choose).append
    ((W₂.takeUntil hex.choose hex.choose_spec.choose_spec.choose).reverse)

lemma lcaBridgeWalk_edges_subset {a b w : V}
    (W₁ : G.graph.Walk a w) (W₂ : G.graph.Walk b w) :
    ∀ e ∈ (G.lcaBridgeWalk W₁ W₂).edges, e ∈ W₁.edges ∨ e ∈ W₂.edges := by
  intro e he
  unfold lcaBridgeWalk at he
  rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
  rcases he with h1 | h2
  · exact Or.inl (Walk.edges_takeUntil_subset_edges _ _ h1)
  · exact Or.inr (Walk.edges_takeUntil_subset_edges _ _ h2)

private lemma takeUntil_edges_eq_nil_of_start_eq_lca {a w v : V}
    (W : G.graph.Walk a w) (hv : v ∈ W.support) (hav : a = v) :
    (W.takeUntil v hv).edges = [] := by
  subst hav
  cases W <;> simp [Walk.takeUntil]

lemma lcaBridgeWalk_self_edges_eq_nil {a w : V}
    (W : G.graph.Walk a w) (_hW : W.IsPath) :
    (G.lcaBridgeWalk W W).edges = [] := by
  unfold lcaBridgeWalk
  dsimp only
  let hex := exists_first_shared_vertex_on_walk_lca W W
  let v := hex.choose
  have hv₁ : v ∈ W.support := hex.choose_spec.choose
  have hv₂ : v ∈ W.support := hex.choose_spec.choose_spec.choose
  have hfirst : ∀ x ∈ (W.takeUntil v hv₁).support, x ∈ W.support → x = v :=
    hex.choose_spec.choose_spec.choose_spec
  have ha_eq : a = v := hfirst a (Walk.start_mem_support _) (Walk.start_mem_support W)
  change ((W.takeUntil v hv₁).append ((W.takeUntil v hv₂).reverse)).edges = []
  rw [Walk.edges_append, Walk.edges_reverse,
    G.takeUntil_edges_eq_nil_of_start_eq_lca W hv₁ ha_eq]
  rfl

/-- LCA-trimmed two-wing absorption path for an absorbed visitor `p ∈ D t`. -/
noncomputable def lcaTwoWingAbsorbPath
    {i : Player}
    (P_i : G.graph.Walk (G.src i) (G.dst i))
    {q_L q_R : ℕ → Player} (K_L : ℕ)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (t : ℕ) {p : Player}
    (hpdst : G.dst p = G.dst i)
    (P_in_p : G.graph.Walk (G.src p) (w_br t)) :
    G.graph.Path (G.src p) (G.dst p) :=
  ((G.lcaBridgeWalk P_in_p (P_br_pre t)).append
    ((G.twoWingBackWalk K_L Q_L Q_R t).append (G.castDstWalk hpdst.symm P_i))).toPath

/-- LCA-trimmed simultaneous two-wing absorption profile. -/
noncomputable def lcaTwoWingAbsorbProfile
    (σ : G.Profile) {i : Player}
    (P_i : G.graph.Walk (G.src i) (G.dst i))
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t)) : G.Profile :=
  fun p ↦
    if hex : ∃ t < K_L + K_R, p ∈ D t then
      let t := Nat.find hex
      have ht : t < K_L + K_R := (Nat.find_spec hex).1
      have hp : p ∈ D t := (Nat.find_spec hex).2
      G.lcaTwoWingAbsorbPath P_i K_L Q_L Q_R w_br P_br_pre t
        (hdst t ht p hp) (P_in t ht p hp)
    else
      σ p

lemma mem_pathEdgeFinset_lcaTwoWingAbsorbPath
    {i : Player}
    (P_i : G.graph.Walk (G.src i) (G.dst i))
    {q_L q_R : ℕ → Player} (K_L : ℕ)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (t : ℕ) {p : Player}
    (hpdst : G.dst p = G.dst i)
    (P_in_p : G.graph.Walk (G.src p) (w_br t))
    {e : Sym2 V}
    (he : e ∈ G.pathEdgeFinset
      (G.lcaTwoWingAbsorbPath P_i K_L Q_L Q_R w_br P_br_pre t hpdst P_in_p)) :
    e ∈ (G.lcaBridgeWalk P_in_p (P_br_pre t)).edges.toFinset ∨
      e ∈ (G.twoWingBackWalk K_L Q_L Q_R t).edges.toFinset ∨
      e ∈ P_i.edges.toFinset := by
  have hm := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset _ e).mp he)
  rw [Walk.edges_append, Walk.edges_append, G.castDstWalk_edges,
    List.mem_append, List.mem_append] at hm
  rcases hm with h1 | (h2 | h3)
  · exact Or.inl (List.mem_toFinset.mpr h1)
  · exact Or.inr (Or.inl (List.mem_toFinset.mpr h2))
  · exact Or.inr (Or.inr (List.mem_toFinset.mpr h3))

/-- **Shared-Edge Exclusion from `lcaBridgeWalk` (`not_mem_lcaBridgeWalk_of_mem_both`)**:
Whenever two walks `W₁ : x₁ → w` and `W₂ : x₂ → w` (`hW₂ : W₂.IsPath`) share identical suffix
edge lists from any common vertex `v`, **no** shared edge `e ∈ W₁.edges ∩ W₂.edges` can ever appear
in `(G.lcaBridgeWalk W₁ W₂).edges`, because `lcaBridgeWalk` stops at their earliest shared merge
vertex `v_lca` strictly upstream of `e`. -/
lemma not_mem_lcaBridgeWalk_of_mem_both {x₁ x₂ w : V}
    (W₁ : G.graph.Walk x₁ w) (W₂ : G.graph.Walk x₂ w)
    (hW₂ : W₂.IsPath)
    (hsuf : ∀ v (hv₁ : v ∈ W₁.support) (hv₂ : v ∈ W₂.support),
      (W₁.dropUntil v hv₁).edges = (W₂.dropUntil v hv₂).edges)
    {e : Sym2 V} (he₁ : e ∈ W₁.edges) (he₂ : e ∈ W₂.edges) :
    e ∉ (G.lcaBridgeWalk W₁ W₂).edges := by
  intro hmem
  unfold lcaBridgeWalk at hmem
  dsimp only at hmem
  let hex := exists_first_shared_vertex_on_walk_lca W₁ W₂
  let v := hex.choose
  have hv₁ : v ∈ W₁.support := hex.choose_spec.choose
  have hv₂ : v ∈ W₂.support := hex.choose_spec.choose_spec.choose
  have hfirst : ∀ x ∈ (W₁.takeUntil v hv₁).support, x ∈ W₂.support → x = v :=
    hex.choose_spec.choose_spec.choose_spec
  change e ∈ ((W₁.takeUntil v hv₁).append ((W₂.takeUntil v hv₂).reverse)).edges at hmem
  rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hmem
  have hnot_tk₁ : e ∉ (W₁.takeUntil v hv₁).edges := by
    intro htk₁
    induction e using Sym2.ind with
    | _ a b =>
      have ha₁ : a ∈ (W₁.takeUntil v hv₁).support :=
        Walk.fst_mem_support_of_mem_edges _ htk₁
      have hb₁ : b ∈ (W₁.takeUntil v hv₁).support :=
        Walk.snd_mem_support_of_mem_edges _ htk₁
      have ha₂ : a ∈ W₂.support := Walk.fst_mem_support_of_mem_edges W₂ he₂
      have hb₂ : b ∈ W₂.support := Walk.snd_mem_support_of_mem_edges W₂ he₂
      have ha_eq : a = v := hfirst a ha₁ ha₂
      have hb_eq : b = v := hfirst b hb₁ hb₂
      exact ((W₁.takeUntil v hv₁).edges_subset_edgeSet htk₁).ne (ha_eq.trans hb_eq.symm)
  rcases hmem with htk₁ | htk₂
  · exact hnot_tk₁ htk₁
  · have he₁_split : e ∈ ((W₁.takeUntil v hv₁).append (W₁.dropUntil v hv₁)).edges := by
      rwa [Walk.take_spec W₁ hv₁]
    rw [Walk.edges_append, List.mem_append] at he₁_split
    have hdu₁ : e ∈ (W₁.dropUntil v hv₁).edges := he₁_split.resolve_left hnot_tk₁
    have hdu₂ : e ∈ (W₂.dropUntil v hv₂).edges := (hsuf v hv₁ hv₂) ▸ hdu₁
    exact Finset.disjoint_left.mp (isPath_takeUntil_disjoint_dropUntil_lca hW₂ hv₂)
      (List.mem_toFinset.mpr htk₂) (List.mem_toFinset.mpr hdu₂)

lemma eoptConfined_lcaTwoWingAbsorbProfile
    (E_base : Set (Sym2 V)) (σ : G.Profile) {i : Player}
    (P_i : G.graph.Walk (G.src i) (G.dst i))
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    (hPi_sub : P_i.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hbr_pre_sub : ∀ t < K_L + K_R,
      (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)))
    (hin_sub : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hQL_safe : ∀ h < K_L, ∀ e ∈ (Q_L h).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_base)
    (hQR_safe : ∀ h < K_R, ∀ e ∈ (Q_R h).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_base) :
    G.EoptConfined E_base σ
      (G.lcaTwoWingAbsorbProfile σ P_i K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst P_in) := by
  intro p e he
  dsimp only [lcaTwoWingAbsorbProfile] at he
  split_ifs at he with hex
  · let t := Nat.find hex
    have ht : t < K_L + K_R := (Nat.find_spec hex).1
    have hp : p ∈ D t := (Nat.find_spec hex).2
    rcases G.mem_pathEdgeFinset_lcaTwoWingAbsorbPath P_i K_L Q_L Q_R w_br P_br_pre t
        (hdst t ht p hp) (P_in t ht p hp) he with
      hlca | (hback | hPi)
    · rcases G.lcaBridgeWalk_edges_subset (P_in t ht p hp) (P_br_pre t) e
          (List.mem_toFinset.mp hlca) with h1 | h2
      · exact Or.inl ⟨p, hin_sub t ht p hp (List.mem_toFinset.mpr h1)⟩
      · exact Or.inl ⟨twoWingAnchor q_L q_R K_L t, hbr_pre_sub t ht (List.mem_toFinset.mpr h2)⟩
    · rcases G.mem_edges_twoWingBackWalk K_L Q_L Q_R t (List.mem_toFinset.mp hback) with
        ⟨htL, h, hh_le, hmL⟩ | ⟨htR, h, hh_le, hmR⟩
      · exact hQL_safe h (lt_of_le_of_lt hh_le htL) e hmL
      · exact hQR_safe h (by omega) e hmR
    · exact Or.inl ⟨i, hPi_sub hPi⟩
  · exact Or.inl ⟨p, he⟩

lemma lcaTwoWingAbsorb_edgeLoad_eq_zero
    (σ : G.Profile) {i : Player}
    (P_i : G.graph.Walk (G.src i) (G.dst i))
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    {e : Sym2 V}
    (husers : ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) → ∃ t < K_L + K_R, p ∈ D t)
    (hnot_lca : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      e ∉ (G.lcaBridgeWalk (P_in t ht p hp) (P_br_pre t)).edges.toFinset)
    (hnot_QL : ∀ h < K_L, e ∉ (Q_L h).edges.toFinset)
    (hnot_QR : ∀ h < K_R, e ∉ (Q_R h).edges.toFinset)
    (hnot_Pi : e ∉ P_i.edges.toFinset) :
    G.edgeLoad
      (G.lcaTwoWingAbsorbProfile σ P_i K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst P_in) e = 0 := by
  unfold ShapleyNetworkGame.edgeLoad
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ hep
  dsimp only [lcaTwoWingAbsorbProfile] at hep
  split_ifs at hep with hex
  · let t := Nat.find hex
    have ht : t < K_L + K_R := (Nat.find_spec hex).1
    have hp : p ∈ D t := (Nat.find_spec hex).2
    rcases G.mem_pathEdgeFinset_lcaTwoWingAbsorbPath P_i K_L Q_L Q_R w_br P_br_pre t
        (hdst t ht p hp) (P_in t ht p hp) hep with
      hlca | (hback | hPi)
    · exact hnot_lca t ht p hp hlca
    · rcases G.mem_edges_twoWingBackWalk K_L Q_L Q_R t (List.mem_toFinset.mp hback) with
        ⟨htL, h, hh_le, hmL⟩ | ⟨htR, h, hh_le, hmR⟩
      · exact hnot_QL h (lt_of_le_of_lt hh_le htL) (List.mem_toFinset.mpr hmL)
      · exact hnot_QR h (by omega) (List.mem_toFinset.mpr hmR)
    · exact hnot_Pi hPi
  · exact hex (husers p hep)

theorem rosenthalPotential_lcaTwoWingAbsorb_sub_le
    (σ : G.Profile) {i : Player}
    (E_ext : Finset (Sym2 V))
    (hExt_sub : E_ext ⊆ G.pathEdgeFinset (σ i))
    (hExt_load1 : ∀ e ∈ E_ext, G.edgeLoad σ e = 1)
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (E_br_suf : ℕ → Finset (Sym2 V))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    (hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K_L + K_R → t₂ < K_L + K_R → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂))
    (hi_not_D : ∀ t < K_L + K_R, i ∉ D t)
    (hbr_pre_sub : ∀ t < K_L + K_R,
      (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)))
    (hqt_decomp : ∀ t < K_L + K_R,
      G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)) ⊆
        (P_br_pre t).edges.toFinset ∪ E_br_suf t)
    (hin_sub : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hsuf_sub : ∀ (t : ℕ) (_ : t < K_L + K_R) (p : Player) (_ : p ∈ D t),
      E_br_suf t ⊆ G.pathEdgeFinset (σ p))
    (hin_disj : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) :
    let K := K_L + K_R
    let M := ∑ t ∈ range K, (D t).card
    let τ := G.lcaTwoWingAbsorbProfile σ (σ i).1 K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst P_in
    G.rosenthalPotential τ - G.rosenthalPotential σ ≤
      -((M : ℝ) + 1 - harmonicSum (M + 1)) * (∑ e ∈ E_ext, G.cost e) +
        (∑ t ∈ range K,
          ((D t).card : ℝ) *
            (G.playerCost σ i - G.playerCost σ (twoWingAnchor q_L q_R K_L t))) +
        (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
        (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) := by
  intro K M τ
  refine G.rosenthalPotential_generalTwoWingAbsorb_sub_le σ τ E_ext hExt_sub hExt_load1
    K_L K_R q_L q_R Q_L Q_R w_br P_br_pre E_br_suf D P_in hD_disj hi_not_D
    hbr_pre_sub hqt_decomp hin_sub hsuf_sub hin_disj ?_ ?_
  · intro p hnot
    dsimp only [τ, lcaTwoWingAbsorbProfile]
    exact dite_eq_right_of_eq_false (eq_false hnot)
  · intro t ht p hp e he
    have hex : ∃ s < K_L + K_R, p ∈ D s := ⟨t, ht, hp⟩
    dsimp only [τ, lcaTwoWingAbsorbProfile] at he
    rw [dite_eq_left_of_eq_true (eq_true hex)] at he
    let s := Nat.find hex
    have hs : s < K_L + K_R := (Nat.find_spec hex).1
    have hps : p ∈ D s := (Nat.find_spec hex).2
    have hst : s = t := by
      by_contra hne
      exact Finset.disjoint_left.mp (hD_disj hs ht hne) hps hp
    subst hst
    rcases G.mem_pathEdgeFinset_lcaTwoWingAbsorbPath (σ i).1 K_L Q_L Q_R w_br P_br_pre s
        (hdst s hs p hps) (P_in s hs p hps) he with
      hlca | (hback | hPi)
    · rcases G.lcaBridgeWalk_edges_subset (P_in s hs p hps) (P_br_pre s) e
          (List.mem_toFinset.mp hlca) with h1 | h2
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr h1)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr h2)))
    · exact mem_union_left _ (mem_union_right _ hback)
    · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ i) e).mpr (List.mem_toFinset.mp hPi))

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma takeUntil_start_eq_nil_lca {H : SimpleGraph V}
    {x y : V} (w : H.Walk x y) (hx : x ∈ w.support) :
    w.takeUntil x hx = Walk.nil := by
  cases w with
  | nil => rfl
  | cons _ _ => simp [Walk.takeUntil]

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma takeUntil_append_left_lca {H : SimpleGraph V} :
    ∀ {a b c : V} (u : H.Walk a b) (w : H.Walk b c),
      (u.append w).IsPath → ∀ (hb : b ∈ (u.append w).support),
      (u.append w).takeUntil b hb = u
  | _, _, _, Walk.nil, w, _, hb => takeUntil_start_eq_nil_lca w hb
  | a, b, _, Walk.cons hadj rest, w, huw, hb => by
    have ha_not : a ∉ (rest.append w).support :=
      (Walk.cons_isPath_iff hadj (rest.append w)).mp huw |>.2
    have hb_in : b ∈ (rest.append w).support := by
      rw [Walk.support_append, List.mem_append]
      exact Or.inl (Walk.end_mem_support rest)
    have hne : a ≠ b := fun hab ↦ ha_not (hab ▸ hb_in)
    simp only [Walk.cons_append, Walk.takeUntil, hne, ↓reduceDIte]
    congr 1
    exact takeUntil_append_left_lca rest w huw.of_cons hb_in

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_dropUntil_eq_of_append_lca {H : SimpleGraph V}
    {a b c : V} (u : H.Walk a b) (w : H.Walk b c)
    (hp : (u.append w).IsPath) {p : H.Walk a c} (hp_eq : p = u.append w)
    (hb : b ∈ p.support) :
    p.dropUntil b hb = w := by
  subst hp_eq
  have htk : (u.append w).takeUntil b hb = u := takeUntil_append_left_lca u w hp hb
  have hsp := Walk.take_spec (u.append w) hb
  rw [htk] at hsp
  exact walk_append_left_cancel_lca u hsp

private lemma castDstWalk_takeUntil_lca {x y z u : V} (hyz : y = z)
    (p : G.graph.Walk x y) (hu : u ∈ (G.castDstWalk hyz p).support) (hu' : u ∈ p.support) :
    (G.castDstWalk hyz p).takeUntil u hu = p.takeUntil u hu' := by
  subst hyz; rfl

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] G in
private lemma mem_support_of_mem_sym2_of_mem_edges_lca {H : SimpleGraph V}
    {x y v : V} {e : Sym2 V} (w : H.Walk x y) (he : e ∈ w.edges) (hv : v ∈ e) :
    v ∈ w.support := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Walk.fst_mem_support_of_mem_edges w he
    · exact Walk.snd_mem_support_of_mem_edges w he

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] G in
private lemma walk_non_nil_first_edge_lca {H : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) (w : H.Walk x y) :
    ∃ (e : Sym2 V) (rest : List (Sym2 V)), w.edges = e :: rest ∧ x ∈ e := by
  cases w with
  | nil => exact False.elim (hxy rfl)
  | @cons _ nxt _ _ tail =>
    exact ⟨s(x, nxt), tail.edges, rfl, Sym2.mem_mk_left x nxt⟩

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma dropUntil_edges_congr_vertex_lca {H : SimpleGraph V}
    {x z u₁ u₂ : V} (p : H.Walk x z) (heq : u₁ = u₂)
    (h₁ : u₁ ∈ p.support) (h₂ : u₂ ∈ p.support) :
    (p.dropUntil u₁ h₁).edges = (p.dropUntil u₂ h₂).edges := by
  subst heq; rfl

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_dropUntil_length_le_and_eq_lca {H : SimpleGraph V}
    {s d x y : V} {p : H.Walk s d} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy_sub : y ∈ (p.dropUntil x hx).support)
    (hy : y ∈ p.support) :
    (p.dropUntil y hy).length ≤ (p.dropUntil x hx).length ∧
      ((p.dropUntil y hy).length = (p.dropUntil x hx).length → y = x) := by
  let sub := p.dropUntil x hx
  have hp_eq :
      p = ((p.takeUntil x hx).append (sub.takeUntil y hy_sub)).append (sub.dropUntil y hy_sub) := by
    calc p
        = (p.takeUntil x hx).append sub := (Walk.take_spec p hx).symm
      _ = (p.takeUntil x hx).append ((sub.takeUntil y hy_sub).append (sub.dropUntil y hy_sub)) := by
          rw [Walk.take_spec sub hy_sub]
      _ = ((p.takeUntil x hx).append (sub.takeUntil y hy_sub)).append (sub.dropUntil y hy_sub) := by
          rw [← Walk.append_assoc]
  have hp' : (((p.takeUntil x hx).append (sub.takeUntil y hy_sub)).append
      (sub.dropUntil y hy_sub)).IsPath := hp_eq ▸ hp
  have hdrop_y : p.dropUntil y hy = sub.dropUntil y hy_sub :=
    isPath_dropUntil_eq_of_append_lca _ _ hp' hp_eq hy
  have hlen_sub :
      (p.dropUntil x hx).length = (sub.takeUntil y hy_sub).length + (p.dropUntil y hy).length := by
    change sub.length = (sub.takeUntil y hy_sub).length + (p.dropUntil y hy).length
    rw [hdrop_y]
    have hsp := congrArg Walk.length (Walk.take_spec sub hy_sub).symm
    rwa [Walk.length_append] at hsp
  refine ⟨by omega, fun _ ↦ ?_⟩
  have htk0 : (sub.takeUntil y hy_sub).length = 0 := by omega
  cases htk : sub.takeUntil y hy_sub with
  | nil => rfl
  | cons _ _ =>
    rw [htk, Walk.length_cons] at htk0
    omega

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_dichotomy_dropUntil_lca {H : SimpleGraph V}
    {s d x y : V} {p : H.Walk s d} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    y ∈ (p.dropUntil x hx).support ∨ x ∈ (p.dropUntil y hy).support := by
  have hmem : y ∈ ((p.takeUntil x hx).append (p.dropUntil x hx)).support := by
    rwa [Walk.take_spec p hx]
  rw [Walk.support_append, List.mem_append] at hmem
  rcases hmem with hy_tk | hy_dr
  · let tk := p.takeUntil x hx
    have hp_eq :
        p = (tk.takeUntil y hy_tk).append ((tk.dropUntil y hy_tk).append (p.dropUntil x hx)) := by
      calc p
          = tk.append (p.dropUntil x hx) := (Walk.take_spec p hx).symm
        _ = ((tk.takeUntil y hy_tk).append (tk.dropUntil y hy_tk)).append (p.dropUntil x hx) := by
            rw [Walk.take_spec tk hy_tk]
        _ = (tk.takeUntil y hy_tk).append ((tk.dropUntil y hy_tk).append (p.dropUntil x hx)) := by
            rw [Walk.append_assoc]
    have hp' : ((tk.takeUntil y hy_tk).append
        ((tk.dropUntil y hy_tk).append (p.dropUntil x hx))).IsPath := hp_eq ▸ hp
    have hdrop_y :
        p.dropUntil y hy = (tk.dropUntil y hy_tk).append (p.dropUntil x hx) :=
      isPath_dropUntil_eq_of_append_lca _ _ hp' hp_eq hy
    refine Or.inr ?_
    rw [hdrop_y, Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support _)
  · exact Or.inl (List.mem_of_mem_tail hy_dr)

/-- At any `IsBaseFrozenLocalMin E_base i σ_fr`, two non-frozen prefixes
`W₁ = ((σ_fr p₁).1).takeUntil w hw₁` and `W₂ = ((σ_fr p₂).1).takeUntil w hw₂` ending at a shared
vertex `w` agree identically on all suffixes from any shared intermediate vertex `v`. -/
private lemma isBaseFrozenLocalMin_takeUntil_shared_dropUntil_eq
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_base : Set (Sym2 V)} {i : Player} {σ_fr : G.Profile}
    (hmin_fr : G.IsBaseFrozenLocalMin E_base i σ_fr)
    {p₁ p₂ : Player} (hp₁ : p₁ ≠ i) (hp₂ : p₂ ≠ i)
    {w : V} (hw₁ : w ∈ (σ_fr p₁).1.support) (hw₂ : w ∈ (σ_fr p₂).1.support)
    {v : V}
    (hv₁ : v ∈ (((σ_fr p₁).1).takeUntil w hw₁).support)
    (hv₂ : v ∈ (((σ_fr p₂).1).takeUntil w hw₂).support) :
    ((((σ_fr p₁).1).takeUntil w hw₁).dropUntil v hv₁) =
      ((((σ_fr p₂).1).takeUntil w hw₂).dropUntil v hv₂) := by
  let P₁ := (σ_fr p₁).1
  let P₂ := (σ_fr p₂).1
  let W₁ := P₁.takeUntil w hw₁
  let W₂ := P₂.takeUntil w hw₂
  have hvP₁ : v ∈ P₁.support := Walk.support_takeUntil_subset_support P₁ hw₁ hv₁
  have hvP₂ : v ∈ P₂.support := Walk.support_takeUntil_subset_support P₂ hw₂ hv₂
  have hP₁_decomp : P₁ = (W₁.takeUntil v hv₁).append ((W₁.dropUntil v hv₁).append (P₁.dropUntil w hw₁)) := by
    calc P₁
        = W₁.append (P₁.dropUntil w hw₁) := (Walk.take_spec P₁ hw₁).symm
      _ = ((W₁.takeUntil v hv₁).append (W₁.dropUntil v hv₁)).append (P₁.dropUntil w hw₁) := by
          rw [Walk.take_spec W₁ hv₁]
      _ = (W₁.takeUntil v hv₁).append ((W₁.dropUntil v hv₁).append (P₁.dropUntil w hw₁)) := by
          rw [Walk.append_assoc]
  have hP₂_decomp : P₂ = (W₂.takeUntil v hv₂).append ((W₂.dropUntil v hv₂).append (P₂.dropUntil w hw₂)) := by
    calc P₂
        = W₂.append (P₂.dropUntil w hw₂) := (Walk.take_spec P₂ hw₂).symm
      _ = ((W₂.takeUntil v hv₂).append (W₂.dropUntil v hv₂)).append (P₂.dropUntil w hw₂) := by
          rw [Walk.take_spec W₂ hv₂]
      _ = (W₂.takeUntil v hv₂).append ((W₂.dropUntil v hv₂).append (P₂.dropUntil w hw₂)) := by
          rw [Walk.append_assoc]
  have hdu₁ : P₁.dropUntil v hvP₁ = (W₁.dropUntil v hv₁).append (P₁.dropUntil w hw₁) :=
    isPath_dropUntil_eq_of_append_lca _ _ (hP₁_decomp ▸ (σ_fr p₁).2) hP₁_decomp hvP₁
  have hdu₂ : P₂.dropUntil v hvP₂ = (W₂.dropUntil v hv₂).append (P₂.dropUntil w hw₂) :=
    isPath_dropUntil_eq_of_append_lca _ _ (hP₂_decomp ▸ (σ_fr p₂).2) hP₂_decomp hvP₂
  have hw_du₁ : w ∈ (P₁.dropUntil v hvP₁).support := by
    rw [hdu₁, Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support _)
  have hw_du₂ : w ∈ (P₂.dropUntil v hvP₂).support := by
    rw [hdu₂, Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support _)
  have htk_du₁ : (P₁.dropUntil v hvP₁).takeUntil w hw_du₁ = W₁.dropUntil v hv₁ := by
    have hdu₁_p : ((W₁.dropUntil v hv₁).append (P₁.dropUntil w hw₁)).IsPath :=
      hdu₁ ▸ ((σ_fr p₁).2.dropUntil hvP₁)
    have hw_a : w ∈ ((W₁.dropUntil v hv₁).append (P₁.dropUntil w hw₁)).support := hdu₁ ▸ hw_du₁
    have h1 := takeUntil_append_left_lca (W₁.dropUntil v hv₁) (P₁.dropUntil w hw₁) hdu₁_p hw_a
    have hcongr :
        ∀ (Q₁ Q₂ : G.graph.Walk v (G.dst p₁)) (hQ : Q₁ = Q₂)
          (h₁ : w ∈ Q₁.support) (h₂ : w ∈ Q₂.support),
          Q₁.takeUntil w h₁ = Q₂.takeUntil w h₂ := by
      intro Q₁ Q₂ hQ _ _; subst hQ; rfl
    exact (hcongr _ _ hdu₁ hw_du₁ hw_a).trans h1
  have htk_du₂ : (P₂.dropUntil v hvP₂).takeUntil w hw_du₂ = W₂.dropUntil v hv₂ := by
    have hdu₂_p : ((W₂.dropUntil v hv₂).append (P₂.dropUntil w hw₂)).IsPath :=
      hdu₂ ▸ ((σ_fr p₂).2.dropUntil hvP₂)
    have hw_a : w ∈ ((W₂.dropUntil v hv₂).append (P₂.dropUntil w hw₂)).support := hdu₂ ▸ hw_du₂
    have h1 := takeUntil_append_left_lca (W₂.dropUntil v hv₂) (P₂.dropUntil w hw₂) hdu₂_p hw_a
    have hcongr :
        ∀ (Q₁ Q₂ : G.graph.Walk v (G.dst p₂)) (hQ : Q₁ = Q₂)
          (h₁ : w ∈ Q₁.support) (h₂ : w ∈ Q₂.support),
          Q₁.takeUntil w h₁ = Q₂.takeUntil w h₂ := by
      intro Q₁ Q₂ hQ _ _; subst hQ; rfl
    exact (hcongr _ _ hdu₂ hw_du₂ hw_a).trans h1
  have hdrop_eq :=
    G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr hp₁ hp₂ hvP₁ hvP₂
  have hdst_21 : G.dst p₂ = G.dst p₁ := (hmulticast p₂).trans (hmulticast p₁).symm
  have hw_cast : w ∈ (G.castDstWalk hdst_21 (P₂.dropUntil v hvP₂)).support :=
    hdrop_eq ▸ hw_du₁
  have hcongr_cast :
      (P₁.dropUntil v hvP₁).takeUntil w hw_du₁ =
        (G.castDstWalk hdst_21 (P₂.dropUntil v hvP₂)).takeUntil w hw_cast := by
    have hfn :
        ∀ (Q₁ Q₂ : G.graph.Walk v (G.dst p₁)) (hQ : Q₁ = Q₂)
          (h₁ : w ∈ Q₁.support) (h₂ : w ∈ Q₂.support),
          Q₁.takeUntil w h₁ = Q₂.takeUntil w h₂ := by
      intro Q₁ Q₂ hQ _ _; subst hQ; rfl
    exact hfn _ _ hdrop_eq hw_du₁ hw_cast
  rw [← htk_du₁, hcongr_cast, G.castDstWalk_takeUntil_lca hdst_21 _ hw_cast hw_du₂, htk_du₂]

private def castBothWalk_lca {x x' y y' : V} (hx : x = x') (hy : y = y')
    (w : G.graph.Walk x y) : G.graph.Walk x' y' := by
  subst hx; subst hy; exact w

private lemma castBothWalk_edges_lca {x x' y y' : V} (hx : x = x') (hy : y = y')
    (w : G.graph.Walk x y) : (G.castBothWalk_lca hx hy w).edges = w.edges := by
  subst hx; subst hy; rfl

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] G in
private lemma indexedWing_connector_cost_le_lca
    (m : ℕ) (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    {α j_L j_R K_W : ℕ} (hj_R : j_R ≤ m)
    (hval : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j_L j_R)
    (idx : ℕ → ℕ)
    (hidx_mem : ∀ h < K_W, idx h ∈ Ico j_L j_R)
    (hidx_inj : ∀ ⦃h₁ h₂ : ℕ⦄, h₁ < K_W → h₂ < K_W → idx h₁ = idx h₂ → h₁ = h₂)
    (D_W : ℕ → Finset Player)
    (hKW_le : K_W ≤ ∑ t ∈ range K_W, (D_W t).card)
    (w_conn : ℕ → ℝ)
    (hw_nn : ∀ h < K_W, 0 ≤ w_conn h)
    (hw_le : ∀ h < K_W, w_conn h ≤ c_step (idx h)) :
    (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) ≤
      ((∑ t ∈ range K_W, (D_W t).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) := by
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let M_W : ℕ := ∑ t ∈ range K_W, (D_W t).card
  let F_act := (range K_W).filter fun h ↦ idx h ∈ Ref
  have hconn_filt :
      (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) ≤
        ∑ h ∈ F_act, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h) := by
    have hsplit :
        (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) =
          ∑ h ∈ range K_W,
            if idx h ∈ Ref then harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h
            else 0 := by
      refine sum_congr rfl fun h hh ↦ ?_
      have hlt : h < K_W := mem_range.mp hh
      by_cases href : idx h ∈ Ref
      · simp [href]
      · simp only [href, ↓reduceIte]
        have hlt_m : idx h < m := lt_of_lt_of_le (mem_Ico.mp (hidx_mem h hlt)).2 hj_R
        have hnot_pos : ¬ (0 < c_step (idx h)) := fun hp ↦
          href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩)
        have hc0 : c_step (idx h) = 0 :=
          le_antisymm (le_of_not_gt hnot_pos) (hc_nn (idx h) hlt_m)
        have hw0 : w_conn h = 0 :=
          le_antisymm ((hw_le h hlt).trans_eq hc0) (hw_nn h hlt)
        rw [hw0, mul_zero]
    rw [hsplit, ← sum_filter]
    refine sum_le_sum fun h hh ↦ ?_
    have hlt : h < K_W := mem_range.mp (mem_of_mem_filter _ hh)
    exact mul_le_mul_of_nonneg_left (hw_le h hlt) (harmonicSum_nonneg _)
  have hmaps : ∀ h ∈ F_act, cls (idx h) ∈ range (α - 1) := by
    intro h hh
    rcases mem_filter.mp hh with ⟨hrK, href⟩
    have hico := hidx_mem h (mem_range.mp hrK)
    have hcls2 : cls (idx h) + 2 ≤ α := hval.2.1 (idx h) (mem_inter.mpr ⟨hico, href⟩)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun h ↦ harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h))] at hconn_filt
  have hconn_fib :
      (∑ β ∈ range (α - 1),
          ∑ h ∈ F_act.filter (fun x ↦ cls (idx x) = β),
            harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
        (M_W : ℝ) *
          (∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun β _ ↦ ?_
    let F_β := F_act.filter fun x ↦ cls (idx x) = β
    have h1 :
        (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
          (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card)) * (256 : ℝ) ^ (β + 1) := by
      rw [sum_mul]
      refine sum_le_sum fun h hh ↦ ?_
      rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
      rcases mem_filter.mp hFact with ⟨_, href⟩
      rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
      have hone_c : 1 ≤ c_step (idx h) := hc_one (idx h) (mem_range.mp hrm) hpos_c
      have hlt_256 := (dyadicClass256_spec hone_c).2
      change c_step (idx h) < (256 : ℝ) ^ (cls (idx h) + 1) at hlt_256
      rw [hcls_eq] at hlt_256
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256) (harmonicSum_nonneg _)
    have hFβ_sub : F_β ⊆ range K_W := (filter_subset _ _).trans (filter_subset _ _)
    have hFβ_card_le : F_β.card ≤ M_W :=
      ((card_le_card hFβ_sub).trans_eq (card_range K_W)).trans hKW_le
    have h2 := sum_harmonicSum_tail_le_mul_sq_of_le_sum (fun t ↦ (D_W t).card) F_β
      hFβ_sub hFβ_card_le
    have hcard_le :
        F_β.card ≤ (((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card := by
      have himg_sub :
          F_β.image idx ⊆ ((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β := by
        intro s hs
        rcases mem_image.mp hs with ⟨x, hx, rfl⟩
        rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨hrK, href⟩
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hidx_mem x (mem_range.mp hrK), href⟩, hcls_eq⟩
      have hinj_on : Set.InjOn idx (↑F_β : Set ℕ) := by
        intro x₁ hx₁ x₂ hx₂ heq
        exact hidx_inj (mem_range.mp (hFβ_sub hx₁)) (mem_range.mp (hFβ_sub hx₂)) heq
      rw [← card_image_of_injOn hinj_on]
      exact card_le_card himg_sub
    have hH_sq_le :
        (harmonicSum F_β.card) ^ 2 ≤
          (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (harmonicSum_nonneg F_β.card) (harmonicSum_mono hcard_le)
    have hpow_β : (0 : ℝ) ≤ (256 : ℝ) ^ (β + 1) := pow_nonneg (by norm_num) _
    have hMW_nn : (0 : ℝ) ≤ (M_W : ℝ) := Nat.cast_nonneg M_W
    have hle_prod := mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le hMW_nn)) hpow_β
    exact h1.trans (by linarith)
  have hbud :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  exact hconn_filt.trans
    (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud (Nat.cast_nonneg M_W)))

private lemma solo_abandon_or_neighbor_payment_ge_lca
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V)) {σ_fr : G.Profile} {i q_nb : Player}
    (hq_ne : q_nb ≠ i)
    (hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base)
    (E_ext : Finset (Sym2 V))
    (hExt_not_base : ∀ e ∈ E_ext, e ∉ E_base)
    (W_nb : G.graph.Walk (G.src i) (G.src q_nb))
    (hWnb_base : ∀ e ∈ W_nb.edges, e ∈ E_base) :
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr) ∨
    G.playerCost σ_fr i - G.playerCost σ_fr q_nb ≤ G.walkEdgeCost W_nb := by
  let p_ab : G.graph.Path (G.src i) (G.dst i) :=
    (W_nb.append
      (G.castDstWalk ((hmulticast q_nb).trans (hmulticast i).symm) (σ_fr q_nb).1)).toPath
  let τ_ab : G.Profile := Function.update σ_fr i p_ab
  have hτ_ab_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      dsimp only [τ_ab] at he
      rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq
      · exact hWnb_base e hQ
      · exact hother_base q_nb hq_ne e ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq)
    · dsimp only [τ_ab] at he
      rw [Function.update_of_ne hpi] at he
      exact hother_base p hpi e he
  have hτ_ab_zero : ∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0 := by
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hep
    exact hExt_not_base e he (hτ_ab_base p e hep)
  by_cases habandon : G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr
  · exact Or.inl ⟨τ_ab, hτ_ab_base, hτ_ab_zero, habandon⟩
  · refine Or.inr ?_
    have hpot_ge : G.rosenthalPotential σ_fr ≤ G.rosenthalPotential τ_ab :=
      le_of_not_gt habandon
    have hpc_le_ab : G.playerCost σ_fr i ≤ G.playerCost τ_ab i := by
      have hex := G.rosenthalPotential_update_sub σ_fr i p_ab
      change G.rosenthalPotential τ_ab - G.rosenthalPotential σ_fr =
        G.playerCost τ_ab i - G.playerCost σ_fr i at hex
      linarith
    have hsub_ab :
        G.pathEdgeFinset (τ_ab i) ⊆
          W_nb.edges.toFinset ∪ G.pathEdgeFinset (σ_fr q_nb) := by
      intro e he
      dsimp only [τ_ab] at he
      rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq
      · exact mem_union_left _ (List.mem_toFinset.mpr hQ)
      · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq)
    have hwalk_sub_edge :
        ∀ {x y : V} (w : G.graph.Walk x y), w.edges.toFinset ⊆ G.graph.edgeFinset := by
      intro x y w e he
      exact G.graph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hpoint_ab :
        ∀ e ∈ G.pathEdgeFinset (τ_ab i),
          G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤
            (if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
              (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then
                G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0) := by
      intro e he
      have hl_ab_pos : 0 < G.edgeLoad τ_ab e := G.edgeLoad_pos_of_mem he
      by_cases heq₀ : e ∈ G.pathEdgeFinset (σ_fr q_nb)
      · have hl_ge : G.edgeLoad σ_fr e ≤ G.edgeLoad τ_ab e := by
          apply card_le_card
          intro p hp
          rw [mem_filter] at hp ⊢
          refine ⟨mem_univ p, ?_⟩
          by_cases hpi : p = i
          · rwa [hpi]
          · dsimp only [τ_ab]; rw [Function.update_of_ne hpi]; exact hp.2
        have hl_σ_pos : (0 : ℝ) < (G.edgeLoad σ_fr e : ℝ) :=
          Nat.cast_pos.mpr (card_pos.mpr ⟨q_nb, mem_filter.mpr ⟨mem_univ q_nb, heq₀⟩⟩)
        have hdiv_le :
            G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
          div_le_div_of_nonneg_left (G.cost_nonneg e) hl_σ_pos (by exact_mod_cast hl_ge)
        have hQ_nn : 0 ≤ (if e ∈ W_nb.edges.toFinset then G.cost e else 0) := by
          split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
        simp only [heq₀, ↓reduceIte]
        linarith
      · have heQ : e ∈ W_nb.edges.toFinset :=
          (mem_union.mp (hsub_ab he)).resolve_right heq₀
        have hdiv1 : G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e := by
          have h1r : (1 : ℝ) ≤ (G.edgeLoad τ_ab e : ℝ) := by exact_mod_cast hl_ab_pos
          calc G.cost e / (G.edgeLoad τ_ab e : ℝ)
              ≤ G.cost e / 1 :=
                div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1r
            _ = G.cost e := div_one _
        simp only [heQ, heq₀, ↓reduceIte, add_zero]
        exact hdiv1
    have hpc_ab_upper :
        G.playerCost τ_ab i ≤ G.walkEdgeCost W_nb + G.playerCost σ_fr q_nb := by
      unfold ShapleyNetworkGame.playerCost
      calc (∑ e ∈ G.pathEdgeFinset (τ_ab i), G.cost e / (G.edgeLoad τ_ab e : ℝ))
          ≤ ∑ e ∈ G.pathEdgeFinset (τ_ab i),
              ((if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum hpoint_ab
        _ ≤ ∑ e ∈ G.graph.edgeFinset,
              ((if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset _)
              (fun e _ _ ↦ by
                apply add_nonneg
                · split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
                · split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg (G.edgeLoad σ_fr e)); exact le_rfl])
        _ = G.walkEdgeCost W_nb +
              ∑ e ∈ G.pathEdgeFinset (σ_fr q_nb), G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
            rw [sum_add_distrib]
            congr 1
            · unfold ShapleyNetworkGame.walkEdgeCost
              rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (hwalk_sub_edge W_nb)]
            · rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ_fr q_nb))]
    linarith

/-- **Scheduled LCA-Trimmed Same-Visitor Prefix & Maximal-Root Two-Wing Abandon-or-Absorb Theorem
(`scheduled_lcaTrimmed_fullPrefix_abandon_or_absorb`)**:
For every scale `α ≥ 2` and every two-sided harmonic wing pair `[j₀ - K_L, j₀]` and `[j₀, j₀ + K_R]`
with `1 ≤ K_L + K_R < Fintype.card Player`, freezing `i = a (j₀ % n)` guarantees **either**:
1. solo abandonment of `E_ext` back to load `0` inside `E_base` strictly lowering `Φ`, **or**
2. LCA-trimmed simultaneous two-wing maximal-root absorption `(σ_fr, τ_abs, w_br, e_root, M)`
   confined to `E_base ∪ pathEdgeFinset (σ_act i)` with `K_L + K_R ≤ M`,
   `Φ(τ_abs) - Φ(σ_act) < -(11 / 64) * M * C₀`, root visitor count bounded by `M`, unconditional
   load-`0` deletion of every outgoing maximal-root edge `e_root t` outside `Q_step ∪ σ_act(i)`,
   **and** unconditional load-`0` deletion of **every** prefix edge
   `e ∈ (((σ_fr (q t)).1).takeUntil (w_br t) hw).edges` outside `Q_step ∪ σ_act(i)` whose downstream
   root `w_br t` introduces no new non-`i` visitors (`∀ p ≠ i, w_br t ∈ (σ_fr p).1.support →
   e ∈ G.pathEdgeFinset (σ_fr p)` — in particular, every degree-2 super-edge containing `w_br t`
   and the entire prefix `takeUntil (w_br t)` whenever `q t` is the sole non-`i` visitor of `w_br t`). -/
theorem scheduled_lcaTrimmed_fullPrefix_abandon_or_absorb
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V)) (m : ℕ) (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < m, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < m, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₀ K_L K_R : ℕ} (hα : 2 ≤ α)
    (hKL_le : K_L ≤ j₀) (hjKR_le : j₀ + K_R ≤ m)
    (hK1 : 1 ≤ K_L + K_R) (hK_lt : K_L + K_R < Fintype.card Player)
    (hval_L : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α (j₀ - K_L) j₀)
    (hval_R : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₀ (j₀ + K_R))
    (σ_act : G.Profile)
    (hact_other_base : ∀ p : Player, p ≠ a (j₀ % Fintype.card Player) →
      ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base)
    (E_ext : Finset (Sym2 V))
    (hExt_sub : E_ext ⊆ G.pathEdgeFinset (σ_act (a (j₀ % Fintype.card Player))))
    (hExt_not_base : ∀ e ∈ E_ext, e ∉ E_base)
    (hExt_cls : (256 : ℝ) ^ α ≤ ∑ e ∈ E_ext, G.cost e) :
    let n := Fintype.card Player
    let i := a (j₀ % n)
    let K := K_L + K_R
    let q_L : ℕ → Player := fun t ↦ a (((j₀ - 1) - t) % n)
    let q_R : ℕ → Player := fun u ↦ a (((j₀ + u) + 1) % n)
    let q : ℕ → Player := twoWingAnchor q_L q_R K_L
    let C₀ : ℝ := ∑ e ∈ E_ext, G.cost e
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
    (∃ (σ_fr τ_abs : G.Profile) (w_br : ℕ → V) (e_root : ℕ → Sym2 V) (M : ℕ),
      G.BaseConfinedExcept E_base i σ_act σ_fr ∧
      G.IsBaseFrozenLocalMin E_base i σ_fr ∧
      G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act ∧
      K ≤ M ∧
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
        e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i)) ∧
      (∀ t < K, ∃ hw : w_br t ∈ (σ_fr (q t)).1.support,
        w_br t ≠ r ∧ w_br t ∈ e_root t ∧
        e_root t ∈ (((σ_fr (q t)).1).dropUntil (w_br t) hw).edges.toFinset ∧
        G.walkSharedPay σ_fr (((σ_fr (q t)).1).takeUntil (w_br t) hw) ≤ (1 / 8 : ℝ) * C₀) ∧
      (∀ t < K, ∀ y ∈ (σ_fr (q t)).1.support,
        (∀ hy : y ∈ (σ_fr (q t)).1.support,
          G.walkSharedPay σ_fr (((σ_fr (q t)).1).takeUntil y hy) ≤ (1 / 32 : ℝ) * C₀) →
        ∀ hy : y ∈ (σ_fr (q t)).1.support,
          w_br t ∈ (((σ_fr (q t)).1).dropUntil y hy).support) ∧
      (∀ t < K, (univ.filter fun p : Player ↦ p ≠ i ∧ w_br t ∈ (σ_fr p).1.support).card ≤ M) ∧
      (∀ t < K,
        (∀ s < m, e_root t ∉ (Q_step s).edges.toFinset) →
        e_root t ∉ G.pathEdgeFinset (σ_act i) →
        G.edgeLoad τ_abs (e_root t) = 0) ∧
      (∀ (t : ℕ) (_ : t < K) (hw : w_br t ∈ (σ_fr (q t)).1.support) (e : Sym2 V),
        e ∈ (((σ_fr (q t)).1).takeUntil (w_br t) hw).edges.toFinset →
        (∀ p : Player, p ≠ i → w_br t ∈ (σ_fr p).1.support → e ∈ G.pathEdgeFinset (σ_fr p)) →
        (∀ s < m, e ∉ (Q_step s).edges.toFinset) →
        e ∉ G.pathEdgeFinset (σ_act i) →
        G.edgeLoad τ_abs e = 0) ∧
      G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
        -(11 / 64 : ℝ) * (M : ℝ) * C₀) := by
  intro n i K q_L q_R q C₀
  have hcard : 0 < Fintype.card Player := by omega
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  have hmod_ne_of_lt :
      ∀ {x y : ℕ}, x < y → y - x < n → a (x % n) ≠ a (y % n) := by
    intro x y hxy hdiff heq_a
    have hmod_eq : x % n = y % n :=
      hinj (Nat.mod_lt x hcard) (Nat.mod_lt y hcard) heq_a
    let d := y - x
    have hy_eq : y = x + d := by omega
    have hd_lt : d < n := hdiff
    have hd_pos : 0 < d := by omega
    have hx_mod_lt : x % n < n := Nat.mod_lt x hcard
    have hadd_mod : (x + d) % n = (x % n + d) % n := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hd_lt]
    rw [hy_eq, hadd_mod] at hmod_eq
    by_cases hsum_lt : x % n + d < n
    · rw [Nat.mod_eq_of_lt hsum_lt] at hmod_eq; omega
    · have hsub_lt : x % n + d - n < n := by omega
      have hrw : x % n + d = (x % n + d - n) + n := by omega
      rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hmod_eq
      omega
  let pos_idx : ℕ → ℕ := fun t ↦ if t < K_L then (j₀ - 1) - t else (j₀ + (t - K_L)) + 1
  have hq_eq_pos : ∀ t < K, q t = a ((pos_idx t) % n) := by
    intro t _
    dsimp only [q, twoWingAnchor, q_L, q_R, pos_idx]
    split_ifs <;> rfl
  have hpos_bounds :
      ∀ t < K, j₀ - K_L ≤ pos_idx t ∧ pos_idx t ≤ j₀ + K_R ∧ pos_idx t ≠ j₀ := by
    intro t ht
    dsimp only [pos_idx]
    split_ifs with htL
    · refine ⟨by omega, by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega⟩
  have hq_ne_i : ∀ t < K, q t ≠ i := by
    intro t ht
    rw [hq_eq_pos t ht]
    dsimp only [i]
    rcases hpos_bounds t ht with ⟨_, _, hne_j⟩
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · exact hmod_ne_of_lt hlt (by omega)
    · exact Ne.symm (hmod_ne_of_lt hgt (by omega))
  have hq_inj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → q t₁ = q t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq_q
    rw [hq_eq_pos t₁ ht₁, hq_eq_pos t₂ ht₂] at heq_q
    rcases hpos_bounds t₁ ht₁ with ⟨_, _, _⟩
    rcases hpos_bounds t₂ ht₂ with ⟨_, _, _⟩
    have hp_eq : pos_idx t₁ = pos_idx t₂ := by
      by_contra hne_p
      rcases lt_or_gt_of_ne hne_p with hlt | hgt
      · exact hmod_ne_of_lt hlt (by omega) heq_q
      · exact hmod_ne_of_lt hgt (by omega) heq_q.symm
    dsimp only [pos_idx] at hp_eq
    split_ifs at hp_eq <;> omega
  obtain ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, hsole_fr⟩ :=
    G.exists_isBaseFrozenLocalMin_preserving_soleUser E_base i σ_act hact_other_base
  have hfr_i : σ_fr i = σ_act i := hbc_fr.1
  have hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base :=
    hbc_fr.2
  have hExt_sub_fr : E_ext ⊆ G.pathEdgeFinset (σ_fr i) := by rwa [hfr_i]
  have hExt_load1 : ∀ e ∈ E_ext, G.edgeLoad σ_fr e = 1 :=
    fun e he ↦ hsole_fr e (hExt_sub he) (hExt_not_base e he)
  have hstep_le_pow :
      ∀ {s : ℕ} (hsm : s < m) (hcls_s : (s ∈ Ref → cls s + 2 ≤ α)),
        G.walkEdgeCost (Q_step s) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro s hsm hcls_s
    have h1 := hQ_cost s hsm
    by_cases hpos_s : 0 < c_step s
    · have href_s : s ∈ Ref := mem_filter.mpr ⟨mem_range.mpr hsm, hpos_s⟩
      have hcls2 := hcls_s href_s
      have hone_s : 1 ≤ c_step s := hc_one s hsm hpos_s
      have hlt_pow : c_step s < (256 : ℝ) ^ (cls s + 1) := (dyadicClass256_spec hone_s).2
      have hpow_le : (256 : ℝ) ^ (cls s + 1) ≤ (256 : ℝ) ^ (α - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
        have hα1 : α = (α - 1) + 1 := by omega
        conv_rhs => rw [hα1, pow_succ]
        ring
      linarith
    · have hc0 : c_step s ≤ 0 := le_of_not_gt hpos_s
      have hpow_nn : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
      linarith
  have hleft_or_hom :
      (∃ τ_ab : G.Profile,
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
        (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
        G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
      (∀ t < K_L,
        G.playerCost σ_fr i - G.playerCost σ_fr (q_L t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    by_cases hKL_pos : 0 < K_L
    · have hidx_eq : ((j₀ - 1) + 1) = j₀ := by omega
      let W_nbL : G.graph.Walk (G.src i) (G.src (q_L 0)) :=
        (G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) hidx_eq)
          (Q_step (j₀ - 1))).reverse
      have hWnbL_edges : W_nbL.edges.toFinset = (Q_step (j₀ - 1)).edges.toFinset := by
        ext e; simp [W_nbL, G.castDstWalk_edges, Walk.edges_reverse]
      have hWnbL_base : ∀ e ∈ W_nbL.edges, e ∈ E_base := by
        intro e he
        have hm := List.mem_toFinset.mp (hWnbL_edges ▸ List.mem_toFinset.mpr he)
        exact hQ_base (j₀ - 1) (by omega) e hm
      have hqL0_ne : q_L 0 ≠ i := by
        have h0 : q 0 = q_L 0 := by dsimp only [q, twoWingAnchor]; simp [hKL_pos]
        rw [← h0]; exact hq_ne_i 0 (by omega)
      rcases G.solo_abandon_or_neighbor_payment_ge_lca hmulticast E_base hqL0_ne
          hother_base E_ext hExt_not_base W_nbL hWnbL_base with
        ⟨τ_ab, h1, h2, hlt⟩ | hgeL
      · exact Or.inl ⟨τ_ab, h1, h2, lt_of_lt_of_le hlt hpot_fr_le⟩
      · refine Or.inr fun t ht ↦ ?_
        have hWnbL_ec : G.walkEdgeCost W_nbL = G.walkEdgeCost (Q_step (j₀ - 1)) := by
          unfold walkEdgeCost; rw [hWnbL_edges]
        have hcostL : G.walkEdgeCost W_nbL ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          rw [hWnbL_ec]
          refine hstep_le_pow (by omega) fun href ↦ ?_
          exact hval_L.2.1 (j₀ - 1) (mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩)
        have hval_subL : IsValidHarmonicRange Ref cls α (j₀ - 1 - t) (j₀ - 1) :=
          isValidHarmonicRange_sub Ref cls α (by omega) (by omega) (by omega) hval_L
        have hne_frL :
            ∀ x ≤ (j₀ - 1) - (j₀ - 1 - t), a (((j₀ - 1 - t) + x) % n) ≠ i :=
          fun x hx ↦ hmod_ne_of_lt (by omega) (by omega)
        have habsL :=
          G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
            hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
            (j_L := j₀ - 1 - t) (j_R := j₀ - 1) (by omega) (by omega) hne_frL hval_subL
        change |G.playerCost σ_fr (q_L t) - G.playerCost σ_fr (q_L 0)| ≤
          (256 : ℝ) ^ α / 32 at habsL
        linarith [(abs_le.mp habsL).1]
    · exact Or.inr fun t ht ↦ False.elim (by omega)
  rcases hleft_or_hom with hab_L | hhom_L
  · exact Or.inl hab_L
  have hright_or_hom :
      (∃ τ_ab : G.Profile,
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
        (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
        G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
      (∀ u < K_R,
        G.playerCost σ_fr i - G.playerCost σ_fr (q_R u) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    by_cases hKR_pos : 0 < K_R
    · let W_nbR : G.graph.Walk (G.src i) (G.src (q_R 0)) := Q_step j₀
      have hWnbR_base : ∀ e ∈ W_nbR.edges, e ∈ E_base :=
        fun e he ↦ hQ_base j₀ (by omega) e he
      have hqR0_ne : q_R 0 ≠ i := by
        have hKR0 : q K_L = q_R 0 := by dsimp only [q, twoWingAnchor]; simp
        rw [← hKR0]; exact hq_ne_i K_L (by omega)
      rcases G.solo_abandon_or_neighbor_payment_ge_lca hmulticast E_base hqR0_ne
          hother_base E_ext hExt_not_base W_nbR hWnbR_base with
        ⟨τ_ab, h1, h2, hlt⟩ | hgeR
      · exact Or.inl ⟨τ_ab, h1, h2, lt_of_lt_of_le hlt hpot_fr_le⟩
      · refine Or.inr fun u hu ↦ ?_
        have hcostR : G.walkEdgeCost W_nbR ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          refine hstep_le_pow (by omega) fun href ↦ ?_
          exact hval_R.2.1 j₀ (mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, href⟩)
        have hval_subR : IsValidHarmonicRange Ref cls α (j₀ + 1) ((j₀ + 1) + u) :=
          isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ u) (by omega) hval_R
        have hne_frR :
            ∀ x ≤ ((j₀ + 1) + u) - (j₀ + 1), a (((j₀ + 1) + x) % n) ≠ i :=
          fun x hx ↦ Ne.symm (hmod_ne_of_lt (by omega) (by omega))
        have habsR :=
          G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
            hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
            (j_L := j₀ + 1) (j_R := (j₀ + 1) + u) (by omega) (by omega) hne_frR hval_subR
        change |G.playerCost σ_fr (q_R 0) - G.playerCost σ_fr (a (((j₀ + 1) + u) % n))| ≤
          (256 : ℝ) ^ α / 32 at habsR
        have hqR_eq : a (((j₀ + 1) + u) % n) = q_R u := by
          dsimp only [q_R]; congr 2; omega
        rw [hqR_eq] at habsR
        linarith [(abs_le.mp habsR).2]
    · exact Or.inr fun u hu ↦ False.elim (by omega)
  rcases hright_or_hom with hab_R | hhom_R
  · exact Or.inl hab_R
  have hhom_i :
      ∀ t < K, G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro t ht
    dsimp only [q, twoWingAnchor]
    split_ifs with htL
    · exact hhom_L t htL
    · exact hhom_R (t - K_L) (by omega)
  have hanchor_gap :
      ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K →
        |G.playerCost σ_fr (q t₁) - G.playerCost σ_fr (q t₂)| ≤ (3 / 32 : ℝ) * (256 : ℝ) ^ α :=
    G.isBaseFrozenLocalMin_twoWing_anchor_cost_abs_sub_le hmulticast m a hinj
      Q_step hQ_base c_step hc_nn hc_one hQ_cost hKL_le hjKR_le hK_lt hval_L hval_R hmin_fr
  have hpow_pos : (0 : ℝ) < (256 : ℝ) ^ α := by positivity
  have hC0_pos : 0 < C₀ := lt_of_lt_of_le hpow_pos hExt_cls
  have hci_ge_C0 : C₀ ≤ G.playerCost σ_fr i := by
    unfold ShapleyNetworkGame.playerCost
    have hnn : ∀ e ∈ G.pathEdgeFinset (σ_fr i), 0 ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
      fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
    calc C₀
        = ∑ e ∈ E_ext, G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
          refine sum_congr rfl fun e he ↦ ?_
          rw [hExt_load1 e he, Nat.cast_one, div_one]
      _ ≤ ∑ e ∈ G.pathEdgeFinset (σ_fr i), G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hExt_sub_fr (fun e he _ ↦ hnn e he)
  let S_cand : ℕ → Finset V := fun s ↦
    ((σ_fr (q s)).1.support.toFinset).filter fun x ↦
      ∀ hx : x ∈ (σ_fr (q s)).1.support,
        G.walkSharedPay σ_fr (((σ_fr (q s)).1).takeUntil x hx) ≤ (1 / 32 : ℝ) * C₀
  let Pool : Finset V := (range K).biUnion S_cand
  let dropLen : Player → V → ℕ := fun p x ↦
    if hx : x ∈ (σ_fr p).1.support then ((σ_fr p).1.dropUntil x hx).length else 0
  have hsrc_mem_Scand : ∀ t : ℕ, G.src (q t) ∈ S_cand t := by
    intro t
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.start_mem_support _), fun hx ↦ ?_⟩
    rw [takeUntil_start_eq_nil_lca _ hx]
    unfold walkSharedPay
    simp [le_of_lt hC0_pos]
  have hr_not_Pool : r ∉ Pool := by
    intro hr_mem
    rcases mem_biUnion.mp hr_mem with ⟨s, hs_r, hrs⟩
    have hs : s < K := mem_range.mp hs_r
    rcases mem_filter.mp hrs with ⟨hr_sup_fin, hr_pay⟩
    have hr_sup : r ∈ (σ_fr (q s)).1.support := List.mem_toFinset.mp hr_sup_fin
    have hdrop_nil :
        G.castDstWalk (hmulticast (q s)) (((σ_fr (q s)).1).dropUntil r hr_sup) = Walk.nil := by
      have hpath :
          (G.castDstWalk (hmulticast (q s)) (((σ_fr (q s)).1).dropUntil r hr_sup)).IsPath :=
        G.castDstWalk_isPath_lca (hmulticast (q s)) ((σ_fr (q s)).2.dropUntil hr_sup)
      cases hw : G.castDstWalk (hmulticast (q s)) (((σ_fr (q s)).1).dropUntil r hr_sup) with
      | nil => rfl
      | cons _ rest =>
        rw [hw, Walk.cons_isPath_iff] at hpath
        exact False.elim (hpath.2 (Walk.end_mem_support rest))
    have hdrop_pay0 : G.walkSharedPay σ_fr (((σ_fr (q s)).1).dropUntil r hr_sup) = 0 := by
      rw [← G.walkSharedPay_castDstWalk σ_fr (hmulticast (q s)), hdrop_nil]
      unfold walkSharedPay; simp
    have hq_pay_le : G.playerCost σ_fr (q s) ≤ (1 / 32 : ℝ) * C₀ := by
      rw [G.playerCost_eq_takeUntil_add_dropUntil σ_fr (q s) hr_sup, hdrop_pay0, add_zero]
      exact hr_pay hr_sup
    have hgap_s := hhom_i s hs
    linarith
  let Cand : ℕ → Finset V := fun t ↦ Pool ∩ (σ_fr (q t)).1.support.toFinset
  have hCand_ne : ∀ t < K, (Cand t).Nonempty := by
    intro t ht
    refine ⟨G.src (q t), mem_inter.mpr ⟨?_, List.mem_toFinset.mpr (Walk.start_mem_support _)⟩⟩
    exact mem_biUnion.mpr ⟨t, mem_range.mpr ht, hsrc_mem_Scand t⟩
  let w_br : ℕ → V := fun t ↦
    if ht : t < K then (exists_min_image (Cand t) (dropLen (q t)) (hCand_ne t ht)).choose
    else G.src (q t)
  have hw_br_spec :
      ∀ (t : ℕ) (ht : t < K),
        w_br t ∈ Cand t ∧ ∀ x ∈ Cand t, dropLen (q t) (w_br t) ≤ dropLen (q t) x := by
    intro t ht
    have hspec := (exists_min_image (Cand t) (dropLen (q t)) (hCand_ne t ht)).choose_spec
    dsimp only [w_br]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact hspec
  have hw_br_Pool : ∀ t < K, w_br t ∈ Pool :=
    fun t ht ↦ (mem_inter.mp (hw_br_spec t ht).1).1
  have hw_br_sup : ∀ t < K, w_br t ∈ (σ_fr (q t)).1.support :=
    fun t ht ↦ List.mem_toFinset.mp (mem_inter.mp (hw_br_spec t ht).1).2
  have hw_br_ne_r : ∀ t < K, w_br t ≠ r :=
    fun t ht h ↦ hr_not_Pool (h ▸ hw_br_Pool t ht)
  have hantichain_dir :
      ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ < K) (ht₂ : t₂ < K) {p : Player} (hp_ne : p ≠ i)
        (hp₁ : w_br t₁ ∈ (σ_fr p).1.support),
        w_br t₂ ∈ (((σ_fr p).1).dropUntil (w_br t₁) hp₁).support →
        w_br t₂ = w_br t₁ := by
    intro t₁ t₂ ht₁ ht₂ p hp_ne hp₁ hsub_p
    have hdrop_eq :=
      G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr hp_ne (hq_ne_i t₁ ht₁)
        hp₁ (hw_br_sup t₁ ht₁)
    have hsub_q1 :
        w_br t₂ ∈ (((σ_fr (q t₁)).1).dropUntil (w_br t₁) (hw_br_sup t₁ ht₁)).support := by
      have h1 :
          w_br t₂ ∈
            (G.castDstWalk ((hmulticast (q t₁)).trans (hmulticast p).symm)
              (((σ_fr (q t₁)).1).dropUntil (w_br t₁) (hw_br_sup t₁ ht₁))).support := by
        rwa [← hdrop_eq]
      rwa [G.castDstWalk_support_lca] at h1
    have hwb2_sup_q1 : w_br t₂ ∈ (σ_fr (q t₁)).1.support :=
      Walk.support_dropUntil_subset_support (σ_fr (q t₁)).1 (hw_br_sup t₁ ht₁) hsub_q1
    have hwb2_Cand1 : w_br t₂ ∈ Cand t₁ :=
      mem_inter.mpr ⟨hw_br_Pool t₂ ht₂, List.mem_toFinset.mpr hwb2_sup_q1⟩
    have hmin_len := (hw_br_spec t₁ ht₁).2 (w_br t₂) hwb2_Cand1
    dsimp only [dropLen] at hmin_len
    rw [dite_eq_left_of_eq_true (eq_true (hw_br_sup t₁ ht₁)),
      dite_eq_left_of_eq_true (eq_true hwb2_sup_q1)] at hmin_len
    have ⟨hlen_le, heq_fn⟩ :=
      isPath_dropUntil_length_le_and_eq_lca (σ_fr (q t₁)).2
        (hw_br_sup t₁ ht₁) hsub_q1 hwb2_sup_q1
    exact heq_fn (Nat.le_antisymm hlen_le hmin_len)
  have hantichain :
      ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ < K) (ht₂ : t₂ < K) {p : Player} (hp_ne : p ≠ i),
        w_br t₁ ∈ (σ_fr p).1.support → w_br t₂ ∈ (σ_fr p).1.support →
        w_br t₁ = w_br t₂ := by
    intro t₁ t₂ ht₁ ht₂ p hp_ne hp₁ hp₂
    rcases isPath_dichotomy_dropUntil_lca (σ_fr p).2 hp₁ hp₂ with h12 | h21
    · exact (hantichain_dir ht₁ ht₂ hp_ne hp₁ h12).symm
    · exact hantichain_dir ht₂ ht₁ hp_ne hp₂ h21
  have hdom_Scand :
      ∀ t < K, ∀ y ∈ (σ_fr (q t)).1.support,
        (∀ hy : y ∈ (σ_fr (q t)).1.support,
          G.walkSharedPay σ_fr (((σ_fr (q t)).1).takeUntil y hy) ≤ (1 / 32 : ℝ) * C₀) →
        ∀ hy : y ∈ (σ_fr (q t)).1.support,
          w_br t ∈ (((σ_fr (q t)).1).dropUntil y hy).support := by
    intro t ht y _ hy_pay hy
    have hy_Cand : y ∈ Cand t :=
      mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨t, mem_range.mpr ht,
          mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hy_pay⟩⟩,
          List.mem_toFinset.mpr hy⟩
    rcases isPath_dichotomy_dropUntil_lca (σ_fr (q t)).2 hy (hw_br_sup t ht) with hok | hrev
    · exact hok
    · have hmin_len := (hw_br_spec t ht).2 y hy_Cand
      dsimp only [dropLen] at hmin_len
      rw [dite_eq_left_of_eq_true (eq_true (hw_br_sup t ht)),
        dite_eq_left_of_eq_true (eq_true hy)] at hmin_len
      have ⟨hlen_le, heq_fn⟩ :=
        isPath_dropUntil_length_le_and_eq_lca (σ_fr (q t)).2 (hw_br_sup t ht) hrev hy
      have hy_eq : y = w_br t := heq_fn (Nat.le_antisymm hlen_le hmin_len)
      subst hy_eq
      exact Walk.start_mem_support _
  let P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t) := fun t ↦
    if ht : t < K then ((σ_fr (q t)).1).takeUntil (w_br t) (hw_br_sup t ht)
    else by
      have heq : w_br t = G.src (q t) := dite_eq_right_of_eq_false (eq_false ht)
      exact heq ▸ Walk.nil
  let E_br_suf : ℕ → Finset (Sym2 V) := fun t ↦
    if ht : t < K then (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)).edges.toFinset
    else ∅
  have hPbr_sub :
      ∀ t < K, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr (q t)) := by
    intro t ht e he
    dsimp only [P_br_pre] at he
    rw [dite_eq_left_of_eq_true (eq_true ht)] at he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr (q t)).1 (hw_br_sup t ht), Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hqt_decomp :
      ∀ t < K, G.pathEdgeFinset (σ_fr (q t)) ⊆ (P_br_pre t).edges.toFinset ∪ E_br_suf t := by
    intro t ht e he
    dsimp only [P_br_pre, E_br_suf]
    rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht)]
    have hedg := (G.mem_pathEdgeFinset (σ_fr (q t)) e).mp he
    rw [← Walk.take_spec (σ_fr (q t)).1 (hw_br_sup t ht), Walk.edges_append, List.mem_append] at hedg
    rcases hedg with h1 | h2
    · exact mem_union_left _ (List.mem_toFinset.mpr h1)
    · exact mem_union_right _ (List.mem_toFinset.mpr h2)
  have htake_wb_pay :
      ∀ (t : ℕ) (ht : t < K),
        G.walkSharedPay σ_fr (((σ_fr (q t)).1).takeUntil (w_br t) (hw_br_sup t ht)) ≤
          (1 / 8 : ℝ) * C₀ := by
    intro t ht
    rcases mem_biUnion.mp (hw_br_Pool t ht) with ⟨s, hs_r, hwb_Scand_s⟩
    have hs : s < K := mem_range.mp hs_r
    rcases mem_filter.mp hwb_Scand_s with ⟨hwb_sup_s_fin, hwb_pay_s⟩
    have hwb_sup_s : w_br t ∈ (σ_fr (q s)).1.support := List.mem_toFinset.mp hwb_sup_s_fin
    have hps_le : G.walkSharedPay σ_fr (((σ_fr (q s)).1).takeUntil (w_br t) hwb_sup_s) ≤
        (1 / 32 : ℝ) * C₀ :=
      hwb_pay_s hwb_sup_s
    have hdrop_pay_eq :
        G.walkSharedPay σ_fr (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)) =
          G.walkSharedPay σ_fr (((σ_fr (q s)).1).dropUntil (w_br t) hwb_sup_s) :=
      (G.isBaseFrozenLocalMin_shared_vertex_suffix_eq hmin_fr
        (hq_ne_i t ht) (hq_ne_i s hs)
        ((hmulticast (q t)).trans (hmulticast (q s)).symm)
        (hw_br_sup t ht) hwb_sup_s).1
    have hpt_split := G.playerCost_eq_takeUntil_add_dropUntil σ_fr (q t) (hw_br_sup t ht)
    have hps_split := G.playerCost_eq_takeUntil_add_dropUntil σ_fr (q s) hwb_sup_s
    have hgap_ts := (abs_le.mp (hanchor_gap ht hs)).2
    linarith
  have hPbr_pay :
      ∀ t < K,
        (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
          (1 / 8 : ℝ) * C₀ := by
    intro t ht
    change G.walkSharedPay σ_fr (P_br_pre t) ≤ (1 / 8 : ℝ) * C₀
    dsimp only [P_br_pre]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact htake_wb_pay t ht
  let D : ℕ → Finset Player := fun t ↦
    if ht : t < K then
      {q t} ∪ univ.filter fun p : Player ↦
        p ≠ i ∧ (∀ s < K, q s ≠ p) ∧
        w_br t ∈ (σ_fr p).1.support ∧ (∀ s < t, w_br s ≠ w_br t)
    else ∅
  have hqt_mem_D : ∀ t < K, q t ∈ D t := by
    intro t ht
    dsimp only [D]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact mem_union_left _ (mem_singleton_self _)
  have hi_not_D : ∀ t < K, i ∉ D t := by
    intro t ht hmem
    dsimp only [D] at hmem; rw [dite_eq_left_of_eq_true (eq_true ht)] at hmem
    rcases mem_union.mp hmem with hsing | hfilt
    · exact hq_ne_i t ht (mem_singleton.mp hsing).symm
    · exact (mem_filter.mp hfilt).2.1 rfl
  have hD_ne_i : ∀ t < K, ∀ p ∈ D t, p ≠ i :=
    fun t ht p hp hpi ↦ hi_not_D t ht (hpi ▸ hp)
  have hD_vis_wb : ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
      w_br t ∈ (σ_fr p).1.support := by
    intro t ht p hp
    dsimp only [D] at hp; rw [dite_eq_left_of_eq_true (eq_true ht)] at hp
    rcases mem_union.mp hp with hsing | hfilt
    · rw [mem_singleton.mp hsing]; exact hw_br_sup t ht
    · exact (mem_filter.mp hfilt).2.2.2.1
  have hD_disj :
      ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂) := by
    intro t₁ t₂ ht₁ ht₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 : p ∈ {q t₁} ∪ univ.filter (fun p' : Player ↦
        p' ≠ i ∧ (∀ s < K, q s ≠ p') ∧
        w_br t₁ ∈ (σ_fr p').1.support ∧ (∀ s < t₁, w_br s ≠ w_br t₁)) := by
      dsimp only [D] at hp₁; rwa [dite_eq_left_of_eq_true (eq_true ht₁)] at hp₁
    have h2 : p ∈ {q t₂} ∪ univ.filter (fun p' : Player ↦
        p' ≠ i ∧ (∀ s < K, q s ≠ p') ∧
        w_br t₂ ∈ (σ_fr p').1.support ∧ (∀ s < t₂, w_br s ≠ w_br t₂)) := by
      dsimp only [D] at hp₂; rwa [dite_eq_left_of_eq_true (eq_true ht₂)] at hp₂
    rcases mem_union.mp h1 with hs₁ | hf₁
    · have hp_eq1 : p = q t₁ := mem_singleton.mp hs₁
      rcases mem_union.mp h2 with hs₂ | hf₂
      · exact hne (hq_inj ht₁ ht₂ (hp_eq1.symm.trans (mem_singleton.mp hs₂)))
      · exact (mem_filter.mp hf₂).2.2.1 t₁ ht₁ hp_eq1.symm
    · rcases mem_union.mp h2 with hs₂ | hf₂
      · exact (mem_filter.mp hf₁).2.2.1 t₂ ht₂ (mem_singleton.mp hs₂).symm
      · rcases (mem_filter.mp hf₁).2 with ⟨hp_ne, _, hvis₁, hmin₁⟩
        rcases (mem_filter.mp hf₂).2 with ⟨_, _, hvis₂, hmin₂⟩
        have hwb_eq : w_br t₁ = w_br t₂ := hantichain ht₁ ht₂ hp_ne hvis₁ hvis₂
        rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
        · exact hmin₂ t₁ hlt hwb_eq
        · exact hne heq
        · exact hmin₁ t₂ hgt hwb_eq.symm
  have hD_cover :
      ∀ t < K, ∀ p : Player, p ≠ i → w_br t ∈ (σ_fr p).1.support →
        ∃ s < K, p ∈ D s := by
    intro t ht p hp_ne hp_vis
    by_cases hanc : ∃ s < K, q s = p
    · rcases hanc with ⟨s, hs, rfl⟩
      exact ⟨s, hs, hqt_mem_D s hs⟩
    · push Not at hanc
      let S_eq : Finset ℕ := (range K).filter fun s ↦ w_br s = w_br t
      have hSeq_ne : S_eq.Nonempty := ⟨t, mem_filter.mpr ⟨mem_range.mpr ht, rfl⟩⟩
      let s₀ := S_eq.min' hSeq_ne
      have hs0_mem : s₀ ∈ S_eq := min'_mem S_eq hSeq_ne
      have hs0_lt : s₀ < K := mem_range.mp (mem_filter.mp hs0_mem).1
      have hwb_s0 : w_br s₀ = w_br t := (mem_filter.mp hs0_mem).2
      refine ⟨s₀, hs0_lt, ?_⟩
      dsimp only [D]; rw [dite_eq_left_of_eq_true (eq_true hs0_lt)]
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ p, hp_ne, hanc, hwb_s0 ▸ hp_vis, ?_⟩)
      intro s hs_lt hwb_eq
      have hs_mem : s ∈ S_eq :=
        mem_filter.mpr ⟨mem_range.mpr (lt_trans hs_lt hs0_lt), hwb_eq.trans hwb_s0⟩
      exact not_lt_of_ge (min'_le S_eq s hs_mem) hs_lt
  let P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t) :=
    fun t ht p hp ↦ ((σ_fr p).1).takeUntil (w_br t) (hD_vis_wb t ht p hp)
  have hPin_sub :
      ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p) := by
    intro t ht p hp e he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr p).1 (hD_vis_wb t ht p hp), Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hD_drop_eq :
      ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        (((σ_fr p).1).dropUntil (w_br t) (hD_vis_wb t ht p hp)).edges.toFinset = E_br_suf t := by
    intro t ht p hp
    dsimp only [E_br_suf]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hdrop :=
      G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
        (hD_ne_i t ht p hp) (hq_ne_i t ht) (hD_vis_wb t ht p hp) (hw_br_sup t ht)
    rw [hdrop, G.castDstWalk_edges]
  have hsuf_sub_D :
      ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
        E_br_suf t ⊆ G.pathEdgeFinset (σ_fr p) := by
    intro t ht p hp e he
    rw [← hD_drop_eq t ht p hp] at he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr p).1 (hD_vis_wb t ht p hp), Walk.edges_append]
    exact List.mem_append_right _ (List.mem_toFinset.mp he)
  have hPin_disj :
      ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t) := by
    intro t ht p hp
    rw [← hD_drop_eq t ht p hp]
    exact isPath_takeUntil_disjoint_dropUntil_lca (σ_fr p).2 (hD_vis_wb t ht p hp)
  let e_root : ℕ → Sym2 V := fun t ↦
    if ht : t < K then
      match (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)).edges with
      | [] => s(w_br t, r)
      | e :: _ => e
    else s(r, r)
  have heroot_spec : ∀ t < K, e_root t ∈ E_br_suf t ∧ w_br t ∈ e_root t := by
    intro t ht
    dsimp only [e_root, E_br_suf]
    rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht)]
    have hne_dst : w_br t ≠ G.dst (q t) := by
      rw [hmulticast (q t)]; exact hw_br_ne_r t ht
    obtain ⟨e₀, rest₀, hedg_eq, hwb_e0⟩ :=
      walk_non_nil_first_edge_lca hne_dst (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht))
    rw [hedg_eq]
    exact ⟨List.mem_toFinset.mpr List.mem_cons_self, hwb_e0⟩
  have heroot_users :
      ∀ t < K, ∀ p : Player, p ≠ i → e_root t ∈ G.pathEdgeFinset (σ_fr p) →
        ∃ s < K, p ∈ D s := by
    intro t ht p hp_ne hep
    have hedg : e_root t ∈ (σ_fr p).1.edges := (G.mem_pathEdgeFinset (σ_fr p) _).mp hep
    have hvis : w_br t ∈ (σ_fr p).1.support :=
      mem_support_of_mem_sym2_of_mem_edges_lca (σ_fr p).1 hedg (heroot_spec t ht).2
    exact hD_cover t ht p hp_ne hvis
  have heroot_not_Pin :
      ∀ t < K, ∀ (s : ℕ) (hs : s < K) (p : Player) (hp : p ∈ D s),
        e_root t ∉ (P_in s hs p hp).edges.toFinset := by
    intro t ht s hs p hp hmem_in
    have hedg_in : e_root t ∈ (((σ_fr p).1).takeUntil (w_br s) (hD_vis_wb s hs p hp)).edges :=
      List.mem_toFinset.mp hmem_in
    have hvis_t_tk :
        w_br t ∈ (((σ_fr p).1).takeUntil (w_br s) (hD_vis_wb s hs p hp)).support :=
      mem_support_of_mem_sym2_of_mem_edges_lca _ hedg_in (heroot_spec t ht).2
    have hvis_t : w_br t ∈ (σ_fr p).1.support :=
      Walk.support_takeUntil_subset_support (σ_fr p).1 (hD_vis_wb s hs p hp) hvis_t_tk
    have hwb_eq : w_br t = w_br s :=
      hantichain ht hs (hD_ne_i s hs p hp) hvis_t (hD_vis_wb s hs p hp)
    have heroot_in_suf_s : e_root t ∈ E_br_suf s := by
      have hwb_t_in_qs : w_br t ∈ (σ_fr (q s)).1.support := hwb_eq.symm ▸ hw_br_sup s hs
      have hdrop_ts :=
        G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
          (hq_ne_i s hs) (hq_ne_i t ht) hwb_t_in_qs (hw_br_sup t ht)
      dsimp only [E_br_suf]; rw [dite_eq_left_of_eq_true (eq_true hs)]
      have hmem_t :
          e_root t ∈ (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)).edges.toFinset := by
        have hm := (heroot_spec t ht).1
        dsimp only [E_br_suf] at hm
        rwa [dite_eq_left_of_eq_true (eq_true ht)] at hm
      have hcast_eq :
          (((σ_fr (q s)).1).dropUntil (w_br s) (hw_br_sup s hs)).edges =
            (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)).edges := by
        rw [dropUntil_edges_congr_vertex_lca (σ_fr (q s)).1 hwb_eq.symm (hw_br_sup s hs) hwb_t_in_qs,
            hdrop_ts, G.castDstWalk_edges]
      rwa [hcast_eq]
    exact Finset.disjoint_left.mp (hPin_disj s hs p hp) hmem_in heroot_in_suf_s
  have heroot_not_Pbr :
      ∀ t < K, ∀ s < K, e_root t ∉ (P_br_pre s).edges.toFinset := by
    intro t ht s hs
    have hP_eq : (P_br_pre s).edges.toFinset =
        (P_in s hs (q s) (hqt_mem_D s hs)).edges.toFinset := by
      dsimp only [P_br_pre, P_in]; rw [dite_eq_left_of_eq_true (eq_true hs)]
    rw [hP_eq]
    exact heroot_not_Pin t ht s hs (q s) (hqt_mem_D s hs)
  let Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h)
    | 0 =>
      if hj : 1 ≤ j₀ then
        G.castBothWalk_lca rfl
          (show G.src (a (((j₀ - 1) + 1) % n)) = G.tourChainVertex i q_L 0 from
            congrArg (fun x ↦ G.src (a (x % n))) (by omega : (j₀ - 1) + 1 = j₀))
          (Q_step (j₀ - 1))
      else
        G.castBothWalk_lca rfl
          (show G.tourChainVertex i q_L 1 = G.tourChainVertex i q_L 0 from
            congrArg (fun x ↦ G.src (a (x % n))) (by omega : j₀ - 1 - 0 = j₀))
          Walk.nil
    | h' + 1 =>
      if hj : h' + 1 < j₀ then
        G.castBothWalk_lca rfl
          (show G.src (a (((j₀ - 1 - (h' + 1)) + 1) % n)) = G.tourChainVertex i q_L (h' + 1) from
            congrArg (fun x ↦ G.src (a (x % n)))
              (by omega : (j₀ - 1 - (h' + 1)) + 1 = j₀ - 1 - h'))
          (Q_step (j₀ - 1 - (h' + 1)))
      else
        G.castBothWalk_lca rfl
          (show G.tourChainVertex i q_L (h' + 2) = G.tourChainVertex i q_L (h' + 1) from
            congrArg (fun x ↦ G.src (a (x % n)))
              (by omega : j₀ - 1 - (h' + 1) = j₀ - 1 - h'))
          Walk.nil
  let Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h)
    | 0 => (Q_step j₀).reverse
    | h' + 1 => (Q_step (j₀ + (h' + 1))).reverse
  have hQL_edges :
      ∀ h < K_L, (Q_L h).edges.toFinset = (Q_step (j₀ - 1 - h)).edges.toFinset := by
    intro h hh
    cases h with
    | zero =>
      have hj : 1 ≤ j₀ := by omega
      dsimp only [Q_L]
      rw [dite_eq_left_of_eq_true (eq_true hj), Nat.sub_zero]; erw [G.castBothWalk_edges_lca]; rfl
    | succ h' =>
      have hj : h' + 1 < j₀ := by omega
      dsimp only [Q_L]
      rw [dite_eq_left_of_eq_true (eq_true hj)]; erw [G.castBothWalk_edges_lca]; rfl
  have hQR_edges :
      ∀ h < K_R, (Q_R h).edges.toFinset = (Q_step (j₀ + h)).edges.toFinset := by
    intro h _
    have hrev_fs : ∀ {x y : V} (P : G.graph.Walk x y),
        P.reverse.edges.toFinset = P.edges.toFinset := by
      intro x y P; ext e; simp [Walk.edges_reverse]
    cases h with
    | zero => exact hrev_fs (Q_step j₀)
    | succ h' => exact hrev_fs (Q_step (j₀ + (h' + 1)))
  have hQL_cost :
      ∀ h < K_L, G.walkEdgeCost (Q_L h) = G.walkEdgeCost (Q_step (j₀ - 1 - h)) := by
    intro h hh; unfold walkEdgeCost; rw [hQL_edges h hh]
  have hQR_cost :
      ∀ h < K_R, G.walkEdgeCost (Q_R h) = G.walkEdgeCost (Q_step (j₀ + h)) := by
    intro h hh; unfold walkEdgeCost; rw [hQR_edges h hh]
  have hdst_all : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i :=
    fun _ _ p _ ↦ (hmulticast p).trans (hmulticast i).symm
  let τ_abs := G.lcaTwoWingAbsorbProfile σ_fr (σ_fr i).1
    K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
  let M : ℕ := ∑ t ∈ range K, (D t).card
  have hKL_sum : K_L ≤ ∑ t ∈ range K_L, (D t).card := by
    calc K_L
        = ∑ _t ∈ range K_L, 1 := by simp
      _ ≤ ∑ t ∈ range K_L, (D t).card :=
          sum_le_sum fun t ht ↦
            card_pos.mpr ⟨q t, hqt_mem_D t (lt_of_lt_of_le (mem_range.mp ht) (Nat.le_add_right _ _))⟩
  have hKR_sum : K_R ≤ ∑ u ∈ range K_R, (D (K_L + u)).card := by
    calc K_R
        = ∑ _u ∈ range K_R, 1 := by simp
      _ ≤ ∑ u ∈ range K_R, (D (K_L + u)).card :=
          sum_le_sum fun u hu ↦
            card_pos.mpr ⟨q (K_L + u), hqt_mem_D (K_L + u) (by have := mem_range.mp hu; omega)⟩
  have hM_split :
      M = (∑ t ∈ range K_L, (D t).card) + ∑ u ∈ range K_R, (D (K_L + u)).card := by
    dsimp only [M, K]
    exact sum_range_add (fun t ↦ (D t).card) K_L K_R
  have hK_le_M : K ≤ M := by
    rw [hM_split]
    exact Nat.add_le_add hKL_sum hKR_sum
  have hM_ge_1 : 1 ≤ M := le_trans hK1 hK_le_M
  have hσ_fr_i_edges : (σ_fr i).1.edges.toFinset = G.pathEdgeFinset (σ_fr i) := by
    ext e; simp [ShapleyNetworkGame.pathEdgeFinset]
  have hτ_supp :
      ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
        e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i) := by
    have hQL_safe :
        ∀ h < K_L, ∀ e ∈ (Q_L h).edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
      intro h hh e he
      have hm := List.mem_toFinset.mp ((hQL_edges h hh) ▸ List.mem_toFinset.mpr he)
      exact Or.inr (hQ_base (j₀ - 1 - h) (by omega) e hm)
    have hQR_safe :
        ∀ h < K_R, ∀ e ∈ (Q_R h).edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
      intro h hh e he
      have hm := List.mem_toFinset.mp ((hQR_edges h hh) ▸ List.mem_toFinset.mpr he)
      exact Or.inr (hQ_base (j₀ + h) (by omega) e hm)
    have hconf := G.eoptConfined_lcaTwoWingAbsorbProfile E_base σ_fr (σ_fr i).1
      K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
      (by rw [hσ_fr_i_edges]) hPbr_sub hPin_sub hQL_safe hQR_safe
    intro p e he
    rcases hconf p e he with ⟨q', hq'⟩ | hbase
    · by_cases hq'i : q' = i
      · subst hq'i; rw [hfr_i] at hq'; exact Or.inr hq'
      · exact Or.inl (hother_base q' hq'i e hq')
    · exact Or.inl hbase
  have habs := G.rosenthalPotential_lcaTwoWingAbsorb_sub_le σ_fr E_ext hExt_sub_fr hExt_load1
    K_L K_R q_L q_R Q_L Q_R w_br P_br_pre E_br_suf D hdst_all P_in hD_disj hi_not_D
    hPbr_sub hqt_decomp hPin_sub hsuf_sub_D hPin_disj
  have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
    Nat.cast_sum (range K) (fun t ↦ (D t).card)
  have hM_split_cast :
      (M : ℝ) =
        ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) +
          ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) := by
    exact_mod_cast hM_split
  have hterm_ear :
      -((M : ℝ) + 1 - harmonicSum (M + 1)) * C₀ ≤ -(1 / 2 : ℝ) * (M : ℝ) * C₀ := by
    have hhalf := harmonicSum_succ_sub_one_le_half M
    have hcoef : -((M : ℝ) + 1 - harmonicSum (M + 1)) ≤ -(1 / 2 : ℝ) * (M : ℝ) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcoef (le_of_lt hC0_pos)
    linarith
  have hterm_gap :
      (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ_fr i - G.playerCost σ_fr (q t))) ≤
        (M : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    calc (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ_fr i - G.playerCost σ_fr (q t)))
        ≤ ∑ t ∈ range K, ((D t).card : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
          refine sum_le_sum fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left (hhom_i t (mem_range.mp ht)) (Nat.cast_nonneg _)
      _ = (M : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
          rw [← sum_mul, ← hM_cast]
  have hterm_rev :
      (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) ≤
        (M : ℝ) * ((1 / 4 : ℝ) * C₀) := by
    calc (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)))
        ≤ ∑ t ∈ range K, ((D t).card : ℝ) * ((1 / 4 : ℝ) * C₀) := by
          refine sum_le_sum fun t ht ↦ ?_
          have h1 := hPbr_pay t (mem_range.mp ht)
          have h2 : (0 : ℝ) ≤ ((D t).card : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = (M : ℝ) * ((1 / 4 : ℝ) * C₀) := by
          rw [← sum_mul, ← hM_cast]
  have hterm_QL :
      (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) ≤
        ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) :=
    indexedWing_connector_cost_le_lca m c_step hc_nn hc_one (by omega) hval_L
      (fun h ↦ j₀ - 1 - h)
      (fun h hh ↦ mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun h₁ h₂ hh₁ hh₂ heq ↦ by omega)
      D hKL_sum
      (fun h ↦ G.walkEdgeCost (Q_L h))
      (fun h _ ↦ G.walkEdgeCost_nonneg _)
      (fun h hh ↦ by rw [hQL_cost h hh]; exact hQ_cost (j₀ - 1 - h) (by omega))
  have hterm_QR :
      (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) ≤
        ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) :=
    indexedWing_connector_cost_le_lca m c_step hc_nn hc_one hjKR_le hval_R
      (fun h ↦ j₀ + h)
      (fun h hh ↦ mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun h₁ h₂ _ _ heq ↦ by omega)
      (fun u ↦ D (K_L + u)) hKR_sum
      (fun h ↦ G.walkEdgeCost (Q_R h))
      (fun h _ ↦ G.walkEdgeCost_nonneg _)
      (fun h hh ↦ by rw [hQR_cost h hh]; exact hQ_cost (j₀ + h) (by omega))
  have hterm_Q_both :
      (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) ≤
        (M : ℝ) * ((256 : ℝ) ^ α / 32) := by
    rw [hM_split_cast, add_mul]
    exact add_le_add hterm_QL hterm_QR
  have hdrop_act :
      G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
        -(11 / 64 : ℝ) * (M : ℝ) * C₀ := by
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge_1
    have hpow_le_ext : (M : ℝ) * (256 : ℝ) ^ α ≤ (M : ℝ) * C₀ :=
      mul_le_mul_of_nonneg_left hExt_cls (le_of_lt hM_pos_r)
    have hMC_pos : 0 < (M : ℝ) * C₀ := mul_pos hM_pos_r hC0_pos
    change G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr ≤
      -((M : ℝ) + 1 - harmonicSum (M + 1)) * C₀ +
        (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ_fr i - G.playerCost σ_fr (q t))) +
        (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) +
        (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) at habs
    linarith [habs, hpot_fr_le, hterm_ear, hterm_gap, hterm_rev, hterm_Q_both,
      hpow_le_ext, hMC_pos]
  have hvis_wb_le_M :
      ∀ t < K, (univ.filter fun p : Player ↦ p ≠ i ∧ w_br t ∈ (σ_fr p).1.support).card ≤ M := by
    intro t ht
    have hsub_bi :
        (univ.filter fun p : Player ↦ p ≠ i ∧ w_br t ∈ (σ_fr p).1.support) ⊆
          (range K).biUnion D := by
      intro p hp
      rcases (mem_filter.mp hp).2 with ⟨hp_ne, hp_vis⟩
      obtain ⟨s, hs, hps⟩ := hD_cover t ht p hp_ne hp_vis
      exact mem_biUnion.mpr ⟨s, mem_range.mpr hs, hps⟩
    have hpw : ((range K : Finset ℕ) : Set ℕ).PairwiseDisjoint D :=
      fun s₁ hs₁ s₂ hs₂ hne ↦ hD_disj (mem_range.mp hs₁) (mem_range.mp hs₂) hne
    calc (univ.filter fun p : Player ↦ p ≠ i ∧ w_br t ∈ (σ_fr p).1.support).card
        ≤ ((range K).biUnion D).card := card_le_card hsub_bi
      _ = M := card_biUnion hpw
  have hroot_zero :
      ∀ t < K,
        (∀ s < m, e_root t ∉ (Q_step s).edges.toFinset) →
        e_root t ∉ G.pathEdgeFinset (σ_act i) →
        G.edgeLoad τ_abs (e_root t) = 0 := by
    intro t ht hnot_Q hnot_act
    refine G.lcaTwoWingAbsorb_edgeLoad_eq_zero σ_fr (σ_fr i).1 K_L K_R q_L q_R Q_L Q_R
      w_br P_br_pre D hdst_all P_in ?_ ?_ ?_ ?_ ?_
    · intro p hep
      by_cases hpi : p = i
      · subst hpi; rw [hfr_i] at hep; exact False.elim (hnot_act hep)
      · exact heroot_users t ht p hpi hep
    · intro s hs p hp hlca
      rcases G.lcaBridgeWalk_edges_subset (P_in s hs p hp) (P_br_pre s) (e_root t)
          (List.mem_toFinset.mp hlca) with h1 | h2
      · exact heroot_not_Pin t ht s hs p hp (List.mem_toFinset.mpr h1)
      · exact heroot_not_Pbr t ht s hs (List.mem_toFinset.mpr h2)
    · intro h hh; rw [hQL_edges h hh]; exact hnot_Q (j₀ - 1 - h) (by omega)
    · intro h hh; rw [hQR_edges h hh]; exact hnot_Q (j₀ + h) (by omega)
    · rw [hσ_fr_i_edges, hfr_i]; exact hnot_act
  have hwb_reach_of_prefix_edge :
      ∀ {t : ℕ} (ht : t < K) (hw : w_br t ∈ (σ_fr (q t)).1.support)
        {e : Sym2 V} (he_tk : e ∈ (((σ_fr (q t)).1).takeUntil (w_br t) hw).edges)
        {p₀ : Player} (hp₀_ne : p₀ ≠ i) (hep₀ : e ∈ G.pathEdgeFinset (σ_fr p₀)),
        w_br t ∈ (σ_fr p₀).1.support := by
    intro t ht hw e he_tk p₀ hp₀_ne hep₀
    let P_qt := (σ_fr (q t)).1
    let tk := P_qt.takeUntil (w_br t) hw
    induction e using Sym2.ind with
    | _ a b =>
      have ha_tk : a ∈ tk.support := Walk.fst_mem_support_of_mem_edges tk he_tk
      have ha_qt : a ∈ P_qt.support := Walk.support_takeUntil_subset_support P_qt hw ha_tk
      have ha_p₀ : a ∈ (σ_fr p₀).1.support :=
        Walk.fst_mem_support_of_mem_edges (σ_fr p₀).1 ((G.mem_pathEdgeFinset _ _).mp hep₀)
      have hPqt_eq :
          P_qt = (tk.takeUntil a ha_tk).append ((tk.dropUntil a ha_tk).append (P_qt.dropUntil (w_br t) hw)) := by
        calc P_qt
            = tk.append (P_qt.dropUntil (w_br t) hw) := (Walk.take_spec P_qt hw).symm
          _ = ((tk.takeUntil a ha_tk).append (tk.dropUntil a ha_tk)).append
                (P_qt.dropUntil (w_br t) hw) := by rw [Walk.take_spec tk ha_tk]
          _ = (tk.takeUntil a ha_tk).append
                ((tk.dropUntil a ha_tk).append (P_qt.dropUntil (w_br t) hw)) := by
                rw [Walk.append_assoc]
      have hdu_a :
          P_qt.dropUntil a ha_qt = (tk.dropUntil a ha_tk).append (P_qt.dropUntil (w_br t) hw) :=
        isPath_dropUntil_eq_of_append_lca _ _ (hPqt_eq ▸ (σ_fr (q t)).2) hPqt_eq ha_qt
      have hwb_in_du_qt : w_br t ∈ (P_qt.dropUntil a ha_qt).support := by
        rw [hdu_a, Walk.support_append, List.mem_append]
        exact Or.inl (Walk.end_mem_support _)
      have hdrop_p0 :=
        G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
          hp₀_ne (hq_ne_i t ht) ha_p₀ ha_qt
      have hwb_in_du_p0 : w_br t ∈ (((σ_fr p₀).1).dropUntil a ha_p₀).support := by
        have h1 :
            w_br t ∈
              (G.castDstWalk ((hmulticast (q t)).trans (hmulticast p₀).symm)
                (P_qt.dropUntil a ha_qt)).support := by
          rwa [G.castDstWalk_support_lca]
        rwa [← hdrop_p0] at h1
      exact Walk.support_dropUntil_subset_support (σ_fr p₀).1 ha_p₀ hwb_in_du_p0
  have hprefix_zero :
      ∀ (t : ℕ) (_ : t < K) (hw : w_br t ∈ (σ_fr (q t)).1.support) (e : Sym2 V),
        e ∈ (((σ_fr (q t)).1).takeUntil (w_br t) hw).edges.toFinset →
        (∀ p : Player, p ≠ i → w_br t ∈ (σ_fr p).1.support → e ∈ G.pathEdgeFinset (σ_fr p)) →
        (∀ s < m, e ∉ (Q_step s).edges.toFinset) →
        e ∉ G.pathEdgeFinset (σ_act i) →
        G.edgeLoad τ_abs e = 0 := by
    intro t ht hw e he_tk_fs hsame hnot_Q hnot_act
    have he_tk : e ∈ (((σ_fr (q t)).1).takeUntil (w_br t) hw).edges :=
      List.mem_toFinset.mp he_tk_fs
    have he_not_du_qt : e ∉ (((σ_fr (q t)).1).dropUntil (w_br t) hw).edges := fun hdu ↦
      Finset.disjoint_left.mp (isPath_takeUntil_disjoint_dropUntil_lca (σ_fr (q t)).2 hw)
        he_tk_fs (List.mem_toFinset.mpr hdu)
    refine G.lcaTwoWingAbsorb_edgeLoad_eq_zero σ_fr (σ_fr i).1 K_L K_R q_L q_R Q_L Q_R
      w_br P_br_pre D hdst_all P_in ?_ ?_ ?_ ?_ ?_
    · intro p hep
      by_cases hpi : p = i
      · subst hpi; rw [hfr_i] at hep; exact False.elim (hnot_act hep)
      · exact hD_cover t ht p hpi (hwb_reach_of_prefix_edge ht hw he_tk hpi hep)
    · intro s hs p hp hlca
      have hwb_eq : w_br t = w_br s := by
        rcases G.lcaBridgeWalk_edges_subset (P_in s hs p hp) (P_br_pre s) e
            (List.mem_toFinset.mp hlca) with h1 | h2
        · have hep : e ∈ G.pathEdgeFinset (σ_fr p) := hPin_sub s hs p hp (List.mem_toFinset.mpr h1)
          exact hantichain ht hs (hD_ne_i s hs p hp)
            (hwb_reach_of_prefix_edge ht hw he_tk (hD_ne_i s hs p hp) hep)
            (hD_vis_wb s hs p hp)
        · have heqs : e ∈ G.pathEdgeFinset (σ_fr (q s)) := hPbr_sub s hs (List.mem_toFinset.mpr h2)
          exact hantichain ht hs (hq_ne_i s hs)
            (hwb_reach_of_prefix_edge ht hw he_tk (hq_ne_i s hs) heqs)
            (hw_br_sup s hs)
      have hp_vis_t : w_br t ∈ (σ_fr p).1.support := hwb_eq.symm ▸ hD_vis_wb s hs p hp
      have hqs_vis_t : w_br t ∈ (σ_fr (q s)).1.support := hwb_eq.symm ▸ hw_br_sup s hs
      have hep_all : e ∈ (σ_fr p).1.edges :=
        (G.mem_pathEdgeFinset _ _).mp (hsame p (hD_ne_i s hs p hp) hp_vis_t)
      have heqs_all : e ∈ (σ_fr (q s)).1.edges :=
        (G.mem_pathEdgeFinset _ _).mp (hsame (q s) (hq_ne_i s hs) hqs_vis_t)
      have he_not_du_p : e ∉ (((σ_fr p).1).dropUntil (w_br s) (hD_vis_wb s hs p hp)).edges := by
        have hdrop_p :=
          G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
            (hD_ne_i s hs p hp) (hq_ne_i t ht) hp_vis_t hw
        rw [dropUntil_edges_congr_vertex_lca (σ_fr p).1 hwb_eq.symm (hD_vis_wb s hs p hp) hp_vis_t,
            hdrop_p, G.castDstWalk_edges]
        exact he_not_du_qt
      have he_not_du_qs : e ∉ (((σ_fr (q s)).1).dropUntil (w_br s) (hw_br_sup s hs)).edges := by
        have hdrop_qs :=
          G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
            (hq_ne_i s hs) (hq_ne_i t ht) hqs_vis_t hw
        rw [dropUntil_edges_congr_vertex_lca (σ_fr (q s)).1 hwb_eq.symm (hw_br_sup s hs) hqs_vis_t,
            hdrop_qs, G.castDstWalk_edges]
        exact he_not_du_qt
      have he_Pin : e ∈ (P_in s hs p hp).edges := by
        have hsp : e ∈ ((P_in s hs p hp).append
            (((σ_fr p).1).dropUntil (w_br s) (hD_vis_wb s hs p hp))).edges := by
          dsimp only [P_in]
          rwa [Walk.take_spec (σ_fr p).1 (hD_vis_wb s hs p hp)]
        rw [Walk.edges_append, List.mem_append] at hsp
        exact hsp.resolve_right he_not_du_p
      have hPbr_eq : P_br_pre s = ((σ_fr (q s)).1).takeUntil (w_br s) (hw_br_sup s hs) := by
        dsimp only [P_br_pre]; rw [dite_eq_left_of_eq_true (eq_true hs)]
      have he_Pbr : e ∈ (P_br_pre s).edges := by
        rw [hPbr_eq]
        have hsp : e ∈ ((((σ_fr (q s)).1).takeUntil (w_br s) (hw_br_sup s hs)).append
            (((σ_fr (q s)).1).dropUntil (w_br s) (hw_br_sup s hs))).edges := by
          rwa [Walk.take_spec (σ_fr (q s)).1 (hw_br_sup s hs)]
        rw [Walk.edges_append, List.mem_append] at hsp
        exact hsp.resolve_right he_not_du_qs
      have hPbr_path : (P_br_pre s).IsPath := by
        rw [hPbr_eq]; exact (σ_fr (q s)).2.takeUntil (hw_br_sup s hs)
      have hsuf_eq :
          ∀ v (hv₁ : v ∈ (P_in s hs p hp).support) (hv₂ : v ∈ (P_br_pre s).support),
            ((P_in s hs p hp).dropUntil v hv₁).edges = ((P_br_pre s).dropUntil v hv₂).edges := by
        intro v hv₁ hv₂
        have hv₂' : v ∈ (((σ_fr (q s)).1).takeUntil (w_br s) (hw_br_sup s hs)).support :=
          hPbr_eq ▸ hv₂
        have hwalk_eq :=
          G.isBaseFrozenLocalMin_takeUntil_shared_dropUntil_eq hpos hmulticast hmin_fr
            (hD_ne_i s hs p hp) (hq_ne_i s hs) (hD_vis_wb s hs p hp) (hw_br_sup s hs) hv₁ hv₂'
        have hcongr :
            ((P_br_pre s).dropUntil v hv₂).edges =
              ((((σ_fr (q s)).1).takeUntil (w_br s) (hw_br_sup s hs)).dropUntil v hv₂').edges := by
          have hfn :
              ∀ (Q₁ Q₂ : G.graph.Walk (G.src (q s)) (w_br s)) (hQ : Q₁ = Q₂)
                (h₁ : v ∈ Q₁.support) (h₂ : v ∈ Q₂.support),
                (Q₁.dropUntil v h₁).edges = (Q₂.dropUntil v h₂).edges := by
            intro Q₁ Q₂ hQ _ _; subst hQ; rfl
          exact hfn _ _ hPbr_eq hv₂ hv₂'
        rw [hcongr, ← hwalk_eq]
      exact G.not_mem_lcaBridgeWalk_of_mem_both (P_in s hs p hp) (P_br_pre s)
        hPbr_path hsuf_eq he_Pin he_Pbr (List.mem_toFinset.mp hlca)
    · intro h hh; rw [hQL_edges h hh]; exact hnot_Q (j₀ - 1 - h) (by omega)
    · intro h hh; rw [hQR_edges h hh]; exact hnot_Q (j₀ + h) (by omega)
    · rw [hσ_fr_i_edges, hfr_i]; exact hnot_act
  refine Or.inr ⟨σ_fr, τ_abs, w_br, e_root, M, hbc_fr, hmin_fr, hpot_fr_le, hK_le_M, hτ_supp,
    fun t ht ↦ ⟨hw_br_sup t ht, hw_br_ne_r t ht, (heroot_spec t ht).2, ?_, htake_wb_pay t ht⟩,
    hdom_Scand, hvis_wb_le_M, hroot_zero, hprefix_zero, hdrop_act⟩
  have hm := (heroot_spec t ht).1
  dsimp only [E_br_suf] at hm
  rwa [dite_eq_left_of_eq_true (eq_true ht)] at hm

end LCATrimmedFullPrefixTwoWingAbsorption

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
