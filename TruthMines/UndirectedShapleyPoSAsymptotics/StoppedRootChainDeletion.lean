/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.StoppedRootPrefixHelpers

/-!
# Earliest-Stop Outside-Visitor Partition & Heavy Same-Visitor Chain Edge Deletion

Given per-anchor heavy-chain-stopped roots `w_br t ∈ S_pool t` (`t < K`) at a base-frozen
arborescence `IsBaseFrozenLocalMin E_base i σ_fr`, assigns each outside player `p` to its earliest
hit `w_br (s_of p)` along `(σ_fr p).1` and proves that every heavy same-visitor chain
`W_chain : u₀ → v₀` (`u₀ ∈ S_pool t`, `walkExtSetCost E_opt W_chain ≥ (1 / 16) * C₀`) has an
internal stop `w_br s_max ∈ W_chain.support \ {v₀}` whose outgoing edge `e_del ∈ W_chain.edges`
drops to load `0` in `lcaTwoWingAbsorbProfile` (and satisfies `e_del ∉ E_opt` whenever
`walkSharedPay ≤ (1 / 32) * C₀` up to `v₀`).
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section StoppedRootChainDeletion

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

omit [Fintype V] in
private lemma takeUntil_edges_congr_vertex_srcd {H : SimpleGraph V}
    {a b x y : V} (p : H.Walk a b) (hxy : x = y) (hx : x ∈ p.support) (hy : y ∈ p.support) :
    (p.takeUntil x hx).edges = (p.takeUntil y hy).edges := by
  subst hxy; rfl

omit [Fintype V] [DecidableEq V] in
private lemma walk_non_nil_cons_srcd {H : SimpleGraph V}
    {a b : V} (W : H.Walk a b) (hne : a ≠ b) :
    ∃ (y : V) (hadj : H.Adj a y) (rest : H.Walk y b), W = Walk.cons hadj rest := by
  cases W with
  | nil => exact False.elim (hne rfl)
  | cons hadj rest => exact ⟨_, hadj, rest, rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma mem_tail_support_of_ne_start_srcd {H : SimpleGraph V}
    {a b x : V} (W : H.Walk a b) (hx : x ∈ W.support) (hne : x ≠ a) :
    x ∈ W.support.tail := by
  cases W with
  | nil => exact False.elim (hne (by simpa using hx))
  | cons _ _ =>
    rw [Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun h ↦ False.elim (hne h)) id

omit [Fintype V] [DecidableEq V] in
private lemma mem_support_of_mem_sym2_of_mem_edges_srcd {H : SimpleGraph V}
    {a b v : V} {e : Sym2 V} (p : H.Walk a b) (he : e ∈ p.edges) (hv : v ∈ e) :
    v ∈ p.support := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Walk.fst_mem_support_of_mem_edges p he
    · exact Walk.snd_mem_support_of_mem_edges p he

omit [Fintype V] in
private lemma takeUntil_length_lt_of_mem_takeUntil_ne_srcd {H : SimpleGraph V}
    {a b x y : V} {p : H.Walk a b} (hp : p.IsPath)
    (hy : y ∈ p.support) (hx_tk : x ∈ (p.takeUntil y hy).support) (hxy : x ≠ y)
    (hx : x ∈ p.support) :
    (p.takeUntil x hx).length < (p.takeUntil y hy).length := by
  let tk_y := p.takeUntil y hy
  have happ : (tk_y.append (p.dropUntil y hy)) = p := Walk.take_spec p hy
  have htk_x : p.takeUntil x hx = tk_y.takeUntil x hx_tk := by
    have h1 := isPath_takeUntil_append_left_sr tk_y (p.dropUntil y hy)
      (happ.symm ▸ hp) hx_tk (happ.symm ▸ hx)
    have hfn : ∀ (Q₁ Q₂ : H.Walk a b) (hQ : Q₁ = Q₂)
        (h₁ : x ∈ Q₁.support) (h₂ : x ∈ Q₂.support),
        Q₁.takeUntil x h₁ = Q₂.takeUntil x h₂ := by
      intro Q₁ Q₂ hQ _ _; subst hQ; rfl
    exact (hfn _ _ happ.symm hx (happ.symm ▸ hx)).trans h1
  have hlen : tk_y.length = (tk_y.takeUntil x hx_tk).length + (tk_y.dropUntil x hx_tk).length := by
    conv_lhs => rw [← Walk.take_spec tk_y hx_tk, Walk.length_append]
  obtain ⟨_, hadj_d, rest_d, hdu⟩ := walk_non_nil_cons_srcd (tk_y.dropUntil x hx_tk) hxy
  have hdu_pos : 0 < (tk_y.dropUntil x hx_tk).length := by rw [hdu]; simp
  dsimp only [tk_y] at hlen hdu_pos htk_x
  rw [htk_x]; omega

/-- Outgoing edge of `w` along `(σ_fr p).1` when `w ≠ dst p`. -/
def firstDropEdge (σ_fr : G.Profile) (p : Player) (w : V) (hw : w ∈ (σ_fr p).1.support)
    (hdflt : V) : Sym2 V :=
  match (((σ_fr p).1).dropUntil w hw).edges with
  | [] => s(w, hdflt)
  | e :: _ => e

lemma firstDropEdge_mem_and_inc (σ_fr : G.Profile) (p : Player) {w : V}
    (hw : w ∈ (σ_fr p).1.support) (hne : w ≠ G.dst p) (hdflt : V) :
    ∃ (y_next : V) (hadj : G.graph.Adj w y_next) (rest : G.graph.Walk y_next (G.dst p)),
      ((σ_fr p).1).dropUntil w hw = Walk.cons hadj rest ∧
      G.firstDropEdge σ_fr p w hw hdflt = s(w, y_next) ∧
      G.firstDropEdge σ_fr p w hw hdflt ∈ (((σ_fr p).1).dropUntil w hw).edges.toFinset ∧
      w ∈ G.firstDropEdge σ_fr p w hw hdflt := by
  obtain ⟨y_next, hadj, rest, hdu⟩ := walk_non_nil_cons_srcd (((σ_fr p).1).dropUntil w hw) hne
  have heq : G.firstDropEdge σ_fr p w hw hdflt = s(w, y_next) := by
    unfold firstDropEdge; simp [hdu]
  refine ⟨y_next, hadj, rest, hdu, heq, ?_, heq ▸ Sym2.mem_mk_left w y_next⟩
  rw [heq, hdu]; simp

/-- **Stopped-Root Heavy-Chain Outgoing-Edge Load-Zero Theorem**:
Under earliest-hit outside-visitor assignment (`s_of p` minimizing `takeUntil` length to `w_br s`)
and per-anchor furthest-valid stopped roots `w_br t` (`t < K`), every heavy same-visitor chain
`W_chain = (takeUntil_{q t}(v₀)).dropUntil u₀` reaching `u₀` with `IsStoppedRootPrefixValid` on
`takeUntil_{q t}(u₀)` and `walkExtSetCost E_opt W_chain ≥ (1 / 16) * C₀` contains an internal stop
`w_br s_max ∈ W_chain.support \ {v₀}` whose outgoing edge `e_del ∈ W_chain.edges.toFinset` drops to
load `0` in `lcaTwoWingAbsorbProfile` (and satisfies `e_del ∉ E_opt` whenever `walkSharedPay ≤ (1 / 32) * C₀`
holds up to `v₀` on all visiting anchors). -/
theorem stoppedRoot_heavyChain_exists_deleted_edge
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_base E_opt : Set (Sym2 V)} {i : Player} {σ_fr : G.Profile}
    (hmin_fr : G.IsBaseFrozenLocalMin E_base i σ_fr)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (hq_ne_i : ∀ s < K_L + K_R, twoWingAnchor q_L q_R K_L s ≠ i)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (hw_sup : ∀ s < K_L + K_R, w_br s ∈ (σ_fr (twoWingAnchor q_L q_R K_L s)).1.support)
    (hw_ne_r : ∀ s < K_L + K_R, w_br s ≠ r)
    (hw_valid : ∀ (s : ℕ) (hs : s < K_L + K_R),
      G.IsStoppedRootPrefixValid E_opt σ_fr i C₀
        (((σ_fr (twoWingAnchor q_L q_R K_L s)).1).takeUntil (w_br s) (hw_sup s hs)))
    (hw_max : ∀ (s : ℕ) (_ : s < K_L + K_R) (y : V)
      (hy : y ∈ (σ_fr (twoWingAnchor q_L q_R K_L s)).1.support),
      G.IsStoppedRootPrefixValid E_opt σ_fr i C₀
        (((σ_fr (twoWingAnchor q_L q_R K_L s)).1).takeUntil y hy) →
      w_br s ∈ (((σ_fr (twoWingAnchor q_L q_R K_L s)).1).dropUntil y hy).support)
    (P_br_pre : ∀ s : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L s)) (w_br s))
    (hPbr_eq : ∀ (s : ℕ) (hs : s < K_L + K_R),
      P_br_pre s = ((σ_fr (twoWingAnchor q_L q_R K_L s)).1).takeUntil (w_br s) (hw_sup s hs))
    (D : ℕ → Finset Player)
    (hdst_all : ∀ s < K_L + K_R, ∀ p ∈ D s, G.dst p = G.dst i)
    (hD_vis : ∀ (s : ℕ) (_ : s < K_L + K_R) (p : Player) (_ : p ∈ D s),
      w_br s ∈ (σ_fr p).1.support)
    (hD_ne_i : ∀ s < K_L + K_R, ∀ p ∈ D s, p ≠ i)
    (hD_cover : ∀ s < K_L + K_R, ∀ p : Player, p ≠ i → w_br s ∈ (σ_fr p).1.support →
      ∃ s' < K_L + K_R, p ∈ D s')
    (hD_earliest : ∀ (s' : ℕ) (hs' : s' < K_L + K_R) (p : Player) (hp : p ∈ D s'),
      p ≠ twoWingAnchor q_L q_R K_L s' →
      ∀ (s : ℕ) (_ : s < K_L + K_R) (hvis : w_br s ∈ (σ_fr p).1.support),
        (((σ_fr p).1).takeUntil (w_br s') (hD_vis s' hs' p hp)).length ≤
          (((σ_fr p).1).takeUntil (w_br s) hvis).length)
    (P_in : ∀ s < K_L + K_R, ∀ p ∈ D s, G.graph.Walk (G.src p) (w_br s))
    (hPin_eq : ∀ (s : ℕ) (hs : s < K_L + K_R) (p : Player) (hp : p ∈ D s),
      P_in s hs p hp = ((σ_fr p).1).takeUntil (w_br s) (hD_vis s hs p hp))
    {t : ℕ} (ht : t < K_L + K_R)
    {v₀ u₀ : V} (hv₀ : v₀ ∈ (σ_fr (twoWingAnchor q_L q_R K_L t)).1.support)
    (hu₀ : u₀ ∈ (((σ_fr (twoWingAnchor q_L q_R K_L t)).1).takeUntil v₀ hv₀).support)
    (hu₀_val : G.IsStoppedRootPrefixValid E_opt σ_fr i C₀
      (((σ_fr (twoWingAnchor q_L q_R K_L t)).1).takeUntil u₀
        (Walk.support_takeUntil_subset_support _ hv₀ hu₀)))
    (hconst : ∀ x ∈ ((((σ_fr (twoWingAnchor q_L q_R K_L t)).1).takeUntil v₀ hv₀).dropUntil u₀ hu₀).support,
      x ≠ v₀ →
      G.nonFrozenVisitors σ_fr i x = G.nonFrozenVisitors σ_fr i u₀)
    (hheavy : (1 / 16 : ℝ) * C₀ ≤
      G.walkExtSetCost E_opt
        ((((σ_fr (twoWingAnchor q_L q_R K_L t)).1).takeUntil v₀ hv₀).dropUntil u₀ hu₀)) :
    let q := twoWingAnchor q_L q_R K_L
    let W_chain := (((σ_fr (q t)).1).takeUntil v₀ hv₀).dropUntil u₀ hu₀
    let τ_abs := G.lcaTwoWingAbsorbProfile σ_fr (σ_fr i).1
      K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
    ∃ e_del ∈ W_chain.edges.toFinset,
      ((∀ h < K_L, e_del ∉ (Q_L h).edges.toFinset) →
        (∀ h < K_R, e_del ∉ (Q_R h).edges.toFinset) →
        e_del ∉ G.pathEdgeFinset (σ_fr i) →
        G.edgeLoad τ_abs e_del = 0) ∧
      ((∀ s < K_L + K_R, q s ∈ G.nonFrozenVisitors σ_fr i u₀ →
          ∀ hv_s : v₀ ∈ (σ_fr (q s)).1.support,
            G.walkSharedPay σ_fr (((σ_fr (q s)).1).takeUntil v₀ hv_s) ≤ (1 / 32 : ℝ) * C₀) →
        e_del ∉ E_opt) := by
  intro q W_chain τ_abs
  let K := K_L + K_R
  have hu₀_t : u₀ ∈ (σ_fr (q t)).1.support :=
    Walk.support_takeUntil_subset_support (σ_fr (q t)).1 hv₀ hu₀
  let S_vis : Finset ℕ := (range K).filter fun s ↦ q s ∈ G.nonFrozenVisitors σ_fr i u₀
  have ht_Svis : t ∈ S_vis :=
    mem_filter.mpr ⟨mem_range.mpr ht, mem_filter.mpr ⟨mem_univ _, hq_ne_i t ht, hu₀_t⟩⟩
  let dropLen_s : ℕ → ℕ := fun s ↦
    if hs : s < K then (((σ_fr (q s)).1).dropUntil (w_br s) (hw_sup s hs)).length else 0
  obtain ⟨s_max, hs_max_mem, hs_max_min⟩ :=
    S_vis.exists_min_image dropLen_s ⟨t, ht_Svis⟩
  have hs_max : s_max < K := mem_range.mp (mem_filter.mp hs_max_mem).1
  have hu₀_smax : u₀ ∈ (σ_fr (q s_max)).1.support :=
    (mem_filter.mp (mem_filter.mp hs_max_mem).2).2.2
  have hdu_u₀_eq :=
    G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
      (hq_ne_i s_max hs_max) (hq_ne_i t ht) hu₀_smax hu₀_t
  have hdu_u₀_len :
      (((σ_fr (q s_max)).1).dropUntil u₀ hu₀_smax).length =
        (((σ_fr (q t)).1).dropUntil u₀ hu₀_t).length := by
    have hlen_cast : ∀ {a b c : V} (hbc : b = c) (W : G.graph.Walk a b),
        (G.castDstWalk hbc W).length = W.length := by intro _ _ _ hbc _; subst hbc; rfl
    rw [hdu_u₀_eq, hlen_cast]
  have hw_t_in_du : w_br t ∈ (((σ_fr (q t)).1).dropUntil u₀ hu₀_t).support :=
    hw_max t ht u₀ hu₀_t hu₀_val
  have hdl_le_u₀ :
      (((σ_fr (q s_max)).1).dropUntil (w_br s_max) (hw_sup s_max hs_max)).length ≤
        (((σ_fr (q s_max)).1).dropUntil u₀ hu₀_smax).length := by
    have h1 := hs_max_min t ht_Svis
    dsimp only [dropLen_s] at h1
    rw [dite_eq_left_of_eq_true (eq_true hs_max), dite_eq_left_of_eq_true (eq_true ht)] at h1
    have h2 := (isPath_dropUntil_length_le_and_eq_sr (σ_fr (q t)).2 hu₀_t hw_t_in_du
      (hw_sup t ht)).1
    omega
  have hw_smax_in_du_u₀ :
      w_br s_max ∈ (((σ_fr (q s_max)).1).dropUntil u₀ hu₀_smax).support := by
    rcases isPath_dichotomy_dropUntil_sr (σ_fr (q s_max)).2 hu₀_smax (hw_sup s_max hs_max) with
      hok | hrev
    · exact hok
    · obtain ⟨hle_rev, heq_fn⟩ := isPath_dropUntil_length_le_and_eq_sr (σ_fr (q s_max)).2
        (hw_sup s_max hs_max) hrev hu₀_smax
      have heq_u : u₀ = w_br s_max := heq_fn (Nat.le_antisymm hle_rev hdl_le_u₀)
      rw [← heq_u]; exact Walk.start_mem_support _
  have hPt_decomp :
      (σ_fr (q t)).1 =
        ((((σ_fr (q t)).1).takeUntil v₀ hv₀).takeUntil u₀ hu₀).append
          (W_chain.append (((σ_fr (q t)).1).dropUntil v₀ hv₀)) := by
    have h1 := (Walk.take_spec (σ_fr (q t)).1 hv₀).symm
    rw [← Walk.take_spec (((σ_fr (q t)).1).takeUntil v₀ hv₀) hu₀] at h1
    rw [← Walk.append_assoc] at h1; exact h1
  have hdu_t_u₀ :
      ((σ_fr (q t)).1).dropUntil u₀ hu₀_t =
        W_chain.append (((σ_fr (q t)).1).dropUntil v₀ hv₀) :=
    isPath_dropUntil_eq_of_append_sr _ _ (σ_fr (q t)).2 hPt_decomp hu₀_t
  have hv₀_in_du_smax : v₀ ∈ (((σ_fr (q s_max)).1).dropUntil u₀ hu₀_smax).support := by
    rw [hdu_u₀_eq, G.castDstWalk_support_aet, hdu_t_u₀, Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support W_chain)
  have hv₀_smax : v₀ ∈ (σ_fr (q s_max)).1.support :=
    Walk.support_dropUntil_subset_support _ hu₀_smax hv₀_in_du_smax
  have hPs_decomp :
      (σ_fr (q s_max)).1 =
        (((σ_fr (q s_max)).1).takeUntil u₀ hu₀_smax).append
          (W_chain.append (((σ_fr (q s_max)).1).dropUntil v₀ hv₀_smax)) := by
    have hdu_v₀_eq :=
      G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
        (hq_ne_i t ht) (hq_ne_i s_max hs_max) hv₀ hv₀_smax
    have hcast_app :
        ∀ {a b c d : V} (hcd : c = d) (W₁ : G.graph.Walk a b) (W₂ : G.graph.Walk b c),
          G.castDstWalk hcd (W₁.append W₂) = W₁.append (G.castDstWalk hcd W₂) := by
      intro _ _ _ _ hcd _ _; subst hcd; rfl
    have hdu_s_u₀ :
        ((σ_fr (q s_max)).1).dropUntil u₀ hu₀_smax =
          W_chain.append (((σ_fr (q s_max)).1).dropUntil v₀ hv₀_smax) := by
      rw [hdu_u₀_eq, hdu_t_u₀, hcast_app, hdu_v₀_eq]
      have hcc : ∀ {a b c : V} (h₁ : b = c) (W : G.graph.Walk a b),
          G.castDstWalk h₁.symm (G.castDstWalk h₁ W) = W := by intro _ _ _ h₁ _; subst h₁; rfl
      rw [hcc]
    have h1 := (Walk.take_spec (σ_fr (q s_max)).1 hu₀_smax).symm
    rwa [hdu_s_u₀] at h1
  have htk_s_v₀ :
      ((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax =
        (((σ_fr (q s_max)).1).takeUntil u₀ hu₀_smax).append W_chain := by
    have h1 : (σ_fr (q s_max)).1 =
        ((((σ_fr (q s_max)).1).takeUntil u₀ hu₀_smax).append W_chain).append
          (((σ_fr (q s_max)).1).dropUntil v₀ hv₀_smax) := by
      rw [← Walk.append_assoc]; exact hPs_decomp
    exact takeUntil_eq_left_of_isPath_append _ _ (σ_fr (q s_max)).2 h1 hv₀_smax
  have hnot_val_v₀ :
      ¬ G.IsStoppedRootPrefixValid E_opt σ_fr i C₀
          (((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax) := by
    intro hval_v
    have hu_in_tk : u₀ ∈ (((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax).support := by
      rw [htk_s_v₀, Walk.support_append, List.mem_append]
      exact Or.inl (Walk.end_mem_support _)
    have htk_self :
        (((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax).takeUntil v₀ (Walk.end_mem_support _) =
          ((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax :=
      takeUntil_eq_left_of_isPath_append _ Walk.nil
        (by simpa using (σ_fr (q s_max)).2.takeUntil hv₀_smax)
        (Walk.append_nil _).symm _
    have hu_in_tk2 :
        u₀ ∈ ((((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax).takeUntil v₀
          (Walk.end_mem_support _)).support := htk_self.symm ▸ hu_in_tk
    have hseg_eq :
        ((((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax).takeUntil v₀
          (Walk.end_mem_support _)).dropUntil u₀ hu_in_tk2 = W_chain := by
      have hfn : ∀ (Q₁ Q₂ : G.graph.Walk (G.src (q s_max)) v₀) (hQ : Q₁ = Q₂)
          (h₁ : u₀ ∈ Q₁.support) (h₂ : u₀ ∈ Q₂.support),
          Q₁.dropUntil u₀ h₁ = Q₂.dropUntil u₀ h₂ := by
        intro Q₁ Q₂ hQ _ _; subst hQ; rfl
      exact (hfn _ _ htk_self hu_in_tk2 hu_in_tk).trans
        (isPath_dropUntil_eq_of_append_sr _ _ ((σ_fr (q s_max)).2.takeUntil hv₀_smax)
          htk_s_v₀ hu_in_tk)
    have hlt := hval_v.2 v₀ (Walk.end_mem_support _) u₀ hu_in_tk2 (by rwa [hseg_eq])
    rw [hseg_eq] at hlt
    linarith
  have hw_not_in_du_v₀ :
      w_br s_max ∉ (((σ_fr (q s_max)).1).dropUntil v₀ hv₀_smax).support := by
    intro hmem_v
    have hv_in_tk_w :
        v₀ ∈ (((σ_fr (q s_max)).1).takeUntil (w_br s_max) (hw_sup s_max hs_max)).support := by
      have h1 := hv₀_smax
      rw [← Walk.take_spec (σ_fr (q s_max)).1 (hw_sup s_max hs_max),
        Walk.support_append, List.mem_append] at h1
      rcases h1 with htk | htl
      · exact htk
      · obtain ⟨hle1, hfn1⟩ := isPath_dropUntil_length_le_and_eq_sr (σ_fr (q s_max)).2
          (hw_sup s_max hs_max) (List.mem_of_mem_tail htl) hv₀_smax
        obtain ⟨hle2, _⟩ := isPath_dropUntil_length_le_and_eq_sr (σ_fr (q s_max)).2
          hv₀_smax hmem_v (hw_sup s_max hs_max)
        have heq_vw : v₀ = w_br s_max := hfn1 (Nat.le_antisymm hle1 hle2)
        rw [heq_vw]; exact Walk.end_mem_support _
    have hval_tk := G.isStoppedRootPrefixValid_takeUntil
      ((σ_fr (q s_max)).2.takeUntil (hw_sup s_max hs_max)) hv_in_tk_w (hw_valid s_max hs_max)
    have htk_eq :
        (((σ_fr (q s_max)).1).takeUntil (w_br s_max) (hw_sup s_max hs_max)).takeUntil v₀ hv_in_tk_w =
          ((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax := by
      have happ := Walk.take_spec (σ_fr (q s_max)).1 (hw_sup s_max hs_max)
      have h1 := isPath_takeUntil_append_left_sr
        (((σ_fr (q s_max)).1).takeUntil (w_br s_max) (hw_sup s_max hs_max))
        (((σ_fr (q s_max)).1).dropUntil (w_br s_max) (hw_sup s_max hs_max))
        (happ.symm ▸ (σ_fr (q s_max)).2) hv_in_tk_w (happ.symm ▸ hv₀_smax)
      have hfn : ∀ (Q₁ Q₂ : G.graph.Walk (G.src (q s_max)) (G.dst (q s_max))) (hQ : Q₁ = Q₂)
          (h₁ : v₀ ∈ Q₁.support) (h₂ : v₀ ∈ Q₂.support),
          Q₁.takeUntil v₀ h₁ = Q₂.takeUntil v₀ h₂ := by
        intro Q₁ Q₂ hQ _ _; subst hQ; rfl
      exact h1.symm.trans (hfn _ _ happ (happ.symm ▸ hv₀_smax) hv₀_smax)
    exact hnot_val_v₀ (htk_eq ▸ hval_tk)
  have hw_in_Wchain : w_br s_max ∈ W_chain.support ∧ w_br s_max ≠ v₀ := by
    have hdu_s_u₀ :
        ((σ_fr (q s_max)).1).dropUntil u₀ hu₀_smax =
          W_chain.append (((σ_fr (q s_max)).1).dropUntil v₀ hv₀_smax) :=
      isPath_dropUntil_eq_of_append_sr _ _ (σ_fr (q s_max)).2 hPs_decomp hu₀_smax
    have hm := hw_smax_in_du_u₀
    rw [hdu_s_u₀, Walk.support_append, List.mem_append] at hm
    rcases hm with hW | hD
    · exact ⟨hW, fun heq ↦ hw_not_in_du_v₀ (by rw [heq]; exact Walk.start_mem_support _)⟩
    · exact False.elim (hw_not_in_du_v₀ (List.mem_of_mem_tail hD))
  let e_del := G.firstDropEdge σ_fr (q s_max) (w_br s_max) (hw_sup s_max hs_max) r
  have hne_dst : w_br s_max ≠ G.dst (q s_max) := by
    rw [hmulticast (q s_max)]; exact hw_ne_r s_max hs_max
  obtain ⟨y_next, hadj_yn, rest_yn, hdu_smax_cons, he_del_eq, he_del_in_du, hw_in_edel⟩ :=
    G.firstDropEdge_mem_and_inc σ_fr (q s_max) (hw_sup s_max hs_max) hne_dst r
  have he_del_Wchain : e_del ∈ W_chain.edges.toFinset := by
    have hdu_w_in_W :
        ((σ_fr (q s_max)).1).dropUntil (w_br s_max) (hw_sup s_max hs_max) =
          (W_chain.dropUntil (w_br s_max) hw_in_Wchain.1).append
            (((σ_fr (q s_max)).1).dropUntil v₀ hv₀_smax) := by
      have hfull_w :
          (σ_fr (q s_max)).1 =
            ((((σ_fr (q s_max)).1).takeUntil u₀ hu₀_smax).append
              (W_chain.takeUntil (w_br s_max) hw_in_Wchain.1)).append
              ((W_chain.dropUntil (w_br s_max) hw_in_Wchain.1).append
                (((σ_fr (q s_max)).1).dropUntil v₀ hv₀_smax)) := by
        have h1 := hPs_decomp
        have hW : W_chain = (W_chain.takeUntil (w_br s_max) hw_in_Wchain.1).append
            (W_chain.dropUntil (w_br s_max) hw_in_Wchain.1) :=
          (Walk.take_spec W_chain hw_in_Wchain.1).symm
        rw [hW, ← Walk.append_assoc, Walk.append_assoc (((σ_fr (q s_max)).1).takeUntil u₀ hu₀_smax)] at h1
        exact h1
      exact isPath_dropUntil_eq_of_append_sr _ _ (σ_fr (q s_max)).2 hfull_w (hw_sup s_max hs_max)
    obtain ⟨_, hadjW, restW, hWdu⟩ :=
      walk_non_nil_cons_srcd (W_chain.dropUntil (w_br s_max) hw_in_Wchain.1) hw_in_Wchain.2
    have hcons_eq : Walk.cons hadj_yn rest_yn =
        Walk.cons hadjW (restW.append (((σ_fr (q s_max)).1).dropUntil v₀ hv₀_smax)) := by
      rw [← hdu_smax_cons, hdu_w_in_W, hWdu, Walk.cons_append]
    have he_first : e_del = (Walk.cons hadjW restW).edges.head (by simp) := by
      dsimp only [e_del]; rw [he_del_eq]
      simp only [Walk.cons.injEq] at hcons_eq; rw [hcons_eq.1]; rfl
    refine List.mem_toFinset.mpr ?_
    rw [← Walk.take_spec W_chain hw_in_Wchain.1, hWdu, Walk.edges_append, List.mem_append]
    refine Or.inr ?_; rw [he_first]; exact List.head_mem _
  refine ⟨e_del, he_del_Wchain, ?_, ?_⟩
  · intro hnot_QL hnot_QR hnot_fr_i
    have hnot_Pi : e_del ∉ (σ_fr i).1.edges.toFinset := by
      intro hm; exact hnot_fr_i ((G.mem_pathEdgeFinset (σ_fr i) e_del).mpr (List.mem_toFinset.mp hm))
    refine G.lcaTwoWingAbsorb_edgeLoad_eq_zero σ_fr (σ_fr i).1 K_L K_R q_L q_R Q_L Q_R
      w_br P_br_pre D hdst_all P_in ?_ ?_ hnot_QL hnot_QR hnot_Pi
    · intro p hep
      have hpi : p ≠ i := fun h ↦ hnot_fr_i (h ▸ hep)
      have hvis_w : w_br s_max ∈ (σ_fr p).1.support :=
        mem_support_of_mem_sym2_of_mem_edges_srcd (σ_fr p).1
          ((G.mem_pathEdgeFinset (σ_fr p) e_del).mp hep) hw_in_edel
      exact hD_cover s_max hs_max p hpi hvis_w
    · intro s hs p hp hlca
      by_cases hpq : p = q s
      · subst hpq
        have hPeq : P_in s hs (q s) hp = P_br_pre s := by
          rw [hPin_eq s hs (q s) hp, hPbr_eq s hs]
        rw [hPeq, G.lcaBridgeWalk_self_edges_eq_nil (P_br_pre s)
          (by rw [hPbr_eq s hs]; exact (σ_fr (q s)).2.takeUntil (hw_sup s hs))] at hlca
        simp at hlca
      · rcases G.lcaBridgeWalk_edges_subset (P_in s hs p hp) (P_br_pre s) e_del
            (List.mem_toFinset.mp hlca) with hIn | hBr
        · rw [hPin_eq s hs p hp] at hIn
          have hw_tk : w_br s_max ∈ (((σ_fr p).1).takeUntil (w_br s) (hD_vis s hs p hp)).support :=
            mem_support_of_mem_sym2_of_mem_edges_srcd _ hIn hw_in_edel
          have hw_p : w_br s_max ∈ (σ_fr p).1.support :=
            Walk.support_takeUntil_subset_support _ (hD_vis s hs p hp) hw_tk
          have hdu_p_smax := G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
            (hD_ne_i s hs p hp) (hq_ne_i s_max hs_max) hw_p (hw_sup s_max hs_max)
          have he_in_dup : e_del ∈ (((σ_fr p).1).dropUntil (w_br s_max) hw_p).edges.toFinset := by
            rw [hdu_p_smax, G.castDstWalk_edges]; exact he_del_in_du
          by_cases hweq : w_br s_max = w_br s
          · have htk_congr :
                (((σ_fr p).1).takeUntil (w_br s) (hD_vis s hs p hp)).edges =
                  (((σ_fr p).1).takeUntil (w_br s_max) hw_p).edges :=
              takeUntil_edges_congr_vertex_srcd (σ_fr p).1 hweq.symm (hD_vis s hs p hp) hw_p
            exact Finset.disjoint_left.mp
              (isPath_takeUntil_disjoint_dropUntil_aet (σ_fr p).2 hw_p)
              (List.mem_toFinset.mpr (htk_congr ▸ hIn)) he_in_dup
          · have hlt_len := takeUntil_length_lt_of_mem_takeUntil_ne_srcd (σ_fr p).2
              (hD_vis s hs p hp) hw_tk hweq hw_p
            have hle_len := hD_earliest s hs p hp hpq s_max hs_max hw_p
            omega
        · rw [hPbr_eq s hs] at hBr
          have hw_tk_qs : w_br s_max ∈ (((σ_fr (q s)).1).takeUntil (w_br s) (hw_sup s hs)).support :=
            mem_support_of_mem_sym2_of_mem_edges_srcd _ hBr hw_in_edel
          have hw_qs : w_br s_max ∈ (σ_fr (q s)).1.support :=
            Walk.support_takeUntil_subset_support _ (hw_sup s hs) hw_tk_qs
          have hqs_vis_w : q s ∈ G.nonFrozenVisitors σ_fr i (w_br s_max) :=
            mem_filter.mpr ⟨mem_univ _, hq_ne_i s hs, hw_qs⟩
          rw [hconst (w_br s_max) hw_in_Wchain.1 hw_in_Wchain.2] at hqs_vis_w
          have hs_Svis : s ∈ S_vis := mem_filter.mpr ⟨mem_range.mpr hs, hqs_vis_w⟩
          have hdu_qs_smax := G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
            (hq_ne_i s hs) (hq_ne_i s_max hs_max) hw_qs (hw_sup s_max hs_max)
          have he_in_du_qs : e_del ∈ (((σ_fr (q s)).1).dropUntil (w_br s_max) hw_qs).edges.toFinset := by
            rw [hdu_qs_smax, G.castDstWalk_edges]; exact he_del_in_du
          by_cases hweq : w_br s_max = w_br s
          · have htk_congr :
                (((σ_fr (q s)).1).takeUntil (w_br s) (hw_sup s hs)).edges =
                  (((σ_fr (q s)).1).takeUntil (w_br s_max) hw_qs).edges :=
              takeUntil_edges_congr_vertex_srcd (σ_fr (q s)).1 hweq.symm (hw_sup s hs) hw_qs
            exact Finset.disjoint_left.mp
              (isPath_takeUntil_disjoint_dropUntil_aet (σ_fr (q s)).2 hw_qs)
              (List.mem_toFinset.mpr (htk_congr ▸ hBr)) he_in_du_qs
          · have hwb_in_du :
                w_br s ∈ (((σ_fr (q s)).1).dropUntil (w_br s_max) hw_qs).support := by
              rcases isPath_dichotomy_dropUntil_sr (σ_fr (q s)).2 hw_qs (hw_sup s hs) with
                hok | hrev
              · exact hok
              · exfalso
                have hlen1 := takeUntil_length_lt_of_mem_takeUntil_ne_srcd (σ_fr (q s)).2
                  (hw_sup s hs) hw_tk_qs hweq hw_qs
                obtain ⟨hdle, _⟩ := isPath_dropUntil_length_le_and_eq_sr (σ_fr (q s)).2
                  (hw_sup s hs) hrev hw_qs
                have hsum1 : ((σ_fr (q s)).1).length =
                    (((σ_fr (q s)).1).takeUntil (w_br s) (hw_sup s hs)).length +
                      (((σ_fr (q s)).1).dropUntil (w_br s) (hw_sup s hs)).length := by
                  conv_lhs => rw [← Walk.take_spec (σ_fr (q s)).1 (hw_sup s hs), Walk.length_append]
                have hsum2 : ((σ_fr (q s)).1).length =
                    (((σ_fr (q s)).1).takeUntil (w_br s_max) hw_qs).length +
                      (((σ_fr (q s)).1).dropUntil (w_br s_max) hw_qs).length := by
                  conv_lhs => rw [← Walk.take_spec (σ_fr (q s)).1 hw_qs, Walk.length_append]
                omega
            obtain ⟨hd_le, hd_eq_fn⟩ := isPath_dropUntil_length_le_and_eq_sr (σ_fr (q s)).2
              hw_qs hwb_in_du (hw_sup s hs)
            have hd_lt :
                (((σ_fr (q s)).1).dropUntil (w_br s) (hw_sup s hs)).length <
                  (((σ_fr (q s)).1).dropUntil (w_br s_max) hw_qs).length :=
              lt_of_le_of_ne hd_le fun heq_l ↦ hweq (hd_eq_fn heq_l).symm
            have hlen_cast : ∀ {a b c : V} (hbc : b = c) (W : G.graph.Walk a b),
                (G.castDstWalk hbc W).length = W.length := by intro _ _ _ hbc _; subst hbc; rfl
            have hd_eq_smax :
                (((σ_fr (q s)).1).dropUntil (w_br s_max) hw_qs).length =
                  (((σ_fr (q s_max)).1).dropUntil (w_br s_max) (hw_sup s_max hs_max)).length := by
              rw [hdu_qs_smax, hlen_cast]
            have hmin_s := hs_max_min s hs_Svis
            dsimp only [dropLen_s] at hmin_s
            rw [dite_eq_left_of_eq_true (eq_true hs_max),
              dite_eq_left_of_eq_true (eq_true hs)] at hmin_s
            omega
  · intro hpay_v₀
    have hyn_sup : y_next ∈ (σ_fr (q s_max)).1.support :=
      Walk.support_dropUntil_subset_support _ (hw_sup s_max hs_max)
        (by rw [hdu_smax_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _))
    have hnot_val_yn :
        ¬ G.IsStoppedRootPrefixValid E_opt σ_fr i C₀
            (((σ_fr (q s_max)).1).takeUntil y_next hyn_sup) := by
      intro hval_yn
      have hw_in_du_yn :
          w_br s_max ∈ (((σ_fr (q s_max)).1).dropUntil y_next hyn_sup).support :=
        hw_max s_max hs_max y_next hyn_sup hval_yn
      have hyn_in_du_w :
          y_next ∈ (((σ_fr (q s_max)).1).dropUntil (w_br s_max) (hw_sup s_max hs_max)).support := by
        rw [hdu_smax_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      obtain ⟨hle1, hfn1⟩ := isPath_dropUntil_length_le_and_eq_sr (σ_fr (q s_max)).2
        (hw_sup s_max hs_max) hyn_in_du_w hyn_sup
      obtain ⟨hle2, _⟩ := isPath_dropUntil_length_le_and_eq_sr (σ_fr (q s_max)).2
        hyn_sup hw_in_du_yn (hw_sup s_max hs_max)
      have heq_yw : y_next = w_br s_max := hfn1 (Nat.le_antisymm hle1 hle2)
      exact hadj_yn.ne heq_yw.symm
    have hyn_in_tk_v₀ :
        y_next ∈ (((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax).support := by
      have hedg_W : s(w_br s_max, y_next) ∈ W_chain.edges := by
        have hm := List.mem_toFinset.mp he_del_Wchain
        dsimp only [e_del] at hm; rwa [he_del_eq] at hm
      have hyn_W : y_next ∈ W_chain.support := Walk.snd_mem_support_of_mem_edges W_chain hedg_W
      rw [htk_s_v₀, Walk.support_append, List.mem_append]
      by_cases hyu : y_next = u₀
      · rw [hyu]; exact Or.inl (Walk.end_mem_support _)
      · exact Or.inr (mem_tail_support_of_ne_start_srcd W_chain hyn_W hyu)
    have hpay_yn :
        G.walkSharedPay σ_fr (((σ_fr (q s_max)).1).takeUntil y_next hyn_sup) ≤
          (1 / 32 : ℝ) * C₀ := by
      have hsub :
          (((σ_fr (q s_max)).1).takeUntil y_next hyn_sup).edges.toFinset ⊆
            (((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax).edges.toFinset := by
        have happ := Walk.take_spec (σ_fr (q s_max)).1 hv₀_smax
        have h1 := isPath_takeUntil_append_left_sr
          (((σ_fr (q s_max)).1).takeUntil v₀ hv₀_smax)
          (((σ_fr (q s_max)).1).dropUntil v₀ hv₀_smax)
          (happ.symm ▸ (σ_fr (q s_max)).2) hyn_in_tk_v₀ (happ.symm ▸ hyn_sup)
        have hfn : ∀ (Q₁ Q₂ : G.graph.Walk (G.src (q s_max)) (G.dst (q s_max))) (hQ : Q₁ = Q₂)
            (h₁ : y_next ∈ Q₁.support) (h₂ : y_next ∈ Q₂.support),
            Q₁.takeUntil y_next h₁ = Q₂.takeUntil y_next h₂ := by
          intro Q₁ Q₂ hQ _ _; subst hQ; rfl
        have heq_tk := (hfn _ _ happ.symm hyn_sup (happ.symm ▸ hyn_sup)).trans h1
        intro e he
        rw [heq_tk] at he
        exact List.mem_toFinset.mpr
          (Walk.edges_takeUntil_subset_edges _ hyn_in_tk_v₀ (List.mem_toFinset.mp he))
      exact (sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))).trans
        (hpay_v₀ s_max hs_max (mem_filter.mp hs_max_mem).2 hv₀_smax)
    dsimp only [e_del]; rw [he_del_eq]
    exact G.ext_edge_of_stoppedRoot_step hC₀ (σ_fr (q s_max)).2 (hw_sup s_max hs_max)
      hadj_yn rest_yn hdu_smax_cons hyn_sup (hw_valid s_max hs_max) hnot_val_yn hpay_yn

end StoppedRootChainDeletion

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
