module

public import TruthMines.Results.ShapleyNetworkDesignPoS.GadgetBridge

/-!
# Improved Lower Bounds on the Price of Stability of Undirected Shapley Network Design Games

Proves top-down equilibrium uniqueness (`posGame_nash_all_direct`) on the recursive depth-`t`
network design game `posGame t ε` (`t ≥ 1`, `0 < ε ≤ 1`) and derives two pure-kernel headline lower
bounds on the Price of Stability (`priceOfStability`) of multi-source undirected Shapley network
design games, breaking the `348 / 155 ≈ 2.24516129` lower bound of Bilò, Caragiannis, Fanelli, and
Monaco (*SAGT* 2010 / *Theory of Computing Systems* 52(4):668–686, 2013):

* `exists_shapleyNetworkGame_pos_gt_seven_thirds`: there exists a finite simple undirected Shapley
  network design game `G` with distinct player terminals and positive edge costs satisfying
  `(7 : ℝ) / 3 < G.priceOfStability` (`t = 8`, `ε = 1`).
* `exists_shapleyNetworkGame_pos_ge_sub`: for every `δ > 0`, there exists a finite simple undirected
  Shapley network design game `G` with distinct player terminals and positive edge costs satisfying
  `(39745444 : ℝ) / 17025863 - δ ≤ G.priceOfStability` (`39745444 / 17025863 ≈ 2.3344158237`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyNetworkDesignPoS

open Finset SimpleGraph

private lemma walk_edges_nonempty_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (w : G.Walk u v) :
    ∃ e ∈ w.edges, True := by
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ y _ _ _ => exact ⟨s(u, y), List.mem_cons_self, trivial⟩

/-- In any pure Nash equilibrium of `posGame t ε` (`t ≥ 1`), the roof player uses her direct edge. -/
lemma posGame_roof_direct {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ) :
    directEdge .roof ∈ (posGame t ε h0 h1).pathEdgeFinset (σ .roof) := by
  let G := posGame t ε h0 h1
  let topAddr : Addr t := ⟨⟨0, ht⟩, Fin.elim0⟩
  by_contra hnot_dir
  have hnot_ed : directEdge .roof ∉ (σ .roof).1.edges :=
    fun hm ↦ hnot_dir ((G.mem_pathEdgeFinset _ _).mpr hm)
  have hall_nonroof_in : ∀ p : PosPlayer t, p ≠ .roof → IsPlayerInBlock topAddr p := by
    intro p hp
    cases p with
    | roof => exact absurd rfl hp
    | chord a _ _ | floor a _ _ _ =>
      exact ⟨Nat.zero_le _, fun i ↦ Fin.elim0 i⟩
  obtain ⟨e₀, he₀, _⟩ := walk_edges_nonempty_of_ne (playerSrc_ne_playerDst .roof) (σ .roof).1
  have hedge₀ : e₀ ∈ (posGraph t).edgeSet := Walk.edges_subset_edgeSet (σ .roof).1 he₀
  rw [posGraph, edgeSet_fromEdgeSet] at hedge₀
  rcases hedge₀.1 with ⟨p₀, rfl⟩
  have hp₀_ne : p₀ ≠ .roof := fun h_eq ↦ hnot_ed (h_eq ▸ he₀)
  have het₀ : edgeTouches (blockIntV topAddr) (directEdge p₀) :=
    (directEdge_touches_blockIntV_iff topAddr p₀).mpr (hall_nonroof_in p₀ hp₀_ne)
  have hroof_ext : PosPlayer.roof ∈ extPlayers h0 h1 σ topAddr := by
    rw [extPlayers, mem_filter]
    exact ⟨mem_univ _, (fun h ↦ by cases h), directEdge p₀, he₀, het₀⟩
  have hext_eq : extPlayers h0 h1 σ topAddr = {.roof} := by
    apply Subset.antisymm
    · intro p hp
      rw [extPlayers, mem_filter] at hp
      rw [mem_singleton]
      by_contra hne
      exact hp.2.1 (hall_nonroof_in p hne)
    · rw [singleton_subset_iff]; exact hroof_ext
  have hgt := (blockInvariant_all h0 h1 hNash topAddr).ext_cost_gt .roof hroof_ext
  have hcard1 : (extPlayers h0 h1 σ topAddr).card = 1 := by rw [hext_eq, card_singleton]
  have hscale1 : blockScale ε topAddr = 1 := by
    simp [topAddr, blockScale, blockScaleAux]
  rw [hcard1, hscale1, Nat.cast_one, div_one] at hgt
  have hpay_gt : 1 < G.playerCost σ .roof :=
    hgt.trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)))
  have hadj_r : G.graph.Adj (G.src .roof) (G.dst .roof) := posGraph_adj_directEdge .roof
  have hdev_le : G.playerCost (Function.update σ .roof (G.singleEdgePath hadj_r)) .roof ≤ 1 := by
    have hle := G.playerCost_update_singleEdge_le_cost σ .roof hadj_r
    have heq : G.cost s(G.src .roof, G.dst .roof) = 1 := posGame_cost_directEdge h0 h1 .roof
    linarith
  have hnash_r := hNash .roof (G.singleEdgePath hadj_r)
  linarith

private lemma extPlayers_step {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t) (hempty : extPlayers h0 h1 σ addr = ∅) :
    (∀ (q : Fin 6) (seg : Fin 7) (sub : Fin 6),
      directEdge (.floor addr q seg sub) ∈
        (posGame t ε h0 h1).pathEdgeFinset (σ (.floor addr q seg sub))) ∧
    (∀ (q : Fin 6) (seg : Fin 7) (sub : Fin 6) (hch : addr.1.1 + 1 < t),
      extPlayers h0 h1 σ (childAddr addr hch (q, seg, sub)) = ∅) := by
  let G := posGame t ε h0 h1
  have hinv := blockInvariant_all h0 h1 hNash
  have hchords_dir := (hinv addr).vacuum_chords hempty
  -- Disjointness between distinct sub-cells `(q₁, seg₁, sub₁) ≠ (q, seg, sub)` at `addr`.
  have hsubCell_disj_triple :
      ∀ {q₁ q : Fin 6} {seg₁ seg : Fin 7} {sub₁ sub : Fin 6},
        (q₁, seg₁, sub₁) ≠ (q, seg, sub) →
        ∀ {e : Sym2 (PosVertex t)}, e ∈ (posGraph t).edgeSet →
          edgeTouches (subCellIntV addr q₁ seg₁ sub₁) e →
          ¬ edgeTouches (subCellIntV addr q seg sub) e := by
    intro q₁ q seg₁ seg sub₁ sub hne e hedge h1 h2
    by_cases hq : q₁ = q
    · subst q₁
      by_cases hseg : seg₁ = seg
      · subst seg₁
        have hsub : sub₁ ≠ sub := fun hs ↦ hne (by rw [hs])
        exact edgeTouches_subCellIntV_disjoint addr q seg hsub hedge h1 h2
      · have hs1 : edgeTouches (segIntV addr q seg₁) e := by
          rcases h1 with ⟨v, hv, he⟩; exact ⟨v, subCellIntV_subset_segIntV addr q seg₁ sub₁ hv, he⟩
        have hs2 : edgeTouches (segIntV addr q seg) e := by
          rcases h2 with ⟨v, hv, he⟩; exact ⟨v, subCellIntV_subset_segIntV addr q seg sub hv, he⟩
        exact edgeTouches_segIntV_disjoint addr q hseg hedge hs1 hs2
    · have hg1 : edgeTouches (gadgetIntV addr q₁) e := by
        rcases h1 with ⟨v, hv, he⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q₁ seg₁
          (subCellIntV_subset_segIntV addr q₁ seg₁ sub₁ hv), he⟩
      have hg2 : edgeTouches (gadgetIntV addr q) e := by
        rcases h2 with ⟨v, hv, he⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q seg
          (subCellIntV_subset_segIntV addr q seg sub hv), he⟩
      exact edgeTouches_gadgetIntV_disjoint addr hq hedge hg1 hg2
  -- For any child under `(q, seg, sub)`, only `F = .floor addr q seg sub` can cross `child`.
  have hchild_ext_sub :
      ∀ (q : Fin 6) (seg : Fin 7) (sub : Fin 6) (hch : addr.1.1 + 1 < t),
        extPlayers h0 h1 σ (childAddr addr hch (q, seg, sub)) ⊆
          {PosPlayer.floor addr q seg sub} := by
    intro q seg sub hch p hp
    set child := childAddr addr hch (q, seg, sub)
    rw [extPlayers, mem_filter] at hp
    obtain ⟨_, hnot_c, ec, hec_ed, het_c⟩ := hp
    have het_cell : edgeTouches (subCellIntV addr q seg sub) ec := by
      simpa only [subCellIntV, hch, ↓reduceDIte] using het_c
    have het_blk : edgeTouches (blockIntV addr) ec := by
      rcases het_cell with ⟨v, hv, he⟩
      exact ⟨v, gadgetIntV_subset_blockIntV addr q
        (segIntV_subset_gadgetIntV addr q seg
          (subCellIntV_subset_segIntV addr q seg sub hv)), he⟩
    have hin_addr : IsPlayerInBlock addr p := by
      by_contra hnot_a
      have hp_ext : p ∈ extPlayers h0 h1 σ addr :=
        mem_filter.mpr ⟨mem_univ p, hnot_a, ec, hec_ed, het_blk⟩
      rw [hempty] at hp_ext
      exact notMem_empty p hp_ext
    have hedge : ec ∈ (posGraph t).edgeSet := Walk.edges_subset_edgeSet (σ p).1 hec_ed
    rw [mem_singleton]
    cases p with
    | roof => cases hin_addr
    | chord a' q' r' =>
      exfalso
      rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin_addr with ha' | ⟨⟨q₁, seg₁, sub₁⟩, hu⟩
      · subst a'
        have hsing : (σ (.chord addr q' r')).1.edges = [directEdge (.chord addr q' r')] :=
          isPath_edges_eq_singleton_of_mem (σ _)
            ((G.mem_pathEdgeFinset _ _).mp (hchords_dir q' r'))
        rw [hsing, List.mem_singleton] at hec_ed
        subst hec_ed
        rw [directEdge_touches_blockIntV_iff] at het_c
        rcases het_c with ⟨hle, _⟩; dsimp only [child, childAddr] at hle; omega
      · have hsub₁ := (isUnderStep_iff_childAddr addr hch (q₁, seg₁, sub₁) a').mp hu
        by_cases htr : (q₁, seg₁, sub₁) = (q, seg, sub)
        · rw [htr] at hsub₁; exact hnot_c hsub₁
        · have hconf₁ := (hinv (childAddr addr hch (q₁, seg₁, sub₁))).confined
            (.chord a' q' r') hsub₁ ec hec_ed
          have hcell₁ : edgeTouches (subCellIntV addr q₁ seg₁ sub₁) ec := by
            simpa only [subCellIntV, hch, ↓reduceDIte] using hconf₁
          exact hsubCell_disj_triple htr hedge hcell₁ het_cell
    | floor a' q' seg' sub' =>
      rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin_addr with ha' | ⟨⟨q₁, seg₁, sub₁⟩, hu⟩
      · subst a'
        by_cases htr : (q', seg', sub') = (q, seg, sub)
        · injection htr with hq_eq hrest
          injection hrest with hs_eq hsub_eq
          subst q'; subst seg'; subst sub'; rfl
        · exfalso
          rcases (hinv addr).floor_choice q' seg' sub' with hdir' | ⟨_, hch_ed⟩
          · have hsing : (σ (.floor addr q' seg' sub')).1.edges =
                [directEdge (.floor addr q' seg' sub')] :=
              isPath_edges_eq_singleton_of_mem (σ _) ((G.mem_pathEdgeFinset _ _).mp hdir')
            rw [hsing, List.mem_singleton] at hec_ed
            subst hec_ed
            rw [directEdge_touches_blockIntV_iff] at het_c
            rcases het_c with ⟨hle, _⟩; dsimp only [child, childAddr] at hle; omega
          · have hcell' : edgeTouches (subCellIntV addr q' seg' sub') ec := by
              simpa only [subCellIntV, hch, ↓reduceDIte] using hch_ed ec hec_ed
            exact hsubCell_disj_triple htr hedge hcell' het_cell
      · exfalso
        have hsub₁ := (isUnderStep_iff_childAddr addr hch (q₁, seg₁, sub₁) a').mp hu
        by_cases htr : (q₁, seg₁, sub₁) = (q, seg, sub)
        · rw [htr] at hsub₁; exact hnot_c hsub₁
        · have hconf₁ := (hinv (childAddr addr hch (q₁, seg₁, sub₁))).confined
            (.floor a' q' seg' sub') hsub₁ ec hec_ed
          have hcell₁ : edgeTouches (subCellIntV addr q₁ seg₁ sub₁) ec := by
            simpa only [subCellIntV, hch, ↓reduceDIte] using hconf₁
          exact hsubCell_disj_triple htr hedge hcell₁ het_cell
  have hfloor_dir : ∀ (q : Fin 6) (seg : Fin 7) (sub : Fin 6),
      directEdge (.floor addr q seg sub) ∈ G.pathEdgeFinset (σ (.floor addr q seg sub)) := by
    intro q seg sub
    set F := PosPlayer.floor addr q seg sub
    rcases (hinv addr).floor_choice q seg sub with hdir | ⟨hch, hch_ed⟩
    · exact hdir
    · exfalso
      set child := childAddr addr hch (q, seg, sub)
      obtain ⟨e₀, he₀, _⟩ := walk_edges_nonempty_of_ne (playerSrc_ne_playerDst F) (σ F).1
      have hF_ext : F ∈ extPlayers h0 h1 σ child := by
        rw [extPlayers, mem_filter]
        refine ⟨mem_univ _, ?_, e₀, he₀, hch_ed e₀ he₀⟩
        rintro ⟨hle, _⟩; dsimp only [child, childAddr] at hle; omega
      have hext_eq : extPlayers h0 h1 σ child = {F} :=
        Subset.antisymm (hchild_ext_sub q seg sub hch) (singleton_subset_iff.mpr hF_ext)
      have hgt := (hinv child).ext_cost_gt F hF_ext
      have hcard1 : (extPlayers h0 h1 σ child).card = 1 := by rw [hext_eq, card_singleton]
      rw [hcard1, Nat.cast_one, div_one, blockScale_child] at hgt
      have hpay_gt : playerEdgeCost ε F < G.playerCost σ F :=
        hgt.trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)))
      have hadj_F : G.graph.Adj (G.src F) (G.dst F) := posGraph_adj_directEdge F
      have hdev_le :
          G.playerCost (Function.update σ F (G.singleEdgePath hadj_F)) F ≤
            playerEdgeCost ε F := by
        have hle := G.playerCost_update_singleEdge_le_cost σ F hadj_F
        have heq : G.cost s(G.src F, G.dst F) = playerEdgeCost ε F :=
          posGame_cost_directEdge h0 h1 F
        linarith
      have hnash_F := hNash F (G.singleEdgePath hadj_F)
      linarith
  refine ⟨hfloor_dir, fun q seg sub hch ↦ ?_⟩
  set F := PosPlayer.floor addr q seg sub
  set child := childAddr addr hch (q, seg, sub)
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have hp_eq : p = F := mem_singleton.mp (hchild_ext_sub q seg sub hch hp)
  subst p
  rw [extPlayers, mem_filter] at hp
  rcases hp.2.2 with ⟨ec, hec_ed, het_c⟩
  have hsing : (σ F).1.edges = [directEdge F] :=
    isPath_edges_eq_singleton_of_mem (σ F) ((G.mem_pathEdgeFinset _ _).mp (hfloor_dir q seg sub))
  rw [hsing, List.mem_singleton] at hec_ed
  subst hec_ed
  rw [directEdge_touches_blockIntV_iff] at het_c
  rcases het_c with ⟨hle, _⟩; dsimp only [child, childAddr] at hle; omega
/-- **Top-Down Equilibrium Characterization (`Lemma 2`)**:
In any pure Nash equilibrium `σ` of `posGame t ε` (`t ≥ 1`), every player `p` uses her direct edge
`directEdge p`. -/
theorem posGame_nash_all_direct {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ) :
    ∀ p : PosPlayer t, directEdge p ∈ (posGame t ε h0 h1).pathEdgeFinset (σ p) := by
  let G := posGame t ε h0 h1
  have hroof_dir := posGame_roof_direct ht h0 h1 hNash
  have hempty_all : ∀ (d : Nat) (addr : Addr t), addr.1.1 = d →
      extPlayers h0 h1 σ addr = ∅ := by
    intro d
    induction d with
    | zero =>
      intro addr hd0
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      rw [extPlayers, mem_filter] at hp
      rcases hp with ⟨_, hnot_in, ec, hec_ed, het_b⟩
      cases p with
      | roof =>
        have hsing : (σ .roof).1.edges = [directEdge .roof] :=
          isPath_edges_eq_singleton_of_mem (σ .roof)
            ((G.mem_pathEdgeFinset _ _).mp hroof_dir)
        rw [hsing, List.mem_singleton] at hec_ed
        subst hec_ed
        rw [directEdge_touches_blockIntV_iff] at het_b
        cases het_b
      | chord a _ _ | floor a _ _ _ =>
        apply hnot_in
        refine ⟨by omega, fun i ↦ ?_⟩
        exfalso; have := i.2; omega
    | succ d ih =>
      intro addr hds
      rcases addr with ⟨⟨da, hda⟩, fa⟩
      dsimp only at hds
      subst hds
      let pAddr : Addr t := ⟨⟨d, Nat.lt_of_succ_lt hda⟩, Fin.init fa⟩
      have hp_emp := ih pAddr rfl
      rcases hstep : fa (Fin.last d) with ⟨q, seg, sub⟩
      have hchild_eq :
          childAddr pAddr hda (q, seg, sub) = ⟨⟨d + 1, hda⟩, fa⟩ := by
        dsimp only [childAddr, pAddr]
        rw [← hstep, Fin.snoc_init_self]
      rw [← hchild_eq]
      exact (extPlayers_step h0 h1 hNash pAddr hp_emp).2 q seg sub hda
  intro p
  cases p with
  | roof => exact hroof_dir
  | chord addr q r =>
    exact (blockInvariant_all h0 h1 hNash addr).vacuum_chords (hempty_all addr.1.1 addr rfl) q r
  | floor addr q seg sub =>
    exact (extPlayers_step h0 h1 hNash addr (hempty_all addr.1.1 addr rfl)).1 q seg sub

private lemma posGame_socialCost_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile) :
    0 < (posGame t ε h0 h1).socialCost σ := by
  classical
  let G := posGame t ε h0 h1
  obtain ⟨e₀, he₀, _⟩ := walk_edges_nonempty_of_ne (playerSrc_ne_playerDst .roof) (σ .roof).1
  have he₀_pf : e₀ ∈ G.pathEdgeFinset (σ .roof) := (G.mem_pathEdgeFinset _ _).mpr he₀
  have he₀_es : e₀ ∈ G.graph.edgeSet := Walk.edges_subset_edgeSet (σ .roof).1 he₀
  have he₀_filt : e₀ ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e) :=
    mem_filter.mpr ⟨mem_edgeFinset.mpr he₀_es, G.edgeLoad_pos_of_mem he₀_pf⟩
  calc 0 < G.cost e₀ := posGame_cost_pos h0 h1 e₀ he₀_es
    _ ≤ ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e), G.cost e :=
        single_le_sum (fun e _ ↦ G.cost_nonneg e) he₀_filt

private lemma posGame_optSocialCost_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    0 < (posGame t ε h0 h1).optSocialCost := by
  obtain ⟨σ₀, h₀⟩ := (posGame t ε h0 h1).exists_optSocialCost_eq
  rw [← h₀]
  exact posGame_socialCost_pos h0 h1 σ₀

private lemma geom_inv_sum_telescoping {α : ℝ} (hα : α ≠ 0) (t : Nat) :
    (1 - α) * ∑ d ∈ Finset.range t, (α⁻¹) ^ (d + 1) = (α⁻¹) ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep : α * (α⁻¹) ^ (t + 1) = (α⁻¹) ^ t := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    linarith

/-- Closed-form lower bound on `(posGame t ε h0 h1).priceOfStability` for every `t ≥ 1` and
`ε ∈ (0, 1]`. -/
theorem posGame_priceOfStability_ge {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (alphaParam ε) ^ t +
        (1 + ∑ r ∈ Finset.range 4, xParam ε (7 + r)) *
          ((1 - (alphaParam ε) ^ t) / (1 - alphaParam ε)) ≤
      (posGame t ε h0 h1).priceOfStability := by
  let G := posGame t ε h0 h1
  set α := alphaParam ε
  set W := ∑ r ∈ Finset.range 4, xParam ε (7 + r)
  have hα_pos : 0 < α := alphaParam_pos h0 h1
  have hα_lt1 : α < 1 := alphaParam_lt_one h0.le h1
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have h1mα_pos : 0 < 1 - α := by linarith
  have h1mα_ne : 1 - α ≠ 0 := h1mα_pos.ne'
  have hW_nn : 0 ≤ W := sum_nonneg fun r _ ↦ xParam_nonneg h0.le h1 (7 + r)
  let C_ne : ℝ := 1 + ∑ d ∈ Finset.range t, (1 + W) * (α⁻¹) ^ (d + 1)
  let C_opt : ℝ := (α⁻¹) ^ t
  have hCne_nn : 0 ≤ C_ne := by
    dsimp only [C_ne]
    have hs_nn : 0 ≤ ∑ d ∈ Finset.range t, (1 + W) * (α⁻¹) ^ (d + 1) :=
      sum_nonneg fun d _ ↦ by positivity
    linarith
  have hdiv_le : C_ne / C_opt ≤ G.priceOfStability :=
    G.div_le_priceOfStability
      (posGame_socialCost_pos h0 h1)
      (posGame_exists_opt_le ht h0 h1)
      (fun σ_ne hNash ↦
        (posGame_socialCost_of_all_direct h0 h1 σ_ne
          (posGame_nash_all_direct ht h0 h1 hNash)).symm.le)
      hCne_nn
  have hratio_eq :
      C_ne / C_opt = α ^ t + (1 + W) * ((1 - α ^ t) / (1 - α)) := by
    dsimp only [C_ne, C_opt]
    rw [← Finset.mul_sum]
    have htel := geom_inv_sum_telescoping hα_ne t
    have hsum_eq : ∑ d ∈ Finset.range t, (α⁻¹) ^ (d + 1) = ((α⁻¹) ^ t - 1) / (1 - α) := by
      rw [eq_div_iff h1mα_ne, mul_comm]
      exact htel
    rw [hsum_eq, inv_pow]
    have hpow_ne : α ^ t ≠ 0 := pow_ne_zero t hα_ne
    field_simp [h1mα_ne, hpow_ne]
  rwa [← hratio_eq]

/-- **Headline Theorem 1 (`PoS > 7 / 3`)**:
There exists a finite simple undirected Shapley network design game `G` with distinct player
terminals, strictly positive edge costs on every graph edge, and positive optimal social cost
satisfying `(7 : ℝ) / 3 < G.priceOfStability` (strictly exceeding `348 / 155`). -/
theorem exists_shapleyNetworkGame_pos_gt_seven_thirds_aux :
    ∃ (V Player : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype Player) (_ : DecidableEq Player)
      (G : ShapleyNetworkGame V Player),
      (∀ i : Player, G.src i ≠ G.dst i) ∧
      (∀ e ∈ G.graph.edgeSet, 0 < G.cost e) ∧
      0 < G.optSocialCost ∧
      (7 : ℝ) / 3 < G.priceOfStability := by
  have h0 : (0 : ℝ) < 1 := zero_lt_one
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  have ht : 1 ≤ 8 := by decide
  refine ⟨PosVertex 8, PosPlayer 8, inferInstance, inferInstance, inferInstance, inferInstance,
    posGame 8 1 h0 h1, playerSrc_ne_playerDst, posGame_cost_pos h0 h1,
    posGame_optSocialCost_pos h0 h1, ?_⟩
  have hge := posGame_priceOfStability_ge ht h0 h1
  have hgt :
      (7 : ℝ) / 3 <
        (alphaParam 1) ^ 8 +
          (1 + ∑ r ∈ Finset.range 4, xParam 1 (7 + r)) *
            ((1 - (alphaParam 1) ^ 8) / (1 - alphaParam 1)) := by
    rw [sum_chords_xParam 1]
    unfold alphaParam a0Num a1Num
    norm_num
  exact hgt.trans_le hge

/-- **Headline Theorem 2 (`sup PoS ≥ 39745444 / 17025863 ≈ 2.3344158237`)**:
For every `δ > 0`, there exists a finite simple undirected Shapley network design game `G` with
distinct player terminals, strictly positive edge costs on every graph edge, and positive optimal
social cost satisfying `(39745444 : ℝ) / 17025863 - δ ≤ G.priceOfStability`. -/
theorem exists_shapleyNetworkGame_pos_ge_sub_aux {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V Player : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype Player) (_ : DecidableEq Player)
      (G : ShapleyNetworkGame V Player),
      (∀ i : Player, G.src i ≠ G.dst i) ∧
      (∀ e ∈ G.graph.edgeSet, 0 < G.cost e) ∧
      0 < G.optSocialCost ∧
      (39745444 : ℝ) / 17025863 - δ ≤ G.priceOfStability := by
  let ε : ℝ := min 1 (δ / 2)
  have h0 : 0 < ε := lt_min zero_lt_one (half_pos hδ)
  have h1 : ε ≤ 1 := min_le_left 1 (δ / 2)
  have hε_le : ε ≤ δ / 2 := min_le_right 1 (δ / 2)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / δ)
  let t : Nat := n + 1
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le n)
  refine ⟨PosVertex t, PosPlayer t, inferInstance, inferInstance, inferInstance, inferInstance,
    posGame t ε h0 h1, playerSrc_ne_playerDst, posGame_cost_pos h0 h1,
    posGame_optSocialCost_pos h0 h1, ?_⟩
  have hge := posGame_priceOfStability_ge ht h0 h1
  set α := alphaParam ε
  set W := ∑ r ∈ Finset.range 4, xParam ε (7 + r)
  have hα_pos : 0 < α := alphaParam_pos h0 h1
  have hα_le_half : α ≤ 1 / 2 := by
    dsimp only [α]
    unfold alphaParam a0Num a1Num
    linarith
  have h1mα_pos : 0 < 1 - α := by linarith
  let R : ℝ := (1 + W) / (1 - α)
  -- `R ≥ 39745444 / 17025863 - ε`
  have hR_ge : (39745444 : ℝ) / 17025863 - ε ≤ R := by
    dsimp only [R]
    rw [le_div_iff₀ h1mα_pos]
    dsimp only [W, α]
    rw [sum_chords_xParam ε]
    unfold alphaParam a0Num a1Num
    nlinarith
  -- `R ≤ 3`
  have hR_le3 : R ≤ 3 := by
    dsimp only [R]
    rw [div_le_iff₀ h1mα_pos]
    dsimp only [W, α]
    rw [sum_chords_xParam ε]
    unfold alphaParam a0Num a1Num
    linarith
  -- `R ≥ 1`
  have hR_ge1 : 1 ≤ R := by
    have hW_nn : 0 ≤ W := sum_nonneg fun r _ ↦ xParam_nonneg h0.le h1 (7 + r)
    dsimp only [R]
    rw [le_div_iff₀ h1mα_pos]
    linarith
  -- Finite-depth error `(R - 1) * α ^ t ≤ 2 * (1 / 2) ^ t ≤ δ / 2`
  have hpow_le : α ^ t ≤ (1 / 2 : ℝ) ^ t :=
    pow_le_pow_left₀ hα_pos.le hα_le_half t
  have h2pow_gt : (4 / δ : ℝ) < (2 : ℝ) ^ t := by
    have hnt : (n : ℝ) < (t : ℝ) := by dsimp only [t]; push_cast; linarith
    have ht_lt_pow : (t : ℝ) < (2 : ℝ) ^ t := by
      exact_mod_cast Nat.lt_two_pow_self (n := t)
    linarith
  have hhalf_pow_le : 2 * (1 / 2 : ℝ) ^ t ≤ δ / 2 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    rw [one_div, inv_pow, show 2 * ((2 : ℝ) ^ t)⁻¹ = 2 / (2 : ℝ) ^ t by ring,
      div_le_iff₀ h2pos]
    have hmul : (4 / δ) * δ < (2 : ℝ) ^ t * δ := mul_lt_mul_of_pos_right h2pow_gt hδ
    rw [div_mul_cancel₀ 4 hδ.ne'] at hmul
    linarith
  have herr_le : (R - 1) * α ^ t ≤ δ / 2 := by
    have h1_le : (R - 1) * α ^ t ≤ 2 * (1 / 2 : ℝ) ^ t := by
      calc (R - 1) * α ^ t
          ≤ (R - 1) * (1 / 2 : ℝ) ^ t :=
            mul_le_mul_of_nonneg_left hpow_le (by linarith)
        _ ≤ 2 * (1 / 2 : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1_le.trans hhalf_pow_le
  have hrewrite :
      α ^ t + (1 + W) * ((1 - α ^ t) / (1 - α)) = R - (R - 1) * α ^ t := by
    dsimp only [R]
    field_simp [h1mα_pos.ne']
    ring
  have hbound : (39745444 : ℝ) / 17025863 - δ ≤ α ^ t + (1 + W) * ((1 - α ^ t) / (1 - α)) := by
    rw [hrewrite]
    linarith
  exact hbound.trans hge

end TruthMines.Results.ShapleyNetworkDesignPoS
