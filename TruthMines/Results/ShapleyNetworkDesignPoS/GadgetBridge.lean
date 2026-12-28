module

public import TruthMines.Results.ShapleyNetworkDesignPoS.BlockInduction

/-!
# Single-Gadget Equilibrium Bridge and Full Bottom-Up Block Induction

Connects the pure-kernel 1-gadget theorems (`gadget_h0_equilibrium` and `gadget_h_pos_bound` from
`GadgetCheck.lean`) to the recursive `k = 6` block network `posGame t ε`, completing the proof of
`blockInvariant_all` for every block `addr : Addr t` in any pure Nash equilibrium `σ`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyNetworkDesignPoS

open Finset SimpleGraph

private lemma list_filter_four_eq_card {L0 L1 L2 L3 : List Nat} (e : Nat) :
    (([L0, L1, L2, L3].filter fun p ↦ p.contains e).length) =
      ((univ : Finset (Fin 4)).filter fun r : Fin 4 ↦
        ([L0, L1, L2, L3].getD r.1 []).contains e).card := by
  have huniv : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  by_cases h0 : e ∈ L0 <;> by_cases h1 : e ∈ L1 <;>
    by_cases h2 : e ∈ L2 <;> by_cases h3 : e ∈ L3 <;>
    simp [List.filter, List.getD, h0, h1, h2, h3, Finset.filter_insert, Finset.filter_singleton]

/-- Exact common crossing path across `gadgetIntV addr q` shared by all players in
`gadgetExtPlayers h0 h1 σ addr q` when nonempty. -/
lemma gadgetExtPlayers_common_crossing {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t) (q : Fin 6) {p₀ : PosPlayer t}
    (hp₀ : p₀ ∈ gadgetExtPlayers h0 h1 σ addr q) :
    ∃ Q_ext : (posGraph t).Path (gadgetVert addr q 0) (gadgetVert addr q 7),
      ∀ p ∈ gadgetExtPlayers h0 h1 σ addr q,
        (∀ e ∈ Q_ext.1.edges, e ∈ (σ p).1.edges ∧ edgeTouches (gadgetIntV addr q) e) ∧
        (∀ e ∈ (σ p).1.edges, edgeTouches (gadgetIntV addr q) e → e ∈ Q_ext.1.edges) := by
  let G := posGame t ε h0 h1
  have hTT_gad :
      IsTwoTerminal (posGraph t) (gadgetIntV addr q)
        (gadgetVert addr q 0) (gadgetVert addr q 7) :=
    isTwoTerminal_gadgetIntV addr q
  have hex_one :
      ∀ p ∈ gadgetExtPlayers h0 h1 σ addr q,
        ∃ Q : (posGraph t).Path (gadgetVert addr q 0) (gadgetVert addr q 7),
          (∀ e ∈ Q.1.edges, e ∈ (σ p).1.edges ∧ edgeTouches (gadgetIntV addr q) e) ∧
          (∀ e ∈ (σ p).1.edges, edgeTouches (gadgetIntV addr q) e → e ∈ Q.1.edges) := by
    intro p hp
    rw [gadgetExtPlayers, mem_filter] at hp
    obtain ⟨_, hnot_in, hex_e⟩ := hp
    have hs_not : G.src p ∉ gadgetIntV addr q := fun hm ↦
      hnot_in (isPlayerInGadget_of_endpoint_mem (Or.inl hm))
    have hd_not : G.dst p ∉ gadgetIntV addr q := fun hm ↦
      hnot_in (isPlayerInGadget_of_endpoint_mem (Or.inr hm))
    obtain ⟨Q, hQ_ed, hQ_all, _⟩ := hTT_gad.extract_crossing_exact (σ p) hs_not hd_not hex_e
    exact ⟨Q, hQ_ed, hQ_all⟩
  obtain ⟨Q₀, hQ₀_ed, _⟩ := hex_one p₀ hp₀
  refine ⟨Q₀, fun p hp ↦ ?_⟩
  obtain ⟨Qp, hQp_ed, hQp_all⟩ := hex_one p hp
  have hQp_eq : Qp = Q₀ := by
    apply G.nash_subpath_eq (posGame_cost_pos h0 h1) (i := p) (j := p₀) hNash Qp Q₀
    · intro e he
      exact mem_union_left _ ((G.mem_pathEdgeFinset _ _).mpr
        ((hQp_ed e ((G.mem_pathEdgeFinset _ _).mp he)).1))
    · intro e he
      exact mem_union_right _ ((G.mem_pathEdgeFinset _ _).mpr
        ((hQ₀_ed e ((G.mem_pathEdgeFinset _ _).mp he)).1))
  subst hQp_eq
  exact ⟨hQp_ed, hQp_all⟩

/-- **Single-Gadget Equilibrium Analysis**:
Assuming all child blocks under `addr` satisfy `BlockInvariant`, all floor sub-edge players at `addr`
satisfy `floor_choice`, and all 4 internal chord players of `(addr, q)` stay inside `gadgetIntV addr q`:
1. If `gadgetExtPlayers h0 h1 σ addr q = ∅`, all 4 chord players of `(addr, q)` use their direct
   chord edges.
2. Every `p ∈ gadgetExtPlayers h0 h1 σ addr q` pays strictly more than
   `(blockScale ε addr / 6) / (gadgetExtPlayers h0 h1 σ addr q).card` on edges touching
   `gadgetIntV addr q`. -/
theorem singleGadget_analysis {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t)
    (hchild : ∀ (q' : Fin 6) (seg' : Fin 7) (sub' : Fin 6) (hch : addr.1.1 + 1 < t),
      BlockInvariant h0 h1 σ (childAddr addr hch (q', seg', sub')))
    (hfloor : ∀ (q' : Fin 6) (seg' : Fin 7) (sub' : Fin 6),
      let F := PosPlayer.floor addr q' seg' sub'
      directEdge F ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q', seg', sub'))) e)
    (q : Fin 6)
    (hchord_q : ∀ r : Fin 4, ∀ e ∈ (σ (.chord addr q r)).1.edges,
      edgeTouches (gadgetIntV addr q) e) :
    (gadgetExtPlayers h0 h1 σ addr q = ∅ →
      ∀ r : Fin 4,
        directEdge (.chord addr q r) ∈
          (posGame t ε h0 h1).pathEdgeFinset (σ (.chord addr q r))) ∧
    (∀ p ∈ gadgetExtPlayers h0 h1 σ addr q,
      (blockScale ε addr / 6) / ((gadgetExtPlayers h0 h1 σ addr q).card : ℝ) <
        ∑ e ∈ ((posGame t ε h0 h1).pathEdgeFinset (σ p)).filter
            (edgeTouches (gadgetIntV addr q)),
          (posGame t ε h0 h1).cost e / ((posGame t ε h0 h1).edgeLoad σ e : ℝ)) := by
  let G := posGame t ε h0 h1
  set ExtQ := gadgetExtPlayers h0 h1 σ addr q
  set h : Nat := ExtQ.card
  have hb_pos : 0 < blockScale ε addr := blockScale_pos h0 h1 addr
  have ha_pos : 0 < alphaParam ε := alphaParam_pos h0 h1
  set scaleQ : ℝ := blockScale ε addr / (6 * alphaParam ε)
  have hscaleQ_pos : 0 < scaleQ := by positivity
  -- Project the 4 internal chord players' paths to `genVPaths`.
  let Pch (r : Fin 4) : (posGraph t).Path
      (gadgetVert addr q ⟨r.1, by omega⟩) (gadgetVert addr q ⟨r.1 + 4, by omega⟩) :=
    σ (.chord addr q r)
  let vp (r : Fin 4) : List Nat := projectGadgetPath addr q (Pch r)
  have hvp_spec : ∀ r : Fin 4,
      vp r ∈ genVPaths r.1 (r.1 + 4) ∧
      (vp r).Nodup ∧
      (∀ r' : Fin 4, (7 + r'.1) ∈ edgesOfVPath (vp r) ↔
        directEdge (.chord addr q r') ∈ (σ (.chord addr q r)).1.edges) ∧
      (∀ seg : Fin 7, seg.1 ∈ edgesOfVPath (vp r) ↔
        ∃ e ∈ (σ (.chord addr q r)).1.edges, edgeTouches (segIntV addr q seg) e) :=
    fun r ↦ projectGadgetPath_spec addr q (Pch r) (hchord_q r)
  have hvp_prop : ∀ r₁ r₂ : Fin 4, vpathProper (vp r₁) (vp r₂) = true :=
    fun r₁ r₂ ↦ vpathProper_projectGadgetPath h0 h1 hNash addr q
      (Pch r₁) (Pch r₂) (fun _ he ↦ he) (fun _ he ↦ he)
  set eprof : List (List Nat) :=
    [vp 0, vp 1, vp 2, vp 3].map edgesOfVPath
  have heprof_get : ∀ r : Fin 4, eprof.getD r.1 [] = edgesOfVPath (vp r) := by
    intro r; fin_cases r <;> rfl
  -- Shared cost-translation core parameterized by `(ex : List Nat)` satisfying external load characterization.
  have hcore :
      ∀ (ex : List Nat),
        (∀ r : Fin 4,
          (ExtQ.filter fun p ↦ directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p)).card =
            if ex.contains (7 + r.1) then h else 0) →
        (∀ seg : Fin 7,
          (ExtQ.filter fun p ↦
            ∃ e ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) e).card ≤
            if ex.contains seg.1 then h else 0) →
        (∀ r : Fin 4,
          G.edgeLoad σ (directEdge (.chord addr q r)) = edgeLoadIn eprof ex h (7 + r.1)) ∧
        (∀ (player : PosPlayer t) {u_s u_t : Fin 8}
            (P : (posGraph t).Path (gadgetVert addr q u_s) (gadgetVert addr q u_t)),
          (¬ ∃ seg sub,
            ∃ hch : addr.1.1 + 1 < t,
              IsPlayerInBlock (childAddr addr hch (q, seg, sub)) player) →
          (∀ e ∈ P.1.edges, e ∈ (σ player).1.edges ∧ edgeTouches (gadgetIntV addr q) e) →
          scaleQ * ∑ m ∈ (edgesOfVPath (projectGadgetPath addr q P)).toFinset,
              xParam ε m / (edgeLoadIn eprof ex h m : ℝ) ≤
            ∑ e' ∈ (G.pathEdgeFinset (σ player)).filter (edgeTouches (gadgetIntV addr q)),
              G.cost e' / (G.edgeLoad σ e' : ℝ)) := by
    intro ex hext_ch hext_seg
    have hch_load : ∀ r : Fin 4,
        G.edgeLoad σ (directEdge (.chord addr q r)) = edgeLoadIn eprof ex h (7 + r.1) := by
      intro r
      unfold ShapleyNetworkGame.edgeLoad
      set S := univ.filter (fun p : PosPlayer t ↦
        directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p))
      have hsplit :
          (S.filter (IsPlayerInGadget addr q)).card +
            (S.filter fun p ↦ ¬ IsPlayerInGadget addr q p).card = S.card := by
        have hdisj : Disjoint (S.filter (IsPlayerInGadget addr q))
            (S.filter fun p ↦ ¬ IsPlayerInGadget addr q p) :=
          disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
        have hun : S.filter (IsPlayerInGadget addr q) ∪
            S.filter (fun p ↦ ¬ IsPlayerInGadget addr q p) = S := by
          ext p; simp only [mem_union, mem_filter]; tauto
        rw [← card_union_of_disjoint hdisj, hun]
      have hSout :
          S.filter (fun p ↦ ¬ IsPlayerInGadget addr q p) =
            ExtQ.filter (fun p ↦ directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p)) := by
        ext p
        simp only [S, ExtQ, gadgetExtPlayers, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hp_mem, hnot_in⟩
          refine ⟨⟨hnot_in, directEdge (.chord addr q r), (G.mem_pathEdgeFinset _ _).mp hp_mem, ?_⟩,
            hp_mem⟩
          exact (directEdge_touches_gadgetIntV_iff addr q _).mpr (Or.inl ⟨rfl, rfl⟩)
        · rintro ⟨⟨hnot_in, _⟩, hp_mem⟩
          exact ⟨hp_mem, hnot_in⟩
      have hSin :
          (S.filter (IsPlayerInGadget addr q)).card =
            ((univ : Finset (Fin 4)).filter fun r' : Fin 4 ↦
              (eprof.getD r'.1 []).contains (7 + r.1)).card := by
        let emb : Fin 4 ↪ PosPlayer t :=
          ⟨PosPlayer.chord addr q, fun r₁ r₂ h_eq ↦ by injection h_eq⟩
        have himg :
            S.filter (IsPlayerInGadget addr q) =
              ((univ : Finset (Fin 4)).filter fun r' : Fin 4 ↦
                (eprof.getD r'.1 []).contains (7 + r.1)).map emb := by
          ext p
          simp only [S, mem_filter, mem_univ, true_and, mem_map, emb]
          constructor
          · rintro ⟨hp_mem, hin_p⟩
            have hp_ed : directEdge (.chord addr q r) ∈ (σ p).1.edges :=
              (G.mem_pathEdgeFinset _ _).mp hp_mem
            have hnot_seg : ∀ seg' : Fin 7,
                ¬ edgeTouches (segIntV addr q seg') (directEdge (.chord addr q r)) := by
              intro seg'
              rw [directEdge_touches_segIntV_iff]
              rintro ⟨_, hlt, _⟩; omega
            cases p with
            | roof => cases hin_p
            | chord a' q' r' =>
              rcases hin_p with ⟨ha', hq'⟩ | ⟨seg', sub', hu⟩
              · subst a'; subst q'
                refine ⟨r', ?_, rfl⟩
                rw [heprof_get r', List.contains_iff_mem]
                exact ((hvp_spec r').2.2.1 r).mpr hp_ed
              · exfalso
                have hch : addr.1.1 + 1 < t := by
                  rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
                have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg', sub') a').mp hu
                have hconf := (hchild q seg' sub' hch).confined (.chord a' q' r') hsub_ch _ hp_ed
                have hseg : edgeTouches (segIntV addr q seg') (directEdge (.chord addr q r)) := by
                  rcases hconf with ⟨v, hv_c, hv_e⟩
                  exact ⟨v, subCellIntV_subset_segIntV addr q seg' sub'
                    (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c), hv_e⟩
                exact hnot_seg seg' hseg
            | floor a' q' seg' sub' =>
              exfalso
              rcases hin_p with ⟨ha', hq'⟩ | ⟨seg'', sub'', hu⟩
              · subst a'; subst q'
                exact hnot_seg seg'
                  (floor_confined_of_choice (hfloor q seg' sub') _ hp_ed)
              · have hch : addr.1.1 + 1 < t := by
                  rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
                have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg'', sub'') a').mp hu
                have hconf := (hchild q seg'' sub'' hch).confined
                  (.floor a' q' seg' sub') hsub_ch _ hp_ed
                have hseg : edgeTouches (segIntV addr q seg'') (directEdge (.chord addr q r)) := by
                  rcases hconf with ⟨v, hv_c, hv_e⟩
                  exact ⟨v, subCellIntV_subset_segIntV addr q seg'' sub''
                    (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c), hv_e⟩
                exact hnot_seg seg'' hseg
          · rintro ⟨r', hr', rfl⟩
            rw [heprof_get r', List.contains_iff_mem] at hr'
            exact ⟨(G.mem_pathEdgeFinset _ _).mpr (((hvp_spec r').2.2.1 r).mp hr'),
              Or.inl ⟨rfl, rfl⟩⟩
        rw [himg, card_map]
      have hlist4 :
          (eprof.filter fun p ↦ p.contains (7 + r.1)).length =
            ((univ : Finset (Fin 4)).filter fun r' : Fin 4 ↦
              (eprof.getD r'.1 []).contains (7 + r.1)).card := by
        simpa only [eprof, List.map] using
          list_filter_four_eq_card (L0 := edgesOfVPath (vp 0))
            (L1 := edgesOfVPath (vp 1)) (L2 := edgesOfVPath (vp 2))
            (L3 := edgesOfVPath (vp 3)) (7 + r.1)
      have hnot_lt7 : ¬ (7 + r.1 < 7) := by omega
      rw [← hsplit, hSin, ← hlist4, hSout, hext_ch r]
      simp only [edgeLoadIn, hnot_lt7, ↓reduceIte, zero_add]
    refine ⟨hch_load, ?_⟩
    -- Macro-path payment lower bound for any gadget-confined sub-path `P` of `σ player`.
    intro player u_s u_t P hnot_child_player hP_ed
    obtain ⟨_, _, hP_ch, hP_seg⟩ :=
      projectGadgetPath_spec addr q P (fun e he ↦ (hP_ed e he).2)
    set pr := edgesOfVPath (projectGadgetPath addr q P)
    let macroSet (m : Nat) : Finset (Sym2 (PosVertex t)) :=
      if hm7 : m < 7 then
        (G.pathEdgeFinset (σ player)).filter (edgeTouches (segIntV addr q ⟨m, hm7⟩))
      else if hm11 : m < 11 then
        (G.pathEdgeFinset (σ player)).filter
          (fun e ↦ e = directEdge (.chord addr q ⟨m - 7, by omega⟩))
      else ∅
    have hmacro_sub : ∀ m ∈ pr.toFinset,
        macroSet m ⊆ (G.pathEdgeFinset (σ player)).filter (edgeTouches (gadgetIntV addr q)) := by
      intro m _ e he
      dsimp only [macroSet] at he
      split_ifs at he with hm7 hm11
      · rw [mem_filter] at he ⊢
        rcases he.2 with ⟨v, hv_s, hv_e⟩
        exact ⟨he.1, v, segIntV_subset_gadgetIntV addr q ⟨m, hm7⟩ hv_s, hv_e⟩
      · rw [mem_filter] at he ⊢
        rcases he with ⟨he1, rfl⟩
        exact ⟨he1, (directEdge_touches_gadgetIntV_iff addr q _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · cases notMem_empty e he
    have hmacro_disj :
        Set.PairwiseDisjoint (pr.toFinset : Set Nat) macroSet := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun, macroSet]
      rw [Finset.disjoint_left]
      intro e he1 he2
      split_ifs at he1 with h1_7 h1_11 <;> split_ifs at he2 with h2_7 h2_11
      · rw [mem_filter] at he1 he2
        have hseg_ne : (⟨m₁, h1_7⟩ : Fin 7) ≠ ⟨m₂, h2_7⟩ := fun h_eq ↦
          hne (congrArg Fin.val h_eq)
        exact edgeTouches_segIntV_disjoint addr q hseg_ne
          (Walk.edges_subset_edgeSet (σ player).1 ((G.mem_pathEdgeFinset _ _).mp he1.1))
          he1.2 he2.2
      · rw [mem_filter] at he1 he2
        rw [he2.2, directEdge_touches_segIntV_iff] at he1
        rcases he1.2 with ⟨_, hlt, _⟩; omega
      · exact notMem_empty e he2
      · rw [mem_filter] at he1 he2
        rw [he1.2, directEdge_touches_segIntV_iff] at he2
        rcases he2.2 with ⟨_, hlt, _⟩; omega
      · rw [mem_filter] at he1 he2
        have heq_ch := directEdge_injective (he1.2.symm.trans he2.2)
        injection heq_ch with _ _ hr_eq
        have hv := congrArg Fin.val hr_eq
        dsimp only at hv; omega
      · exact notMem_empty e he2
      · exact notMem_empty e he1
      · exact notMem_empty e he1
      · exact notMem_empty e he1
    -- Per-macro-edge cost bound: `scaleQ * (xParam ε m / edgeLoadIn eprof ex h m) ≤ ∑ e' ∈ macroSet m, ...`
    have hper_m : ∀ m ∈ pr.toFinset,
        scaleQ * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ)) ≤
          ∑ e' ∈ macroSet m, G.cost e' / (G.edgeLoad σ e' : ℝ) := by
      intro m hm_fin
      have hm_mem : m ∈ pr := List.mem_toFinset.mp hm_fin
      have hm_lt11 : m < 11 := mem_edgesOfVPath_lt hm_mem
      by_cases hm7 : m < 7
      · -- Floor segment `seg = ⟨m, hm7⟩`: sum across its 6 disjoint sub-cells `sub : Fin 6`!
        let seg : Fin 7 := ⟨m, hm7⟩
        have hseg_touch : ∃ e ∈ P.1.edges, edgeTouches (segIntV addr q seg) e :=
          (hP_seg seg).mp hm_mem
        have hTT_seg := isTwoTerminal_segIntV addr q seg
        obtain ⟨Q_seg, hQseg_ed, _⟩ :=
          hTT_seg.extract_crossing P
            (gadgetVert_notMem_segIntV addr q q u_s seg)
            (gadgetVert_notMem_segIntV addr q q u_t seg) hseg_touch
        let inCell (sub : Fin 6) (e : Sym2 (PosVertex t)) : Prop :=
          e = directEdge (.floor addr q seg sub) ∨ edgeTouches (subCellIntV addr q seg sub) e
        let _ : ∀ sub e, Decidable (inCell sub e) := fun _ _ ↦ by unfold inCell; infer_instance
        -- Upper bound `≤ edgeLoadIn eprof ex h m` on players outside `child_sub` touching cell `sub`.
        have hcell_players_le :
            ∀ (sub : Fin 6) (Cand : Finset (PosPlayer t)),
              (∀ p ∈ Cand,
                (¬ ∃ hch : addr.1.1 + 1 < t,
                  IsPlayerInBlock (childAddr addr hch (q, seg, sub)) p) ∧
                ∃ ep ∈ (σ p).1.edges, inCell sub ep) →
              Cand.card ≤ edgeLoadIn eprof ex h m := by
          intro sub Cand hCand
          set F_sub := PosPlayer.floor addr q seg sub
          -- Partition `Cand` into `{F_sub}`, internal chords of `(addr, q)` touching `seg`, and `ExtQ` touching `seg`.
          let C_fl : Finset (PosPlayer t) := {F_sub}
          let C_ch : Finset (PosPlayer t) :=
            ((univ : Finset (Fin 4)).filter fun r' : Fin 4 ↦
              (eprof.getD r'.1 []).contains m).image (PosPlayer.chord addr q)
          let C_ext : Finset (PosPlayer t) :=
            ExtQ.filter fun p ↦ ∃ ep ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) ep
          have hCand_sub : Cand ⊆ C_fl ∪ C_ch ∪ C_ext := by
            intro p hp
            obtain ⟨hnot_c_p, ep, hep_ed, hep_cell⟩ := hCand p hp
            have hep_seg : edgeTouches (segIntV addr q seg) ep := by
              rcases hep_cell with rfl | htc
              · exact (directEdge_touches_segIntV_iff addr q seg F_sub).mpr
                  (Or.inl ⟨rfl, rfl, rfl⟩)
              · rcases htc with ⟨v, hv_c, hv_e⟩
                exact ⟨v, subCellIntV_subset_segIntV addr q seg sub hv_c, hv_e⟩
            by_cases hin_g : IsPlayerInGadget addr q p
            · apply mem_union_left
              cases p with
              | roof => cases hin_g
              | chord a' q' r' =>
                rcases hin_g with ⟨ha', hq'⟩ | ⟨seg', sub', hu⟩
                · subst a'; subst q'
                  apply mem_union_right
                  rw [mem_image]
                  refine ⟨r', ?_, rfl⟩
                  rw [mem_filter, heprof_get r', List.contains_iff_mem]
                  exact ⟨mem_univ _, ((hvp_spec r').2.2.2 seg).mpr ⟨ep, hep_ed, hep_seg⟩⟩
                · exfalso
                  have hch : addr.1.1 + 1 < t := by
                    rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
                  have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg', sub') a').mp hu
                  have hconf := (hchild q seg' sub' hch).confined
                    (.chord a' q' r') hsub_ch _ hep_ed
                  by_cases hss : seg' = seg ∧ sub' = sub
                  · rcases hss with ⟨hseg', hsub'⟩
                    subst seg'; subst sub'
                    exact hnot_c_p ⟨hch, hsub_ch⟩
                  · have hconf_cell : edgeTouches (subCellIntV addr q seg' sub') ep := by
                      simpa only [subCellIntV, hch, ↓reduceDIte] using hconf
                    have hedge : ep ∈ (posGraph t).edgeSet :=
                      Walk.edges_subset_edgeSet (σ _).1 hep_ed
                    by_cases hseg_eq : seg' = seg
                    · subst seg'
                      have hsub_ne : sub' ≠ sub := fun h_eq ↦ hss ⟨rfl, h_eq⟩
                      rcases hep_cell with rfl | htc
                      · rw [directEdge_touches_subCellIntV_iff] at hconf_cell
                        rcases hconf_cell with ⟨_, hle, _⟩
                        dsimp only [childAddr] at hle; omega
                      · exact edgeTouches_subCellIntV_disjoint addr q seg hsub_ne
                          hedge hconf_cell htc
                    · have hconf_seg : edgeTouches (segIntV addr q seg') ep := by
                        rcases hconf_cell with ⟨v, hv_c, hv_e⟩
                        exact ⟨v, subCellIntV_subset_segIntV addr q seg' sub' hv_c, hv_e⟩
                      exact edgeTouches_segIntV_disjoint addr q hseg_eq hedge hconf_seg hep_seg
              | floor a' q' seg' sub' =>
                rcases hin_g with ⟨ha', hq'⟩ | ⟨seg'', sub'', hu⟩
                · subst a'; subst q'
                  by_cases hss : seg' = seg ∧ sub' = sub
                  · rcases hss with ⟨hseg', hsub'⟩
                    subst seg'; subst sub'
                    exact mem_union_left _ (mem_singleton_self _)
                  · exfalso
                    have hedge : ep ∈ (posGraph t).edgeSet :=
                      Walk.edges_subset_edgeSet (σ _).1 hep_ed
                    by_cases hseg_eq : seg' = seg
                    · subst seg'
                      have hsub_ne : sub' ≠ sub := fun h_eq ↦ hss ⟨rfl, h_eq⟩
                      rcases hfloor q seg sub' with hdir' | ⟨hch, hch_ed⟩
                      · have hsing : (σ (.floor addr q seg sub')).1.edges =
                            [directEdge (.floor addr q seg sub')] :=
                          isPath_edges_eq_singleton_of_mem (σ _)
                            ((G.mem_pathEdgeFinset _ _).mp hdir')
                        rw [hsing, List.mem_singleton] at hep_ed
                        subst hep_ed
                        rcases hep_cell with heq_d | htc
                        · exact hsub_ne (by cases directEdge_injective heq_d; rfl)
                        · rw [directEdge_touches_subCellIntV_iff] at htc
                          rcases htc with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
                      · have hconf_cell : edgeTouches (subCellIntV addr q seg sub') ep := by
                          simpa only [subCellIntV, hch, ↓reduceDIte] using hch_ed ep hep_ed
                        rcases hep_cell with rfl | htc
                        · rw [directEdge_touches_subCellIntV_iff] at hconf_cell
                          rcases hconf_cell with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
                        · exact edgeTouches_subCellIntV_disjoint addr q seg hsub_ne
                            hedge hconf_cell htc
                    · exact edgeTouches_segIntV_disjoint addr q hseg_eq hedge
                        (floor_confined_of_choice (hfloor q seg' sub') ep hep_ed) hep_seg
                · exfalso
                  have hch : addr.1.1 + 1 < t := by
                    rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
                  have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg'', sub'') a').mp hu
                  have hconf := (hchild q seg'' sub'' hch).confined
                    (.floor a' q' seg' sub') hsub_ch _ hep_ed
                  by_cases hss : seg'' = seg ∧ sub'' = sub
                  · rcases hss with ⟨hseg'', hsub''⟩
                    subst seg''; subst sub''
                    exact hnot_c_p ⟨hch, hsub_ch⟩
                  · have hconf_cell : edgeTouches (subCellIntV addr q seg'' sub'') ep := by
                      simpa only [subCellIntV, hch, ↓reduceDIte] using hconf
                    have hedge : ep ∈ (posGraph t).edgeSet :=
                      Walk.edges_subset_edgeSet (σ _).1 hep_ed
                    by_cases hseg_eq : seg'' = seg
                    · subst seg''
                      have hsub_ne : sub'' ≠ sub := fun h_eq ↦ hss ⟨rfl, h_eq⟩
                      rcases hep_cell with rfl | htc
                      · rw [directEdge_touches_subCellIntV_iff] at hconf_cell
                        rcases hconf_cell with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
                      · exact edgeTouches_subCellIntV_disjoint addr q seg hsub_ne
                          hedge hconf_cell htc
                    · have hconf_seg : edgeTouches (segIntV addr q seg'') ep := by
                        rcases hconf_cell with ⟨v, hv_c, hv_e⟩
                        exact ⟨v, subCellIntV_subset_segIntV addr q seg'' sub'' hv_c, hv_e⟩
                      exact edgeTouches_segIntV_disjoint addr q hseg_eq hedge hconf_seg hep_seg
            · apply mem_union_right
              dsimp only [C_ext]
              rw [mem_filter]
              refine ⟨?_, ep, hep_ed, hep_seg⟩
              dsimp only [ExtQ]
              rw [gadgetExtPlayers, mem_filter]
              rcases hep_seg with ⟨v, hv_s, hv_e⟩
              exact ⟨mem_univ _, hin_g, ep, hep_ed, v,
                segIntV_subset_gadgetIntV addr q seg hv_s, hv_e⟩
          have hcard_fl : C_fl.card = 1 := card_singleton F_sub
          have hcard_ch : C_ch.card = (eprof.filter fun p ↦ p.contains m).length := by
            rw [card_image_of_injective _ (fun r₁ r₂ h_eq ↦ by injection h_eq)]
            simpa only [eprof, List.map] using
              (list_filter_four_eq_card (L0 := edgesOfVPath (vp 0))
                (L1 := edgesOfVPath (vp 1)) (L2 := edgesOfVPath (vp 2))
                (L3 := edgesOfVPath (vp 3)) m).symm
          have hcard_ext : C_ext.card ≤ if ex.contains m then h else 0 := hext_seg seg
          calc Cand.card
              ≤ (C_fl ∪ C_ch ∪ C_ext).card := card_le_card hCand_sub
            _ ≤ (C_fl ∪ C_ch).card + C_ext.card := card_union_le _ _
            _ ≤ C_fl.card + C_ch.card + C_ext.card := by
                have := card_union_le C_fl C_ch; omega
            _ ≤ 1 + (eprof.filter fun p ↦ p.contains m).length +
                  (if ex.contains m then h else 0) := by
                rw [hcard_fl, hcard_ch]; omega
            _ = edgeLoadIn eprof ex h m := by
                simp only [edgeLoadIn, hm7, ↓reduceIte]
        -- Each of the 6 sub-cells `sub : Fin 6` contributes `≥ (scaleQ / 6) * xParam ε m / edgeLoadIn ...`
        have hper_sub : ∀ sub : Fin 6,
            (scaleQ / 6) * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ)) ≤
              ∑ e' ∈ (macroSet m).filter (inCell sub),
                G.cost e' / (G.edgeLoad σ e' : ℝ) := by
          intro sub
          set F_sub := PosPlayer.floor addr q seg sub
          have h0_L : gadgetVert addr q seg.castSucc ∈ subCellLeftSet addr q seg sub := by
            rw [← subVert_zero, subVert_mem_subCellLeftSet_iff]; omega
          have h6_notL : gadgetVert addr q seg.succ ∉ subCellLeftSet addr q seg sub := by
            rw [← subVert_six, subVert_mem_subCellLeftSet_iff]; omega
          have hcross_sub := walk_crosses_subCell addr q seg sub Q_seg.1
            (fun e he ↦ (hQseg_ed e he).2) h0_L h6_notL
          have hc_sub_eq : playerEdgeCost ε F_sub = (scaleQ / 6) * xParam ε m := by
            dsimp only [F_sub, playerEdgeCost, scaleQ, seg]
            have ha_ne : alphaParam ε ≠ 0 := ha_pos.ne'
            field_simp [ha_ne]
            ring
          have hc_sub_pos : 0 < (scaleQ / 6) * xParam ε m := by
            rw [← hc_sub_eq]; exact playerEdgeCost_pos h0 h1 F_sub
          rcases hcross_sub with hd_sub | ⟨ec, hec_Q, htc_sub⟩
          · -- Direct sub-edge `directEdge F_sub` is traversed!
            have hd_in_P : directEdge F_sub ∈ (σ player).1.edges :=
              (hP_ed _ (hQseg_ed _ hd_sub).1).1
            have hload_le : G.edgeLoad σ (directEdge F_sub) ≤ edgeLoadIn eprof ex h m := by
              apply hcell_players_le sub
              intro p hp
              rw [mem_filter] at hp
              have hp_ed : directEdge F_sub ∈ (σ p).1.edges := (G.mem_pathEdgeFinset _ _).mp hp.2
              refine ⟨?_, directEdge F_sub, hp_ed, Or.inl rfl⟩
              rintro ⟨hch, hp_in_c⟩
              have hconf := (hchild q seg sub hch).confined p hp_in_c _ hp_ed
              rw [directEdge_touches_blockIntV_iff] at hconf
              rcases hconf with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
            have hload_pos : 0 < G.edgeLoad σ (directEdge F_sub) :=
              G.edgeLoad_pos_of_mem ((G.mem_pathEdgeFinset _ _).mpr hd_in_P)
            have hd_mem_filt : directEdge F_sub ∈ (macroSet m).filter (inCell sub) := by
              rw [mem_filter]
              refine ⟨?_, Or.inl rfl⟩
              dsimp only [macroSet]
              simp only [hm7, ↓reduceDIte, mem_filter]
              exact ⟨(G.mem_pathEdgeFinset _ _).mpr hd_in_P,
                (directEdge_touches_segIntV_iff addr q seg F_sub).mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
            calc (scaleQ / 6) * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ))
                = ((scaleQ / 6) * xParam ε m) / (edgeLoadIn eprof ex h m : ℝ) := by ring
              _ ≤ G.cost (directEdge F_sub) / (G.edgeLoad σ (directEdge F_sub) : ℝ) := by
                  rw [posGame_cost_directEdge h0 h1 F_sub, hc_sub_eq]
                  exact div_le_div_of_nonneg_left hc_sub_pos.le
                    (Nat.cast_pos.mpr hload_pos) (by exact_mod_cast hload_le)
              _ ≤ ∑ e' ∈ (macroSet m).filter (inCell sub),
                    G.cost e' / (G.edgeLoad σ e' : ℝ) :=
                  single_le_sum (fun e' _ ↦ div_nonneg (G.cost_nonneg e') (Nat.cast_nonneg _))
                    hd_mem_filt
          · -- Child under-block `child_sub` is crossed!
            unfold subCellIntV at htc_sub
            split_ifs at htc_sub with hch
            · set child_s := childAddr addr hch (q, seg, sub)
              have hec_pl : ec ∈ (σ player).1.edges := (hP_ed _ (hQseg_ed _ hec_Q).1).1
              have hpl_ext : player ∈ extPlayers h0 h1 σ child_s := by
                rw [extPlayers, mem_filter]
                exact ⟨mem_univ _, fun h_in ↦ hnot_child_player ⟨seg, sub, hch, h_in⟩,
                  ec, hec_pl, htc_sub⟩
              have hext_le : (extPlayers h0 h1 σ child_s).card ≤ edgeLoadIn eprof ex h m := by
                apply hcell_players_le sub
                intro p hp
                rw [extPlayers, mem_filter] at hp
                obtain ⟨_, hnot_in_c, ep, hep_ed, hep_tc⟩ := hp
                refine ⟨?_, ep, hep_ed, Or.inr (by simpa only [subCellIntV, hch, ↓reduceDIte] using hep_tc)⟩
                rintro ⟨hch', hin'⟩
                exact hnot_in_c hin'
              have hext_pos : 0 < (extPlayers h0 h1 σ child_s).card :=
                card_pos.mpr ⟨player, hpl_ext⟩
              have hgt_c := (hchild q seg sub hch).ext_cost_gt player hpl_ext
              have hscale_c : blockScale ε child_s = (scaleQ / 6) * xParam ε m := by
                rw [blockScale_child, ← hc_sub_eq]
                rfl
              have hsub_filt :
                  (G.pathEdgeFinset (σ player)).filter (edgeTouches (blockIntV child_s)) ⊆
                    (macroSet m).filter (inCell sub) := by
                intro e' he'
                rw [mem_filter] at he' ⊢
                have hcell' : edgeTouches (subCellIntV addr q seg sub) e' := by
                  simpa only [subCellIntV, hch, ↓reduceDIte] using he'.2
                refine ⟨?_, Or.inr hcell'⟩
                dsimp only [macroSet]
                simp only [hm7, ↓reduceDIte, mem_filter]
                rcases hcell' with ⟨v, hv_c, hv_e⟩
                exact ⟨he'.1, v, subCellIntV_subset_segIntV addr q seg sub hv_c, hv_e⟩
              calc (scaleQ / 6) * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ))
                  = ((scaleQ / 6) * xParam ε m) / (edgeLoadIn eprof ex h m : ℝ) := by ring
                _ ≤ blockScale ε child_s / ((extPlayers h0 h1 σ child_s).card : ℝ) := by
                    rw [hscale_c]
                    exact div_le_div_of_nonneg_left hc_sub_pos.le
                      (Nat.cast_pos.mpr hext_pos) (by exact_mod_cast hext_le)
                _ ≤ ∑ e' ∈ (G.pathEdgeFinset (σ player)).filter (edgeTouches (blockIntV child_s)),
                      G.cost e' / (G.edgeLoad σ e' : ℝ) := hgt_c.le
                _ ≤ ∑ e' ∈ (macroSet m).filter (inCell sub),
                      G.cost e' / (G.edgeLoad σ e' : ℝ) :=
                    sum_le_sum_of_subset_of_nonneg hsub_filt
                      (fun e' _ _ ↦ div_nonneg (G.cost_nonneg e') (Nat.cast_nonneg _))
            · simp [edgeTouches] at htc_sub
        have hsub_disj :
            Set.PairwiseDisjoint ((univ : Finset (Fin 6)) : Set (Fin 6))
              (fun sub ↦ (macroSet m).filter (inCell sub)) := by
          intro s₁ _ s₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e' he1 he2
          rw [mem_filter] at he1 he2
          have hm_mem1 : e' ∈ G.pathEdgeFinset (σ player) := by
            dsimp only [macroSet] at he1
            simp only [hm7, ↓reduceDIte, mem_filter] at he1
            exact he1.1.1
          have hedge : e' ∈ (posGraph t).edgeSet :=
            Walk.edges_subset_edgeSet (σ player).1 ((G.mem_pathEdgeFinset _ _).mp hm_mem1)
          rcases he1.2 with rfl | ht1 <;> rcases he2.2 with heq2 | ht2
          · exact hne (by cases directEdge_injective heq2; rfl)
          · rw [directEdge_touches_subCellIntV_iff] at ht2
            rcases ht2 with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
          · rw [heq2, directEdge_touches_subCellIntV_iff] at ht1
            rcases ht1 with ⟨_, hle, _⟩; dsimp only [childAddr] at hle; omega
          · exact edgeTouches_subCellIntV_disjoint addr q seg hne hedge ht1 ht2
        have hbi_m :
            (univ : Finset (Fin 6)).biUnion (fun sub ↦ (macroSet m).filter (inCell sub)) ⊆
              macroSet m := by
          intro e' he'
          rw [mem_biUnion] at he'
          rcases he' with ⟨_, _, hf⟩
          exact (mem_filter.mp hf).1
        calc scaleQ * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ))
            = ∑ _ : Fin 6, (scaleQ / 6) * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ)) := by
                simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
                ring
          _ ≤ ∑ sub : Fin 6, ∑ e' ∈ (macroSet m).filter (inCell sub),
                G.cost e' / (G.edgeLoad σ e' : ℝ) :=
              sum_le_sum (fun sub _ ↦ hper_sub sub)
          _ = ∑ e' ∈ (univ : Finset (Fin 6)).biUnion (fun sub ↦ (macroSet m).filter (inCell sub)),
                G.cost e' / (G.edgeLoad σ e' : ℝ) :=
              (sum_biUnion hsub_disj).symm
          _ ≤ ∑ e' ∈ macroSet m, G.cost e' / (G.edgeLoad σ e' : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hbi_m
                (fun e' _ _ ↦ div_nonneg (G.cost_nonneg e') (Nat.cast_nonneg _))
      · -- Direct chord macro-edge `7 ≤ m < 11`: `r = ⟨m - 7, _⟩`!
        let r : Fin 4 := ⟨m - 7, by omega⟩
        have hm_eq : m = 7 + r.1 := by dsimp only [r]; omega
        have hch_in_P : directEdge (.chord addr q r) ∈ P.1.edges := by
          apply (hP_ch r).mp
          rwa [← hm_eq]
        have hch_in_pl : directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ player) :=
          (G.mem_pathEdgeFinset _ _).mpr (hP_ed _ hch_in_P).1
        have hmacro_eq : macroSet m = {directEdge (.chord addr q r)} := by
          dsimp only [macroSet]
          simp only [hm7, hm_lt11, ↓reduceDIte]
          ext e'
          simp only [mem_filter, mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hch_in_pl, h⟩⟩
        rw [hmacro_eq, sum_singleton, posGame_cost_directEdge h0 h1 (.chord addr q r),
          hch_load r, ← hm_eq]
        dsimp only [playerEdgeCost, scaleQ, r]
        have hm_sub : 7 + (m - 7) = m := by omega
        rw [hm_sub]
        apply le_of_eq
        ring
    have hbi_all :
        pr.toFinset.biUnion macroSet ⊆
          (G.pathEdgeFinset (σ player)).filter (edgeTouches (gadgetIntV addr q)) := by
      intro e' he'
      rw [mem_biUnion] at he'
      rcases he' with ⟨m, hm, hmem⟩
      exact hmacro_sub m hm hmem
    calc scaleQ * ∑ m ∈ pr.toFinset, xParam ε m / (edgeLoadIn eprof ex h m : ℝ)
        = ∑ m ∈ pr.toFinset, scaleQ * (xParam ε m / (edgeLoadIn eprof ex h m : ℝ)) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ pr.toFinset, ∑ e' ∈ macroSet m, G.cost e' / (G.edgeLoad σ e' : ℝ) :=
          sum_le_sum hper_m
      _ = ∑ e' ∈ pr.toFinset.biUnion macroSet, G.cost e' / (G.edgeLoad σ e' : ℝ) :=
          (sum_biUnion hmacro_disj).symm
      _ ≤ ∑ e' ∈ (G.pathEdgeFinset (σ player)).filter (edgeTouches (gadgetIntV addr q)),
            G.cost e' / (G.edgeLoad σ e' : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hbi_all
            (fun e' _ _ ↦ div_nonneg (G.cost_nonneg e') (Nat.cast_nonneg _))
  -- Helper ruling out any `r < 4` chord deviation witness using `hNash`.
  have hno_dev_witness :
      ∀ (ex : List Nat),
        (∀ r : Fin 4, G.edgeLoad σ (directEdge (.chord addr q r)) =
          edgeLoadIn eprof ex h (7 + r.1)) →
        (∀ (r : Fin 4),
          scaleQ * ∑ m ∈ (eprof.getD r.1 []).toFinset,
              xParam ε m / (edgeLoadIn eprof ex h m : ℝ) ≤
            G.playerCost σ (.chord addr q r)) →
        ¬ ∃ r < 4,
            (7 + r) ∉ eprof.getD r [] ∧
            xParam ε (7 + r) / ((edgeLoadIn eprof ex h (7 + r) : ℝ) + 1) <
              ∑ m ∈ (eprof.getD r []).toFinset, xParam ε m / (edgeLoadIn eprof ex h m : ℝ) := by
    intro ex hch_load hch_pay ⟨r_nat, hr_lt, hnot_mem, hstrict⟩
    let r : Fin 4 := ⟨r_nat, hr_lt⟩
    set Cr := PosPlayer.chord addr q r
    have hnot_dir : directEdge Cr ∉ G.pathEdgeFinset (σ Cr) := by
      intro hmem
      have hm_ed : directEdge Cr ∈ (σ Cr).1.edges := (G.mem_pathEdgeFinset _ _).mp hmem
      have hm_vp : (7 + r.1) ∈ edgesOfVPath (vp r) := ((hvp_spec r).2.2.1 r).mpr hm_ed
      rw [← heprof_get r] at hm_vp
      exact hnot_mem hm_vp
    have hadj_Cr : G.graph.Adj (G.src Cr) (G.dst Cr) := posGraph_adj_directEdge Cr
    have hdev_eq := G.playerCost_update_singleEdge_of_notMem σ Cr hadj_Cr hnot_dir
    have hcost_Cr : G.cost s(G.src Cr, G.dst Cr) = scaleQ * xParam ε (7 + r_nat) := by
      change G.cost (directEdge Cr) = _
      rw [posGame_cost_directEdge h0 h1 Cr]
      dsimp only [Cr, r, playerEdgeCost, scaleQ]
      ring
    have hload_Cr : G.edgeLoad σ s(G.src Cr, G.dst Cr) = edgeLoadIn eprof ex h (7 + r_nat) :=
      hch_load r
    rw [hcost_Cr, hload_Cr] at hdev_eq
    have hpay_ge := hch_pay r
    dsimp only [r] at hpay_ge
    have hmul_lt :
        scaleQ * (xParam ε (7 + r_nat) / ((edgeLoadIn eprof ex h (7 + r_nat) : ℝ) + 1)) <
          scaleQ * ∑ m ∈ (eprof.getD r_nat []).toFinset,
            xParam ε m / (edgeLoadIn eprof ex h m : ℝ) :=
      mul_lt_mul_of_pos_left hstrict hscaleQ_pos
    have hnash_Cr := hNash Cr (G.singleEdgePath hadj_Cr)
    dsimp only [Cr, r] at hnash_Cr hdev_eq
    rw [mul_div_assoc] at hdev_eq
    linarith
  have hch_not_child : ∀ r : Fin 4,
      ¬ ∃ seg sub, ∃ hch : addr.1.1 + 1 < t,
        IsPlayerInBlock (childAddr addr hch (q, seg, sub)) (.chord addr q r) := by
    intro r ⟨_, _, hch, hle, _⟩
    dsimp only [childAddr] at hle; omega
  -- Prove both clauses (1: `ExtQ = ∅`, 2: `p ∈ ExtQ`)!
  refine ⟨?_, ?_⟩
  · intro hempty
    have hh0 : h = 0 := by simp [h, hempty]
    obtain ⟨hch_load0, hmacro0⟩ := hcore []
      (fun r ↦ by simp [hempty])
      (fun seg ↦ by simp [hempty])
    have hch_pay0 : ∀ r : Fin 4,
        scaleQ * ∑ m ∈ (eprof.getD r.1 []).toFinset,
            xParam ε m / (edgeLoadIn eprof [] h m : ℝ) ≤
          G.playerCost σ (.chord addr q r) := by
      intro r
      rw [heprof_get r]
      have hle := hmacro0 (.chord addr q r) (Pch r) (hch_not_child r)
        (fun e he ↦ ⟨he, hchord_q r e he⟩)
      exact hle.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)))
    have hg0 := gadget_h0_equilibrium h0 h1
      (hvp_spec 0).1 (hvp_spec 1).1 (hvp_spec 2).1 (hvp_spec 3).1
      (hvp_spec 0).2.1 (hvp_spec 1).2.1 (hvp_spec 2).2.1 (hvp_spec 3).2.1
      (hvp_prop 0 1) (hvp_prop 0 2) (hvp_prop 1 2)
      (hvp_prop 0 3) (hvp_prop 1 3) (hvp_prop 2 3)
    dsimp only at hg0
    rw [← hh0] at hg0
    rcases hg0 with heprof_eq | hdev0
    · intro r
      apply (G.mem_pathEdgeFinset _ _).mpr
      apply ((hvp_spec r).2.2.1 r).mp
      rw [← heprof_get r]
      dsimp only [eprof]
      rw [heprof_eq]
      fin_cases r <;> decide
    · exact False.elim (hno_dev_witness [] hch_load0 hch_pay0 hdev0)
  · intro p₀ hp₀
    have hh_pos : 1 ≤ h := Finset.card_pos.mpr ⟨p₀, hp₀⟩
    obtain ⟨Q_ext, hQ_all⟩ := gadgetExtPlayers_common_crossing h0 h1 hNash addr q hp₀
    let vex := projectGadgetPath addr q Q_ext
    let ex := edgesOfVPath vex
    have hvex_spec := projectGadgetPath_spec addr q Q_ext (fun e he ↦ ((hQ_all p₀ hp₀).1 e he).2)
    have hext_ch : ∀ r : Fin 4,
        (ExtQ.filter fun p ↦ directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p)).card =
          if ex.contains (7 + r.1) then h else 0 := by
      intro r
      by_cases hcont : ex.contains (7 + r.1) = true
      · simp only [hcont, ↓reduceIte]
        have hmem_Q : directEdge (.chord addr q r) ∈ Q_ext.1.edges :=
          (hvex_spec.2.2.1 r).mp (List.contains_iff_mem.mp hcont)
        have hfilt_eq :
            ExtQ.filter (fun p ↦ directEdge (.chord addr q r) ∈ G.pathEdgeFinset (σ p)) = ExtQ :=
          filter_eq_self.mpr fun p hp ↦
            (G.mem_pathEdgeFinset _ _).mpr (((hQ_all p hp).1 _ hmem_Q).1)
        rw [hfilt_eq]
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        have hnot_Q : directEdge (.chord addr q r) ∉ Q_ext.1.edges := fun hm ↦
          hcont (List.contains_iff_mem.mpr ((hvex_spec.2.2.1 r).mpr hm))
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p hp hp_mem
        have hp_ed := (G.mem_pathEdgeFinset _ _).mp hp_mem
        have htouch_ch : edgeTouches (gadgetIntV addr q) (directEdge (.chord addr q r)) :=
          (directEdge_touches_gadgetIntV_iff addr q _).mpr (Or.inl ⟨rfl, rfl⟩)
        exact hnot_Q ((hQ_all p hp).2 _ hp_ed htouch_ch)
    have hext_seg : ∀ seg : Fin 7,
        (ExtQ.filter fun p ↦
          ∃ e ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) e).card ≤
          if ex.contains seg.1 then h else 0 := by
      intro seg
      by_cases hcont : ex.contains seg.1 = true
      · simp only [hcont, ↓reduceIte]
        exact card_filter_le ExtQ _
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        have hnot_seg : ¬ ∃ e ∈ Q_ext.1.edges, edgeTouches (segIntV addr q seg) e := fun hx ↦
          hcont (List.contains_iff_mem.mpr ((hvex_spec.2.2.2 seg).mpr hx))
        have hempty_f :
            ExtQ.filter (fun p ↦ ∃ e ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) e) = ∅ := by
          rw [filter_eq_empty_iff]
          intro p hp ⟨e, he_p, het_s⟩
          have het_g : edgeTouches (gadgetIntV addr q) e := by
            rcases het_s with ⟨v, hv_s, hv_e⟩
            exact ⟨v, segIntV_subset_gadgetIntV addr q seg hv_s, hv_e⟩
          exact hnot_seg ⟨e, (hQ_all p hp).2 e he_p het_g, het_s⟩
        rw [hempty_f, card_empty]
    obtain ⟨hch_load, hmacro⟩ := hcore ex hext_ch hext_seg
    have hch_pay : ∀ r : Fin 4,
        scaleQ * ∑ m ∈ (eprof.getD r.1 []).toFinset,
            xParam ε m / (edgeLoadIn eprof ex h m : ℝ) ≤
          G.playerCost σ (.chord addr q r) := by
      intro r
      rw [heprof_get r]
      have hle := hmacro (.chord addr q r) (Pch r) (hch_not_child r)
        (fun e he ↦ ⟨he, hchord_q r e he⟩)
      exact hle.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)))
    have hvex_prop : ∀ r : Fin 4, vpathProper vex (vp r) = true :=
      fun r ↦ vpathProper_projectGadgetPath h0 h1 hNash addr q
        Q_ext (Pch r) (fun e he ↦ ((hQ_all p₀ hp₀).1 e he).1) (fun _ he ↦ he)
    have hgh := gadget_h_pos_bound h0 h1 hh_pos
      (hvp_spec 0).1 (hvp_spec 1).1 (hvp_spec 2).1 (hvp_spec 3).1 hvex_spec.1
      (hvp_spec 0).2.1 (hvp_spec 1).2.1 (hvp_spec 2).2.1 (hvp_spec 3).2.1 hvex_spec.2.1
      (hvp_prop 0 1) (hvp_prop 0 2) (hvp_prop 1 2)
      (hvp_prop 0 3) (hvp_prop 1 3) (hvp_prop 2 3)
      (hvex_prop 0) (hvex_prop 1) (hvex_prop 2) (hvex_prop 3)
    dsimp only at hgh
    rcases hgh with hdev | hext_gt
    · exact False.elim (hno_dev_witness ex hch_load hch_pay hdev)
    · have hp₀_not_child :
          ¬ ∃ seg sub, ∃ hch : addr.1.1 + 1 < t,
            IsPlayerInBlock (childAddr addr hch (q, seg, sub)) p₀ := by
        rintro ⟨seg, sub, hch, hin_c⟩
        dsimp only [ExtQ] at hp₀
        rw [gadgetExtPlayers, mem_filter] at hp₀
        apply hp₀.2.1
        cases p₀ with
        | roof => cases hin_c
        | chord a' _ _ | floor a' _ _ _ =>
          exact Or.inr ⟨seg, sub, (isUnderStep_iff_childAddr addr hch (q, seg, sub) a').mpr hin_c⟩
      have hpay_p₀ := hmacro p₀ Q_ext hp₀_not_child (hQ_all p₀ hp₀).1
      have hscale_id :
          (blockScale ε addr / 6) / (h : ℝ) = scaleQ * (alphaParam ε / (h : ℝ)) := by
        dsimp only [scaleQ]
        have ha_ne : alphaParam ε ≠ 0 := ha_pos.ne'
        field_simp [ha_ne]
      calc (blockScale ε addr / 6) / (h : ℝ)
          = scaleQ * (alphaParam ε / (h : ℝ)) := hscale_id
        _ < scaleQ * ∑ m ∈ ex.toFinset, xParam ε m / (edgeLoadIn eprof ex h m : ℝ) :=
            mul_lt_mul_of_pos_left hext_gt hscaleQ_pos
        _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ p₀)).filter (edgeTouches (gadgetIntV addr q)),
              G.cost e / (G.edgeLoad σ e : ℝ) := hpay_p₀

private lemma isPlayerInBlock_of_isPlayerInGadget {t : Nat} {addr : Addr t} {q : Fin 6}
    {p : PosPlayer t} (h : IsPlayerInGadget addr q p) :
    IsPlayerInBlock addr p := by
  cases p with
  | roof => cases h
  | chord a _ _ | floor a _ _ _ =>
    rcases h with ⟨ha, _⟩ | ⟨seg, sub, hu⟩
    · subst a; exact isSubAddr_refl addr
    · exact (isSubAddr_iff_eq_or_underStep addr a).mpr (Or.inr ⟨(q, seg, sub), hu⟩)

private lemma chord_verts_in_gadget {t : Nat} (addr : Addr t) (q : Fin 6) (r : Fin 4) :
    (playerSrc (.chord addr q r) ∈ gadgetIntV addr q ∨
      playerSrc (.chord addr q r) = gadgetVert addr q 0 ∨
      playerSrc (.chord addr q r) = gadgetVert addr q 7) ∧
    (playerDst (.chord addr q r) ∈ gadgetIntV addr q ∨
      playerDst (.chord addr q r) = gadgetVert addr q 0 ∨
      playerDst (.chord addr q r) = gadgetVert addr q 7) ∧
    (playerSrc (.chord addr q r) ∈ gadgetIntV addr q ∨
      playerDst (.chord addr q r) ∈ gadgetIntV addr q) := by
  have hgv : ∀ u : Fin 8,
      gadgetVert addr q u ∈ gadgetIntV addr q ∨
        gadgetVert addr q u = gadgetVert addr q 0 ∨
        gadgetVert addr q u = gadgetVert addr q 7 := by
    intro u
    rw [gadgetVert_eq_ite addr q u]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨hgv ⟨r.1, by omega⟩, hgv ⟨r.1 + 4, by omega⟩, ?_⟩
  obtain ⟨m, hm | hm⟩ := chord_has_mainIntV addr q r
  · left; rw [hm, gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
  · right; rw [hm, gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩

/-- Chord non-increasingness at block `addr` assuming child `BlockInvariant` holds for all child
blocks under `addr` and floor sub-edge choice holds at `addr`. -/
theorem chord_confined_step {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t)
    (hchild : ∀ (q' : Fin 6) (seg' : Fin 7) (sub' : Fin 6) (hch : addr.1.1 + 1 < t),
      BlockInvariant h0 h1 σ (childAddr addr hch (q', seg', sub')))
    (hfloor : ∀ (q' : Fin 6) (seg' : Fin 7) (sub' : Fin 6),
      let F := PosPlayer.floor addr q' seg' sub'
      directEdge F ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q', seg', sub'))) e)
    (q₀ : Fin 6) (r₀ : Fin 4) :
    ∀ e ∈ (σ (.chord addr q₀ r₀)).1.edges, edgeTouches (gadgetIntV addr q₀) e := by
  let G := posGame t ε h0 h1
  set C₀ := PosPlayer.chord addr q₀ r₀
  by_contra hnot_all
  have hex_out₀ : ∃ e ∈ (σ C₀).1.edges, ¬ edgeTouches (gadgetIntV addr q₀) e := by
    by_contra hnone
    exact hnot_all fun e he ↦ Classical.not_not.mp fun hn ↦ hnone ⟨e, he, hn⟩
  have hTT_q₀ :
      IsTwoTerminal (posGraph t) (gadgetIntV addr q₀)
        (gadgetVert addr q₀ 0) (gadgetVert addr q₀ 7) :=
    isTwoTerminal_gadgetIntV addr q₀
  have hcv₀ := chord_verts_in_gadget addr q₀ r₀
  obtain ⟨Q_esc, hQesc⟩ :=
    hTT_q₀.extract_escape (σ C₀) hcv₀.1 hcv₀.2.1 hcv₀.2.2 hex_out₀
  -- `Q_esc` cannot stay inside `blockIntV addr` without crossing `gadgetIntV addr q₀`.
  have hex_blk_out : ∃ e ∈ Q_esc.1.edges, ¬ edgeTouches (blockIntV addr) e := by
    by_contra hall_nb
    have hall_b : ∀ e ∈ Q_esc.1.edges, edgeTouches (blockIntV addr) e :=
      fun e he ↦ Classical.not_not.mp fun hn ↦ hall_nb ⟨e, he, hn⟩
    have hL₀ : gadgetVert addr q₀ 0 ∈ gadgetLeftSet addr q₀ := by
      rw [gadgetVert_zero, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_castSucc]
    have hR₀ : gadgetVert addr q₀ 7 ∉ gadgetLeftSet addr q₀ := by
      rw [gadgetVert_seven, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_succ]; omega
    obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₀ Q_esc.1 hall_b hL₀ hR₀
    exact (hQesc ec hec).2 htc
  have hTT_blk := isTwoTerminal_blockIntV addr
  -- Extract block-level escape path `Q_blk_esc` of `σ C₀`, locking out external players of `addr`.
  have hC₀_blk_verts :
      (G.src C₀ ∈ blockIntV addr ∨ G.src C₀ = blockEndL addr ∨ G.src C₀ = blockEndR addr) ∧
      (G.dst C₀ ∈ blockIntV addr ∨ G.dst C₀ = blockEndL addr ∨ G.dst C₀ = blockEndR addr) ∧
      (G.src C₀ ∈ blockIntV addr ∨ G.dst C₀ ∈ blockIntV addr) := by
    have hbv := (player_verts_in_block_of_subAddr (isSubAddr_refl addr)).1 q₀
    refine ⟨hbv ⟨r₀.1, by omega⟩, hbv ⟨r₀.1 + 4, by omega⟩, ?_⟩
    rcases hcv₀.2.2 with hs | hd
    · exact Or.inl (gadgetIntV_subset_blockIntV addr q₀ hs)
    · exact Or.inr (gadgetIntV_subset_blockIntV addr q₀ hd)
  obtain ⟨e_blk, he_blk_Q, hnot_blk⟩ := hex_blk_out
  obtain ⟨Q_blk_esc, hQblk_esc⟩ :=
    hTT_blk.extract_escape (σ C₀) hC₀_blk_verts.1 hC₀_blk_verts.2.1 hC₀_blk_verts.2.2
      ⟨e_blk, (hQesc e_blk he_blk_Q).1, hnot_blk⟩
  have hno_ext_blk : ∀ p : PosPlayer t,
      (∃ e ∈ (σ p).1.edges, edgeTouches (blockIntV addr) e) →
        IsPlayerInBlock addr p := by
    intro p hex_p
    by_contra hnot_p
    have hs_not : G.src p ∉ blockIntV addr := fun hm ↦
      hnot_p (isPlayerInBlock_of_endpoint_mem (Or.inl hm))
    have hd_not : G.dst p ∉ blockIntV addr := fun hm ↦
      hnot_p (isPlayerInBlock_of_endpoint_mem (Or.inr hm))
    obtain ⟨Q_in, hQin_ed, _⟩ := hTT_blk.extract_crossing (σ p) hs_not hd_not hex_p
    exact nash_disjoint_subpaths_false h0 h1 hNash hTT_blk.ne (blockIntV addr) Q_blk_esc Q_in
      (fun e he ↦ (hQblk_esc e he).1) (fun e he ↦ (hQin_ed e he).1)
      (fun e he ↦ (hQblk_esc e he).2) (fun e he ↦ (hQin_ed e he).2)
  -- `Q_esc` (and hence `σ C₀`) crosses every other gadget `q₁ ≠ q₀` of `addr`.
  have hcross_other_gad : ∀ q₁ : Fin 6, q₁ ≠ q₀ →
      ∃ e ∈ (σ C₀).1.edges, edgeTouches (gadgetIntV addr q₁) e := by
    intro q₁ hne₁
    have hv_ex : ∃ v_out ∈ Q_esc.1.support, v_out ∉ blockIntV addr := by
      induction e_blk using Sym2.ind with
      | _ u₀ v₀ =>
        refine ⟨u₀, Walk.fst_mem_support_of_mem_edges Q_esc.1 he_blk_Q, ?_⟩
        intro hu₀
        exact hnot_blk ((edgeTouches_mk _ u₀ v₀).mpr (Or.inl hu₀))
    obtain ⟨v_out, hv_sup, hv_not⟩ := hv_ex
    let w_pre := Q_esc.1.takeUntil v_out hv_sup
    let w_suf := Q_esc.1.dropUntil v_out hv_sup
    have hw_spec : w_pre.append w_suf = Q_esc.1 := Walk.take_spec Q_esc.1 hv_sup
    have hpre_Q : ∀ e ∈ w_pre.edges, e ∈ Q_esc.1.edges := by
      intro e he; rw [← hw_spec, Walk.edges_append]; exact List.mem_append_left _ he
    have hsuf_Q : ∀ e ∈ w_suf.edges, e ∈ Q_esc.1.edges := by
      intro e he; rw [← hw_spec, Walk.edges_append]; exact List.mem_append_right _ he
    have hne_val : q₁.1 ≠ q₀.1 := fun h ↦ hne₁ (Fin.ext h)
    by_cases hlt : q₁.1 < q₀.1
    · have hstart_in : gadgetVert addr q₀ 0 ∈ blockIntV addr := by
        rw [gadgetVert_zero, gadgetChain_eq_ite]
        have h1 : q₀.castSucc.1 ≠ 0 := by simp only [Fin.val_castSucc]; omega
        have h2 : q₀.castSucc.1 ≠ 6 := by simp only [Fin.val_castSucc]; omega
        simp only [h1, h2, ↓reduceDIte, blockIntV, mem_filter, mem_univ, true_and]
        exact isSubAddr_refl addr
      obtain ⟨b_L, hb_L, q_L, _, hpre_eq, hqL_ed, _⟩ :=
        prefix_exit_of_mem hTT_blk w_pre hstart_in hv_not
      have hqL_in_Q : ∀ e ∈ q_L.edges, e ∈ Q_esc.1.edges := by
        intro e he; apply hpre_Q; rw [hpre_eq, Walk.edges_append]; exact List.mem_append_left _ he
      have hb_eq : b_L = blockEndL addr := by
        rcases hb_L with rfl | rfl
        · rfl
        · exfalso
          have hL0 : gadgetVert addr q₀ 0 ∈ gadgetLeftSet addr q₀ := by
            rw [gadgetVert_zero, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_castSucc]
          have hR0 : blockEndR addr ∉ gadgetLeftSet addr q₀ := by
            rw [← gadgetChain_six, gadgetChain_mem_gadgetLeftSet_iff]
            change ¬ (6 ≤ q₀.1); omega
          obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₀ q_L hqL_ed hL0 hR0
          exact (hQesc ec (hqL_in_Q ec hec)).2 htc
      subst hb_eq
      have h0_L1 : blockEndL addr ∈ gadgetLeftSet addr q₁ := by
        rw [← gadgetChain_zero, gadgetChain_mem_gadgetLeftSet_iff]
        exact Nat.zero_le _
      have hstart_notL1 : gadgetVert addr q₀ 0 ∉ gadgetLeftSet addr q₁ := by
        rw [gadgetVert_zero, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_castSucc]; omega
      have hrev_ed : ∀ e ∈ q_L.reverse.edges, edgeTouches (blockIntV addr) e := by
        intro e he; rw [Walk.edges_reverse, List.mem_reverse] at he; exact hqL_ed e he
      obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₁ q_L.reverse hrev_ed h0_L1 hstart_notL1
      rw [Walk.edges_reverse, List.mem_reverse] at hec
      exact ⟨ec, (hQesc ec (hqL_in_Q ec hec)).1, htc⟩
    · have hgt : q₀.1 < q₁.1 := by omega
      have hend_in : gadgetVert addr q₀ 7 ∈ blockIntV addr := by
        rw [gadgetVert_seven, gadgetChain_eq_ite]
        have h1 : q₀.succ.1 ≠ 0 := by simp only [Fin.val_succ]; omega
        have h2 : q₀.succ.1 ≠ 6 := by simp only [Fin.val_succ]; omega
        simp only [h1, h2, ↓reduceDIte, blockIntV, mem_filter, mem_univ, true_and]
        exact isSubAddr_refl addr
      obtain ⟨b_R, hb_R, q_R, _, hsuf_eq, hqR_ed, _⟩ :=
        prefix_exit_of_mem hTT_blk w_suf.reverse hend_in hv_not
      have hqR_in_Q : ∀ e ∈ q_R.edges, e ∈ Q_esc.1.edges := by
        intro e he
        have he_rev : e ∈ w_suf.reverse.edges := by
          rw [hsuf_eq, Walk.edges_append]; exact List.mem_append_left _ he
        rw [Walk.edges_reverse, List.mem_reverse] at he_rev
        exact hsuf_Q e he_rev
      have hb_eq : b_R = blockEndR addr := by
        rcases hb_R with rfl | rfl
        · exfalso
          have hL0 : blockEndL addr ∈ gadgetLeftSet addr q₀ := by
            rw [← gadgetChain_zero, gadgetChain_mem_gadgetLeftSet_iff]
            exact Nat.zero_le _
          have hR0 : gadgetVert addr q₀ 7 ∉ gadgetLeftSet addr q₀ := by
            rw [gadgetVert_seven, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_succ]; omega
          have hrev_ed : ∀ e ∈ q_R.reverse.edges, edgeTouches (blockIntV addr) e := by
            intro e he; rw [Walk.edges_reverse, List.mem_reverse] at he; exact hqR_ed e he
          obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₀ q_R.reverse hrev_ed hL0 hR0
          rw [Walk.edges_reverse, List.mem_reverse] at hec
          exact (hQesc ec (hqR_in_Q ec hec)).2 htc
        · rfl
      subst hb_eq
      have hend_L1 : gadgetVert addr q₀ 7 ∈ gadgetLeftSet addr q₁ := by
        rw [gadgetVert_seven, gadgetChain_mem_gadgetLeftSet_iff, Fin.val_succ]; omega
      have h6_notL1 : blockEndR addr ∉ gadgetLeftSet addr q₁ := by
        rw [← gadgetChain_six, gadgetChain_mem_gadgetLeftSet_iff]
        change ¬ (6 ≤ q₁.1); omega
      obtain ⟨ec, hec, htc⟩ := walk_crosses_gadget addr q₁ q_R hqR_ed hend_L1 h6_notL1
      exact ⟨ec, (hQesc ec (hqR_in_Q ec hec)).1, htc⟩
  have hC₀_not_in : ∀ q₁ : Fin 6, q₁ ≠ q₀ → ¬ IsPlayerInGadget addr q₁ C₀ := by
    intro q₁ hne₁ hin
    rcases hin with ⟨_, hq_eq⟩ | ⟨_, _, hlt, _⟩
    · exact hne₁ hq_eq.symm
    · omega
  -- Every chord player of every other gadget `q₁ ≠ q₀` is confined to `gadgetIntV addr q₁`!
  have hchord_other : ∀ q₁ : Fin 6, q₁ ≠ q₀ →
      ∀ r₁ : Fin 4, ∀ e ∈ (σ (.chord addr q₁ r₁)).1.edges, edgeTouches (gadgetIntV addr q₁) e := by
    intro q₁ hne₁ r₁
    have hTT_q₁ :
        IsTwoTerminal (posGraph t) (gadgetIntV addr q₁)
          (gadgetVert addr q₁ 0) (gadgetVert addr q₁ 7) :=
      isTwoTerminal_gadgetIntV addr q₁
    have hs₀_not : G.src C₀ ∉ gadgetIntV addr q₁ := fun hm ↦
      hC₀_not_in q₁ hne₁ (isPlayerInGadget_of_endpoint_mem (Or.inl hm))
    have hd₀_not : G.dst C₀ ∉ gadgetIntV addr q₁ := fun hm ↦
      hC₀_not_in q₁ hne₁ (isPlayerInGadget_of_endpoint_mem (Or.inr hm))
    obtain ⟨P₁, hP₁_ed, _⟩ :=
      hTT_q₁.extract_crossing (σ C₀) hs₀_not hd₀_not (hcross_other_gad q₁ hne₁)
    by_contra hnot₁
    have hex_out₁ : ∃ e ∈ (σ (.chord addr q₁ r₁)).1.edges, ¬ edgeTouches (gadgetIntV addr q₁) e := by
      by_contra hnone₁
      exact hnot₁ fun e he ↦ Classical.not_not.mp fun hn ↦ hnone₁ ⟨e, he, hn⟩
    have hcv₁ := chord_verts_in_gadget addr q₁ r₁
    obtain ⟨Q_esc₁, hQesc₁⟩ :=
      hTT_q₁.extract_escape (σ (.chord addr q₁ r₁)) hcv₁.1 hcv₁.2.1 hcv₁.2.2 hex_out₁
    exact nash_disjoint_subpaths_false h0 h1 hNash hTT_q₁.ne (gadgetIntV addr q₁) Q_esc₁ P₁
      (fun e he ↦ (hQesc₁ e he).1) (fun e he ↦ (hP₁_ed e he).1)
      (fun e he ↦ (hQesc₁ e he).2) (fun e he ↦ (hP₁_ed e he).2)
  -- For each of the 5 other gadgets `q₁ ∈ univ.erase q₀`, `gadgetExtPlayers ... q₁` has card `≤ 4`
  -- and `C₀` pays strictly more than `blockScale ε addr / 24` on edges touching `gadgetIntV addr q₁`!
  have hb_pos : 0 < blockScale ε addr := blockScale_pos h0 h1 addr
  have hper_q₁ : ∀ q₁ ∈ (univ : Finset (Fin 6)).erase q₀,
      blockScale ε addr / 24 ≤
        ∑ e ∈ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁)),
          G.cost e / (G.edgeLoad σ e : ℝ) := by
    intro q₁ hmem₁
    have hne₁ : q₁ ≠ q₀ := ne_of_mem_erase hmem₁
    have hC₀_ext : C₀ ∈ gadgetExtPlayers h0 h1 σ addr q₁ := by
      rw [gadgetExtPlayers, mem_filter]
      exact ⟨mem_univ _, hC₀_not_in q₁ hne₁, hcross_other_gad q₁ hne₁⟩
    have hext_sub :
        gadgetExtPlayers h0 h1 σ addr q₁ ⊆
          (univ : Finset (Fin 4)).image (PosPlayer.chord addr q₀) := by
      intro p hp
      rw [gadgetExtPlayers, mem_filter] at hp
      obtain ⟨_, hnot_in_q₁, ep, hep_ed, hep_tc⟩ := hp
      have hep_blk : edgeTouches (blockIntV addr) ep := by
        rcases hep_tc with ⟨v, hv_q₁, hv_e⟩
        exact ⟨v, gadgetIntV_subset_blockIntV addr q₁ hv_q₁, hv_e⟩
      have hin_blk : IsPlayerInBlock addr p := hno_ext_blk p ⟨ep, hep_ed, hep_blk⟩
      have hedge : ep ∈ (posGraph t).edgeSet := Walk.edges_subset_edgeSet (σ p).1 hep_ed
      cases p with
      | roof => cases hin_blk
      | chord a' q₂ r₂ =>
        rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin_blk with ha' | ⟨⟨q₃, seg₃, sub₃⟩, hu⟩
        · subst a'
          by_cases hq₂_0 : q₂ = q₀
          · subst q₂
            exact mem_image.mpr ⟨r₂, mem_univ r₂, rfl⟩
          · exfalso
            have hq₂_ne₁ : q₂ ≠ q₁ := fun h_eq ↦ hnot_in_q₁ (Or.inl ⟨rfl, h_eq⟩)
            exact edgeTouches_gadgetIntV_disjoint addr hq₂_ne₁ hedge
              (hchord_other q₂ hq₂_0 r₂ ep hep_ed) hep_tc
        · exfalso
          have hq₃_ne₁ : q₃ ≠ q₁ := fun h_eq ↦
            hnot_in_q₁ (Or.inr ⟨seg₃, sub₃, h_eq ▸ hu⟩)
          have hch : addr.1.1 + 1 < t := by
            rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
          have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₃, seg₃, sub₃) a').mp hu
          have hconf := (hchild q₃ seg₃ sub₃ hch).confined (.chord a' q₂ r₂) hsub_ch ep hep_ed
          have hconf_g : edgeTouches (gadgetIntV addr q₃) ep := by
            rcases hconf with ⟨v, hv_c, hv_e⟩
            exact ⟨v, segIntV_subset_gadgetIntV addr q₃ seg₃
              (subCellIntV_subset_segIntV addr q₃ seg₃ sub₃
                (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c)), hv_e⟩
          exact edgeTouches_gadgetIntV_disjoint addr hq₃_ne₁ hedge hconf_g hep_tc
      | floor a' q₂ seg₂ sub₂ =>
        exfalso
        rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin_blk with ha' | ⟨⟨q₃, seg₃, sub₃⟩, hu⟩
        · subst a'
          have hq₂_ne₁ : q₂ ≠ q₁ := fun h_eq ↦ hnot_in_q₁ (Or.inl ⟨rfl, h_eq⟩)
          have hconf_s := floor_confined_of_choice (hfloor q₂ seg₂ sub₂) ep hep_ed
          have hconf_g : edgeTouches (gadgetIntV addr q₂) ep := by
            rcases hconf_s with ⟨v, hv_s, hv_e⟩
            exact ⟨v, segIntV_subset_gadgetIntV addr q₂ seg₂ hv_s, hv_e⟩
          exact edgeTouches_gadgetIntV_disjoint addr hq₂_ne₁ hedge hconf_g hep_tc
        · have hq₃_ne₁ : q₃ ≠ q₁ := fun h_eq ↦
            hnot_in_q₁ (Or.inr ⟨seg₃, sub₃, h_eq ▸ hu⟩)
          have hch : addr.1.1 + 1 < t := by
            rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
          have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₃, seg₃, sub₃) a').mp hu
          have hconf := (hchild q₃ seg₃ sub₃ hch).confined (.floor a' q₂ seg₂ sub₂) hsub_ch ep hep_ed
          have hconf_g : edgeTouches (gadgetIntV addr q₃) ep := by
            rcases hconf with ⟨v, hv_c, hv_e⟩
            exact ⟨v, segIntV_subset_gadgetIntV addr q₃ seg₃
              (subCellIntV_subset_segIntV addr q₃ seg₃ sub₃
                (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c)), hv_e⟩
          exact edgeTouches_gadgetIntV_disjoint addr hq₃_ne₁ hedge hconf_g hep_tc
    have hext_le4 : (gadgetExtPlayers h0 h1 σ addr q₁).card ≤ 4 := by
      calc (gadgetExtPlayers h0 h1 σ addr q₁).card
          ≤ ((univ : Finset (Fin 4)).image (PosPlayer.chord addr q₀)).card :=
            card_le_card hext_sub
        _ ≤ (univ : Finset (Fin 4)).card := card_image_le
        _ = 4 := by simp
    have hext_pos : 0 < (gadgetExtPlayers h0 h1 σ addr q₁).card :=
      card_pos.mpr ⟨C₀, hC₀_ext⟩
    have hgt₁ :=
      (singleGadget_analysis h0 h1 hNash addr hchild hfloor q₁ (hchord_other q₁ hne₁)).2 C₀ hC₀_ext
    have hdiv_le :
        blockScale ε addr / 24 ≤
          (blockScale ε addr / 6) / ((gadgetExtPlayers h0 h1 σ addr q₁).card : ℝ) := by
      rw [show blockScale ε addr / 24 = (blockScale ε addr / 6) / (4 : ℝ) by ring]
      exact div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos.mpr hext_pos) (by exact_mod_cast hext_le4)
    exact hdiv_le.trans hgt₁.le
  have hdisj_gad :
      Set.PairwiseDisjoint (((univ : Finset (Fin 6)).erase q₀) : Set (Fin 6))
        (fun q₁ ↦ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁))) := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_filter] at he1 he2
    exact edgeTouches_gadgetIntV_disjoint addr hne
      (Walk.edges_subset_edgeSet (σ C₀).1 ((G.mem_pathEdgeFinset _ _).mp he1.1)) he1.2 he2.2
  have hbi_sub :
      ((univ : Finset (Fin 6)).erase q₀).biUnion
        (fun q₁ ↦ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁))) ⊆
        G.pathEdgeFinset (σ C₀) := by
    intro e he
    rw [mem_biUnion] at he
    rcases he with ⟨_, _, hf⟩
    exact (mem_filter.mp hf).1
  have hcard5 : ((univ : Finset (Fin 6)).erase q₀).card = 5 := by
    rw [card_erase_of_mem (mem_univ q₀), card_univ, Fintype.card_fin]
  have hpay_ge : (5 : ℝ) * (blockScale ε addr / 24) ≤ G.playerCost σ C₀ := by
    calc (5 : ℝ) * (blockScale ε addr / 24)
        = ∑ _ ∈ (univ : Finset (Fin 6)).erase q₀, (blockScale ε addr / 24) := by
            rw [sum_const, hcard5, nsmul_eq_mul, Nat.cast_ofNat]
      _ ≤ ∑ q₁ ∈ (univ : Finset (Fin 6)).erase q₀,
            ∑ e ∈ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁)),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
          sum_le_sum hper_q₁
      _ = ∑ e ∈ ((univ : Finset (Fin 6)).erase q₀).biUnion
            (fun q₁ ↦ (G.pathEdgeFinset (σ C₀)).filter (edgeTouches (gadgetIntV addr q₁))),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          (sum_biUnion hdisj_gad).symm
      _ ≤ G.playerCost σ C₀ :=
          sum_le_sum_of_subset_of_nonneg hbi_sub
            (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
  -- Compare with deviating `C₀` to her direct chord edge `directEdge C₀` (`4 w_{r₀} < 5 α`).
  have hadj_C₀ : G.graph.Adj (G.src C₀) (G.dst C₀) := posGraph_adj_directEdge C₀
  have hdev_le :
      G.playerCost (Function.update σ C₀ (G.singleEdgePath hadj_C₀)) C₀ ≤
        blockScale ε addr * (xParam ε (7 + r₀.1) / (alphaParam ε * 6)) := by
    have hle := G.playerCost_update_singleEdge_le_cost σ C₀ hadj_C₀
    have heq : G.cost s(G.src C₀, G.dst C₀) =
        blockScale ε addr * (xParam ε (7 + r₀.1) / (alphaParam ε * 6)) :=
      posGame_cost_directEdge h0 h1 C₀
    linarith
  have hguard := chord_guard_xParam h0 h1 r₀.2
  have ha_pos : 0 < alphaParam ε := alphaParam_pos h0 h1
  have hcost_lt :
      blockScale ε addr * (xParam ε (7 + r₀.1) / (alphaParam ε * 6)) <
        (5 : ℝ) * (blockScale ε addr / 24) := by
    have hfrac : xParam ε (7 + r₀.1) / (alphaParam ε * 6) < 5 / 24 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hmul := mul_lt_mul_of_pos_left hfrac hb_pos
    linarith
  have hnash_le := hNash C₀ (G.singleEdgePath hadj_C₀)
  linarith

/-- Single inductive step establishing `BlockInvariant h0 h1 σ addr` from child `BlockInvariant`. -/
theorem blockInvariant_step {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t)
    (hchild : ∀ (q' : Fin 6) (seg' : Fin 7) (sub' : Fin 6) (hch : addr.1.1 + 1 < t),
      BlockInvariant h0 h1 σ (childAddr addr hch (q', seg', sub'))) :
    BlockInvariant h0 h1 σ addr := by
  let G := posGame t ε h0 h1
  have hfloor : ∀ (q : Fin 6) (seg : Fin 7) (sub : Fin 6),
      let F := PosPlayer.floor addr q seg sub
      directEdge F ∈ G.pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q, seg, sub))) e :=
    fun q seg sub ↦ floor_choice_step h0 h1 hNash addr hchild q seg sub
  have hchord : ∀ (q : Fin 6) (r : Fin 4),
      ∀ e ∈ (σ (.chord addr q r)).1.edges, edgeTouches (gadgetIntV addr q) e :=
    fun q r ↦ chord_confined_step h0 h1 hNash addr hchild hfloor q r
  -- Every player in `IsPlayerInGadget addr q` keeps all edges touching `gadgetIntV addr q`.
  have hgad_conf : ∀ (q : Fin 6) (p : PosPlayer t), IsPlayerInGadget addr q p →
      ∀ e ∈ (σ p).1.edges, edgeTouches (gadgetIntV addr q) e := by
    intro q p hin e he
    cases p with
    | roof => cases hin
    | chord a' q' r' =>
      rcases hin with ⟨ha', hq'⟩ | ⟨seg', sub', hu⟩
      · subst a'; subst q'; exact hchord q r' e he
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg', sub') a').mp hu
        rcases (hchild q seg' sub' hch).confined (.chord a' q' r') hsub_ch e he with ⟨v, hv_c, hv_e⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q seg'
          (subCellIntV_subset_segIntV addr q seg' sub'
            (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c)), hv_e⟩
    | floor a' q' seg' sub' =>
      rcases hin with ⟨ha', hq'⟩ | ⟨seg'', sub'', hu⟩
      · subst a'; subst q'
        rcases floor_confined_of_choice (hfloor q seg' sub') e he with ⟨v, hv_s, hv_e⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q seg' hv_s, hv_e⟩
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg'', sub'') a').mp hu
        rcases (hchild q seg'' sub'' hch).confined (.floor a' q' seg' sub') hsub_ch e he with
          ⟨v, hv_c, hv_e⟩
        exact ⟨v, segIntV_subset_gadgetIntV addr q seg''
          (subCellIntV_subset_segIntV addr q seg'' sub''
            (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c)), hv_e⟩
  have hblk_gad : ∀ p : PosPlayer t, IsPlayerInBlock addr p →
      ∃ q : Fin 6, IsPlayerInGadget addr q p := by
    intro p hin
    cases p with
    | roof => cases hin
    | chord a' q' _ | floor a' q' _ _ =>
      rcases (isSubAddr_iff_eq_or_underStep addr a').mp hin with ha' | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · subst a'; exact ⟨q', Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨q₀, Or.inr ⟨seg₀, sub₀, hu⟩⟩
  have hconfined : ∀ p : PosPlayer t, IsPlayerInBlock addr p →
      ∀ e ∈ (σ p).1.edges, edgeTouches (blockIntV addr) e := by
    intro p hin e he
    obtain ⟨q, hin_q⟩ := hblk_gad p hin
    rcases hgad_conf q p hin_q e he with ⟨v, hv_q, hv_e⟩
    exact ⟨v, gadgetIntV_subset_blockIntV addr q hv_q, hv_e⟩
  -- Every gadget `q : Fin 6` sees the exact same external player set `extPlayers h0 h1 σ addr`!
  have hgad_ext_eq : ∀ q : Fin 6,
      gadgetExtPlayers h0 h1 σ addr q = extPlayers h0 h1 σ addr := by
    intro q
    ext p
    simp only [gadgetExtPlayers, extPlayers, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hnot_q, ep, hep_ed, hep_tc⟩
      have hep_blk : edgeTouches (blockIntV addr) ep := by
        rcases hep_tc with ⟨v, hv_q, hv_e⟩
        exact ⟨v, gadgetIntV_subset_blockIntV addr q hv_q, hv_e⟩
      refine ⟨?_, ep, hep_ed, hep_blk⟩
      intro hin_b
      obtain ⟨q', hin_q'⟩ := hblk_gad p hin_b
      have hne_q : q' ≠ q := fun h_eq ↦ hnot_q (h_eq ▸ hin_q')
      exact edgeTouches_gadgetIntV_disjoint addr hne_q
        (Walk.edges_subset_edgeSet (σ p).1 hep_ed)
        (hgad_conf q' p hin_q' ep hep_ed) hep_tc
    · rintro ⟨hnot_b, eb, heb_ed, heb_tc⟩
      refine ⟨fun hin_q ↦ hnot_b (isPlayerInBlock_of_isPlayerInGadget hin_q), ?_⟩
      have hs_not : G.src p ∉ blockIntV addr := fun hm ↦
        hnot_b (isPlayerInBlock_of_endpoint_mem (Or.inl hm))
      have hd_not : G.dst p ∉ blockIntV addr := fun hm ↦
        hnot_b (isPlayerInBlock_of_endpoint_mem (Or.inr hm))
      obtain ⟨Q_blk, hQblk_ed, _⟩ :=
        (isTwoTerminal_blockIntV addr).extract_crossing (σ p) hs_not hd_not ⟨eb, heb_ed, heb_tc⟩
      have h0_L : blockEndL addr ∈ gadgetLeftSet addr q := by
        rw [← gadgetChain_zero, gadgetChain_mem_gadgetLeftSet_iff]
        exact Nat.zero_le _
      have h6_notL : blockEndR addr ∉ gadgetLeftSet addr q := by
        rw [← gadgetChain_six, gadgetChain_mem_gadgetLeftSet_iff]
        change ¬ (6 ≤ q.1); omega
      obtain ⟨eg, heg_Q, htg⟩ := walk_crosses_gadget addr q Q_blk.1
        (fun e he ↦ (hQblk_ed e he).2) h0_L h6_notL
      exact ⟨eg, (hQblk_ed eg heg_Q).1, htg⟩
  refine
    { confined := hconfined
      floor_choice := hfloor
      vacuum_chords := ?_
      ext_cost_gt := ?_ }
  · intro hempty q r
    apply (singleGadget_analysis h0 h1 hNash addr hchild hfloor q (hchord q)).1
    rw [hgad_ext_eq q, hempty]
  · intro p hp
    have hper_q : ∀ q ∈ (univ : Finset (Fin 6)),
        (blockScale ε addr / 6) / ((extPlayers h0 h1 σ addr).card : ℝ) <
          ∑ e ∈ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q)),
            G.cost e / (G.edgeLoad σ e : ℝ) := by
      intro q _
      have hp_q : p ∈ gadgetExtPlayers h0 h1 σ addr q := by rwa [hgad_ext_eq q]
      have hgt_q := (singleGadget_analysis h0 h1 hNash addr hchild hfloor q (hchord q)).2 p hp_q
      rwa [hgad_ext_eq q] at hgt_q
    have hdisj_all :
        Set.PairwiseDisjoint ((univ : Finset (Fin 6)) : Set (Fin 6))
          (fun q ↦ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q))) := by
      intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [mem_filter] at he1 he2
      exact edgeTouches_gadgetIntV_disjoint addr hne
        (Walk.edges_subset_edgeSet (σ p).1 ((G.mem_pathEdgeFinset _ _).mp he1.1)) he1.2 he2.2
    have hbi_blk :
        (univ : Finset (Fin 6)).biUnion
          (fun q ↦ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q))) ⊆
          (G.pathEdgeFinset (σ p)).filter (edgeTouches (blockIntV addr)) := by
      intro e he
      rw [mem_biUnion] at he
      rcases he with ⟨q, _, hf⟩
      rw [mem_filter] at hf ⊢
      rcases hf.2 with ⟨v, hv_q, hv_e⟩
      exact ⟨hf.1, v, gadgetIntV_subset_blockIntV addr q hv_q, hv_e⟩
    calc blockScale ε addr / ((extPlayers h0 h1 σ addr).card : ℝ)
        = ∑ _ : Fin 6, (blockScale ε addr / 6) / ((extPlayers h0 h1 σ addr).card : ℝ) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
            ring
      _ < ∑ q : Fin 6,
            ∑ e ∈ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q)),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
          sum_lt_sum_of_nonempty univ_nonempty hper_q
      _ = ∑ e ∈ (univ : Finset (Fin 6)).biUnion
            (fun q ↦ (G.pathEdgeFinset (σ p)).filter (edgeTouches (gadgetIntV addr q))),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          (sum_biUnion hdisj_all).symm
      _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ p)).filter (edgeTouches (blockIntV addr)),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hbi_blk
            (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))

/-- **Full Bottom-Up Block Invariant (`Lemma 1`)**:
In any pure Nash equilibrium `σ` of `posGame t ε`, `BlockInvariant h0 h1 σ addr` holds at every
block `addr : Addr t`. -/
theorem blockInvariant_all {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t) :
    BlockInvariant h0 h1 σ addr := by
  have haux : ∀ (rem : Nat) (a : Addr t), t - 1 - a.1.1 = rem → BlockInvariant h0 h1 σ a := by
    intro rem
    induction rem with
    | zero =>
      intro a hrem
      apply blockInvariant_step h0 h1 hNash a
      intro _ _ _ hch
      exfalso; omega
    | succ rem ih =>
      intro a hrem
      apply blockInvariant_step h0 h1 hNash a
      intro q' seg' sub' hch
      apply ih (childAddr a hch (q', seg', sub'))
      dsimp only [childAddr]
      omega
  exact haux (t - 1 - addr.1.1) addr rfl

end TruthMines.Results.ShapleyNetworkDesignPoS
