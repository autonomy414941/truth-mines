/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.ShiftedScaleSuperEdgeCharging

/-!
# Arborescence Zero-Load Ear Suffix Decomposition & Visitor Transfer Helpers

Establishes loop-free bypass decomposition and visitor-prefix disjointness for any improving single
zero-load external ear `E_ear : z → w` with active suffix `P₃` at an `IsEoptLocalMin E_opt σ`
arborescence of a strictly positive-cost multicast game.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section ArborescenceEarTransfer

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

lemma castDstWalk_support_aet {x y z : V} (hyz : y = z) (w : G.graph.Walk x y) :
    (G.castDstWalk hyz w).support = w.support := by subst hyz; rfl

lemma castDstWalk_isPath_aet {x y z : V} (hyz : y = z) {w : G.graph.Walk x y}
    (hw : w.IsPath) : (G.castDstWalk hyz w).IsPath := by subst hyz; exact hw

omit [Fintype V] [DecidableEq V] in
lemma walk_append_left_cancel_aet {H : SimpleGraph V}
    {a b c : V} (w₁ : H.Walk a b) {w₂ w₃ : H.Walk b c}
    (h : w₁.append w₂ = w₁.append w₃) : w₂ = w₃ := by
  induction w₁ with
  | nil => exact h
  | cons _ _ ih => simp only [Walk.cons_append, Walk.cons.injEq] at h; exact ih (eq_of_heq h.2)

omit [Fintype V] in
lemma bypass_eq_self_of_isPath_aet {H : SimpleGraph V} :
    ∀ {a b : V} (W : H.Walk a b), W.IsPath → W.bypass = W := by
  intro a b W
  induction W with
  | nil => intro _; rfl
  | @cons x _ _ hadj rest ih =>
    intro hW; have hrest := ih hW.of_cons
    have hx_not : x ∉ rest.bypass.support := by
      rw [hrest]; exact (Walk.cons_isPath_iff hadj rest).mp hW |>.2
    change (if hx : x ∈ rest.bypass.support then (rest.bypass).dropUntil x hx
      else Walk.cons hadj rest.bypass) = _
    rw [dite_eq_right_of_eq_false (eq_false hx_not), hrest]

omit [Fintype V] in
private lemma bypass_append_edges_subset_aet {H : SimpleGraph V} {c : V} :
    ∀ {a b : V} (W₁ : H.Walk a b) (W₂ : H.Walk b c),
      ∀ e ∈ (W₁.append W₂).bypass.edges, e ∈ W₁.edges ∨ e ∈ W₂.bypass.edges := by
  intro a b W₁
  induction W₁ with
  | nil => intro W₂ e he; exact Or.inr he
  | @cons x _ _ hadj rest ih =>
    intro W₂ e he
    change e ∈ (if hx : x ∈ (rest.append W₂).bypass.support then
        ((rest.append W₂).bypass).dropUntil x hx
      else Walk.cons hadj (rest.append W₂).bypass).edges at he
    split_ifs at he with hx
    · exact (ih W₂ e (Walk.edges_dropUntil_subset_edges _ hx he)).imp
        (List.mem_cons_of_mem _) id
    · simp only [Walk.edges_cons, List.mem_cons] at he
      exact he.elim (fun h ↦ Or.inl (h ▸ List.mem_cons_self))
        (fun hr ↦ (ih W₂ e hr).imp (List.mem_cons_of_mem _) id)

omit [Fintype V] in
private lemma bypass_append_of_surviving_edges_aet {H : SimpleGraph V} {c : V} :
    ∀ {a b : V} (W₁ : H.Walk a b), W₁.IsPath → ∀ (W₂ : H.Walk b c),
      (∀ e ∈ W₁.edges, e ∈ (W₁.append W₂).bypass.edges) →
      (∀ e ∈ W₁.edges, e ∉ W₂.edges) →
      (W₁.append W₂).bypass = W₁.append W₂.bypass ∧
        ∀ v ∈ W₁.support, v ∈ W₂.bypass.support → v = b := by
  intro a b W₁
  induction W₁ with
  | nil => intro _ _ _ _; exact ⟨rfl, fun _ hv _ ↦ by simpa using hv⟩
  | @cons x y _ hadj rest ih =>
    intro hW₁ W₂ hsurv hdisj
    have hx_nr : x ∉ rest.support := (Walk.cons_isPath_iff hadj rest).mp hW₁ |>.2
    have he0_nr : s(x, y) ∉ rest.edges :=
      fun hm ↦ hx_nr (Walk.fst_mem_support_of_mem_edges rest hm)
    have he0_nb : s(x, y) ∉ (rest.append W₂).bypass.edges := fun hm ↦ by
      have hs := Walk.edges_bypass_subset_edges (rest.append W₂) hm
      rw [Walk.edges_append, List.mem_append] at hs
      exact hs.elim he0_nr (hdisj s(x, y) List.mem_cons_self)
    have he0_s := hsurv s(x, y) List.mem_cons_self
    have hx_nb : x ∉ (rest.append W₂).bypass.support := fun hx ↦ by
      change s(x, y) ∈ (if hx' : x ∈ (rest.append W₂).bypass.support then
          ((rest.append W₂).bypass).dropUntil x hx'
        else Walk.cons hadj (rest.append W₂).bypass).edges at he0_s
      rw [dite_eq_left_of_eq_true (eq_true hx)] at he0_s
      exact he0_nb (Walk.edges_dropUntil_subset_edges _ hx he0_s)
    have hbyp_c : ((Walk.cons hadj rest).append W₂).bypass =
        Walk.cons hadj (rest.append W₂).bypass := by
      change (if hx' : x ∈ (rest.append W₂).bypass.support then _ else _) = _
      exact dite_eq_right_of_eq_false (eq_false hx_nb)
    obtain ⟨hih_eq, hih_sup⟩ := ih hW₁.of_cons W₂
      (fun e he ↦ by
        have hm := hsurv e (List.mem_cons_of_mem _ he); rw [hbyp_c] at hm
        simp only [Walk.edges_cons, List.mem_cons] at hm
        exact hm.elim (fun h ↦ False.elim (he0_nr (h ▸ he))) id)
      (fun e he ↦ hdisj e (List.mem_cons_of_mem _ he))
    refine ⟨by rw [hbyp_c, hih_eq, Walk.cons_append], fun v hv₁ hv₂ ↦ ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hv₁
    rcases hv₁ with rfl | hvr
    · exfalso; apply hx_nb; rw [hih_eq, Walk.support_append, List.mem_append]
      cases hW2b : W₂.bypass with
      | nil =>
        rw [hW2b, Walk.support_nil, List.mem_singleton] at hv₂; subst hv₂
        exact Or.inl (Walk.end_mem_support rest)
      | cons _ _ =>
        rw [hW2b, Walk.support_cons, List.mem_cons] at hv₂
        exact hv₂.elim (fun h ↦ Or.inl (h ▸ Walk.end_mem_support rest)) Or.inr
    · exact hih_sup v hvr hv₂

omit [Fintype V] in
lemma bypass_append_eq_of_disjoint_support_aet {H : SimpleGraph V} {c : V} :
    ∀ {a b : V} (W₁ : H.Walk a b), W₁.IsPath → ∀ (W₂ : H.Walk b c),
      (∀ v ∈ W₁.support, v ∈ W₂.bypass.support → v = b) →
      (W₁.append W₂).bypass = W₁.append W₂.bypass := by
  intro a b W₁
  induction W₁ with
  | nil => intro _ _ _; rfl
  | @cons x _ z₀ hadj rest ih =>
    intro hW₁ W₂ hinter
    have hx_nr : x ∉ rest.support := (Walk.cons_isPath_iff hadj rest).mp hW₁ |>.2
    have hx_ne : x ≠ z₀ := fun hxz ↦ hx_nr (hxz ▸ Walk.end_mem_support rest)
    have hih := ih hW₁.of_cons W₂ (fun v hv₁ hv₂ ↦ hinter v (List.mem_cons_of_mem _ hv₁) hv₂)
    have hx_na : x ∉ (rest.append W₂).bypass.support := by
      rw [hih, Walk.support_append, List.mem_append]
      rintro (hr | hw₂)
      · exact hx_nr hr
      · exact hx_ne (hinter x (Walk.start_mem_support _) (List.mem_of_mem_tail hw₂))
    change (if hx' : x ∈ (rest.append W₂).bypass.support then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false hx_na), hih, Walk.cons_append]

omit [Fintype V] [DecidableEq V] in
lemma isPath_append_of_inter_eq_aet {H : SimpleGraph V} {a b c : V}
    {W₁ : H.Walk a b} {W₂ : H.Walk b c} (hW₁ : W₁.IsPath) (hW₂ : W₂.IsPath)
    (hinter : ∀ v ∈ W₁.support, v ∈ W₂.support → v = b) :
    (W₁.append W₂).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hW₁.support_nodup, hW₂.support_nodup.tail, fun v hv₁ u hu₂ hvu ↦ ?_⟩
  subst hvu; have hvb := hinter v hv₁ (List.mem_of_mem_tail hu₂); subst hvb
  cases W₂ with
  | nil => rw [Walk.support_nil] at hu₂; exact List.not_mem_nil hu₂
  | cons _ _ =>
    have hnd := hW₂.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 hu₂

omit [Fintype V] in
lemma exists_first_shared_vertex_on_walk_aet {H : SimpleGraph V}
    {a b c : V} (W₁ : H.Walk a c) (W₂ : H.Walk b c) :
    ∃ (v_m : V) (hm₁ : v_m ∈ W₁.support) (_ : v_m ∈ W₂.support),
      ∀ x ∈ (W₁.takeUntil v_m hm₁).support, x ∈ W₂.support → x = v_m := by
  induction W₁ with
  | @nil u =>
    refine ⟨u, Walk.start_mem_support _, Walk.end_mem_support W₂, fun x hx _ ↦ ?_⟩
    simp [Walk.takeUntil] at hx; exact hx
  | @cons x _ _ hadj rest ih =>
    by_cases hx₂ : x ∈ W₂.support
    · refine ⟨x, Walk.start_mem_support _, hx₂, fun u₀ hu₀ _ ↦ ?_⟩
      simp [Walk.takeUntil] at hu₀; exact hu₀
    · obtain ⟨v_m, hm_r, hm₂, hfirst⟩ := ih W₂
      have hne_vx : v_m ≠ x := fun hvx ↦ hx₂ (hvx ▸ hm₂)
      have hm₁ : v_m ∈ (Walk.cons hadj rest).support := List.mem_cons_of_mem _ hm_r
      refine ⟨v_m, hm₁, hm₂, fun u₀ hu₀ hu₂ ↦ ?_⟩
      have htk : (Walk.cons hadj rest).takeUntil v_m hm₁ =
          Walk.cons hadj (rest.takeUntil v_m hm_r) := by simp [Walk.takeUntil, hne_vx.symm]
      rw [htk, Walk.support_cons, List.mem_cons] at hu₀
      exact hu₀.elim (fun h ↦ False.elim (hx₂ (h ▸ hu₂))) (fun hr ↦ hfirst u₀ hr hu₂)

omit [Fintype V] in
lemma isPath_takeUntil_disjoint_dropUntil_aet {H : SimpleGraph V}
    {x y v : V} {p : H.Walk x y} (hp : p.IsPath) (hv : v ∈ p.support) :
    Disjoint (p.takeUntil v hv).edges.toFinset (p.dropUntil v hv).edges.toFinset := by
  rw [Finset.disjoint_left]; intro e he₁ he₂
  have hnd : p.edges.Nodup := hp.edges_nodup
  rw [← Walk.take_spec p hv, Walk.edges_append, List.nodup_append] at hnd
  exact hnd.2.2 e (List.mem_toFinset.mp he₁) e (List.mem_toFinset.mp he₂) rfl

/-- In an `IsEoptLocalMin E_opt σ` arborescence (`hpos`), any improving zero-load external ear
`E_ear : z → w` with active suffix `P₃` satisfies `(E_ear.append P₃).bypass = E_ear.append P₃.bypass`
and meets `takeUntil z` of *every* visitor `p ∈ Vis(z)` solely at `z`. -/
theorem arborescence_ear_clean_suffix_and_inter
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    {u₀ : Player} {z w : V} (hu₀ : z ∈ (σ u₀).1.support) (hw_act : G.IsActiveVertex σ w)
    {E_ear : G.graph.Walk z w} {P₃ : G.graph.Walk w (G.dst u₀)}
    (hEar_path : E_ear.IsPath) (hEar_zero : ∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0)
    (hex_not_opt : ∃ e ∈ E_ear.edges, e ∉ E_opt)
    (hEar_int : ∀ v ∈ E_ear.support, v = z ∨ v = w ∨ ¬ G.IsActiveVertex σ v)
    (hP₃_act : ∀ e ∈ P₃.edges, ∃ p : Player, e ∈ G.pathEdgeFinset (σ p))
    (hEar_sub_pu₀ : E_ear.edges.toFinset ⊆
      G.pathEdgeFinset ((((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃)).toPath)) :
    (E_ear.append P₃).bypass = E_ear.append P₃.bypass ∧
    (E_ear.append P₃.bypass).IsPath ∧
    (∀ e ∈ E_ear.edges, e ∉ P₃.edges) ∧
    (∀ (p : Player) (hp : z ∈ (σ p).1.support),
      ∀ v ∈ (((σ p).1).takeUntil z hp).support,
        v ∈ (E_ear.append P₃.bypass).support → v = z) := by
  have hEar_not_Au₀ : ∀ e ∈ E_ear.edges, e ∉ ((σ u₀).1.takeUntil z hu₀).edges := fun e he hA ↦ by
    have he_u : e ∈ G.pathEdgeFinset (σ u₀) := by
      rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ u₀).1 hu₀, Walk.edges_append, List.mem_append]
      exact Or.inl hA
    have hl := G.edgeLoad_pos_of_mem he_u; have hz0 := hEar_zero e he; omega
  have hEar_not_P₃ : ∀ e ∈ E_ear.edges, e ∉ P₃.edges := fun e he hP ↦ by
    obtain ⟨q, hq⟩ := hP₃_act e hP
    have hl := G.edgeLoad_pos_of_mem hq; have hz0 := hEar_zero e he; omega
  obtain ⟨hEP_byp, hEar_inter_P₃⟩ :=
    bypass_append_of_surviving_edges_aet E_ear hEar_path P₃
      (fun e he ↦ (bypass_append_edges_subset_aet _ _ e
        ((G.mem_pathEdgeFinset _ e).mp (hEar_sub_pu₀ (List.mem_toFinset.mpr he)))).elim
        (fun hA ↦ False.elim (hEar_not_Au₀ e he hA)) id) hEar_not_P₃
  have hEP_path : (E_ear.append P₃.bypass).IsPath := by rw [← hEP_byp]; exact Walk.bypass_isPath _
  obtain ⟨q_w, hqw⟩ := hw_act
  have hP₃_eq_drop : P₃.bypass =
      G.castDstWalk ((hmulticast q_w).trans (hmulticast u₀).symm) (((σ q_w).1).dropUntil w hqw) :=
    G.isEoptLocalMin_activeSimplePath_to_root_eq_dropUntil hpos hmulticast hmin
      (hmulticast u₀) P₃.bypass (Walk.bypass_isPath P₃)
      (fun e he ↦ hP₃_act e (Walk.edges_bypass_subset_edges P₃ he)) hqw
  have hz_ne_w : z ≠ w := fun hzw ↦ by
    subst hzw; rcases hex_not_opt with ⟨e₀, he₀, _⟩
    cases E_ear with
    | nil => simp at he₀
    | cons hadj rest =>
      exact ((Walk.cons_isPath_iff hadj rest).mp hEar_path |>.2) (Walk.end_mem_support rest)
  have hz_not_P₃ : z ∉ P₃.bypass.support :=
    fun hzP ↦ hz_ne_w (hEar_inter_P₃ z (Walk.start_mem_support E_ear) hzP)
  have hz_mem_drop_of_take : ∀ (p : Player) (hp : z ∈ (σ p).1.support) {x : V}
      (hx_tk : x ∈ (((σ p).1).takeUntil z hp).support) (hx_p : x ∈ (σ p).1.support),
      z ∈ (((σ p).1).dropUntil x hx_p).support := by
    intro p hp x hx_tk hx_p
    let tk_z := ((σ p).1).takeUntil z hp
    have hfull : (σ p).1 = (tk_z.takeUntil x hx_tk).append
        ((tk_z.dropUntil x hx_tk).append (((σ p).1).dropUntil z hp)) := by
      have h1 := (Walk.take_spec (σ p).1 hp).symm
      change (σ p).1 = tk_z.append (((σ p).1).dropUntil z hp) at h1
      rw [(Walk.take_spec tk_z hx_tk).symm] at h1; simpa only [Walk.append_assoc] using h1
    have htk_eq := takeUntil_eq_left_of_isPath_append (tk_z.takeUntil x hx_tk)
      ((tk_z.dropUntil x hx_tk).append (((σ p).1).dropUntil z hp)) (σ p).2 hfull hx_p
    have hs2 := (Walk.take_spec (σ p).1 hx_p).symm; rw [htk_eq] at hs2
    rw [(walk_append_left_cancel_aet _ (hfull.symm.trans hs2)).symm,
      Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support _)
  refine ⟨hEP_byp, hEP_path, hEar_not_P₃, fun p hp v hv_tk hv_EP ↦ ?_⟩
  rw [Walk.support_append, List.mem_append] at hv_EP
  rcases hv_EP with hv_Ear | hv_P
  · rcases hEar_int v hv_Ear with h_eq_z | h_eq_w | hinact
    · exact h_eq_z
    · exfalso
      have hw_tk : w ∈ (((σ p).1).takeUntil z hp).support := h_eq_w ▸ hv_tk
      have hw_p := Walk.support_takeUntil_subset_support (σ p).1 hp hw_tk
      have hdu_pw := G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin hw_p hqw
      apply hz_not_P₃; rw [hP₃_eq_drop, G.castDstWalk_support_aet]
      have h1 : z ∈ (G.castDstWalk ((hmulticast q_w).trans (hmulticast p).symm)
          (((σ q_w).1).dropUntil w hqw)).support := by
        rw [← hdu_pw]; exact hz_mem_drop_of_take p hp hw_tk hw_p
      rwa [G.castDstWalk_support_aet] at h1
    · exact False.elim (hinact ⟨p, Walk.support_takeUntil_subset_support (σ p).1 hp hv_tk⟩)
  · exfalso
    have hv_q : v ∈ (((σ q_w).1).dropUntil w hqw).support := by
      have hv_P' := List.mem_of_mem_tail hv_P
      rwa [hP₃_eq_drop, G.castDstWalk_support_aet] at hv_P'
    have hv_qw := Walk.support_dropUntil_subset_support (σ q_w).1 hqw hv_q
    have hv_p := Walk.support_takeUntil_subset_support (σ p).1 hp hv_tk
    have hdu_pv := G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin hv_p hv_qw
    let du_w := ((σ q_w).1).dropUntil w hqw
    have hfull_q : (σ q_w).1 = (((σ q_w).1.takeUntil w hqw).append (du_w.takeUntil v hv_q)).append
        (du_w.dropUntil v hv_q) := by
      have h1 := (Walk.take_spec (σ q_w).1 hqw).symm
      change (σ q_w).1 = ((σ q_w).1.takeUntil w hqw).append du_w at h1
      rw [(Walk.take_spec du_w hv_q).symm] at h1; simpa only [Walk.append_assoc] using h1
    have htk_q := takeUntil_eq_left_of_isPath_append _ (du_w.dropUntil v hv_q) (σ q_w).2 hfull_q hv_qw
    have hs2 := (Walk.take_spec (σ q_w).1 hv_qw).symm; rw [htk_q] at hs2
    have hdu_q := (walk_append_left_cancel_aet _ (hfull_q.symm.trans hs2)).symm
    apply hz_not_P₃; rw [hP₃_eq_drop, G.castDstWalk_support_aet]
    have h1 : z ∈ (G.castDstWalk ((hmulticast q_w).trans (hmulticast p).symm)
        (((σ q_w).1).dropUntil v hv_qw)).support := by
      rw [← hdu_pv]; exact hz_mem_drop_of_take p hp hv_tk hv_p
    rw [G.castDstWalk_support_aet, hdu_q] at h1
    exact Walk.support_dropUntil_subset_support du_w hv_q h1

end ArborescenceEarTransfer

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
