/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.ClosestVisitorEarTransfer

/-!
# Heavy-Chain-Stopped Root Prefix Validity & Connector Cost Helpers

Defines `IsStoppedRootPrefixValid` for stopping candidate absorption roots before any heavy
same-visitor degree-2 segment (`∑ e ∈ Seg \ E_opt, cost e ≥ (1 / 16) * C₀`), proves prefix-closure
and automatic external-edge stopping (`ext_edge_of_stoppedRoot_step`), and provides compact path
and harmonic wing-connector helpers for `StoppedRootDirectAnchorAbsorption`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section StoppedRootPrefixHelpers

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

def castBothWalk_sr {x x' y y' : V} (hx : x = x') (hy : y = y')
    (w : G.graph.Walk x y) : G.graph.Walk x' y' := by
  subst hx; subst hy; exact w

lemma castBothWalk_edges_sr {x x' y y' : V} (hx : x = x') (hy : y = y')
    (w : G.graph.Walk x y) : (G.castBothWalk_sr hx hy w).edges = w.edges := by
  subst hx; subst hy; rfl

omit [Fintype V] in
lemma isPath_takeUntil_append_left_sr {H : SimpleGraph V}
    {a b c : V} (w₁ : H.Walk a b) (w₂ : H.Walk b c)
    (hp : (w₁.append w₂).IsPath) {x : V} (hx₁ : x ∈ w₁.support)
    (hx : x ∈ (w₁.append w₂).support) :
    (w₁.append w₂).takeUntil x hx = w₁.takeUntil x hx₁ := by
  have heq : w₁.append w₂ = (w₁.takeUntil x hx₁).append ((w₁.dropUntil x hx₁).append w₂) := by
    conv_lhs => rw [← Walk.take_spec w₁ hx₁]
    rw [Walk.append_assoc]
  exact takeUntil_eq_left_of_isPath_append (w₁.takeUntil x hx₁)
    ((w₁.dropUntil x hx₁).append w₂) hp heq hx

omit [Fintype V] in
lemma isPath_dropUntil_eq_of_append_sr {H : SimpleGraph V}
    {a b c : V} (w₁ : H.Walk a b) (w₂ : H.Walk b c)
    {p : H.Walk a c} (hp : p.IsPath) (heq : p = w₁.append w₂) (hb : b ∈ p.support) :
    p.dropUntil b hb = w₂ := by
  have htk := takeUntil_eq_left_of_isPath_append w₁ w₂ hp heq hb
  have hs := (Walk.take_spec p hb).symm
  rw [htk] at hs
  exact (walk_append_left_cancel_aet w₁ (heq.symm.trans hs)).symm

omit [Fintype V] in
lemma isPath_dichotomy_dropUntil_sr {H : SimpleGraph V}
    {a b x y : V} {p : H.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    y ∈ (p.dropUntil x hx).support ∨ x ∈ (p.dropUntil y hy).support := by
  have hsup : y ∈ (p.takeUntil x hx).support ∨ y ∈ (p.dropUntil x hx).support := by
    have h := hy; rw [← Walk.take_spec p hx, Walk.support_append, List.mem_append] at h
    exact h.imp id List.mem_of_mem_tail
  rcases hsup with hy_tk | hy_dr
  · let tk := p.takeUntil x hx
    have hfull : p = (tk.takeUntil y hy_tk).append ((tk.dropUntil y hy_tk).append (p.dropUntil x hx)) := by
      have h1 := (Walk.take_spec p hx).symm
      change p = tk.append (p.dropUntil x hx) at h1
      rw [(Walk.take_spec tk hy_tk).symm] at h1; simpa only [Walk.append_assoc] using h1
    have hdu := isPath_dropUntil_eq_of_append_sr _ _ hp hfull hy
    refine Or.inr ?_
    rw [hdu, Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support _)
  · exact Or.inl hy_dr

omit [Fintype V] in
lemma isPath_dropUntil_length_le_and_eq_sr {H : SimpleGraph V}
    {a b x y : V} {p : H.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy_in : y ∈ (p.dropUntil x hx).support) (hy : y ∈ p.support) :
    (p.dropUntil y hy).length ≤ (p.dropUntil x hx).length ∧
      ((p.dropUntil y hy).length = (p.dropUntil x hx).length → y = x) := by
  let du_x := p.dropUntil x hx
  have hfull : p = ((p.takeUntil x hx).append (du_x.takeUntil y hy_in)).append (du_x.dropUntil y hy_in) := by
    have h1 := (Walk.take_spec p hx).symm
    change p = (p.takeUntil x hx).append du_x at h1
    rw [(Walk.take_spec du_x hy_in).symm, Walk.append_assoc] at h1
    exact h1
  have hdu_y : p.dropUntil y hy = du_x.dropUntil y hy_in :=
    isPath_dropUntil_eq_of_append_sr _ _ hp hfull hy
  have hlen_sum :
      (p.dropUntil x hx).length =
        (du_x.takeUntil y hy_in).length + (du_x.dropUntil y hy_in).length := by
    change du_x.length = _
    conv_lhs => rw [← Walk.take_spec du_x hy_in, Walk.length_append]
  rw [hdu_y]
  refine ⟨by omega, fun heq_len ↦ ?_⟩
  have htk0 : (du_x.takeUntil y hy_in).length = 0 := by omega
  cases htk_w : du_x.takeUntil y hy_in with
  | nil => rfl
  | cons _ _ => rw [htk_w] at htk0; simp at htk0

/-- Non-frozen visitor set `Vis_{N \ {i}}(v) = {p ≠ i | v ∈ (σ_fr p).1.support}`. -/
def nonFrozenVisitors (σ_fr : G.Profile) (i : Player) (v : V) : Finset Player :=
  univ.filter fun p : Player ↦ p ≠ i ∧ v ∈ (σ_fr p).1.support

/-- External edge cost of a walk relative to an arbitrary base set `E_opt : Set (Sym2 V)`. -/
noncomputable def walkExtSetCost (E_opt : Set (Sym2 V)) {a b : V} (P : G.graph.Walk a b) : ℝ :=
  ∑ e ∈ P.edges.toFinset.filter (fun e ↦ e ∉ E_opt), G.cost e

/-- Stopped-root prefix validity: shared payment is at most `(1 / 32) * C₀`, and `P` contains no
same-visitor (`nonFrozenVisitors` constant on `Seg.support \ {z₀}`) subwalk `Seg : u₀ → z₀` whose
external edge cost `walkExtSetCost E_opt Seg` is at least `(1 / 16) * C₀`. -/
def IsStoppedRootPrefixValid
    (E_opt : Set (Sym2 V)) (σ_fr : G.Profile) (i : Player) (C₀ : ℝ)
    {a b : V} (P : G.graph.Walk a b) : Prop :=
  G.walkSharedPay σ_fr P ≤ (1 / 32 : ℝ) * C₀ ∧
  ∀ (z₀ : V) (hz₀ : z₀ ∈ P.support)
    (u₀ : V) (hu₀ : u₀ ∈ (P.takeUntil z₀ hz₀).support),
    let Seg := (P.takeUntil z₀ hz₀).dropUntil u₀ hu₀
    (∀ x ∈ Seg.support, x ≠ z₀ →
      G.nonFrozenVisitors σ_fr i x = G.nonFrozenVisitors σ_fr i u₀) →
    G.walkExtSetCost E_opt Seg < (1 / 16 : ℝ) * C₀

lemma isStoppedRootPrefixValid_nil
    (E_opt : Set (Sym2 V)) (σ_fr : G.Profile) (i : Player) {C₀ : ℝ} (hC₀ : 0 < C₀) (a : V) :
    G.IsStoppedRootPrefixValid E_opt σ_fr i C₀ (Walk.nil : G.graph.Walk a a) := by
  refine ⟨by unfold walkSharedPay; simp [le_of_lt hC₀], fun z₀ hz₀ u₀ hu₀ _ ↦ ?_⟩
  have hz : z₀ = a := by simpa using hz₀
  cases hz
  have hu : u₀ = a := by simp [Walk.takeUntil] at hu₀; exact hu₀
  cases hu
  have hnil : ((Walk.nil : G.graph.Walk a a).takeUntil a hz₀).dropUntil a hu₀ = Walk.nil := rfl
  rw [hnil]; unfold walkExtSetCost; simp [hC₀]

lemma isStoppedRootPrefixValid_takeUntil
    {E_opt : Set (Sym2 V)} {σ_fr : G.Profile} {i : Player} {C₀ : ℝ}
    {a b y : V} {P : G.graph.Walk a b} (hP : P.IsPath) (hy : y ∈ P.support)
    (hval : G.IsStoppedRootPrefixValid E_opt σ_fr i C₀ P) :
    G.IsStoppedRootPrefixValid E_opt σ_fr i C₀ (P.takeUntil y hy) := by
  refine ⟨?_, fun z₀ hz₀ u₀ hu₀ hconst ↦ ?_⟩
  · have hsub : (P.takeUntil y hy).edges.toFinset ⊆ P.edges.toFinset :=
      fun e he ↦ List.mem_toFinset.mpr
        (Walk.edges_takeUntil_subset_edges P hy (List.mem_toFinset.mp he))
    exact (sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))).trans hval.1
  · have hzP : z₀ ∈ P.support := Walk.support_takeUntil_subset_support P hy hz₀
    have happ : (P.takeUntil y hy).append (P.dropUntil y hy) = P := Walk.take_spec P hy
    have htk_eq : (P.takeUntil y hy).takeUntil z₀ hz₀ = P.takeUntil z₀ hzP := by
      have h1 := isPath_takeUntil_append_left_sr (P.takeUntil y hy) (P.dropUntil y hy)
        (happ.symm ▸ hP) hz₀ (happ.symm ▸ hzP)
      have hfn : ∀ (Q₁ Q₂ : G.graph.Walk a b) (hQ : Q₁ = Q₂)
          (h₁ : z₀ ∈ Q₁.support) (h₂ : z₀ ∈ Q₂.support),
          Q₁.takeUntil z₀ h₁ = Q₂.takeUntil z₀ h₂ := by
        intro Q₁ Q₂ hQ _ _; subst hQ; rfl
      exact h1.symm.trans (hfn _ _ happ (happ.symm ▸ hzP) hzP)
    have huP : u₀ ∈ (P.takeUntil z₀ hzP).support := htk_eq ▸ hu₀
    have hseg_eq :
        ((P.takeUntil y hy).takeUntil z₀ hz₀).dropUntil u₀ hu₀ =
          (P.takeUntil z₀ hzP).dropUntil u₀ huP := by
      have hfn : ∀ (Q₁ Q₂ : G.graph.Walk a z₀) (hQ : Q₁ = Q₂)
          (h₁ : u₀ ∈ Q₁.support) (h₂ : u₀ ∈ Q₂.support),
          Q₁.dropUntil u₀ h₁ = Q₂.dropUntil u₀ h₂ := by
        intro Q₁ Q₂ hQ _ _; subst hQ; rfl
      exact hfn _ _ htk_eq hu₀ huP
    rw [hseg_eq] at hconst ⊢
    exact hval.2 z₀ hzP u₀ huP hconst

/-- If `w ∈ P.support` has `IsStoppedRootPrefixValid` on `P.takeUntil w`, its next vertex `y_next`
along `P` (`P.dropUntil w = cons hadj rest`) fails `IsStoppedRootPrefixValid` on `P.takeUntil y_next`,
yet `walkSharedPay σ_fr (P.takeUntil y_next) ≤ (1 / 32) * C₀` still holds, then the stepped edge
`s(w, y_next)` is strictly external (`s(w, y_next) ∉ E_opt`). -/
theorem ext_edge_of_stoppedRoot_step
    {E_opt : Set (Sym2 V)} {σ_fr : G.Profile} {i : Player} {C₀ : ℝ} (hC₀ : 0 < C₀)
    {a b w y_next : V} {P : G.graph.Walk a b} (hP : P.IsPath)
    (hw : w ∈ P.support) (hadj : G.graph.Adj w y_next) (rest : G.graph.Walk y_next b)
    (hdu : P.dropUntil w hw = Walk.cons hadj rest)
    (hyn : y_next ∈ P.support)
    (hval_w : G.IsStoppedRootPrefixValid E_opt σ_fr i C₀ (P.takeUntil w hw))
    (hnot_yn : ¬ G.IsStoppedRootPrefixValid E_opt σ_fr i C₀ (P.takeUntil y_next hyn))
    (hpay_yn : G.walkSharedPay σ_fr (P.takeUntil y_next hyn) ≤ (1 / 32 : ℝ) * C₀) :
    s(w, y_next) ∉ E_opt := by
  intro he_opt
  apply hnot_yn
  refine ⟨hpay_yn, fun z₀ hz₀ u₀ hu₀ hconst ↦ ?_⟩
  have hP_decomp : P = ((P.takeUntil w hw).append (Walk.cons hadj Walk.nil)).append rest := by
    have h1 := (Walk.take_spec P hw).symm
    rw [hdu] at h1
    have h2 : Walk.cons hadj rest = (Walk.cons hadj Walk.nil).append rest := rfl
    rw [h2, Walk.append_assoc] at h1; exact h1
  have htk_yn : P.takeUntil y_next hyn = (P.takeUntil w hw).append (Walk.cons hadj Walk.nil) :=
    takeUntil_eq_left_of_isPath_append _ rest hP hP_decomp hyn
  have hz_cases : z₀ ∈ (P.takeUntil w hw).support ∨ z₀ = y_next := by
    have hz' : z₀ ∈ ((P.takeUntil w hw).append (Walk.cons hadj Walk.nil)).support :=
      htk_yn ▸ hz₀
    rw [Walk.support_append, List.mem_append] at hz'
    rcases hz' with h1 | h2
    · exact Or.inl h1
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
      exact Or.inr h2
  rcases hz_cases with hzw | hz_eq
  · have htk_z : (P.takeUntil y_next hyn).takeUntil z₀ hz₀ = (P.takeUntil w hw).takeUntil z₀ hzw := by
      have hfn : ∀ (Q₁ Q₂ : G.graph.Walk a y_next) (hQ : Q₁ = Q₂)
          (hz₁ : z₀ ∈ Q₁.support) (hz₂ : z₀ ∈ Q₂.support),
          Q₁.takeUntil z₀ hz₁ = Q₂.takeUntil z₀ hz₂ := by
        intro Q₁ Q₂ hQ _ _; subst hQ; rfl
      have happ_z : z₀ ∈ ((P.takeUntil w hw).append (Walk.cons hadj Walk.nil)).support :=
        htk_yn ▸ hz₀
      exact (hfn _ _ htk_yn hz₀ happ_z).trans
        (isPath_takeUntil_append_left_sr (P.takeUntil w hw) (Walk.cons hadj Walk.nil)
          (htk_yn ▸ hP.takeUntil hyn) hzw happ_z)
    have huw : u₀ ∈ ((P.takeUntil w hw).takeUntil z₀ hzw).support := htk_z ▸ hu₀
    have hseg_eq : ((P.takeUntil y_next hyn).takeUntil z₀ hz₀).dropUntil u₀ hu₀ =
        ((P.takeUntil w hw).takeUntil z₀ hzw).dropUntil u₀ huw := by
      have hfn : ∀ (Q₁ Q₂ : G.graph.Walk a z₀) (hQ : Q₁ = Q₂)
          (h₁ : u₀ ∈ Q₁.support) (h₂ : u₀ ∈ Q₂.support),
          Q₁.dropUntil u₀ h₁ = Q₂.dropUntil u₀ h₂ := by
        intro Q₁ Q₂ hQ _ _; subst hQ; rfl
      exact hfn _ _ htk_z hu₀ huw
    rw [hseg_eq] at hconst ⊢
    exact hval_w.2 z₀ hzw u₀ huw hconst
  · subst hz_eq
    have htk_self : (P.takeUntil z₀ hyn).takeUntil z₀ hz₀ = P.takeUntil z₀ hyn :=
      takeUntil_eq_left_of_isPath_append (P.takeUntil z₀ hyn) Walk.nil
        (by simpa using hP.takeUntil hyn) (by simp) hz₀
    by_cases hu_eq : u₀ = z₀
    · subst hu_eq
      have hnil : ((P.takeUntil u₀ hyn).takeUntil u₀ hz₀).dropUntil u₀ hu₀ = Walk.nil :=
        isPath_dropUntil_eq_of_append_sr ((P.takeUntil u₀ hyn).takeUntil u₀ hz₀) Walk.nil
          ((hP.takeUntil hyn).takeUntil hz₀) (Walk.append_nil _).symm hu₀
      rw [hnil]; unfold walkExtSetCost; simp [hC₀]
    · have hu_in_w : u₀ ∈ (P.takeUntil w hw).support := by
        have hu' : u₀ ∈ ((P.takeUntil w hw).append (Walk.cons hadj Walk.nil)).support :=
          htk_yn ▸ (htk_self ▸ hu₀)
        rw [Walk.support_append, List.mem_append] at hu'
        rcases hu' with h1 | h2
        · exact h1
        · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
          exact False.elim (hu_eq h2)
      have htkw_self : (P.takeUntil w hw).takeUntil w (Walk.end_mem_support _) = P.takeUntil w hw :=
        takeUntil_eq_left_of_isPath_append (P.takeUntil w hw) Walk.nil
          (by simpa using hP.takeUntil hw) (by simp) _
      have hu_in_tkw : u₀ ∈ ((P.takeUntil w hw).takeUntil w (Walk.end_mem_support _)).support :=
        htkw_self.symm ▸ hu_in_w
      let Seg_w := ((P.takeUntil w hw).takeUntil w (Walk.end_mem_support _)).dropUntil u₀ hu_in_tkw
      let Seg_yn := ((P.takeUntil z₀ hyn).takeUntil z₀ hz₀).dropUntil u₀ hu₀
      have hSeg_eq : Seg_yn = Seg_w.append (Walk.cons hadj Walk.nil) := by
        have h1 : Seg_w = (P.takeUntil w hw).dropUntil u₀ hu_in_w := by
          dsimp only [Seg_w]
          have hfn : ∀ (Q₁ Q₂ : G.graph.Walk a w) (hQ : Q₁ = Q₂)
              (h₁ : u₀ ∈ Q₁.support) (h₂ : u₀ ∈ Q₂.support),
              Q₁.dropUntil u₀ h₁ = Q₂.dropUntil u₀ h₂ := by
            intro Q₁ Q₂ hQ _ _; subst hQ; rfl
          exact hfn _ _ htkw_self hu_in_tkw hu_in_w
        have h2 : Seg_yn = (P.takeUntil z₀ hyn).dropUntil u₀ (htk_self ▸ hu₀) := by
          dsimp only [Seg_yn]
          have hfn : ∀ (Q₁ Q₂ : G.graph.Walk a z₀) (hQ : Q₁ = Q₂)
              (h₁ : u₀ ∈ Q₁.support) (h₂ : u₀ ∈ Q₂.support),
              Q₁.dropUntil u₀ h₁ = Q₂.dropUntil u₀ h₂ := by
            intro Q₁ Q₂ hQ _ _; subst hQ; rfl
          exact hfn _ _ htk_self hu₀ (htk_self ▸ hu₀)
        have hfull_yn :
            P.takeUntil z₀ hyn =
              ((P.takeUntil w hw).takeUntil u₀ hu_in_w).append
                (((P.takeUntil w hw).dropUntil u₀ hu_in_w).append (Walk.cons hadj Walk.nil)) := by
          rw [htk_yn]
          conv_lhs => rw [← Walk.take_spec (P.takeUntil w hw) hu_in_w]
          rw [Walk.append_assoc]
        have h3 := isPath_dropUntil_eq_of_append_sr _ _ (hP.takeUntil hyn) hfull_yn (htk_self ▸ hu₀)
        rw [h2, h3, h1]
      have hext_eq : G.walkExtSetCost E_opt Seg_yn = G.walkExtSetCost E_opt Seg_w := by
        unfold walkExtSetCost; congr 1; ext e
        rw [hSeg_eq, Walk.edges_append]
        simp only [Walk.edges_cons, Walk.edges_nil, mem_filter, List.mem_toFinset,
          List.mem_append, List.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.elim id (fun heq ↦ False.elim (h2 (heq ▸ he_opt))), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩⟩
      have hconst_w :
          ∀ x ∈ Seg_w.support, x ≠ w →
            G.nonFrozenVisitors σ_fr i x = G.nonFrozenVisitors σ_fr i u₀ := by
        intro x hx _
        have hx_yn : x ∈ Seg_yn.support := by
          rw [hSeg_eq, Walk.support_append, List.mem_append]; exact Or.inl hx
        have hx_ne_yn : x ≠ z₀ := by
          intro hxy; subst hxy
          have hx_in_w : x ∈ (P.takeUntil w hw).support := by
            have h1 : x ∈ ((P.takeUntil w hw).takeUntil w (Walk.end_mem_support _)).support :=
              Walk.support_dropUntil_subset_support _ hu_in_tkw hx
            rwa [htkw_self] at h1
          have hnd := (hP.takeUntil hyn).support_nodup
          rw [htk_yn, Walk.support_append, List.nodup_append] at hnd
          exact hnd.2.2 x hx_in_w x (by simp [Walk.support_cons, Walk.support_nil]) rfl
        exact hconst x hx_yn hx_ne_yn
      rw [hext_eq]
      exact hval_w.2 w (Walk.end_mem_support _) u₀ hu_in_tkw hconst_w

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] in
lemma indexedWing_connector_cost_le_sr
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
            if idx h ∈ Ref then harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h else 0 :=
      sum_congr rfl fun h hh ↦ by
        have hlt := mem_range.mp hh
        by_cases href : idx h ∈ Ref
        · simp [href]
        · simp only [href, ↓reduceIte]
          have hlt_m := lt_of_lt_of_le (mem_Ico.mp (hidx_mem h hlt)).2 hj_R
          have hc0 : c_step (idx h) = 0 := le_antisymm
            (le_of_not_gt fun hp ↦ href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩))
            (hc_nn (idx h) hlt_m)
          rw [le_antisymm ((hw_le h hlt).trans_eq hc0) (hw_nn h hlt), mul_zero]
    rw [hsplit, ← sum_filter]
    exact sum_le_sum fun h hh ↦
      mul_le_mul_of_nonneg_left (hw_le h (mem_range.mp (mem_of_mem_filter _ hh)))
        (harmonicSum_nonneg _)
  have hmaps : ∀ h ∈ F_act, cls (idx h) ∈ range (α - 1) := fun h hh ↦ by
    rcases mem_filter.mp hh with ⟨hrK, href⟩
    have hcls2 : cls (idx h) + 2 ≤ α :=
      hval.2.1 (idx h) (mem_inter.mpr ⟨hidx_mem h (mem_range.mp hrK), href⟩)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun h ↦ harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h))] at hconn_filt
  have hconn_fib :
      (∑ β ∈ range (α - 1),
          ∑ h ∈ F_act.filter (fun x ↦ cls (idx x) = β),
            harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
        (M_W : ℝ) * (∑ β ∈ range (α - 1), (256 : ℝ) ^ (β + 1) *
          (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun β _ ↦ ?_
    let F_β := F_act.filter fun x ↦ cls (idx x) = β
    have h1 : (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
        (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card)) * (256 : ℝ) ^ (β + 1) := by
      rw [sum_mul]; refine sum_le_sum fun h hh ↦ ?_
      rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
      rcases mem_filter.mp (mem_filter.mp hFact).2 with ⟨hrm, hpos_c⟩
      have hlt_256 := (dyadicClass256_spec (hc_one (idx h) (mem_range.mp hrm) hpos_c)).2
      change c_step (idx h) < (256 : ℝ) ^ (cls (idx h) + 1) at hlt_256
      rw [hcls_eq] at hlt_256
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256) (harmonicSum_nonneg _)
    have hFβ_sub : F_β ⊆ range K_W := (filter_subset _ _).trans (filter_subset _ _)
    have h2 := sum_harmonicSum_tail_le_mul_sq_of_le_sum (fun t ↦ (D_W t).card) F_β hFβ_sub
      (((card_le_card hFβ_sub).trans_eq (card_range K_W)).trans hKW_le)
    have hcard_le : F_β.card ≤ (((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card := by
      have hinj_on : Set.InjOn idx (↑F_β : Set ℕ) := fun x₁ hx₁ x₂ hx₂ heq ↦
        hidx_inj (mem_range.mp (hFβ_sub hx₁)) (mem_range.mp (hFβ_sub hx₂)) heq
      rw [← card_image_of_injOn hinj_on]
      refine card_le_card fun s hs ↦ ?_
      rcases mem_image.mp hs with ⟨x, hx, rfl⟩
      rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
      rcases mem_filter.mp hFact with ⟨hrK, href⟩
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hidx_mem x (mem_range.mp hrK), href⟩, hcls_eq⟩
    have hH_sq_le : (harmonicSum F_β.card) ^ 2 ≤
        (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (harmonicSum_nonneg F_β.card) (harmonicSum_mono hcard_le)
    have hle_prod := mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le (Nat.cast_nonneg M_W)))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 256) (β + 1))
    exact h1.trans (by linarith)
  have hbud : (∑ β ∈ range (α - 1), (256 : ℝ) ^ (β + 1) *
      (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
      (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  exact hconn_filt.trans (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud (Nat.cast_nonneg M_W)))

end StoppedRootPrefixHelpers

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
