/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.BoundedLoadTwoWingCoalescing

/-!
# External-Set-Free Maximal-Arborescence-Root Antichain Partition and Wing Connector Budget

Provides two reusable building blocks for applying bounded-load two-wing coalescing
(`BoundedLoadTwoWingCoalescing`) directly at `IsEoptLocalMin` and `IsBaseFrozenLocalMin` states
without requiring any load-`1` external edge set:

* **`isBaseFrozenLocalMin_of_isEoptLocalMin`**:
  Every `IsEoptLocalMin E_opt σ` profile satisfies `IsBaseFrozenLocalMin E_base i σ` on
  `E_base = {e | (∃ q, e ∈ pathEdgeFinset (σ q)) ∨ e ∈ E_opt}` for any center player `i`.
* **`wing_harmonic_connector_budget_le`**:
  Bounds any valid class-`β` wing tour connector sum by `M_W * (256 ^ β / 32)`.
* **`exists_anchorGap_maximalRoot_twoWing_partition`**:
  Extracts a pairwise-disjoint maximal-arborescence-root antichain partition `(w_br, P_br_pre,
  E_br_suf, D, P_in)` at any `IsBaseFrozenLocalMin` profile purely from `0 < C₀` and anchor payment
  homogenization `|playerCost σ (q t₁) - playerCost σ (q t₂)| ≤ (3 / 32) * C₀`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section AnchorGapMaximalRootPartition

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma takeUntil_start_eq_nil_agp {H : SimpleGraph V}
    {x y : V} (w : H.Walk x y) (hx : x ∈ w.support) :
    w.takeUntil x hx = Walk.nil := by
  cases w with
  | nil => rfl
  | cons _ _ => simp [Walk.takeUntil]

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_takeUntil_disjoint_dropUntil_agp {H : SimpleGraph V}
    {x y u : V} {w : H.Walk x y} (hw : w.IsPath) (hu : u ∈ w.support) :
    Disjoint (w.takeUntil u hu).edges.toFinset (w.dropUntil u hu).edges.toFinset := by
  have hnodup : w.edges.Nodup := hw.edges_nodup
  rw [← Walk.take_spec w hu, Walk.edges_append, List.nodup_append] at hnodup
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact hnodup.2.2 e (List.mem_toFinset.mp he1) e (List.mem_toFinset.mp he2) rfl

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_append_dropUntil_eq_agp {H : SimpleGraph V}
    {x v z : V} (w₁ : H.Walk x v) (w₂ : H.Walk v z)
    (hp : (w₁.append w₂).IsPath) (hv : v ∈ (w₁.append w₂).support) :
    (w₁.append w₂).dropUntil v hv = w₂ := by
  induction w₁ with
  | nil => cases w₂ <;> simp
  | @cons a b v hadj w₁' ih =>
    have hp' : (Walk.cons hadj (w₁'.append w₂)).IsPath := by
      simpa only [Walk.cons_append] using hp
    have hnot_a : a ∉ (w₁'.append w₂).support := (Walk.cons_isPath_iff hadj _).mp hp' |>.2
    have hv_mem : v ∈ (w₁'.append w₂).support := by
      rw [Walk.support_append, List.mem_append]; exact Or.inl (Walk.end_mem_support w₁')
    have hva : a ≠ v := fun h ↦ hnot_a (h ▸ hv_mem)
    change (Walk.cons hadj (w₁'.append w₂)).dropUntil v _ = w₂
    simp only [Walk.dropUntil, hva, ↓reduceDIte]
    exact ih w₂ ((Walk.cons_isPath_iff hadj _).mp hp').1 hv_mem

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_dropUntil_eq_of_append_agp {H : SimpleGraph V}
    {x v z : V} (w₁ : H.Walk x v) (w₂ : H.Walk v z)
    {p : H.Walk x z} (hp : p.IsPath) (heq : p = w₁.append w₂) (hv : v ∈ p.support) :
    p.dropUntil v hv = w₂ := by
  subst heq
  exact isPath_append_dropUntil_eq_agp w₁ w₂ hp hv

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_dropUntil_length_le_and_eq_agp {H : SimpleGraph V}
    {s d x y : V} {p : H.Walk s d} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy_sub : y ∈ (p.dropUntil x hx).support) (hy : y ∈ p.support) :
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
  have hdrop_y : p.dropUntil y hy = sub.dropUntil y hy_sub :=
    isPath_dropUntil_eq_of_append_agp _ _ hp hp_eq hy
  have hlen_sub :
      (p.dropUntil x hx).length = (sub.takeUntil y hy_sub).length + (p.dropUntil y hy).length := by
    change sub.length = (sub.takeUntil y hy_sub).length + (p.dropUntil y hy).length
    rw [hdrop_y]
    have hsp := congrArg Walk.length (Walk.take_spec sub hy_sub).symm
    rwa [Walk.length_append] at hsp
  refine ⟨by omega, fun heq_len ↦ ?_⟩
  have htk0 : (sub.takeUntil y hy_sub).length = 0 := by omega
  cases htk : sub.takeUntil y hy_sub with
  | nil => rfl
  | cons _ _ => rw [htk, Walk.length_cons] at htk0; omega

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_dichotomy_dropUntil_agp {H : SimpleGraph V}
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
    have hdrop_y : p.dropUntil y hy = (tk.dropUntil y hy_tk).append (p.dropUntil x hx) :=
      isPath_dropUntil_eq_of_append_agp _ _ hp hp_eq hy
    refine Or.inr ?_
    rw [hdrop_y, Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support _)
  · exact Or.inl (List.mem_of_mem_tail hy_dr)

/-- Every `IsEoptLocalMin E_opt σ` profile trivially satisfies `IsBaseFrozenLocalMin` on
`E_base = {e | (∃ q, e ∈ pathEdgeFinset (σ q)) ∨ e ∈ E_opt}` with any frozen center player `i`. -/
lemma isBaseFrozenLocalMin_of_isEoptLocalMin
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ) (i : Player) :
    G.IsBaseFrozenLocalMin
      ({e : Sym2 V | (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt}) i σ := by
  refine ⟨fun p _ e hep ↦ Or.inl ⟨p, hep⟩, fun τ hbc ↦ hmin τ fun p e hep ↦ ?_⟩
  by_cases hpi : p = i
  · subst hpi; rw [hbc.1] at hep; exact Or.inl ⟨p, hep⟩
  · exact hbc.2 p hpi e hep

omit [Fintype Player] [DecidableEq Player] in
/-- Reusable wing tour connector harmonic-budget bound: on any valid class-`β` harmonic range
`[j_L, j_R]` (`j_R ≤ m`), summing `harmonicSum (∑_{t ∈ [h, K_W)} |D_W t|) * w_conn h` over `K_W`
injectively indexed tour steps `idx h ∈ [j_L, j_R)` is at most `M_W * (256 ^ β / 32)`. -/
lemma wing_harmonic_connector_budget_le
    (m : ℕ) (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    {β j_L j_R K_W : ℕ} (hj_R : j_R ≤ m)
    (hval : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) β j_L j_R)
    (idx : ℕ → ℕ)
    (hidx_mem : ∀ h < K_W, idx h ∈ Ico j_L j_R)
    (hidx_inj : ∀ ⦃h₁ h₂ : ℕ⦄, h₁ < K_W → h₂ < K_W → idx h₁ = idx h₂ → h₁ = h₂)
    (D_W : ℕ → Finset Player)
    (hKW_le : K_W ≤ ∑ t ∈ range K_W, (D_W t).card)
    (w_conn : ℕ → ℝ)
    (hw_nn : ∀ h < K_W, 0 ≤ w_conn h)
    (hw_le : ∀ h < K_W, w_conn h ≤ c_step (idx h)) :
    (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) ≤
      ((∑ t ∈ range K_W, (D_W t).card : ℕ) : ℝ) * ((256 : ℝ) ^ β / 32) := by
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
            if idx h ∈ Ref then harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h else 0 := by
      refine sum_congr rfl fun h hh ↦ ?_
      have hlt : h < K_W := mem_range.mp hh
      by_cases href : idx h ∈ Ref
      · exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot href)).symm
      · rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (href hmem)]
        have hlt_m : idx h < m := lt_of_lt_of_le (mem_Ico.mp (hidx_mem h hlt)).2 hj_R
        have hc0 : c_step (idx h) = 0 :=
          le_antisymm
            (le_of_not_gt fun hp ↦ href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩))
            (hc_nn (idx h) hlt_m)
        have hw0 : w_conn h = 0 := le_antisymm ((hw_le h hlt).trans_eq hc0) (hw_nn h hlt)
        rw [hw0, mul_zero]
    rw [hsplit, ← sum_filter]
    exact sum_le_sum fun h hh ↦
      mul_le_mul_of_nonneg_left (hw_le h (mem_range.mp (mem_of_mem_filter _ hh)))
        (harmonicSum_nonneg _)
  have hmaps : ∀ h ∈ F_act, cls (idx h) ∈ range (β - 1) := by
    intro h hh
    rcases mem_filter.mp hh with ⟨hrK, href⟩
    have hcls2 : cls (idx h) + 2 ≤ β :=
      hval.2.1 (idx h) (mem_inter.mpr ⟨hidx_mem h (mem_range.mp hrK), href⟩)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun h ↦ harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h))] at hconn_filt
  have hconn_fib :
      (∑ γ ∈ range (β - 1),
          ∑ h ∈ F_act.filter (fun x ↦ cls (idx x) = γ),
            harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
        (M_W : ℝ) *
          (∑ γ ∈ range (β - 1),
            (256 : ℝ) ^ (γ + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = γ).card)) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun γ _ ↦ ?_
    let F_γ := F_act.filter fun x ↦ cls (idx x) = γ
    have h1 :
        (∑ h ∈ F_γ, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
          (∑ h ∈ F_γ, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card)) * (256 : ℝ) ^ (γ + 1) := by
      rw [sum_mul]
      refine sum_le_sum fun h hh ↦ ?_
      rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
      rcases mem_filter.mp (mem_filter.mp hFact).2 with ⟨hrm, hpos_c⟩
      have hlt_256 := (dyadicClass256_spec (hc_one (idx h) (mem_range.mp hrm) hpos_c)).2
      change c_step (idx h) < (256 : ℝ) ^ (cls (idx h) + 1) at hlt_256
      rw [hcls_eq] at hlt_256
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256) (harmonicSum_nonneg _)
    have hFγ_sub : F_γ ⊆ range K_W := (filter_subset _ _).trans (filter_subset _ _)
    have hFγ_card_le : F_γ.card ≤ M_W :=
      ((card_le_card hFγ_sub).trans_eq (card_range K_W)).trans hKW_le
    have h2 := sum_harmonicSum_tail_le_mul_sq_of_le_sum (fun t ↦ (D_W t).card) F_γ
      hFγ_sub hFγ_card_le
    have hcard_le :
        F_γ.card ≤ (((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = γ).card := by
      have himg_sub : F_γ.image idx ⊆ ((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = γ := by
        intro s hs
        rcases mem_image.mp hs with ⟨x, hx, rfl⟩
        rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨hrK, href⟩
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hidx_mem x (mem_range.mp hrK), href⟩, hcls_eq⟩
      have hinj_on : Set.InjOn idx (↑F_γ : Set ℕ) := fun x₁ hx₁ x₂ hx₂ heq ↦
        hidx_inj (mem_range.mp (hFγ_sub hx₁)) (mem_range.mp (hFγ_sub hx₂)) heq
      rw [← card_image_of_injOn hinj_on]
      exact card_le_card himg_sub
    have hH_sq_le :
        (harmonicSum F_γ.card) ^ 2 ≤
          (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = γ).card)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (harmonicSum_nonneg F_γ.card) (harmonicSum_mono hcard_le)
    have hpow_γ : (0 : ℝ) ≤ (256 : ℝ) ^ (γ + 1) := pow_nonneg (by norm_num) _
    have hle_prod := mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le (Nat.cast_nonneg M_W))) hpow_γ
    exact h1.trans (by linarith)
  have hbud :
      (∑ γ ∈ range (β - 1),
          (256 : ℝ) ^ (γ + 1) *
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = γ).card)) ^ 2) ≤
        (256 : ℝ) ^ β / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  exact hconn_filt.trans
    (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud (Nat.cast_nonneg M_W)))

/-- **External-Set-Free Maximal-Arborescence-Root Antichain Partition**:
At any `IsBaseFrozenLocalMin E_base i σ` state of a strictly positive-cost multicast game, given
any positive threshold `0 < C₀` and `K` pairwise-distinct non-frozen anchors `q 0, …, q (K - 1) ≠ i`
satisfying `|playerCost σ (q t₁) - playerCost σ (q t₂)| ≤ (3 / 32) * C₀`, extracts maximal roots
`w_br`, branch prefixes `P_br_pre` (`walkSharedPay ≤ (1 / 8) * C₀`), suffixes `E_br_suf`,
pairwise-disjoint non-`i` visitor groups `D t` (`1 ≤ (D t).card`, `q t ∈ D t`, `i ∉ D t`), and
incoming prefixes `P_in` ready for `rosenthalPotential_boundedLoadLcaTwoWingAbsorb_sub_le`. -/
theorem exists_anchorGap_maximalRoot_twoWing_partition
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_base : Set (Sym2 V)} {i : Player} {σ : G.Profile}
    (hmin_fr : G.IsBaseFrozenLocalMin E_base i σ)
    {C₀ : ℝ} (hC0_pos : 0 < C₀)
    (K : ℕ) (q : ℕ → Player)
    (hq_ne_i : ∀ t < K, q t ≠ i)
    (hq_inj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → q t₁ = q t₂ → t₁ = t₂)
    (hanchor_gap : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K →
      |G.playerCost σ (q t₁) - G.playerCost σ (q t₂)| ≤ (3 / 32 : ℝ) * C₀) :
    ∃ (w_br : ℕ → V)
      (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t))
      (E_br_suf : ℕ → Finset (Sym2 V))
      (D : ℕ → Finset Player)
      (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t)),
      (∀ t < K, 1 ≤ (D t).card ∧ q t ∈ D t) ∧
      (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂)) ∧
      (∀ t < K, i ∉ D t) ∧
      (∀ t < K, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (q t))) ∧
      (∀ t < K, G.pathEdgeFinset (σ (q t)) ⊆ (P_br_pre t).edges.toFinset ∪ E_br_suf t) ∧
      (∀ t < K,
        (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) ≤
          (1 / 8 : ℝ) * C₀) ∧
      (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p)) ∧
      (∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
        E_br_suf t ⊆ G.pathEdgeFinset (σ p)) ∧
      (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) := by
  let S_cand : ℕ → Finset V := fun s ↦
    ((σ (q s)).1.support.toFinset).filter fun x ↦
      ∀ hx : x ∈ (σ (q s)).1.support,
        G.walkSharedPay σ (((σ (q s)).1).takeUntil x hx) ≤ (1 / 32 : ℝ) * C₀
  let Pool : Finset V := (range K).biUnion S_cand
  let dropLen : Player → V → ℕ := fun p x ↦
    if hx : x ∈ (σ p).1.support then ((σ p).1.dropUntil x hx).length else 0
  have hsrc_mem_Scand : ∀ t : ℕ, G.src (q t) ∈ S_cand t := by
    intro t
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.start_mem_support _), fun hx ↦ ?_⟩
    rw [takeUntil_start_eq_nil_agp _ hx]
    unfold walkSharedPay; simp [le_of_lt hC0_pos]
  let Cand : ℕ → Finset V := fun t ↦ Pool ∩ (σ (q t)).1.support.toFinset
  have hCand_ne : ∀ t < K, (Cand t).Nonempty := fun t ht ↦
    ⟨G.src (q t), mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨t, mem_range.mpr ht, hsrc_mem_Scand t⟩,
        List.mem_toFinset.mpr (Walk.start_mem_support _)⟩⟩
  let w_br : ℕ → V := fun t ↦
    if ht : t < K then (exists_min_image (Cand t) (dropLen (q t)) (hCand_ne t ht)).choose
    else G.src (q t)
  have hw_br_spec :
      ∀ (t : ℕ) (ht : t < K),
        w_br t ∈ Cand t ∧ ∀ x ∈ Cand t, dropLen (q t) (w_br t) ≤ dropLen (q t) x := by
    intro t ht
    have hspec := (exists_min_image (Cand t) (dropLen (q t)) (hCand_ne t ht)).choose_spec
    dsimp only [w_br]; rw [dite_eq_left_of_eq_true (eq_true ht)]; exact hspec
  have hw_br_Pool : ∀ t < K, w_br t ∈ Pool :=
    fun t ht ↦ (mem_inter.mp (hw_br_spec t ht).1).1
  have hw_br_sup : ∀ t < K, w_br t ∈ (σ (q t)).1.support :=
    fun t ht ↦ List.mem_toFinset.mp (mem_inter.mp (hw_br_spec t ht).1).2
  have hmem_of_drop :
      ∀ {x y z₀ : V} (w : G.graph.Walk x z₀) (hy : y ∈ w.support)
        {u : V}, u ∈ (w.dropUntil y hy).support → u ∈ w.support := by
    intro x y z₀ w hy u hu
    rw [← Walk.take_spec w hy, Walk.support_append, List.mem_append]
    cases hdr : w.dropUntil y hy with
    | nil =>
      rw [hdr, Walk.support_nil, List.mem_singleton] at hu; subst hu
      exact Or.inl (Walk.end_mem_support _)
    | cons _ _ =>
      rw [hdr, Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hrest
      · exact Or.inl (Walk.end_mem_support _)
      · simp only [Walk.support_cons, List.tail_cons]; exact Or.inr hrest
  have hantichain_dir :
      ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ < K) (ht₂ : t₂ < K) {p : Player} (hp_ne : p ≠ i)
        (hp₁ : w_br t₁ ∈ (σ p).1.support),
        w_br t₂ ∈ (((σ p).1).dropUntil (w_br t₁) hp₁).support → w_br t₂ = w_br t₁ := by
    intro t₁ t₂ ht₁ ht₂ p hp_ne hp₁ hsub_p
    have hdrop_eq :=
      G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr hp_ne (hq_ne_i t₁ ht₁)
        hp₁ (hw_br_sup t₁ ht₁)
    have hsub_q1 :
        w_br t₂ ∈ (((σ (q t₁)).1).dropUntil (w_br t₁) (hw_br_sup t₁ ht₁)).support := by
      have h1 :
          w_br t₂ ∈
            (G.castDstWalk ((hmulticast (q t₁)).trans (hmulticast p).symm)
              (((σ (q t₁)).1).dropUntil (w_br t₁) (hw_br_sup t₁ ht₁))).support := by
        rwa [← hdrop_eq]
      rwa [G.castDstWalk_support] at h1
    have hwb2_sup_q1 : w_br t₂ ∈ (σ (q t₁)).1.support :=
      hmem_of_drop (σ (q t₁)).1 (hw_br_sup t₁ ht₁) hsub_q1
    have hwb2_Cand1 : w_br t₂ ∈ Cand t₁ :=
      mem_inter.mpr ⟨hw_br_Pool t₂ ht₂, List.mem_toFinset.mpr hwb2_sup_q1⟩
    have hmin_len := (hw_br_spec t₁ ht₁).2 (w_br t₂) hwb2_Cand1
    dsimp only [dropLen] at hmin_len
    rw [dite_eq_left_of_eq_true (eq_true (hw_br_sup t₁ ht₁)),
        dite_eq_left_of_eq_true (eq_true hwb2_sup_q1)] at hmin_len
    have ⟨hlen_le, heq_fn⟩ :=
      isPath_dropUntil_length_le_and_eq_agp (σ (q t₁)).2
        (hw_br_sup t₁ ht₁) hsub_q1 hwb2_sup_q1
    exact heq_fn (Nat.le_antisymm hlen_le hmin_len)
  have hantichain :
      ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ < K) (ht₂ : t₂ < K) {p : Player} (hp_ne : p ≠ i),
        w_br t₁ ∈ (σ p).1.support → w_br t₂ ∈ (σ p).1.support → w_br t₁ = w_br t₂ := by
    intro t₁ t₂ ht₁ ht₂ p hp_ne hp₁ hp₂
    rcases isPath_dichotomy_dropUntil_agp (σ p).2 hp₁ hp₂ with h12 | h21
    · exact (hantichain_dir ht₁ ht₂ hp_ne hp₁ h12).symm
    · exact hantichain_dir ht₂ ht₁ hp_ne hp₂ h21
  let P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t) := fun t ↦
    if ht : t < K then ((σ (q t)).1).takeUntil (w_br t) (hw_br_sup t ht)
    else by
      have heq : w_br t = G.src (q t) := dite_eq_right_of_eq_false (eq_false ht)
      exact heq ▸ Walk.nil
  let E_br_suf : ℕ → Finset (Sym2 V) := fun t ↦
    if ht : t < K then (((σ (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)).edges.toFinset else ∅
  have hPbr_sub : ∀ t < K, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (q t)) := by
    intro t ht e he
    dsimp only [P_br_pre] at he; rw [dite_eq_left_of_eq_true (eq_true ht)] at he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ (q t)).1 (hw_br_sup t ht), Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hqt_decomp :
      ∀ t < K, G.pathEdgeFinset (σ (q t)) ⊆ (P_br_pre t).edges.toFinset ∪ E_br_suf t := by
    intro t ht e he
    dsimp only [P_br_pre, E_br_suf]
    rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht)]
    have hedg := (G.mem_pathEdgeFinset (σ (q t)) e).mp he
    rw [← Walk.take_spec (σ (q t)).1 (hw_br_sup t ht), Walk.edges_append, List.mem_append] at hedg
    rcases hedg with h1 | h2
    · exact mem_union_left _ (List.mem_toFinset.mpr h1)
    · exact mem_union_right _ (List.mem_toFinset.mpr h2)
  have hPbr_pay :
      ∀ t < K,
        (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) ≤
          (1 / 8 : ℝ) * C₀ := by
    intro t ht
    change G.walkSharedPay σ (P_br_pre t) ≤ (1 / 8 : ℝ) * C₀
    dsimp only [P_br_pre]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    rcases mem_biUnion.mp (hw_br_Pool t ht) with ⟨s, hs_r, hwb_Scand_s⟩
    have hs : s < K := mem_range.mp hs_r
    rcases mem_filter.mp hwb_Scand_s with ⟨hwb_sup_s_fin, hwb_pay_s⟩
    have hwb_sup_s : w_br t ∈ (σ (q s)).1.support := List.mem_toFinset.mp hwb_sup_s_fin
    have hps_le := hwb_pay_s hwb_sup_s
    have hdrop_pay_eq :
        G.walkSharedPay σ (((σ (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)) =
          G.walkSharedPay σ (((σ (q s)).1).dropUntil (w_br t) hwb_sup_s) :=
      (G.isBaseFrozenLocalMin_shared_vertex_suffix_eq hmin_fr
        (hq_ne_i t ht) (hq_ne_i s hs)
        ((hmulticast (q t)).trans (hmulticast (q s)).symm)
        (hw_br_sup t ht) hwb_sup_s).1
    have hpt_split := G.playerCost_eq_takeUntil_add_dropUntil σ (q t) (hw_br_sup t ht)
    have hps_split := G.playerCost_eq_takeUntil_add_dropUntil σ (q s) hwb_sup_s
    have hgap_ts := (abs_le.mp (hanchor_gap ht hs)).2
    linarith
  let D : ℕ → Finset Player := fun t ↦
    if ht : t < K then
      {q t} ∪ univ.filter fun p : Player ↦
        p ≠ i ∧ (∀ s < K, q s ≠ p) ∧
        w_br t ∈ (σ p).1.support ∧ (∀ s < t, w_br s ≠ w_br t)
    else ∅
  have hqt_mem_D : ∀ t < K, q t ∈ D t := by
    intro t ht; dsimp only [D]; rw [dite_eq_left_of_eq_true (eq_true ht)]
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
      w_br t ∈ (σ p).1.support := by
    intro t ht p hp
    dsimp only [D] at hp; rw [dite_eq_left_of_eq_true (eq_true ht)] at hp
    rcases mem_union.mp hp with hsing | hfilt
    · rw [mem_singleton.mp hsing]; exact hw_br_sup t ht
    · exact (mem_filter.mp hfilt).2.2.2.1
  have hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂) := by
    intro t₁ t₂ ht₁ ht₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    dsimp only [D] at hp₁ hp₂
    rw [dite_eq_left_of_eq_true (eq_true ht₁)] at hp₁
    rw [dite_eq_left_of_eq_true (eq_true ht₂)] at hp₂
    rcases mem_union.mp hp₁ with hs₁ | hf₁
    · have hp_eq1 : p = q t₁ := mem_singleton.mp hs₁
      rcases mem_union.mp hp₂ with hs₂ | hf₂
      · exact hne (hq_inj ht₁ ht₂ (hp_eq1.symm.trans (mem_singleton.mp hs₂)))
      · exact (mem_filter.mp hf₂).2.2.1 t₁ ht₁ hp_eq1.symm
    · rcases mem_union.mp hp₂ with hs₂ | hf₂
      · exact (mem_filter.mp hf₁).2.2.1 t₂ ht₂ (mem_singleton.mp hs₂).symm
      · rcases (mem_filter.mp hf₁).2 with ⟨hp_ne, _, hvis₁, hmin₁⟩
        rcases (mem_filter.mp hf₂).2 with ⟨_, _, hvis₂, hmin₂⟩
        have hwb_eq : w_br t₁ = w_br t₂ := hantichain ht₁ ht₂ hp_ne hvis₁ hvis₂
        rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
        · exact hmin₂ t₁ hlt hwb_eq
        · exact hne heq
        · exact hmin₁ t₂ hgt hwb_eq.symm
  let P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t) :=
    fun t ht p hp ↦ ((σ p).1).takeUntil (w_br t) (hD_vis_wb t ht p hp)
  have hPin_sub :
      ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p) := by
    intro t ht p hp e he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 (hD_vis_wb t ht p hp), Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hD_drop_eq :
      ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        (((σ p).1).dropUntil (w_br t) (hD_vis_wb t ht p hp)).edges.toFinset = E_br_suf t := by
    intro t ht p hp
    dsimp only [E_br_suf]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hdrop :=
      G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
        (hD_ne_i t ht p hp) (hq_ne_i t ht) (hD_vis_wb t ht p hp) (hw_br_sup t ht)
    rw [hdrop, G.castDstWalk_edges]
  have hsuf_sub_D :
      ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
        E_br_suf t ⊆ G.pathEdgeFinset (σ p) := by
    intro t ht p hp e he
    rw [← hD_drop_eq t ht p hp] at he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 (hD_vis_wb t ht p hp), Walk.edges_append]
    exact List.mem_append_right _ (List.mem_toFinset.mp he)
  have hPin_disj :
      ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t) := by
    intro t ht p hp
    rw [← hD_drop_eq t ht p hp]
    exact isPath_takeUntil_disjoint_dropUntil_agp (σ p).2 (hD_vis_wb t ht p hp)
  exact ⟨w_br, P_br_pre, E_br_suf, D, P_in,
    fun t ht ↦ ⟨card_pos.mpr ⟨q t, hqt_mem_D t ht⟩, hqt_mem_D t ht⟩,
    hD_disj, hi_not_D, hPbr_sub, hqt_decomp, hPbr_pay, hPin_sub, hsuf_sub_D, hPin_disj⟩

end AnchorGapMaximalRootPartition

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
