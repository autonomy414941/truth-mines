import TruthMines.UndirectedShapleyPoSAsymptotics.WeightedTourAndResidualTrajectoryReduction

/-!
# Bounded-Load ($1 \le L \le L_0$) Two-Wing Coalescing Potential Drop

Generalizes LCA-trimmed two-wing absorption (`rosenthalPotential_generalTwoWingAbsorb_sub_le` and
`rosenthalPotential_lcaTwoWingAbsorb_sub_le`) from load-`1`-only external sets `E_ext` to arbitrary
**bounded-load** target edge sets `E_low ⊆ pathEdgeFinset (σ i)` (`∀ e ∈ E_low, edgeLoad σ e ≤ L₀`)
whenever `2 * L₀ ≤ M`, with **zero** disjointness assumption between the absorbed players `S_all`
and existing users of `E_low`:

* **`harmonicSum_boundedLoad_coalesce_ineq`**:
  For `1 ≤ b`, `b + r ≤ L ≤ L₀`, `1 ≤ L₀`, and `2 * L₀ ≤ M`,
  `H_{b + M} - H_L ≤ (M - r) / L - M / (2 * L₀ * (L₀ + 1))`.
* **`rosenthalPotential_boundedLoadGeneralTwoWingAbsorb_sub_le` &
  `rosenthalPotential_boundedLoadLcaTwoWingAbsorb_sub_le`**:
  Proves via cost-splitting (`G_rem` zeroing `E_low` + direct `E_low` evaluation) that absorbing
  `M ≥ 2 * L₀` players across both wings onto `σ i` achieves strict negative gain
  `-(M / (2 * L₀ * (L₀ + 1))) * ∑ e ∈ E_low, G.cost e` on `E_low`, closing the low-load portal entry
  gap (`2 ≤ edgeLoad ≤ L₀`).
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section BoundedLoadTwoWingCoalescing

private lemma harmonicSum_add_sub_le_div_succ_bl (L k : ℕ) :
    harmonicSum (L + k) - harmonicSum L ≤ (k : ℝ) / ((L + 1 : ℕ) : ℝ) := by
  have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep :
        harmonicSum (L + (m + 1)) - harmonicSum (L + m) =
          1 / ((L + m + 1 : ℕ) : ℝ) := by
      rw [show L + (m + 1) = (L + m) + 1 from by omega, harmonicSum]
      ring
    have hinv_le : 1 / ((L + m + 1 : ℕ) : ℝ) ≤ 1 / ((L + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hL1_pos (by exact_mod_cast (by omega : L + 1 ≤ L + m + 1))
    have hadd_div :
        (m : ℝ) / ((L + 1 : ℕ) : ℝ) + 1 / ((L + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) := by push_cast; ring
    linarith

/-- Core bounded-load coalescing harmonic inequality: whenever `1 ≤ b`, `b + r ≤ L ≤ L₀`, and
`2 * L₀ ≤ M`, at least `M - (L - b) > M / 2` new users join edge `e`, yielding net potential-vs-pay
gain `-M / (2 * L₀ * (L₀ + 1))`. -/
theorem harmonicSum_boundedLoad_coalesce_ineq
    {b r L L₀ M : ℕ}
    (hb : 1 ≤ b) (hbr : b + r ≤ L) (hLL₀ : L ≤ L₀) (hM : 2 * L₀ ≤ M) :
    harmonicSum (b + M) - harmonicSum L ≤
      ((M : ℝ) - (r : ℝ)) / (L : ℝ) -
        (M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1)) := by
  have hL_pos : 1 ≤ L := by omega
  have hL₀_pos : 1 ≤ L₀ := by omega
  let k : ℕ := b + M - L
  have hbM_eq : b + M = L + k := by dsimp only [k]; omega
  have hk_le_Mr : (k : ℝ) ≤ (M : ℝ) - (r : ℝ) := by
    have hk_nat : k + r ≤ M := by dsimp only [k]; omega
    have hc : ((k + r : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_nat
    push_cast at hc; linarith
  have hM_half_le_k : (M : ℝ) / 2 ≤ (k : ℝ) := by
    have hk2 : M ≤ 2 * k := by dsimp only [k]; omega
    have hc : (M : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hk2
    push_cast at hc; linarith
  have hL_r_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL1_r_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hLL1_pos : (0 : ℝ) < (L : ℝ) * ((L : ℝ) + 1) := mul_pos hL_r_pos hL1_r_pos
  have hL₀1_pos : (0 : ℝ) < (L₀ : ℝ) * ((L₀ : ℝ) + 1) := by positivity
  have hstep1 : harmonicSum (b + M) - harmonicSum L ≤ (k : ℝ) / ((L : ℝ) + 1) := by
    rw [hbM_eq]
    simpa only [Nat.cast_add, Nat.cast_one] using harmonicSum_add_sub_le_div_succ_bl L k
  have hident :
      (k : ℝ) / ((L : ℝ) + 1) = (k : ℝ) / (L : ℝ) - (k : ℝ) / ((L : ℝ) * ((L : ℝ) + 1)) := by
    field_simp [ne_of_gt hL_r_pos, ne_of_gt hL1_r_pos]
    ring
  have hdiv_le1 : (k : ℝ) / (L : ℝ) ≤ ((M : ℝ) - (r : ℝ)) / (L : ℝ) :=
    div_le_div_of_nonneg_right hk_le_Mr (le_of_lt hL_r_pos)
  have hLL₀_prod : (L : ℝ) * ((L : ℝ) + 1) ≤ (L₀ : ℝ) * ((L₀ : ℝ) + 1) := by
    have hLr : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hLL₀
    nlinarith
  have hdiv_ge2 :
      (M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1)) ≤ (k : ℝ) / ((L : ℝ) * ((L : ℝ) + 1)) := by
    have h1 : ((M : ℝ) / 2) / ((L₀ : ℝ) * ((L₀ : ℝ) + 1)) ≤
        (k : ℝ) / ((L₀ : ℝ) * ((L₀ : ℝ) + 1)) :=
      div_le_div_of_nonneg_right hM_half_le_k (le_of_lt hL₀1_pos)
    have h2 : (k : ℝ) / ((L₀ : ℝ) * ((L₀ : ℝ) + 1)) ≤
        (k : ℝ) / ((L : ℝ) * ((L : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg k) hLL1_pos hLL₀_prod
    have hrw : (M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1)) =
        ((M : ℝ) / 2) / ((L₀ : ℝ) * ((L₀ : ℝ) + 1)) := by
      field_simp [ne_of_gt hL₀1_pos]
    linarith
  linarith

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- General bounded-load (`edgeLoad σ e ≤ L₀` on `E_low ⊆ pathEdgeFinset (σ i)`, `2 * L₀ ≤ M`)
two-wing coalescing potential drop theorem via cost-splitting. -/
theorem rosenthalPotential_boundedLoadGeneralTwoWingAbsorb_sub_le
    (σ σ' : G.Profile) {i : Player}
    (L₀ : ℕ) (E_low : Finset (Sym2 V))
    (hLow_sub : E_low ⊆ G.pathEdgeFinset (σ i))
    (hLow_load : ∀ e ∈ E_low, G.edgeLoad σ e ≤ L₀)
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
    (hM_ge : 2 * L₀ ≤ ∑ t ∈ range (K_L + K_R), (D t).card)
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
      -((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) * (∑ e ∈ E_low, G.cost e) +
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
  let G_rem : ShapleyNetworkGame V Player :=
    { graph := G.graph
      cost := fun e ↦ if e ∈ E_low then 0 else G.cost e
      cost_nonneg := fun e ↦ by split_ifs <;> [exact le_rfl; exact G.cost_nonneg e]
      src := G.src
      dst := G.dst
      reachable := G.reachable }
  have hrem_drop :=
    G_rem.rosenthalPotential_generalTwoWingAbsorb_sub_le σ σ' (∅ : Finset (Sym2 V))
      (empty_subset _) (fun _ h ↦ False.elim (notMem_empty _ h))
      K_L K_R q_L q_R Q_L Q_R w_br P_br_pre E_br_suf D P_in hD_disj hi_not_D
      hbr_pre_sub hqt_decomp hin_sub hsuf_sub hin_disj hσ'_out hσ'_in
  dsimp only at hrem_drop
  rw [sum_empty, mul_zero, zero_add] at hrem_drop
  have hLow_edge : E_low ⊆ G.graph.edgeFinset := fun e he ↦
    G.graph.mem_edgeFinset.mpr
      ((σ i).1.edges_subset_edgeSet ((G.mem_pathEdgeFinset _ e).mp (hLow_sub he)))
  let S_all : Finset Player := (range K).biUnion D
  have hpw_disj : (↑(range K) : Set ℕ).PairwiseDisjoint D := fun t₁ ht₁ t₂ ht₂ hne ↦
    hD_disj (mem_range.mp (mem_coe.mp ht₁)) (mem_range.mp (mem_coe.mp ht₂)) hne
  have hS_all_card : S_all.card = M := card_biUnion hpw_disj
  have hi_not_S : i ∉ S_all := fun hm ↦
    let ⟨t, ht, hpt⟩ := mem_biUnion.mp hm; hi_not_D t (mem_range.mp ht) hpt
  have hlow_edge_bound :
      ∀ e ∈ E_low,
        G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) ≤
          -(G.cost e * ((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1)))) +
            ∑ t ∈ range K,
              ((D t).card : ℝ) *
                (G.cost e / (G.edgeLoad σ e : ℝ) -
                  (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) +
                  2 * (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) := by
    intro e heLow
    have hi_mem : e ∈ G.pathEdgeFinset (σ i) := hLow_sub heLow
    let isIn : Player → Prop := fun p ↦
      ∃ (t : ℕ) (ht : t < K) (hp : p ∈ D t), e ∈ (P_in t ht p hp).edges.toFinset
    let B_stay := ((univ \ S_all).filter fun p ↦ e ∈ G.pathEdgeFinset (σ p)) ∪ S_all.filter isIn
    let R_tail := (range K).biUnion fun t ↦ if e ∈ E_br_suf t then D t else ∅
    have hb_pos : 1 ≤ B_stay.card := card_pos.mpr ⟨i, mem_union_left _
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hi_mem⟩)⟩
    have hdisj_br : Disjoint B_stay R_tail := by
      rw [disjoint_union_left]
      refine ⟨disjoint_sdiff_self_left.mono (filter_subset _ _) fun p hp ↦ ?_, ?_⟩
      · rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
        by_cases h1 : e ∈ E_br_suf t
        · simp only [h1, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
        · simp [h1] at hpt
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases (mem_filter.mp hp1).2 with ⟨t₁, ht₁, hp₁, he_in⟩
        rcases mem_biUnion.mp hp2 with ⟨t₂, ht₂_r, hp_ite⟩
        by_cases h1 : e ∈ E_br_suf t₂
        · simp only [h1, ↓reduceIte] at hp_ite
          have heq : t₁ = t₂ := by
            by_contra hne; exact Finset.disjoint_left.mp (hD_disj ht₁ (mem_range.mp ht₂_r) hne) hp₁ hp_ite
          subst heq
          exact Finset.disjoint_left.mp (hin_disj t₁ ht₁ p hp₁) he_in h1
        · simp [h1] at hp_ite
    have hbr_le : B_stay.card + R_tail.card ≤ G.edgeLoad σ e := by
      unfold ShapleyNetworkGame.edgeLoad
      rw [← card_union_of_disjoint hdisj_br]
      apply card_le_card; intro p hp; rw [mem_filter]; refine ⟨mem_univ p, ?_⟩
      rcases mem_union.mp hp with hp_bs | hp_rt
      · rcases mem_union.mp hp_bs with hp_out | hp_in
        · exact (mem_filter.mp hp_out).2
        · rcases (mem_filter.mp hp_in).2 with ⟨t, ht, hpt, he_in⟩; exact hin_sub t ht p hpt he_in
      · rcases mem_biUnion.mp hp_rt with ⟨t, ht_r, hpt⟩
        by_cases h1 : e ∈ E_br_suf t
        · simp only [h1, ↓reduceIte] at hpt; exact hsuf_sub t (mem_range.mp ht_r) p hpt h1
        · simp [h1] at hpt
    have hσ'_le : G.edgeLoad σ' e ≤ B_stay.card + M := by
      have hsub : (univ.filter fun p ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆ B_stay ∪ S_all := by
        intro p hp
        have hep : e ∈ G.pathEdgeFinset (σ' p) := (mem_filter.mp hp).2
        by_cases hps : p ∈ S_all
        · exact mem_union_right _ hps
        · have hnot : ¬ ∃ t < K, p ∈ D t := fun ⟨t, ht, hpt⟩ ↦
            hps (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hpt⟩)
          rw [hσ'_out p hnot] at hep
          exact mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p, hps⟩, hep⟩))
      unfold ShapleyNetworkGame.edgeLoad
      calc (univ.filter fun p ↦ e ∈ G.pathEdgeFinset (σ' p)).card
          ≤ (B_stay ∪ S_all).card := card_le_card hsub
        _ ≤ B_stay.card + S_all.card := card_union_le _ _
        _ = B_stay.card + M := by rw [hS_all_card]
    have hH_le := (sub_le_sub_right (harmonicSum_mono hσ'_le) _).trans
      (harmonicSum_boundedLoad_coalesce_ineq hb_pos hbr_le (hLow_load e heLow) hM_ge)
    have hpw_r : (↑(range K) : Set ℕ).PairwiseDisjoint
        (fun t ↦ if e ∈ E_br_suf t then D t else ∅) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_ <;> (dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _])
    have hr_sum : (R_tail.card : ℝ) =
        ∑ t ∈ range K, ((D t).card : ℝ) * (if e ∈ E_br_suf t then (1 : ℝ) else 0) := by
      dsimp only [R_tail]; rw [card_biUnion hpw_r, Nat.cast_sum]
      refine sum_congr rfl fun t _ ↦ ?_; split_ifs <;> simp
    have hM_sum : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) := by dsimp only [M]; exact Nat.cast_sum _ _
    have hMr_le :
        (M : ℝ) - (R_tail.card : ℝ) ≤
          ∑ t ∈ range K, ((D t).card : ℝ) *
            (1 - (if e ∈ G.pathEdgeFinset (σ (q t)) then (1 : ℝ) else 0) +
              2 * (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0)) := by
      rw [hM_sum, hr_sum, ← sum_sub_distrib]
      refine sum_le_sum fun t ht_r ↦ ?_
      have ht : t < K := mem_range.mp ht_r
      have h1 : (1 : ℝ) - (if e ∈ E_br_suf t then (1 : ℝ) else 0) ≤
          1 - (if e ∈ G.pathEdgeFinset (σ (q t)) then (1 : ℝ) else 0) +
            2 * (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0) := by
        by_cases hpre : e ∈ (P_br_pre t).edges.toFinset
        · have hqt : e ∈ G.pathEdgeFinset (σ (q t)) := hbr_pre_sub t ht hpre
          by_cases hsuf : e ∈ E_br_suf t <;> simp [hpre, hqt, hsuf]
        · by_cases hsuf : e ∈ E_br_suf t
          · by_cases hqt : e ∈ G.pathEdgeFinset (σ (q t)) <;> simp [hpre, hqt, hsuf]
          · have hqt : e ∉ G.pathEdgeFinset (σ (q t)) := fun hm ↦
              (mem_union.mp (hqt_decomp t ht hm)).elim hpre hsuf
            simp [hpre, hqt, hsuf]
      have hd_nn : (0 : ℝ) ≤ ((D t).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hL_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) := by
      exact_mod_cast (show 0 < G.edgeLoad σ e from by omega)
    have hdiv_le := div_le_div_of_nonneg_right hMr_le (le_of_lt hL_pos)
    have hcomb :
        G.cost e * (((M : ℝ) - (R_tail.card : ℝ)) / (G.edgeLoad σ e : ℝ) -
            (M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) ≤
          -(G.cost e * ((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1)))) +
            ∑ t ∈ range K,
              ((D t).card : ℝ) *
                (G.cost e / (G.edgeLoad σ e : ℝ) -
                  (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) +
                  2 * (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) := by
      have hrew :
          (∑ t ∈ range K,
            ((D t).card : ℝ) *
              (G.cost e / (G.edgeLoad σ e : ℝ) -
                (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) +
                2 * (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0))) =
          G.cost e *
            ((∑ t ∈ range K, ((D t).card : ℝ) *
              (1 - (if e ∈ G.pathEdgeFinset (σ (q t)) then (1 : ℝ) else 0) +
                2 * (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0))) /
              (G.edgeLoad σ e : ℝ)) := by
        have h1 : G.cost e *
            ((∑ t ∈ range K, ((D t).card : ℝ) *
              (1 - (if e ∈ G.pathEdgeFinset (σ (q t)) then (1 : ℝ) else 0) +
                2 * (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0))) /
              (G.edgeLoad σ e : ℝ)) =
          (G.cost e / (G.edgeLoad σ e : ℝ)) *
            ∑ t ∈ range K, ((D t).card : ℝ) *
              (1 - (if e ∈ G.pathEdgeFinset (σ (q t)) then (1 : ℝ) else 0) +
                2 * (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0)) := by ring
        rw [h1, mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (G.cost_nonneg e)
      linarith
    exact (mul_le_mul_of_nonneg_left hH_le (G.cost_nonneg e)).trans hcomb
  have hpot_split :
      ∀ τ : G.Profile,
        G.rosenthalPotential τ =
          G_rem.rosenthalPotential τ +
            ∑ e ∈ E_low, G.cost e * harmonicSum (G.edgeLoad τ e) := by
    intro τ
    unfold ShapleyNetworkGame.rosenthalPotential
    have h1 :
        (∑ e ∈ G.graph.edgeFinset, G.cost e * harmonicSum (G.edgeLoad τ e)) =
          (∑ e ∈ G.graph.edgeFinset,
            (if e ∈ E_low then 0 else G.cost e) * harmonicSum (G.edgeLoad τ e)) +
          (∑ e ∈ G.graph.edgeFinset,
            (if e ∈ E_low then G.cost e * harmonicSum (G.edgeLoad τ e) else 0)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring
    rw [h1, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hLow_edge]
    rfl
  have hpc_split :
      ∀ p : Player,
        G_rem.playerCost σ p +
          (∑ e ∈ E_low, if e ∈ G.pathEdgeFinset (σ p) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) =
        G.playerCost σ p := by
    intro p
    unfold ShapleyNetworkGame.playerCost
    have hsub_p : G.pathEdgeFinset (σ p) ∩ E_low = E_low.filter (fun e ↦ e ∈ G.pathEdgeFinset (σ p)) := by
      ext e; simp [and_comm]
    rw [← sum_filter, ← hsub_p]
    have h1 :
        (∑ e ∈ G.pathEdgeFinset (σ p), G.cost e / (G.edgeLoad σ e : ℝ)) =
          (∑ e ∈ G.pathEdgeFinset (σ p), (if e ∈ E_low then 0 else G.cost e) / (G.edgeLoad σ e : ℝ)) +
          (∑ e ∈ G.pathEdgeFinset (σ p), if e ∈ E_low then G.cost e / (G.edgeLoad σ e : ℝ) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring
    rw [h1, ← sum_filter, filter_mem_eq_inter]
    rfl
  have hpre_split :
      ∀ t : ℕ,
        (∑ e ∈ (P_br_pre t).edges.toFinset, G_rem.cost e / (G.edgeLoad σ e : ℝ)) +
          (∑ e ∈ E_low, if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0) =
        (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
    intro t
    have hsub_t : (P_br_pre t).edges.toFinset ∩ E_low =
        E_low.filter (fun e ↦ e ∈ (P_br_pre t).edges.toFinset) := by
      ext e; simp [and_comm]
    rw [← sum_filter, ← hsub_t]
    have h1 :
        (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
          (∑ e ∈ (P_br_pre t).edges.toFinset, (if e ∈ E_low then 0 else G.cost e) / (G.edgeLoad σ e : ℝ)) +
          (∑ e ∈ (P_br_pre t).edges.toFinset, if e ∈ E_low then G.cost e / (G.edgeLoad σ e : ℝ) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring
    rw [h1, ← sum_filter, filter_mem_eq_inter]
  have hwalk_rem_le : ∀ {x y : V} (W : G.graph.Walk x y), G_rem.walkEdgeCost W ≤ G.walkEdgeCost W := by
    intro x y W
    unfold ShapleyNetworkGame.walkEdgeCost
    refine sum_le_sum fun e _ ↦ ?_
    change (if e ∈ E_low then 0 else G.cost e) ≤ G.cost e
    split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
  have hQL_rem :
      (∑ h ∈ range K_L, harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G_rem.walkEdgeCost (Q_L h)) ≤
        ∑ h ∈ range K_L, harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h) :=
    sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hwalk_rem_le (Q_L h)) (harmonicSum_nonneg _)
  have hQR_rem :
      (∑ h ∈ range K_R, harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G_rem.walkEdgeCost (Q_R h)) ≤
        ∑ h ∈ range K_R, harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h) :=
    sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hwalk_rem_le (Q_R h)) (harmonicSum_nonneg _)
  have hlow_sum := sum_le_sum hlow_edge_bound
  have hlow_diff :
      (∑ e ∈ E_low, G.cost e * harmonicSum (G.edgeLoad σ' e)) -
        (∑ e ∈ E_low, G.cost e * harmonicSum (G.edgeLoad σ e)) =
      ∑ e ∈ E_low, G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun e _ ↦ by ring
  have hlow_rhs :
      (∑ e ∈ E_low,
        (-(G.cost e * ((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1)))) +
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              (G.cost e / (G.edgeLoad σ e : ℝ) -
                (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) +
                2 * (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0)))) =
      -((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) * (∑ e ∈ E_low, G.cost e) +
        ∑ t ∈ range K,
          ((D t).card : ℝ) *
            ((∑ e ∈ E_low, if e ∈ G.pathEdgeFinset (σ i) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
              (∑ e ∈ E_low, if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) +
              2 * (∑ e ∈ E_low, if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) := by
    rw [sum_add_distrib, sum_comm]
    congr 1
    · have hr1 : (∑ x ∈ E_low, -(G.cost x * ((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))))) =
          ∑ x ∈ E_low, (-((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1)))) * G.cost x :=
        sum_congr rfl fun _ _ ↦ by ring
      rw [hr1, ← mul_sum]
    · refine sum_congr rfl fun t _ ↦ ?_
      rw [← mul_sum]
      congr 1
      have hi_if : (∑ e ∈ E_low, if e ∈ G.pathEdgeFinset (σ i) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) =
          ∑ e ∈ E_low, G.cost e / (G.edgeLoad σ e : ℝ) :=
        sum_congr rfl fun e he ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hLow_sub he))
      rw [hi_if, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  have hcombine_terms :
      (∑ t ∈ range K, ((D t).card : ℝ) * (G_rem.playerCost σ i - G_rem.playerCost σ (q t))) +
        (∑ t ∈ range K, (2 * ((D t).card : ℝ)) *
          (∑ e ∈ (P_br_pre t).edges.toFinset, G_rem.cost e / (G.edgeLoad σ e : ℝ))) +
        (∑ t ∈ range K, ((D t).card : ℝ) *
          ((∑ e ∈ E_low, if e ∈ G.pathEdgeFinset (σ i) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
            (∑ e ∈ E_low, if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) +
            2 * (∑ e ∈ E_low, if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0))) =
      (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (twoWingAnchor q_L q_R K_L t))) +
        (∑ t ∈ range K, (2 * ((D t).card : ℝ)) *
          (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    change ((D t).card : ℝ) * (G_rem.playerCost σ i - G_rem.playerCost σ (q t)) +
      (2 * ((D t).card : ℝ)) * (∑ e ∈ (P_br_pre t).edges.toFinset, G_rem.cost e / (G.edgeLoad σ e : ℝ)) +
      ((D t).card : ℝ) *
        ((∑ e ∈ E_low, if e ∈ G.pathEdgeFinset (σ i) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
          (∑ e ∈ E_low, if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) +
          2 * (∑ e ∈ E_low, if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) =
      ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (q t)) +
      (2 * ((D t).card : ℝ)) * (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))
    rw [← hpc_split i, ← hpc_split (q t), ← hpre_split t]
    ring
  change G_rem.rosenthalPotential σ' - G_rem.rosenthalPotential σ ≤
    (∑ t ∈ range K, ((D t).card : ℝ) * (G_rem.playerCost σ i - G_rem.playerCost σ (q t))) +
    (∑ t ∈ range K, (2 * ((D t).card : ℝ)) *
      (∑ e ∈ (P_br_pre t).edges.toFinset, G_rem.cost e / (G.edgeLoad σ e : ℝ))) +
    (∑ h ∈ range K_L, harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G_rem.walkEdgeCost (Q_L h)) +
    (∑ h ∈ range K_R, harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G_rem.walkEdgeCost (Q_R h)) at hrem_drop
  rw [hpot_split σ', hpot_split σ]
  rw [← hlow_diff, hlow_rhs] at hlow_sum
  linarith [hrem_drop, hlow_sum, hQL_rem, hQR_rem, hcombine_terms]

/-- LCA-trimmed two-wing coalescing potential drop on arbitrary bounded-load target edge sets
`E_low ⊆ pathEdgeFinset (σ i)` (`∀ e ∈ E_low, edgeLoad σ e ≤ L₀`) with `2 * L₀ ≤ M`. -/
theorem rosenthalPotential_boundedLoadLcaTwoWingAbsorb_sub_le
    (σ : G.Profile) {i : Player}
    (L₀ : ℕ) (E_low : Finset (Sym2 V))
    (hLow_sub : E_low ⊆ G.pathEdgeFinset (σ i))
    (hLow_load : ∀ e ∈ E_low, G.edgeLoad σ e ≤ L₀)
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
    (hM_ge : 2 * L₀ ≤ ∑ t ∈ range (K_L + K_R), (D t).card)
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
      -((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) * (∑ e ∈ E_low, G.cost e) +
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
  refine G.rosenthalPotential_boundedLoadGeneralTwoWingAbsorb_sub_le σ τ L₀ E_low
    hLow_sub hLow_load K_L K_R q_L q_R Q_L Q_R w_br P_br_pre E_br_suf D P_in
    hD_disj hi_not_D hM_ge hbr_pre_sub hqt_decomp hin_sub hsuf_sub hin_disj ?_ ?_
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

end BoundedLoadTwoWingCoalescing

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
