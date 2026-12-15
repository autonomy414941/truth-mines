import TruthMines.UndirectedShapleyPoSAsymptotics.HybridLCATrimmedTrajectory

/-!
# Weighted Multi-Scale Tour Charging & Residual Surviving-Step Trajectory Reduction

1. **`weighted_multiscale_harmonic_tour_charging_bound`**:
   Generalizes `multiscale_crowded_harmonic_tour_charging_bound` from unweighted item-count crowding
   `card ≤ M₀` to **weighted surviving-cost crowding**
   `∑ e ∈ Ball(e₀), c_ext e ≤ W₀ * 256 ^ (α e₀ + 1)`, reducing to `M₀ = 1` via greedy left-to-right
   harmonic-ball covering on each dyadic fiber.
2. **`hybrid_trajectory_socialCost_le_of_weighted_residual_crowding`**:
   Instantiates `exists_hybrid_lcaTrimmed_trajectory_equilibrium` on the tripled optimal
   terminal-shortcut tour, unconditionally eliminating `E_wrap` (`C_wrap = 0`, since all wrap-around
   absorptions are bounded by `(128 / 11) * OPT` and all residual scale-`≥ 2` steps satisfy
   `rightHarmonicEnd < 3 * n`), bounding paid steps by `(203 / 11) * OPT` and small surviving edges
   (`< 256^2`) by `OPT`, and reducing `G.socialCost (σ T) ≤ (225 / 11 + 6 * W₀ * multiScaleChargingConst) * OPT`
   purely to weighted surviving-cost crowding on residual proper-interior steps.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section WeightedTourAndResidualTrajectoryReduction

/-- Greedy left-to-right harmonic-ball reduction from weighted ball crowding
`≤ W₀ * 256 ^ (α + 1)` to `multiscale_crowded_harmonic_tour_charging_bound` at `M₀ = 1`. -/
theorem weighted_multiscale_harmonic_tour_charging_bound
    {E : Type*} [DecidableEq E]
    (m : ℕ) (Ref : Finset ℕ) (c_ref : ℕ → ℝ) (cls : ℕ → ℕ)
    (href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s)
    (E_star : Finset E) (c_ext : E → ℝ) (hc_nn : ∀ e ∈ E_star, 0 ≤ c_ext e)
    (α : E → ℕ) (idx : E → ℕ) (W₀ : ℝ) (hW₀_nn : 0 ≤ W₀)
    (hidx_le : ∀ e ∈ E_star, idx e ≤ m)
    (hα_ge : ∀ e ∈ E_star, 2 ≤ α e)
    (hno_wrap : ∀ e ∈ E_star, rightHarmonicEnd m Ref cls (α e) (idx e) < m)
    (hwcrowd : ∀ e₀ ∈ E_star,
      (∑ e ∈ E_star.filter (fun e ↦
          α e = α e₀ ∧ idx e₀ ≤ idx e ∧
          idx e ≤ rightHarmonicEnd m Ref cls (α e₀) (idx e₀)),
        c_ext e) ≤ W₀ * (256 : ℝ) ^ (α e₀ + 1)) :
    (∑ e ∈ E_star, c_ext e) ≤
      W₀ * multiScaleChargingConst * ∑ s ∈ Ref, c_ref s := by
  have hfiber_cover :
      ∀ k : ℕ,
        let F_k := E_star.filter fun e ↦ α e = k
        ∃ R_k : Finset E,
          R_k ⊆ F_k ∧
          (∀ r₁ ∈ R_k, ∀ r₂ ∈ R_k, r₁ ≠ r₂ → idx r₁ ≤ idx r₂ →
            rightHarmonicEnd m Ref cls k (idx r₁) < idx r₂) ∧
          (∑ e ∈ F_k, c_ext e) ≤ ∑ r ∈ R_k, W₀ * (256 : ℝ) ^ (α r + 1) := by
    intro k
    let F_k := E_star.filter fun e ↦ α e = k
    have haux :
        ∀ (nc : ℕ) (S : Finset E), S.card = nc → S ⊆ F_k →
          ∃ R : Finset E,
            R ⊆ S ∧
            (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → idx r₁ ≤ idx r₂ →
              rightHarmonicEnd m Ref cls k (idx r₁) < idx r₂) ∧
            (∑ e ∈ S, c_ext e) ≤ ∑ r ∈ R, W₀ * (256 : ℝ) ^ (α r + 1) := by
      intro nc
      induction nc using Nat.strong_induction_on with
      | h nc ih =>
        intro S hcard hS_sub
        by_cases hne : S.Nonempty
        · let min_val := (S.image idx).min' (hne.image idx)
          obtain ⟨r₀, hr₀_S, hr₀_eq⟩ := mem_image.mp (min'_mem (S.image idx) (hne.image idx))
          have hmin_le : ∀ e ∈ S, idx r₀ ≤ idx e := by
            intro e he; rw [hr₀_eq]; exact min'_le _ _ (mem_image_of_mem idx he)
          have hr₀_F : r₀ ∈ F_k := hS_sub hr₀_S
          have hr₀_E : r₀ ∈ E_star := (mem_filter.mp hr₀_F).1
          have hr₀_α : α r₀ = k := (mem_filter.mp hr₀_F).2
          let B₀ := S.filter fun e ↦ idx r₀ ≤ idx e ∧ idx e ≤ rightHarmonicEnd m Ref cls k (idx r₀)
          have hr₀_B₀ : r₀ ∈ B₀ :=
            mem_filter.mpr ⟨hr₀_S, le_rfl,
              (rightHarmonicEnd_mem_and_valid m Ref cls k (hidx_le r₀ hr₀_E)).1⟩
          let S' := S \ B₀
          have hS'_lt : S'.card < nc := by
            rw [← hcard]
            apply card_lt_card
            rw [ssubset_iff_subset_not_subset]
            refine ⟨sdiff_subset, fun hrev ↦ (mem_sdiff.mp (hrev hr₀_S)).2 hr₀_B₀⟩
          obtain ⟨R', hR'_sub, hR'_sep, hR'_sum⟩ :=
            ih S'.card hS'_lt S' rfl (Subset.trans sdiff_subset hS_sub)
          have hr₀_not_R' : r₀ ∉ R' := fun hm ↦ (mem_sdiff.mp (hR'_sub hm)).2 hr₀_B₀
          have hr₀_sep : ∀ r ∈ R', rightHarmonicEnd m Ref cls k (idx r₀) < idx r := by
            intro r hr
            have hr_sdiff := mem_sdiff.mp (hR'_sub hr)
            have hle := hmin_le r hr_sdiff.1
            by_contra hnot
            exact hr_sdiff.2 (mem_filter.mpr ⟨hr_sdiff.1, hle, le_of_not_gt hnot⟩)
          refine ⟨insert r₀ R',
            insert_subset_iff.mpr ⟨hr₀_S, Subset.trans hR'_sub sdiff_subset⟩, ?_, ?_⟩
          · intro r₁ hr₁ r₂ hr₂ hne12 hle12
            rcases mem_insert.mp hr₁ with rfl | hr₁'
            · rcases mem_insert.mp hr₂ with rfl | hr₂'
              · exact False.elim (hne12 rfl)
              · exact hr₀_sep r₂ hr₂'
            · rcases mem_insert.mp hr₂ with rfl | hr₂'
              · have hgt := hr₀_sep r₁ hr₁'
                have hr₀_r := (rightHarmonicEnd_mem_and_valid m Ref cls k (hidx_le r₂ hr₀_E)).1
                omega
              · exact hR'_sep r₁ hr₁' r₂ hr₂' hne12 hle12
          · have hB₀_sub :
                B₀ ⊆ E_star.filter (fun e ↦
                  α e = α r₀ ∧ idx r₀ ≤ idx e ∧
                  idx e ≤ rightHarmonicEnd m Ref cls (α r₀) (idx r₀)) := by
              intro e he
              rcases mem_filter.mp he with ⟨he_S, h1, h2⟩
              have he_F := hS_sub he_S
              rw [hr₀_α]
              exact mem_filter.mpr ⟨(mem_filter.mp he_F).1, (mem_filter.mp he_F).2, h1, h2⟩
            have hB₀_sum : (∑ e ∈ B₀, c_ext e) ≤ W₀ * (256 : ℝ) ^ (α r₀ + 1) :=
              (sum_le_sum_of_subset_of_nonneg hB₀_sub
                (fun e he _ ↦ hc_nn e (mem_filter.mp he).1)).trans (hwcrowd r₀ hr₀_E)
            have hpart : S' ∪ B₀ = S := sdiff_union_of_subset (filter_subset _ S)
            rw [← hpart, sum_union disjoint_sdiff_self_left, sum_insert hr₀_not_R']
            linarith
        · rw [not_nonempty_iff_eq_empty.mp hne]
          exact ⟨∅, Subset.refl _, fun _ h ↦ False.elim (notMem_empty _ h), by simp⟩
    exact haux F_k.card F_k rfl (Subset.refl _)
  let Ks : Finset ℕ := E_star.image α
  let R_of : ℕ → Finset E := fun k ↦ (hfiber_cover k).choose
  have hR_sub : ∀ k : ℕ, R_of k ⊆ E_star.filter (fun e ↦ α e = k) :=
    fun k ↦ (hfiber_cover k).choose_spec.1
  have hR_sep : ∀ (k : ℕ), ∀ r₁ ∈ R_of k, ∀ r₂ ∈ R_of k, r₁ ≠ r₂ → idx r₁ ≤ idx r₂ →
      rightHarmonicEnd m Ref cls k (idx r₁) < idx r₂ :=
    fun k ↦ (hfiber_cover k).choose_spec.2.1
  have hR_sum : ∀ k : ℕ,
      (∑ e ∈ E_star.filter (fun e ↦ α e = k), c_ext e) ≤
        ∑ r ∈ R_of k, W₀ * (256 : ℝ) ^ (α r + 1) :=
    fun k ↦ (hfiber_cover k).choose_spec.2.2
  let R_all : Finset E := Ks.biUnion R_of
  have hpw_R : (↑Ks : Set ℕ).PairwiseDisjoint R_of := by
    intro k₁ _ k₂ _ hne
    change Disjoint (R_of k₁) (R_of k₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 := (mem_filter.mp (hR_sub k₁ he₁)).2
    have h2 := (mem_filter.mp (hR_sub k₂ he₂)).2
    exact hne (h1.symm.trans h2)
  have hR_all_sub : R_all ⊆ E_star := by
    intro e he
    rcases mem_biUnion.mp he with ⟨k, _, hek⟩
    exact (mem_filter.mp (hR_sub k hek)).1
  have hR_crowd1 :
      ∀ r₀ ∈ R_all,
        (R_all.filter fun r ↦
          α r = α r₀ ∧ idx r₀ ≤ idx r ∧
          idx r ≤ rightHarmonicEnd m Ref cls (α r₀) (idx r₀)).card ≤ 1 := by
    intro r₀ hr₀
    have hsub_sing :
        R_all.filter (fun r ↦
          α r = α r₀ ∧ idx r₀ ≤ idx r ∧
          idx r ≤ rightHarmonicEnd m Ref cls (α r₀) (idx r₀)) ⊆ {r₀} := by
      intro r hr
      rcases mem_filter.mp hr with ⟨hr_all, hα_eq, hlo, hhi⟩
      rw [mem_singleton]
      by_contra hne
      rcases mem_biUnion.mp hr_all with ⟨k_r, _, hr_kr⟩
      rcases mem_biUnion.mp hr₀ with ⟨k₀, _, hr₀_k₀⟩
      have hk_r : α r = k_r := (mem_filter.mp (hR_sub k_r hr_kr)).2
      have hk₀ : α r₀ = k₀ := (mem_filter.mp (hR_sub k₀ hr₀_k₀)).2
      have hk_eq : k_r = k₀ := hk_r.symm.trans (hα_eq.trans hk₀)
      subst hk_eq
      have hgt := hR_sep k_r r₀ hr₀_k₀ r hr_kr (Ne.symm hne) hlo
      rw [hk₀] at hhi; omega
    exact (card_le_card hsub_sing).trans (by simp)
  have hR_bound :=
    multiscale_crowded_harmonic_tour_charging_bound m Ref c_ref cls href_cls
      R_all (fun r ↦ (256 : ℝ) ^ (α r + 1)) (fun r _ ↦ by positivity)
      α idx 1
      (fun r hr ↦ hidx_le r (hR_all_sub hr))
      (fun r hr ↦ hα_ge r (hR_all_sub hr))
      (fun _ _ ↦ le_rfl)
      (fun r hr ↦ hno_wrap r (hR_all_sub hr))
      hR_crowd1
  have hpart_E :
      (∑ e ∈ E_star, c_ext e) =
        ∑ k ∈ Ks, ∑ e ∈ E_star.filter (fun e ↦ α e = k), c_ext e := by
    symm
    rw [← sum_biUnion]
    · congr 1; ext e
      dsimp only [Ks]
      simp only [mem_biUnion, mem_image, mem_filter]
      exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ⟨α e, ⟨e, he, rfl⟩, he, rfl⟩⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((mem_filter.mp he₁).2.symm.trans (mem_filter.mp he₂).2)
  calc (∑ e ∈ E_star, c_ext e)
      ≤ ∑ k ∈ Ks, ∑ r ∈ R_of k, W₀ * (256 : ℝ) ^ (α r + 1) := by
        rw [hpart_E]; exact sum_le_sum fun k _ ↦ hR_sum k
    _ = W₀ * ∑ r ∈ R_all, (256 : ℝ) ^ (α r + 1) := by
        rw [← sum_biUnion hpw_R, mul_sum]
    _ ≤ W₀ * ((1 : ℕ) * multiScaleChargingConst * ∑ s ∈ Ref, c_ref s) :=
        mul_le_mul_of_nonneg_left hR_bound hW₀_nn
    _ = W₀ * multiScaleChargingConst * ∑ s ∈ Ref, c_ref s := by push_cast; ring

section GameReduction

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Direct social-cost bound for the equilibrium `σ T` of any hybrid trajectory from
`exists_hybrid_lcaTrimmed_trajectory_equilibrium`, eliminating `E_wrap` (`C_wrap = 0`)
unconditionally and bounding `E_opt` (`≤ OPT`), paid trajectory steps (`≤ (203 / 11) * OPT`),
and small surviving edges (`< 256^2`, `≤ OPT`), leaving only weighted surviving-cost crowding on
residual proper-interior steps (`isPaid = false`, `256^2 ≤ C_ext`, `C_surv > 0`). -/
theorem hybrid_trajectory_socialCost_le_of_weighted_residual_crowding
    (hnorm : (G.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 ≤ G.optSocialCost)
    {σ₀ : G.Profile} (hopt : G.socialCost σ₀ = G.optSocialCost)
    (m : ℕ) (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    (htour_le : (∑ s ∈ range m, c_step s) ≤ 6 * G.optSocialCost)
    (E_opt : Set (Sym2 V))
    (hE_opt_sub : ∀ e ∈ G.graph.edgeFinset, e ∈ E_opt → 0 < G.edgeLoad σ₀ e)
    (T : ℕ) (σ : ℕ → G.Profile) (j_step : ℕ → ℕ)
    (E_ext_step : ℕ → Finset (Sym2 V))
    (isHighEar isWrap isHighMult : ℕ → Bool)
    (hj_le_m : ∀ t < T, j_step t ≤ m)
    (hsurv : ∀ e : Sym2 V, 0 < G.edgeLoad (σ T) e →
      e ∈ E_opt ∨ ∃ t < T, e ∈ E_ext_step t ∧
        ∀ s : ℕ, t + 1 ≤ s → s ≤ T → 0 < G.edgeLoad (σ s) e)
    (hno_hit : ∀ t < T, (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G.cost e) →
      let Ref := (range m).filter fun s ↦ 0 < c_step s
      let cls := fun s ↦ dyadicClass256 (c_step s)
      let α := dyadicClass256 (∑ e ∈ E_ext_step t, G.cost e)
      0 < leftHarmonicStart Ref cls α (j_step t) ∧
        rightHarmonicEnd m Ref cls α (j_step t) < m)
    (hpaid_le :
      (∑ t ∈ (range T).filter (fun t ↦ (isHighEar t || isWrap t || isHighMult t) = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (203 / 11 : ℝ) * G.socialCost σ₀)
    (W₀ : ℝ) (hW₀_nn : 0 ≤ W₀)
    (hwcrowd :
      let Ref := (range m).filter fun s ↦ 0 < c_step s
      let cls := fun s ↦ dyadicClass256 (c_step s)
      let E_surv : ℕ → Finset (Sym2 V) := fun t ↦
        (E_ext_step t).filter fun e ↦
          (256 : ℝ) ^ 2 ≤ G.cost e ∧ ∀ s : ℕ, t + 1 ≤ s → s ≤ T → 0 < G.edgeLoad (σ s) e
      let C_surv : ℕ → ℝ := fun t ↦ ∑ e ∈ E_surv t, G.cost e
      let α_step : ℕ → ℕ := fun t ↦ dyadicClass256 (∑ e ∈ E_ext_step t, G.cost e)
      let T_res : Finset ℕ := (range T).filter fun t ↦
        (isHighEar t || isWrap t || isHighMult t) = false ∧
        (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G.cost e) ∧
        (E_surv t).Nonempty
      ∀ t₀ ∈ T_res,
        (∑ t ∈ T_res.filter (fun t ↦
            α_step t = α_step t₀ ∧ j_step t₀ ≤ j_step t ∧
            j_step t ≤ rightHarmonicEnd m Ref cls (α_step t₀) (j_step t₀)),
          C_surv t) ≤ W₀ * (256 : ℝ) ^ (α_step t₀ + 1)) :
    G.socialCost (σ T) ≤
      (225 / 11 + 6 * W₀ * multiScaleChargingConst) * G.optSocialCost := by
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let isPaid : ℕ → Bool := fun t ↦ isHighEar t || isWrap t || isHighMult t
  let E_surv : ℕ → Finset (Sym2 V) := fun t ↦
    (E_ext_step t).filter fun e ↦
      (256 : ℝ) ^ 2 ≤ G.cost e ∧ ∀ s : ℕ, t + 1 ≤ s → s ≤ T → 0 < G.edgeLoad (σ s) e
  let C_surv : ℕ → ℝ := fun t ↦ ∑ e ∈ E_surv t, G.cost e
  let α_step : ℕ → ℕ := fun t ↦ dyadicClass256 (∑ e ∈ E_ext_step t, G.cost e)
  let T_paid : Finset ℕ := (range T).filter fun t ↦ isPaid t = true
  let T_res : Finset ℕ := (range T).filter fun t ↦
    isPaid t = false ∧ (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G.cost e) ∧ (E_surv t).Nonempty
  let Act := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad (σ T) e
  let A_opt := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ₀ e
  let A_small := G.graph.edgeFinset.filter fun e ↦ G.cost e < (256 : ℝ) ^ 2
  let A_paid := T_paid.biUnion E_ext_step
  let A_res := T_res.biUnion E_surv
  have hAct_cover : Act ⊆ A_opt ∪ (A_small ∪ (A_paid ∪ A_res)) := by
    intro e he
    rcases mem_filter.mp he with ⟨he_fin, hpos_e⟩
    rw [mem_union, mem_union, mem_union]
    rcases hsurv e hpos_e with he_opt | ⟨t, ht_lt, he_ext, hcont⟩
    · exact Or.inl (mem_filter.mpr ⟨he_fin, hE_opt_sub e he_fin he_opt⟩)
    · by_cases hsm : G.cost e < (256 : ℝ) ^ 2
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨he_fin, hsm⟩))
      · cases hp : isPaid t
        · have hC_ge : (256 : ℝ) ^ 2 ≤ ∑ e' ∈ E_ext_step t, G.cost e' :=
            le_trans (le_of_not_gt hsm)
              (single_le_sum (fun e' _ ↦ G.cost_nonneg e') he_ext)
          have he_es : e ∈ E_surv t := mem_filter.mpr ⟨he_ext, le_of_not_gt hsm, hcont⟩
          refine Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨t, ?_, he_es⟩)))
          exact mem_filter.mpr ⟨mem_range.mpr ht_lt, hp, hC_ge, ⟨e, he_es⟩⟩
        · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨t,
            mem_filter.mpr ⟨mem_range.mpr ht_lt, hp⟩, he_ext⟩)))
  have hunion_cost : ∀ X Y : Finset (Sym2 V),
      (∑ e ∈ X ∪ Y, G.cost e) ≤ (∑ e ∈ X, G.cost e) + ∑ e ∈ Y, G.cost e := by
    intro X Y
    rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
    exact add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ ↦ G.cost_nonneg e)
  have hbiUnion_cost : ∀ (S : Finset ℕ) (F : ℕ → Finset (Sym2 V)),
      (∑ e ∈ S.biUnion F, G.cost e) ≤ ∑ t ∈ S, ∑ e ∈ F t, G.cost e := by
    intro S F
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [biUnion_insert, sum_insert ha]
      exact (hunion_cost (F a) (s.biUnion F)).trans (add_le_add le_rfl ih)
  have hA_opt_le : (∑ e ∈ A_opt, G.cost e) ≤ G.optSocialCost := le_of_eq hopt
  have hA_small_le : (∑ e ∈ A_small, G.cost e) ≤ G.optSocialCost := by
    calc (∑ e ∈ A_small, G.cost e)
        ≤ ∑ _e ∈ A_small, (256 : ℝ) ^ 2 :=
          sum_le_sum fun e he ↦ le_of_lt (mem_filter.mp he).2
      _ ≤ ∑ _e ∈ G.graph.edgeFinset, (256 : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (G.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ G.optSocialCost := hnorm
  have hA_paid_le : (∑ e ∈ A_paid, G.cost e) ≤ (203 / 11 : ℝ) * G.optSocialCost := by
    rw [← hopt]
    exact (hbiUnion_cost T_paid E_ext_step).trans hpaid_le
  have href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_step s := by
    intro s hs
    rcases mem_filter.mp hs with ⟨hs_r, hs_pos⟩
    exact (dyadicClass256_spec (hc_one s (mem_range.mp hs_r) hs_pos)).1
  have href_sum_le : (∑ s ∈ Ref, c_step s) ≤ 6 * G.optSocialCost :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun s hs _ ↦ hc_nn s (mem_range.mp hs)).trans htour_le
  have hT_res_le :
      (∑ t ∈ T_res, C_surv t) ≤ W₀ * multiScaleChargingConst * (6 * G.optSocialCost) := by
    have h1 :=
      weighted_multiscale_harmonic_tour_charging_bound m Ref c_step cls href_cls
        T_res C_surv (fun t _ ↦ sum_nonneg fun e _ ↦ G.cost_nonneg e)
        α_step j_step W₀ hW₀_nn
        (fun t ht ↦ hj_le_m t (mem_range.mp (mem_filter.mp ht).1))
        (fun t ht ↦ two_le_dyadicClass256 (mem_filter.mp ht).2.2.1)
        (fun t ht ↦ (hno_hit t (mem_range.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2.2.1).2)
        hwcrowd
    exact h1.trans
      (mul_le_mul_of_nonneg_left href_sum_le
        (mul_nonneg hW₀_nn (le_of_lt multiScaleChargingConst_pos)))
  have hA_res_le :
      (∑ e ∈ A_res, G.cost e) ≤ (6 * W₀ * multiScaleChargingConst) * G.optSocialCost := by
    calc (∑ e ∈ A_res, G.cost e)
        ≤ ∑ t ∈ T_res, C_surv t := hbiUnion_cost T_res E_surv
      _ ≤ W₀ * multiScaleChargingConst * (6 * G.optSocialCost) := hT_res_le
      _ = (6 * W₀ * multiScaleChargingConst) * G.optSocialCost := by ring
  have hsc_eq : G.socialCost (σ T) = ∑ e ∈ Act, G.cost e := rfl
  rw [hsc_eq]
  have hc0 := sum_le_sum_of_subset_of_nonneg hAct_cover (fun e _ _ ↦ G.cost_nonneg e)
  have hu1 := hunion_cost A_opt (A_small ∪ (A_paid ∪ A_res))
  have hu2 := hunion_cost A_small (A_paid ∪ A_res)
  have hu3 := hunion_cost A_paid A_res
  linarith

end GameReduction

end WeightedTourAndResidualTrajectoryReduction

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
