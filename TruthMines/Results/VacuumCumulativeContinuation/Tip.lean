module

public import TruthMines.Results.VacuumShrinkingEndContinuation.MaximalityTransfer

/-! # From a normal geodesic anchor to a uniform endpoint in the maximal development -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff ENNReal NNReal Real Topology
open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces

namespace TruthMines.Results.VacuumCumulativeContinuation

/-- After the anchor, use the synchronous vacuum extension and the Cauchy
embedding theorem of `VacuumShrinkingEndContinuation`. The last closed-side
argument is adapted from `strictly_outflowing_end_continuation` in
`MaximalityTransfer.lean`, with the anchor supplied directly. -/
theorem tip_of_anchor {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] (dev : VacuumDevelopment4 M)
    (hmax_dev : IsMaximalVacuumDevelopment4 dev) {R Λ' : ℝ}
    (hR : 0 < R) (hΛ' : 2 ≤ Λ') {Φ : SpacetimePt4 → M}
    (W : StrictlyOutflowingWindow4 dev R Λ' Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ' Φ W.toShrinkingVacuumEndWindow4) :
    ∃ p : M, ∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
      ∀ q ∈ shrinkingCone4 R, -a < q 0 → Φ q ∈ O := by
  obtain ⟨D⟩ := exists_seeley_periodic_background_near_tip dev hR hΛ' W A
  obtain ⟨T⟩ := exists_synchronous_vacuum_continuation_near_tip hΛ' D
  obtain ⟨S⟩ := exists_thickenedSyncPatchData4 dev hR hΛ' W A D T
  have h0_max : (0 : SpacetimePt4) ∈ maxSyncDomain4 S :=
    tip_mem_maxSyncDomain4 hmax_dev hR hΛ' S
  have hmax_iso := (syncPastLocalIsometry4_max hR hΛ' S).1
  let p : M := maxSyncMap4 S 0
  refine ⟨p, fun O hO => ?_⟩
  -- Build a compact (hence closed in `[T2Space M]`) neighborhood `K_M ∈ nhds p` with `K_M ⊆ O`:
  obtain ⟨e, he, hp_e⟩ := dev.atlas.covers p
  have hep_t : e p ∈ e.target := e.map_source hp_e
  have hsymm_cont : ContinuousAt e.symm (e p) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hep_t)
  have hO_ep : e.symm ⁻¹' O ∩ e.target ∈ nhds (e p) :=
    Filter.inter_mem
      (hsymm_cont.eventually (by rwa [e.left_inv hp_e]))
      (e.open_target.mem_nhds hep_t)
  obtain ⟨r_b, hr_b_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hO_ep
  let r_half : ℝ := r_b / 2
  have hrh_pos : 0 < r_half := half_pos hr_b_pos
  have hcb_sub : Metric.closedBall (e p) r_half ⊆ e.symm ⁻¹' O ∩ e.target :=
    Subset.trans (Metric.closedBall_subset_ball (half_lt_self hr_b_pos)) hball_sub
  let K_M : Set M := e.symm '' Metric.closedBall (e p) r_half
  have hKM_sub_O : K_M ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩; exact (hcb_sub hy).1
  have hKM_cpt : IsCompact K_M :=
    (isCompact_closedBall (e p) r_half).image_of_continuousOn
      (e.continuousOn_symm.mono fun y hy => (hcb_sub hy).2)
  have hKM_closed : IsClosed K_M := hKM_cpt.isClosed
  have hKM_nhds : K_M ∈ nhds p := by
    have he_cont : ContinuousAt e p := e.continuousAt hp_e
    have hV_nhds : e.source ∩ e ⁻¹' Metric.ball (e p) r_half ∈ nhds p :=
      Filter.inter_mem (e.open_source.mem_nhds hp_e)
        (he_cont.eventually (Metric.ball_mem_nhds (e p) hrh_pos))
    refine Filter.mem_of_superset hV_nhds ?_
    rintro m ⟨hm_src, hm_ball⟩
    exact ⟨e m, Metric.ball_subset_closedBall hm_ball, e.left_inv hm_src⟩
  -- Pull `K_M ∈ nhds p` back along `maxSyncMap4 S` at `0 ∈ maxSyncDomain4 S` and apply `S.hlate_cone_in_P_old`:
  have hψ_cont_0 : ContinuousAt (maxSyncMap4 S) 0 :=
    (hmax_iso.continuousAt_and_any_chart h0_max).1
  have hU₀_nhds : maxSyncMap4 S ⁻¹' K_M ∈ nhds (0 : SpacetimePt4) :=
    hψ_cont_0.eventually hKM_nhds
  obtain ⟨a, ha_pos, ha_le_R, hlate⟩ := S.hlate_cone_in_P_old (maxSyncMap4 S ⁻¹' K_M) hU₀_nhds
  have hopen_in_KM : ∀ q' ∈ fullOpenCone4 a, Φ q' ∈ K_M := by
    intro q' hq'
    obtain ⟨z, ⟨hz_old, hz_KM⟩, hzq'⟩ := hlate q' hq'
    have hmap_eq : maxSyncMap4 S z = Φ q' := by
      rw [hmax_iso.heq_old z hz_old, hzq']
    rwa [mem_preimage, hmap_eq] at hz_KM
  refine ⟨a, ha_pos, fun q hq hqa => ?_⟩
  apply hKM_sub_O
  -- Radial spatial contraction `q_n ∈ fullOpenCone4 a ⊆ shrinkingCone4 R` converging to `q ∈ shrinkingCone4 R`:
  let q_seq : ℕ → SpacetimePt4 := fun n =>
    mkSpacetimePt4 (q 0) ((((n : ℝ) / ((n : ℝ) + 1))) • spatialPart4 q)
  have hqn_open : ∀ n : ℕ, q_seq n ∈ fullOpenCone4 a := fun n => by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hn_lt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    refine ⟨hqa, hq.2.1, ?_⟩
    change ‖(((n : ℝ) / ((n : ℝ) + 1))) • spatialPart4 q‖ < - q 0
    rw [norm_smul, Real.norm_of_nonneg hn_nn]
    calc ((n : ℝ) / ((n : ℝ) + 1)) * ‖spatialPart4 q‖
        ≤ ((n : ℝ) / ((n : ℝ) + 1)) * (- q 0) :=
          mul_le_mul_of_nonneg_left hq.2.2 hn_nn
      _ < 1 * (- q 0) :=
          mul_lt_mul_of_pos_right hn_lt1 (neg_pos.mpr hq.2.1)
      _ = - q 0 := one_mul _
  have hqn_cone : ∀ n : ℕ, q_seq n ∈ shrinkingCone4 R := fun n =>
    ⟨by change -R ≤ q 0; linarith [ha_le_R, hqa], hq.2.1, le_of_lt (hqn_open n).2.2⟩
  have hratio_tend : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    have hfn : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := fun n => by
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]; ring
    simp_rw [hfn]
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using tendsto_const_nhds.sub h1
  have hqn_tend : Tendsto q_seq atTop (nhds q) := by
    have hmk_eq : (fun r : ℝ => mkSpacetimePt4 (q 0) (r • spatialPart4 q)) =
        fun r => mkSpacetimePt4 (q 0) 0 + r • mkSpacetimePt4 0 (spatialPart4 q) := by
      funext r; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, spatialPart4]
    have hmk_cont : Continuous (fun r : ℝ => mkSpacetimePt4 (q 0) (r • spatialPart4 q)) := by
      rw [hmk_eq]; exact continuous_const.add (continuous_id.smul continuous_const)
    have h1 := (hmk_cont.tendsto 1).comp hratio_tend
    rw [one_smul, mkSpacetimePt4_eta] at h1
    exact h1
  have hΦ_cont_cone : ContinuousOn Φ (shrinkingCone4 R) := by
    let W₀ := W.toShrinkingVacuumEndWindow4
    exact (W₀.chart.continuousOn_symm.mono W₀.cone_subset_target).congr
      fun w hw => W₀.eq_symm_on_target w (W₀.cone_subset_target hw)
  have hΦ_tend : Tendsto (Φ ∘ q_seq) atTop (nhds (Φ q)) :=
    (hΦ_cont_cone q hq).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      q_seq hqn_tend (Eventually.of_forall hqn_cone))
  exact hKM_closed.mem_of_tendsto hΦ_tend (Eventually.of_forall fun n => hopen_in_KM (q_seq n) (hqn_open n))

end TruthMines.Results.VacuumCumulativeContinuation
