module

public import TruthMines.Results.VacuumShrinkingEndContinuation.CollarReduction

/-! # Strict outflow with pointwise control on the enlarged chart -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff ENNReal NNReal Real Topology
open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces

namespace TruthMines.Results.VacuumCumulativeContinuation

/-- Adapted from the proof of `exists_strictlyOutflowingWindow4` in
`VacuumShrinkingEndContinuation/CollarReduction.lean`. We need the intermediate
pointwise comparison on every slice, before passage to its squared time moment.
No estimate on derivatives of the collar near the tip is assumed. -/
theorem strict_collar {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) :
    ∃ Φ' : SpacetimePt4 → M, Nonempty (StrictlyOutflowingWindow4 dev R (4 * Λ) Φ') ∧
      (∀ t ∈ Ico (-R) (0 : ℝ),
        windowDeformationMax4 dev Φ' t ≤ windowDeformationMax4 dev Φ t + 1) ∧
      (∀ p : M,
        (∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
          ∀ q' ∈ shrinkingCone4 R, -a < q' 0 → Φ' q' ∈ O) →
        (∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
          ∀ q ∈ shrinkingCone4 R, -a < q 0 → Φ q ∈ O)) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  choose c K hc_pos hc_cap hK_ge hc_target hc_bounds hc_lip using
    fun n : ℕ => exists_dyadic_collar_margin_and_lipschitz4 dev hR hΛ W n
  obtain ⟨w, hw_cd, hw_pos_deriv, hw_dyadic⟩ :=
    exists_smooth_exterior_collar4 hR hc_pos hK_ge
  let α : ℝ → ℝ := fun τ => 1 + w τ / τ
  have hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioi (0 : ℝ)) :=
    contDiffOn_const.add (hw_cd.div contDiffOn_id fun τ hτ => (mem_Ioi.mp hτ).ne')
  have hα_gt_one : ∀ τ : ℝ, 0 < τ → 1 < α τ := fun τ hτ => by
    dsimp [α]; linarith [div_pos (hw_pos_deriv τ hτ).1 hτ]
  have hα_pos : ∀ τ : ℝ, 0 < τ → 0 < α τ := fun τ hτ =>
    lt_trans zero_lt_one (hα_gt_one τ hτ)
  have hα_diff : ∀ τ : ℝ, 0 < τ → DifferentiableAt ℝ α τ := fun τ hτ =>
    (hα_cd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).differentiableAt (by simp)
  have hw_diff : ∀ τ : ℝ, 0 < τ → DifferentiableAt ℝ w τ := fun τ hτ =>
    (hw_cd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).differentiableAt (by simp)
  have hα_deriv_id : ∀ τ : ℝ, 0 < τ →
      deriv α τ = (deriv w τ - w τ / τ) / τ ∧ α τ + τ * deriv α τ = 1 + deriv w τ := by
    intro τ hτ
    have hne : τ ≠ 0 := hτ.ne'
    have hd_prod : HasDerivAt (fun s : ℝ => s * α s) (1 * α τ + τ * deriv α τ) τ :=
      (hasDerivAt_id τ).mul (hα_diff τ hτ).hasDerivAt
    have hd_rhs : HasDerivAt (fun s : ℝ => s + w s) (1 + deriv w τ) τ :=
      (hasDerivAt_id τ).add (hw_diff τ hτ).hasDerivAt
    have hev : (fun s : ℝ => s * α s) =ᶠ[nhds τ] (fun s : ℝ => s + w s) := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ] with s hs
      have hs_ne : s ≠ 0 := (mem_Ioi.mp hs).ne'
      dsimp [α]; field_simp [hs_ne]
    have hlin_eq : α τ + τ * deriv α τ = 1 + deriv w τ := by
      have h1 := (hd_prod.congr_of_eventuallyEq hev.symm).unique hd_rhs
      linarith
    refine ⟨?_, hlin_eq⟩
    have h2 : τ * deriv α τ = deriv w τ - w τ / τ := by
      dsimp [α] at hlin_eq; linarith
    rw [eq_div_iff hne]
    linarith
  have hα_Ioc_bounds : ∀ τ ∈ Ioc (0 : ℝ) R,
      w τ ≤ τ / 4 ∧ α τ ≤ 5 / 4 ∧ |deriv α τ| * τ ≤ 1 / 4 := by
    intro τ hτ
    obtain ⟨n, hn⟩ := exists_dyadic_index_of_mem_Ioc hR hτ
    have hw_lt_cn : w τ < c n := (hw_dyadic n τ hn).1
    have hcn_le : c n ≤ R * ((1 / 2 : ℝ) ^ (n + 3)) :=
      le_trans (hc_cap n) (min_le_left _ _)
    have hpow_rel : R * ((1 / 2 : ℝ) ^ (n + 3)) = (1 / 4 : ℝ) * (R * ((1 / 2 : ℝ) ^ (n + 1))) := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add]; norm_num; ring
    have hw_le_q : w τ ≤ τ / 4 := by linarith [hn.1]
    have hw_div_le : w τ / τ ≤ 1 / 4 := by
      rw [div_le_iff₀ hτ.1]; linarith
    have hw_pos : 0 < w τ := (hw_pos_deriv τ hτ.1).1
    have hdw_pos : 0 < deriv w τ := (hw_pos_deriv τ hτ.1).2.1
    have hdw_le : deriv w τ ≤ 1 / 4 := (hw_pos_deriv τ hτ.1).2.2
    have hα_le : α τ ≤ 5 / 4 := by dsimp [α]; linarith
    have hdα_eq := (hα_deriv_id τ hτ.1).1
    have hdα_mul : |deriv α τ| * τ = |deriv w τ - w τ / τ| := by
      rw [hdα_eq, abs_div, abs_of_pos hτ.1, div_mul_cancel₀ _ hτ.1.ne']
    have habs_le : |deriv w τ - w τ / τ| ≤ 1 / 4 := by
      rw [abs_le]
      have hdiv_pos : 0 < w τ / τ := div_pos hw_pos hτ.1
      constructor <;> linarith
    exact ⟨hw_le_q, hα_le, by rw [hdα_mul]; exact habs_le⟩
  let Ψ := spatialRescale4 α
  let Φ' := Φ ∘ Ψ
  let g4 := dev.pullbackMetric Φ
  let g' := dev.pullbackMetric Φ'
  let chart' := rescaledChart4 W.chart α hα_cd hα_pos
  have hcompat' : IsCompatibleOrientedChart4 dev.atlas chart' :=
    isCompatibleOrientedChart4_rescaledChart4 W.compatible_chart hα_cd hα_pos
  have hU_open : IsOpen W.chart.target := W.chart.open_target
  have hg4_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p μ ν) W.chart.target :=
    contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  have hvac : SatisfiesEinsteinVacuum4 g4 W.chart.target :=
    satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  -- Every `q ∈ shrinkingCone4 R` maps under `Ψ` into `dyadicThickSlab4 R n (c n) ⊆ W.chart.target`.
  have hcone_dyadic : ∀ q ∈ shrinkingCone4 R,
      ∃ n : ℕ, -q 0 ∈ Icc (R * ((1 / 2 : ℝ) ^ (n + 1))) (R * ((1 / 2 : ℝ) ^ n)) ∧
        Ψ q ∈ dyadicThickSlab4 R n (c n) := by
    intro q hq
    have hτ_Ioc : -q 0 ∈ Ioc (0 : ℝ) R := ⟨neg_pos.mpr hq.2.1, by linarith [hq.1]⟩
    obtain ⟨n, hn⟩ := exists_dyadic_index_of_mem_Ioc hR hτ_Ioc
    refine ⟨n, hn, ?_, ?_, ?_⟩
    · dsimp only [Ψ]; rw [spatialRescale4_zero]; linarith [hn.2]
    · dsimp only [Ψ]; rw [spatialRescale4_zero]; linarith [hn.1]
    · dsimp only [Ψ]
      rw [spatialPart4_spatialRescale4, spatialRescale4_zero, norm_smul,
          Real.norm_of_nonneg (hα_pos (-q 0) hτ_Ioc.1).le]
      have h1 : α (-q 0) * ‖spatialPart4 q‖ ≤ α (-q 0) * (-q 0) :=
        mul_le_mul_of_nonneg_left hq.2.2 (hα_pos (-q 0) hτ_Ioc.1).le
      have h2 : α (-q 0) * (-q 0) = -q 0 + w (-q 0) := by
        have hq0_ne : q 0 ≠ 0 := neg_ne_zero.mp hτ_Ioc.1.ne'
        dsimp [α]; field_simp [hq0_ne]; ring
      have hw_lt : w (-q 0) < c n := (hw_dyadic n (-q 0) hn).1
      linarith
  have hcone_sub_target' : shrinkingCone4 R ⊆ chart'.target := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hΨq_t : Ψ q ∈ W.chart.target := hc_target n hΨq_th
    have hΨq_neg : (Ψ q) 0 < 0 := by dsimp only [Ψ]; rw [spatialRescale4_zero]; exact hq.2.1
    exact ⟨hq.2.1, hΨq_t, hΨq_neg⟩
  have heq_symm' : ∀ q ∈ chart'.target, Φ' q = chart'.symm q := by
    intro q hq
    dsimp [Φ', chart', rescaledChart4]
    exact W.eq_symm_on_target (Ψ q) hq.2.1
  -- Base margin `δ'_base := W.δ_base / 4` maps into `coneBaseMargin4 R W.δ_base`.
  let δ'_base : ℝ := W.δ_base / 4
  have hδ'_pos : 0 < δ'_base := by dsimp [δ'_base]; linarith [W.δ_base_pos]
  have hbase_maps : MapsTo Ψ (coneBaseMargin4 R δ'_base) (coneBaseMargin4 R W.δ_base) := by
    intro q hq
    have hR_Icc0 : R ∈ Icc (R * ((1 / 2 : ℝ) ^ (0 + 1))) (R * ((1 / 2 : ℝ) ^ 0)) := by
      simp; linarith
    have hwR_lt : w R < c 0 := (hw_dyadic 0 R hR_Icc0).1
    have hc0_le : c 0 ≤ W.δ_base / 4 := le_trans (hc_cap 0) (min_le_right _ _)
    have hαR_le : α R ≤ 5 / 4 := (hα_Ioc_bounds R ⟨hR, le_rfl⟩).2.1
    refine ⟨?_, ?_⟩
    · dsimp only [Ψ]; rw [spatialRescale4_zero]; exact hq.1
    · dsimp only [Ψ]
      rw [spatialPart4_spatialRescale4, hq.1, neg_neg, norm_smul,
          Real.norm_of_nonneg (hα_pos R hR).le]
      have h1 : α R * ‖spatialPart4 q‖ ≤ α R * (R + δ'_base) :=
        mul_le_mul_of_nonneg_left hq.2 (hα_pos R hR).le
      have h2 : α R * R = R + w R := by dsimp [α]; field_simp [hR.ne']
      have h3 : α R * (R + δ'_base) = α R * R + α R * δ'_base := by ring
      dsimp [δ'_base] at h1 h3
      nlinarith [W.δ_base_pos]
  have hbase_sub_target' : coneBaseMargin4 R δ'_base ⊆ chart'.target := by
    intro q hq
    have hq_neg : q 0 < 0 := by rw [hq.1]; linarith
    have hΨq_neg : (Ψ q) 0 < 0 := by dsimp only [Ψ]; rw [spatialRescale4_zero]; exact hq_neg
    exact ⟨hq_neg, W.base_subset_target (hbase_maps hq), hΨq_neg⟩
  have hbase_acausal' : IsAcausalSet4 dev (Φ' '' coneBaseMargin4 R δ'_base) := by
    intro p₁ hp₁ p₂ hp₂
    rcases hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases hp₂ with ⟨q₂, hq₂, rfl⟩
    exact W.base_acausal (Φ (Ψ q₁)) ⟨Ψ q₁, hbase_maps hq₁, rfl⟩
      (Φ (Ψ q₂)) ⟨Ψ q₂, hbase_maps hq₂, rfl⟩
  have hbase_future' : ∀ q ∈ coneBaseMargin4 R δ'_base,
      inCausalFutureOfSet4 dev dev.cauchySlice (Φ' q) :=
    fun q hq => W.base_in_causal_future (Ψ q) (hbase_maps hq)
  -- Metric pullback representation `g' q = pullbackSym2Field4 g4 Ψ q` on `chart'.target`.
  have hg'_eq_on_target : ∀ q ∈ chart'.target, g' q = pullbackSym2Field4 g4 Ψ q := by
    intro q hq
    have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.1
    have hΨ_diff : DifferentiableAt ℝ Ψ q :=
      differentiableAt_spatialRescale4 (hα_diff (-q 0) hτ_pos)
    exact pullbackMetric_comp_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target hq.2.1 hΨ_diff
  -- ADM and time-orientation bounds on `shrinkingCone4 R` at scale `4 * Λ`.
  have ht_fut' : ∀ q ∈ shrinkingCone4 R,
      dev.pullbackTimePairing Φ' q (admObserverVec4 g' q) < 0 := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
    have hΨ_diff : DifferentiableAt ℝ Ψ q :=
      differentiableAt_spatialRescale4 (hα_diff (-q 0) hτ_pos)
    obtain ⟨hh_pos_p, hn_low_p, _, _, _, hpr_p, _⟩ := hc_bounds n (Ψ q) hΨq_th
    have hn_pos_p : 0 < admLapse4 g4 (Ψ q) := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hn_low_p
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_pos)
      (hα_pos (-q 0) hτ_pos) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) hh_pos_p
    have hT'_eq : admObserverVec4 g' q = admObserverVec4 (pullbackSym2Field4 g4 Ψ) q := by
      have hg'q := hg'_eq_on_target q hq_t
      have hsp : admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
        ext i j; simp [admSpatialBlock4, hg'q]
      have hts : admTimeSpaceVec4 g' q = admTimeSpaceVec4 (pullbackSym2Field4 g4 Ψ) q := by
        ext i; simp [admTimeSpaceVec4, hg'q]
      have hsh : admShiftVec4 g' q = admShiftVec4 (pullbackSym2Field4 g4 Ψ) q := by
        unfold admShiftVec4; rw [hsp, hts]
      have hlsq : admLapseSq4 g' q = admLapseSq4 (pullbackSym2Field4 g4 Ψ) q := by
        unfold admLapseSq4; rw [hsp, hsh, hg'q]
      have hlap : admLapse4 g' q = admLapse4 (pullbackSym2Field4 g4 Ψ) q := by
        unfold admLapse4; rw [hlsq]
      ext μ; simp [admObserverVec4, hlap, hsh]
    rw [pullbackTimePairing_comp_of_compatible dev W.compatible_chart
          hU_open Subset.rfl W.eq_symm_on_target hq_t.2.1 hΨ_diff,
        hT'_eq, hadm.2.2.2.2.2 hn_pos_p]
    exact hpr_p
  have hspatial_posDef' : ∀ q ∈ shrinkingCone4 R, (admSpatialBlock4 g' q).PosDef := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_pos)
      (hα_pos (-q 0) hτ_pos) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) (hc_bounds n (Ψ q) hΨq_th).1
    have hsp : admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i j; simp [admSpatialBlock4, hg'_eq_on_target q hq_t]
    rw [hsp]; exact hadm.2.1
  have hlapse_bounds' : ∀ q ∈ shrinkingCone4 R,
      0 ≤ admLapseSq4 g' q ∧ (4 * Λ)⁻¹ ≤ admLapse4 g' q ∧ admLapse4 g' q ≤ 4 * Λ := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
    obtain ⟨hh_pos_p, hn_low_p, hn_high_p, _, _, _, _⟩ := hc_bounds n (Ψ q) hΨq_th
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_pos)
      (hα_pos (-q 0) hτ_pos) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) hh_pos_p
    have hg'q := hg'_eq_on_target q hq_t
    have hsp : admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i j; simp [admSpatialBlock4, hg'q]
    have hts : admTimeSpaceVec4 g' q = admTimeSpaceVec4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i; simp [admTimeSpaceVec4, hg'q]
    have hsh : admShiftVec4 g' q = admShiftVec4 (pullbackSym2Field4 g4 Ψ) q := by
      unfold admShiftVec4; rw [hsp, hts]
    have hlsq : admLapseSq4 g' q = admLapseSq4 g4 (Ψ q) := by
      calc admLapseSq4 g' q = admLapseSq4 (pullbackSym2Field4 g4 Ψ) q := by
            unfold admLapseSq4; rw [hsp, hsh, hg'q]
        _ = admLapseSq4 g4 (Ψ q) := hadm.2.2.2.1
    have hlap : admLapse4 g' q = admLapse4 g4 (Ψ q) := by
      unfold admLapse4; rw [hlsq]
    have hsq_pos_p := (admLapse_pos_and_differentiableAt_admObserverVec4 hU_open
      (fun a b => (hg4_cd a b).of_le (by simp)) hvac.lorentzian hq_t.2.1 hh_pos_p.det_pos).1
    have h4_le_2 : (4 * Λ)⁻¹ ≤ (2 * Λ)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    rw [hlsq, hlap]
    exact ⟨hsq_pos_p.le, le_trans h4_le_2 hn_low_p, by linarith⟩
  have hspatial_bounds' : ∀ q ∈ shrinkingCone4 R, ∀ v : Vec3,
      (4 * Λ)⁻¹ * ‖v‖ ^ 2 ≤
        dotProduct (fun i => v i) ((admSpatialBlock4 g' q).mulVec (fun i => v i)) ∧
      dotProduct (fun i => v i) ((admSpatialBlock4 g' q).mulVec (fun i => v i)) ≤
        (4 * Λ) * ‖v‖ ^ 2 := by
    intro q hq v
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_Ioc : -q 0 ∈ Ioc (0 : ℝ) R := ⟨neg_pos.mpr hq.2.1, by linarith [hq.1]⟩
    obtain ⟨hh_pos_p, _, _, hh_quad_p, _, _, _⟩ := hc_bounds n (Ψ q) hΨq_th
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_Ioc.1)
      (hα_pos (-q 0) hτ_Ioc.1) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) hh_pos_p
    have hsp : admSpatialBlock4 g' q =
        (α (-q 0)) ^ 2 • admSpatialBlock4 g4 (Ψ q) := by
      calc admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
            ext i j; simp [admSpatialBlock4, hg'_eq_on_target q hq_t]
        _ = (α (-q 0)) ^ 2 • admSpatialBlock4 g4 (Ψ q) := hadm.1
    have hquad_scale :
        dotProduct (fun i => v i) ((admSpatialBlock4 g' q).mulVec (fun i => v i)) =
          (α (-q 0)) ^ 2 *
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 (Ψ q)).mulVec (fun i => v i)) := by
      rw [hsp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hquad_scale]
    have hα_gt1 : 1 < α (-q 0) := hα_gt_one (-q 0) hτ_Ioc.1
    have hα_le : α (-q 0) ≤ 5 / 4 := (hα_Ioc_bounds (-q 0) hτ_Ioc).2.1
    have hα2_ge1 : 1 ≤ (α (-q 0)) ^ 2 := by nlinarith
    have hα2_le2 : (α (-q 0)) ^ 2 ≤ 2 := by nlinarith
    obtain ⟨hlow_p, hhigh_p⟩ := hh_quad_p v
    have h4_le_2 : (4 * Λ)⁻¹ ≤ (2 * Λ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    refine ⟨?_, ?_⟩
    · calc (4 * Λ)⁻¹ * ‖v‖ ^ 2
          ≤ (2 * Λ)⁻¹ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h4_le_2 (sq_nonneg _)
        _ ≤ 1 * dotProduct (fun i => v i) ((admSpatialBlock4 g4 (Ψ q)).mulVec (fun i => v i)) := by
            simpa using hlow_p
        _ ≤ (α (-q 0)) ^ 2 *
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 (Ψ q)).mulVec (fun i => v i)) :=
          mul_le_mul_of_nonneg_right hα2_ge1
            (le_trans (mul_nonneg (by positivity) (sq_nonneg _)) hlow_p)
    · calc (α (-q 0)) ^ 2 *
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 (Ψ q)).mulVec (fun i => v i))
          ≤ 2 * ((2 * Λ) * ‖v‖ ^ 2) :=
            mul_le_mul hα2_le2 hhigh_p
              (le_trans (mul_nonneg (by positivity) (sq_nonneg _)) hlow_p) (by norm_num)
        _ = (4 * Λ) * ‖v‖ ^ 2 := by ring
  have hshift_le' : ∀ q ∈ shrinkingCone4 R, ‖admShiftVec4 g' q‖ ≤ 4 * Λ := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_Ioc : -q 0 ∈ Ioc (0 : ℝ) R := ⟨neg_pos.mpr hq.2.1, by linarith [hq.1]⟩
    obtain ⟨hh_pos_p, _, _, _, hsh_p, _, _⟩ := hc_bounds n (Ψ q) hΨq_th
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_Ioc.1)
      (hα_pos (-q 0) hτ_Ioc.1) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) hh_pos_p
    have hg'q := hg'_eq_on_target q hq_t
    have hsp : admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i j; simp [admSpatialBlock4, hg'q]
    have hts : admTimeSpaceVec4 g' q = admTimeSpaceVec4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i; simp [admTimeSpaceVec4, hg'q]
    have hsh_eq : admShiftVec4 g' q =
        (α (-q 0))⁻¹ • (admShiftVec4 g4 (Ψ q) - deriv α (-q 0) • spatialPart4 q) := by
      calc admShiftVec4 g' q = admShiftVec4 (pullbackSym2Field4 g4 Ψ) q := by
            unfold admShiftVec4; rw [hsp, hts]
        _ = _ := hadm.2.2.1
    rw [hsh_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hα_pos (-q 0) hτ_Ioc.1).le)]
    have hα_inv_le : (α (-q 0))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hα_gt_one (-q 0) hτ_Ioc.1).le
    have htri : ‖admShiftVec4 g4 (Ψ q) - deriv α (-q 0) • spatialPart4 q‖ ≤
        ‖admShiftVec4 g4 (Ψ q)‖ + |deriv α (-q 0)| * (-q 0) := by
      calc ‖admShiftVec4 g4 (Ψ q) - deriv α (-q 0) • spatialPart4 q‖
          ≤ ‖admShiftVec4 g4 (Ψ q)‖ + ‖deriv α (-q 0) • spatialPart4 q‖ := norm_sub_le _ _
        _ = ‖admShiftVec4 g4 (Ψ q)‖ + |deriv α (-q 0)| * ‖spatialPart4 q‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖admShiftVec4 g4 (Ψ q)‖ + |deriv α (-q 0)| * (-q 0) := by
            linarith [mul_le_mul_of_nonneg_left hq.2.2 (abs_nonneg (deriv α (-q 0)))]
    have hdα_le : |deriv α (-q 0)| * (-q 0) ≤ 1 / 4 := (hα_Ioc_bounds (-q 0) hτ_Ioc).2.2
    calc (α (-q 0))⁻¹ * ‖admShiftVec4 g4 (Ψ q) - deriv α (-q 0) • spatialPart4 q‖
        ≤ 1 * (2 * Λ + 1 / 4) :=
          mul_le_mul hα_inv_le (by linarith [hsh_p, htri, hdα_le]) (norm_nonneg _) zero_le_one
      _ ≤ 4 * Λ := by linarith [hΛ]
  -- Pointwise strict lateral outflow on `‖spatialPart4 q‖ = -q 0`.
  have hstrict_outflow' :
      ∀ q ∈ shrinkingCone4 R, ‖spatialPart4 q‖ = -q 0 →
        ∀ V' : Fin 4 → ℝ,
          dotProduct V' ((g' q).mulVec V') ≤ 0 →
          dev.pullbackTimePairing Φ' q V' < 0 →
          0 < V' 0 + ∑ i : Fin 3, ((spatialPart4 q i) / ‖spatialPart4 q‖) * V' (spatialIdx4 i) := by
    intro q hq hlat V' hV'_causal hV'_fut
    obtain ⟨n, hn_Icc, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    let τ : ℝ := -q 0
    have hτ_pos : 0 < τ := neg_pos.mpr hq.2.1
    have hΨ_diff : DifferentiableAt ℝ Ψ q :=
      differentiableAt_spatialRescale4 (hα_diff τ hτ_pos)
    let p := Ψ q
    have hp_U : p ∈ W.chart.target := hq_t.2.1
    obtain ⟨hh_pos_p, hn_low_p, _, _, _, hpr_p, _⟩ := hc_bounds n p hΨq_th
    have hn_pos_p : 0 < admLapse4 g4 p := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hn_low_p
    have hsq_pos_p := (admLapse_pos_and_differentiableAt_admObserverVec4 hU_open
      (fun a b => (hg4_cd a b).of_le (by simp)) hvac.lorentzian hp_U hh_pos_p.det_pos).1
    let V : Fin 4 → ℝ := (jacMatrix4 Ψ q).mulVec V'
    have hV_causal : dotProduct V ((g4 p).mulVec V) ≤ 0 := by
      have hg'q : g' q = (jacMatrix4 Ψ q)ᵀ * g4 p * jacMatrix4 Ψ q := by
        rw [hg'_eq_on_target q hq_t, pullbackSym2Field4_eq_matrix_mul]
      have hquad_eq : dotProduct V' ((g' q).mulVec V') = dotProduct V ((g4 p).mulVec V) := by
        rw [hg'q, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        dsimp only [V]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
        ring
      linarith
    have hV_fut : dev.pullbackTimePairing Φ p V < 0 := by
      have hcomp_pair := pullbackTimePairing_comp_of_compatible dev W.compatible_chart
        hU_open Subset.rfl W.eq_symm_on_target hp_U hΨ_diff V'
      dsimp only [Φ', p, V] at hV'_fut hcomp_pair ⊢
      linarith
    have hV0_pos : 0 < V 0 :=
      (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
        hU_open Subset.rfl W.eq_symm_on_target hp_U hh_pos_p hpr_p hV_causal).mp hV_fut
    obtain ⟨hJ00, hJ0j, hJi0, hJij⟩ := jacMatrix4_spatialRescale4 (q := q) (hα_diff τ hτ_pos)
    have hV0_eq : V 0 = V' 0 := by
      dsimp only [V]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
      rw [hs1, hs2, hs3, hJ00, hJ0j 0, hJ0j 1, hJ0j 2]
      ring
    have hVi_eq : ∀ i : Fin 3,
        V (spatialIdx4 i) =
          -(deriv α τ) * (q (spatialIdx4 i)) * V' 0 + α τ * V' (spatialIdx4 i) := by
      intro i
      dsimp only [V]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
      rw [hs1, hs2, hs3, hJi0 i, hJij i 0, hJij i 1, hJij i 2]
      dsimp only [τ]
      fin_cases i <;> simp
    have hsp_q_ne : spatialPart4 q ≠ 0 := norm_pos_iff.mp (by rw [hlat]; exact hτ_pos)
    have hsp_p_ne : spatialPart4 p ≠ 0 := by
      dsimp [p, Ψ]
      rw [spatialPart4_spatialRescale4]
      exact smul_ne_zero (hα_pos τ hτ_pos).ne' hsp_q_ne
    obtain ⟨hom_sq, _⟩ := sum_sq_dirRadial4 hsp_q_ne
    have hdir_pq : dirRadial4 p = dirRadial4 q := dirRadial4_spatialRescale4 (hα_pos τ hτ_pos)
    have hqi_eq : ∀ i : Fin 3, q (spatialIdx4 i) = τ * dirRadial4 q i := by
      intro i
      unfold dirRadial4
      rw [hlat]
      change q (spatialIdx4 i) = τ * (q (spatialIdx4 i) / τ)
      field_simp [hτ_pos.ne']
    have hout_id :
        α τ * (V' 0 + ∑ i : Fin 3, dirRadial4 q i * V' (spatialIdx4 i)) =
          deriv w τ * V 0 + (V 0 + ∑ i : Fin 3, dirRadial4 p i * V (spatialIdx4 i)) := by
      rw [hdir_pq, hV0_eq]
      simp_rw [hVi_eq, hqi_eq]
      have hα_rel : α τ + τ * deriv α τ = 1 + deriv w τ := (hα_deriv_id τ hτ_pos).2
      have h1 : ∑ i : Fin 3, dirRadial4 q i *
          (-(deriv α τ) * (τ * dirRadial4 q i) * V' 0 + α τ * V' (spatialIdx4 i)) =
          -(τ * deriv α τ * V' 0) * (∑ i : Fin 3, (dirRadial4 q i) ^ 2) +
            α τ * (∑ i : Fin 3, dirRadial4 q i * V' (spatialIdx4 i)) := by
        simp only [Fin.sum_univ_three]; ring
      rw [h1, hom_sq, mul_one]
      nlinarith [hα_rel]
    have hlow_V : (1 - inwardRadialSpeed4 g4 p) * V 0 ≤
        V 0 + ∑ i : Fin 3, dirRadial4 p i * V (spatialIdx4 i) :=
      causal_lateral_pairing_ge_one_sub_inwardRadialSpeed4 g4 p
        (hvac.lorentzian.symm p hp_U) hh_pos_p hsq_pos_p.le hn_pos_p hsp_p_ne hV_causal hV0_pos
    -- Compare `inwardRadialSpeed4 g4 p` with `inwardRadialSpeed4 g4 q ≤ 1` along radial segment.
    let om_v : Vec3 := τ⁻¹ • spatialPart4 q
    have hom_v_norm : ‖om_v‖ = 1 := by
      dsimp [om_v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le), hlat]
      exact inv_mul_cancel₀ hτ_pos.ne'
    have hq_eq_om : q = mkSpacetimePt4 (-τ) (τ • om_v) := by
      dsimp [om_v]
      rw [smul_inv_smul₀ hτ_pos.ne']
      have h1 : -τ = q 0 := by dsimp [τ]; ring
      rw [h1, mkSpacetimePt4_eta]
    have hp_eq_om : p = mkSpacetimePt4 (-τ) ((τ + w τ) • om_v) := by
      ext μ
      by_cases hμ : μ = 0
      · subst hμ; dsimp only [p, Ψ, τ]; rw [spatialRescale4_zero, mkSpacetimePt4_zero]; ring
      · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = spatialIdx4 i :=
          ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp [spatialIdx4]; omega⟩
        dsimp only [p, Ψ, om_v]
        rw [spatialRescale4_spatialIdx4]
        dsimp only [spatialIdx4]
        rw [mkSpacetimePt4_succ]
        simp only [PiLp.smul_apply, smul_eq_mul, spatialPart4_apply]
        have hne : τ ≠ 0 := hτ_pos.ne'
        have h2 : α τ * τ = τ + w τ := by dsimp [α]; field_simp [hne]
        change α τ * q ⟨i.val + 1, _⟩ = (τ + w τ) * (τ⁻¹ * q ⟨i.val + 1, _⟩)
        rw [← h2, mul_assoc, mul_inv_cancel_left₀ hne]
    have hσ_q_le1 : inwardRadialSpeed4 g4 q ≤ 1 :=
      inwardRadialSpeed4_le_one_on_lateral dev W hq hlat
    have hw_Icc : w τ ∈ Icc (0 : ℝ) (c n) :=
      ⟨(hw_pos_deriv τ hτ_pos).1.le, (hw_dyadic n τ hn_Icc).1.le⟩
    have hlip := hc_lip n τ hn_Icc om_v hom_v_norm (w τ) hw_Icc
    rw [← hp_eq_om, ← hq_eq_om] at hlip
    have hσ_diff_le : inwardRadialSpeed4 g4 p - inwardRadialSpeed4 g4 q ≤ K n * w τ :=
      (abs_le.mp hlip).2
    have hKw_lt : K n * w τ < deriv w τ := (hw_dyadic n τ hn_Icc).2
    have hmargin_pos : 0 < deriv w τ + 1 - inwardRadialSpeed4 g4 p := by
      linarith [hσ_q_le1, hσ_diff_le, hKw_lt]
    have hprod_pos : 0 < α τ * (V' 0 + ∑ i : Fin 3, dirRadial4 q i * V' (spatialIdx4 i)) := by
      calc 0 < (deriv w τ + 1 - inwardRadialSpeed4 g4 p) * V 0 :=
            mul_pos hmargin_pos hV0_pos
        _ = deriv w τ * V 0 + (1 - inwardRadialSpeed4 g4 p) * V 0 := by ring
        _ ≤ deriv w τ * V 0 + (V 0 + ∑ i : Fin 3, dirRadial4 p i * V (spatialIdx4 i)) := by
            linarith [hlow_V]
        _ = α τ * (V' 0 + ∑ i : Fin 3, dirRadial4 q i * V' (spatialIdx4 i)) := hout_id.symm
    exact (mul_pos_iff_of_pos_left (hα_pos τ hτ_pos)).mp hprod_pos
  let W' : StrictlyOutflowingWindow4 dev R (4 * Λ) Φ' :=
    { chart := chart'
      compatible_chart := hcompat'
      cone_subset_target := hcone_sub_target'
      eq_symm_on_target := heq_symm'
      δ_base := δ'_base
      δ_base_pos := hδ'_pos
      base_subset_target := hbase_sub_target'
      base_acausal := hbase_acausal'
      base_in_causal_future := hbase_future'
      t_future_increasing := ht_fut'
      spatial_posDef := hspatial_posDef'
      lapse_bounds := hlapse_bounds'
      spatial_metric_bounds := hspatial_bounds'
      shift_norm_le := hshift_le'
      lateral_outflow := fun q hq hlat V' hV' hfut =>
        le_of_lt (hstrict_outflow' q hq hlat V' hV' hfut)
      strict_lateral_outflow := hstrict_outflow' }
  -- Slice deformation bound `H'(t) ≤ H(t) + 1` on `t ∈ [-R, 0)`.
  have hH'_le : ∀ t ∈ Ico (-R) (0 : ℝ),
      windowDeformationMax4 dev Φ' t ≤ windowDeformationMax4 dev Φ t + 1 := by
    intro t ht
    have hτ_pos : 0 < -t := neg_pos.mpr ht.2
    unfold windowDeformationMax4
    have hB_ne : (Metric.closedBall (0 : Vec3) (-t)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hτ_pos.le⟩
    refine csSup_le (hB_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    let q := mkSpacetimePt4 t x
    have hq_cone : q ∈ shrinkingCone4 R :=
      ⟨by simpa [q] using ht.1, by simpa [q] using ht.2,
       by simpa [q, spatialPart4_mkSpacetimePt4] using hx_le⟩
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq_cone
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq_cone
    obtain ⟨hh_pos_p, _, _, _, _, _, hdf_p⟩ := hc_bounds n (Ψ q) hΨq_th
    have hev_g' : g' =ᶠ[nhds q] pullbackSym2Field4 g4 Ψ := by
      filter_upwards [chart'.open_target.mem_nhds hq_t] with y hy
      exact hg'_eq_on_target y hy
    have hnorm_eq1 : observerDeformationNorm4 g' q =
        observerDeformationNorm4 (pullbackSym2Field4 g4 Ψ) q :=
      observerDeformationNorm4_congr_nhds hev_g'
    have hnorm_eq2 : observerDeformationNorm4 (pullbackSym2Field4 g4 Ψ) q =
        observerDeformationNorm4 g4 (Ψ q) :=
      observerDeformationNorm4_spatialRescale4_eq hU_open
        (fun a b => (hg4_cd a b).of_le (by simp)) hvac.lorentzian
        isOpen_Ioi (hα_cd.of_le (by simp))
        (show -q 0 ∈ Ioi (0 : ℝ) by simpa [q] using hτ_pos)
        (hα_pos (-q 0) (by simpa [q] using hτ_pos))
        hq_t.2.1 hh_pos_p
    have hΨq0 : (Ψ q) 0 = t := by
      dsimp only [Ψ, q]; rw [spatialRescale4_zero, mkSpacetimePt4_zero]
    dsimp only
    rw [show dev.pullbackMetric (Φ ∘ spatialRescale4 α) = g' from rfl,
        show mkSpacetimePt4 t x = q from rfl, hnorm_eq1, hnorm_eq2]
    rw [hΨq0] at hdf_p
    exact hdf_p
  refine ⟨Φ', ⟨W'⟩, hH'_le, ?_⟩
  intro p hconv O hO
  obtain ⟨a, ha_pos, ha⟩ := hconv O hO
  refine ⟨a, ha_pos, fun q hq hqa => ?_⟩
  let Ψ_inv := spatialRescale4 (fun τ => (α τ)⁻¹)
  let q' := Ψ_inv q
  have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
  have hα_gt1 : 1 < α (-q 0) := hα_gt_one (-q 0) hτ_pos
  have hα_inv_pos : 0 < (α (-q 0))⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hα_gt1)
  have hα_inv_le1 : (α (-q 0))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα_gt1.le
  have hq'0 : q' 0 = q 0 := by dsimp only [q', Ψ_inv]; exact spatialRescale4_zero _ q
  have hq'_cone : q' ∈ shrinkingCone4 R := by
    refine ⟨by rw [hq'0]; exact hq.1, by rw [hq'0]; exact hq.2.1, ?_⟩
    dsimp only [q', Ψ_inv]
    rw [spatialPart4_spatialRescale4, norm_smul, Real.norm_of_nonneg hα_inv_pos.le]
    calc (α (-q 0))⁻¹ * ‖spatialPart4 q‖
        ≤ 1 * (-q 0) := mul_le_mul hα_inv_le1 hq.2.2 (norm_nonneg _) zero_le_one
      _ = -q 0 := one_mul _
  have hΨq' : Ψ q' = q := by
    dsimp [Ψ, q', Ψ_inv]
    rw [spatialRescale4_comp]
    have hα_ne : α (-q 0) ≠ 0 := (lt_trans zero_lt_one hα_gt1).ne'
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; simp [spatialRescale4_zero]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = spatialIdx4 i :=
        ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp [spatialIdx4]; omega⟩
      rw [spatialRescale4_spatialIdx4, mul_inv_cancel₀ hα_ne, one_mul]
  have hΦq : Φ q = (Φ ∘ Ψ) q' := by dsimp [Function.comp]; rw [hΨq']
  rw [hΦq]
  exact ha q' hq'_cone (by rwa [hq'0])

end TruthMines.Results.VacuumCumulativeContinuation
