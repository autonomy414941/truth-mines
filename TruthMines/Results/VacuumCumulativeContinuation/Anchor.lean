module

public import TruthMines.Results.VacuumShrinkingEndContinuation.NormalChartCoverage

/-! # Normal geodesic anchor from three first-moment consequences -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff NNReal
open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces

namespace TruthMines.Results.VacuumCumulativeContinuation

/-- The ray estimates need only boost control, pointwise curvature decay,
and one arbitrarily late slice with small rescaled deformation. Adapted from
`exists_normal_jacobi_anchor_and_bounds` in `NormalFrameExtension.lean`.
Here these are separate inputs and no time integral of a square is carried
in the conclusion. -/
theorem anchor_of_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : 2 ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {C_boot : ℝ} (hCboot_1 : 1 ≤ C_boot)
    (hexp_amp : ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp ((max (200 * Λ) (256 * Λ ^ 3)) * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C_boot * (R / (-t₂)) ^ ((1 : ℝ) / 10000))
    (hanchor : ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ R →
      ∃ a : ℝ, 0 < a ∧ a < r₁ ∧
        a * windowDeformationMax4 dev Φ (-a) ≤ 1 / max (200 * Λ) (256 * Λ ^ 3))
    (hu012 : ∀ t : ℝ, -R ≤ t → t < 0 →
      sliceCurvMax4 (dev.pullbackMetric Φ) 0 t +
        sliceCurvMax4 (dev.pullbackMetric Φ) 1 t +
        sliceCurvMax4 (dev.pullbackMetric Φ) 2 t ≤ C_boot * (-t) ^ (-(16 : ℝ) / 100)) :
    Nonempty (NormalGeodesicAnchorData4 dev R Λ Φ W) := by
  let g4 := dev.pullbackMetric Φ
  let K_extra := max (200 * Λ) (256 * Λ ^ 3)
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, _, _, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hadm_fields := contDiffOn_adm_fields4 hU_adm hg4_cd hvac.lorentzian
  have hdef_cont : ContinuousOn (observerDeformationNorm4 g4) (windowAdmOpen4 W) :=
    hadm_fields.2.2.2.2.2.2.2.mono fun p hp => ⟨hp, hp.2.det_pos⟩
  let C_tidal : ℝ := 16 * Λ * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)
  have hCtidal_pos : 0 < C_tidal := by
    dsimp [C_tidal]
    have hR_pow : 0 < R ^ ((1 : ℝ) / 10000) := Real.rpow_pos_of_pos hR _
    positivity
  let r₁ : ℝ := min R (min 1 (1 / (2000 * Λ ^ 3 * C_tidal)))
  have hr₁_pos : 0 < r₁ := by
    dsimp [r₁]
    exact lt_min hR (lt_min zero_lt_one (by positivity))
  have hr₁_le_R : r₁ ≤ R := min_le_left _ _
  have hr₁_le_1 : r₁ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr₁_le_inv : r₁ ≤ 1 / (2000 * Λ ^ 3 * C_tidal) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨a, ha_pos, ha_lt_r₁, haH_le⟩ := hanchor r₁ hr₁_pos hr₁_le_R
  have ha_le_R : a ≤ R := le_trans ha_lt_r₁.le hr₁_le_R
  have ha_le_1 : a ≤ 1 := le_trans ha_lt_r₁.le hr₁_le_1
  have ha_tidal_le : 2000 * Λ ^ 3 * C_tidal * a ≤ 1 := by
    have h1 : a ≤ 1 / (2000 * Λ ^ 3 * C_tidal) := le_trans ha_lt_r₁.le hr₁_le_inv
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2000 * Λ ^ 3 * C_tidal)
    rwa [mul_one_div_cancel (by positivity)] at h2
  obtain ⟨𝒟_open, Z, h𝒟_open, hZ_cd, hZ_zero, hball_Y, hZ_star, hZ_ode,
    hZ_orth, hZ_capture, hZ_cont_strip⟩ :=
    exists_canonical_geodesic_patch20 dev hR hΛ W ha_pos ha_le_R
  let Y_adm : Set Vec3 := {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W}
  have hZ_adm : ∀ p ∈ 𝒟_open, state20Pos (Z p) ∈ windowAdmOpen4 W := fun p hp => (hZ_star p hp).2.1
  obtain ⟨hpos_cd, hfr_cd, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W a h𝒟_open hZ_cd hZ_zero hZ_adm
  obtain ⟨_, hcov_orth_U, hvar_orth_U, hvar_decomp, hsync_eq, hJ_s, hK_s⟩ :=
    patch_gauss_and_jacobi_ode dev W a h𝒟_open hZ_cd hZ_zero hZ_star hZ_ode hZ_orth
  refine ⟨⟨C_boot, a, 𝒟_open, Z, hCboot_1, ha_pos, ha_le_R, ha_le_1,
    hexp_amp, hu012, h𝒟_open, hZ_cd, hZ_zero, hball_Y, hZ_star, hZ_ode,
    hZ_orth, hZ_capture, hZ_cont_strip, ?_⟩⟩
  intro y hy_cb s₁ hs₁ hray
  have hy_adm : y ∈ Y_adm := hball_Y y hy_cb
  obtain ⟨hp0_y, hfr0_y, hvar0_y, hcov0_y, hsync0_y⟩ := hinit0 y hy_adm
  have hp0_cone : mkSpacetimePt4 (-a) y ∈ shrinkingCone4 R :=
    ⟨by simp; linarith, by simp; linarith,
      by simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hy_cb⟩
  -- Apply `geodesicFrameSpray20_bU_bounds` along `[0, s₁]`.
  have hz0_pos : (state20Pos (Z (0, y))) 0 = -a := by
    change (patchPos4 Z (0, y)) 0 = -a; rw [hp0_y, mkSpacetimePt4_zero]
  have hz0_vel : state20Frame (Z (0, y)) 0 = admObserverVec4 g4 (state20Pos (Z (0, y))) := by
    change patchFrame4 Z (0, y) 0 = admObserverVec4 g4 (patchPos4 Z (0, y))
    rw [hp0_y, hfr0_y 0, initLorentzFrame4_zero]
  have hb_all := geodesicFrameSpray20_bU_bounds dev hR hΛ W ha_pos ha_le_R hs₁
    hz0_pos hz0_vel (fun τ hτ => (hray τ hτ).2)
    (fun τ hτ => (hZ_ode (τ, y) (hray τ hτ).1).hasDerivWithinAt)
  -- Proper-time monotonicity and `s₁ < Λ * a`.
  have hq0_mono : ∀ {τ₁ τ₂ : ℝ}, τ₁ ∈ Icc 0 s₁ → τ₂ ∈ Icc 0 s₁ → τ₁ ≤ τ₂ →
      τ₂ - τ₁ ≤ Λ * ((patchPos4 Z (τ₂, y)) 0 - (patchPos4 Z (τ₁, y)) 0) := by
    intro τ₁ τ₂ hτ₁ hτ₂ h12
    let φ_t : ℝ → ℝ := fun τ => Λ * (patchPos4 Z (τ, y)) 0 - τ
    have hφ_cont : ContinuousOn φ_t (Icc τ₁ τ₂) := by
      refine ContinuousOn.sub ?_ continuousOn_id
      refine continuousOn_const.mul ?_
      intro τ hτ
      have hc : τ ∈ Icc 0 s₁ := ⟨le_trans hτ₁.1 hτ.1, le_trans hτ.2 hτ₂.2⟩
      exact (((hb_all τ hc).2.2.2.2.1).mono (Icc_subset_Icc hτ₁.1 hτ₂.2)).continuousWithinAt
    have hφ_d : ∀ τ ∈ interior (Icc τ₁ τ₂),
        HasDerivWithinAt φ_t (Λ * (- dotProduct (patchFrame4 Z (τ, y) 0)
            ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) /
          admLapse4 g4 (patchPos4 Z (τ, y))) - 1) (interior (Icc τ₁ τ₂)) τ := by
      intro τ hτ
      have hc : τ ∈ Icc 0 s₁ :=
        ⟨le_trans hτ₁.1 (interior_subset hτ).1, le_trans (interior_subset hτ).2 hτ₂.2⟩
      have hd1 := ((hb_all τ hc).2.2.2.2.1).mono
        (Subset.trans interior_subset (Icc_subset_Icc hτ₁.1 hτ₂.2))
      exact (hd1.const_mul Λ).sub ((hasDerivAt_id τ).hasDerivWithinAt)
    have hφ_nn : ∀ τ ∈ interior (Icc τ₁ τ₂),
        0 ≤ Λ * (- dotProduct (patchFrame4 Z (τ, y) 0)
            ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) /
          admLapse4 g4 (patchPos4 Z (τ, y))) - 1 := by
      intro τ hτ
      have hc : τ ∈ Icc 0 s₁ :=
        ⟨le_trans hτ₁.1 (interior_subset hτ).1, le_trans (interior_subset hτ).2 hτ₂.2⟩
      obtain ⟨_, hb_eq_nU, _, hU0_ge, _, _⟩ := hb_all τ hc
      have hn_pos : 0 < admLapse4 g4 (state20Pos (Z (τ, y))) :=
        (hpt_adm (patchPos4 Z (τ, y)) (hcone_sub (hray τ hc).2)).1
      have hb_eq' : - dotProduct (patchFrame4 Z (τ, y) 0)
          ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) =
          admLapse4 g4 (state20Pos (Z (τ, y))) * state20Frame (Z (τ, y)) 0 0 := hb_eq_nU
      have hU0_ge' : Λ⁻¹ ≤ state20Frame (Z (τ, y)) 0 0 := hU0_ge
      change 0 ≤ Λ * (- dotProduct (patchFrame4 Z (τ, y) 0)
        ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) /
        admLapse4 g4 (state20Pos (Z (τ, y)))) - 1
      rw [hb_eq', mul_div_cancel_left₀ _ hn_pos.ne']
      have hm := mul_le_mul_of_nonneg_left hU0_ge' hΛ_pos.le
      rw [mul_inv_cancel₀ hΛ_pos.ne'] at hm
      linarith
    have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ₁ τ₂) hφ_cont hφ_d hφ_nn
      ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
    dsimp [φ_t] at hle
    linarith
  have hq0_ge_a : ∀ τ ∈ Icc 0 s₁, -a ≤ (patchPos4 Z (τ, y)) 0 := by
    intro τ hτ
    have h1 := hq0_mono ⟨le_rfl, hs₁⟩ hτ hτ.1
    rw [hp0_y, mkSpacetimePt4_zero] at h1
    have h2 : 0 ≤ Λ * ((patchPos4 Z (τ, y)) 0 - (-a)) := by linarith [hτ.1]
    have h3 := nonneg_of_mul_nonneg_right h2 hΛ_pos
    linarith
  have hs₁_lt : s₁ < Λ * a := by
    have h1 := hq0_mono ⟨le_rfl, hs₁⟩ ⟨hs₁, le_rfl⟩ hs₁
    rw [hp0_y, mkSpacetimePt4_zero] at h1
    have hq_neg : (patchPos4 Z (s₁, y)) 0 < 0 := (hray s₁ ⟨hs₁, le_rfl⟩).2.2.1
    have hmul_lt : Λ * ((patchPos4 Z (s₁, y)) 0 - (-a)) < Λ * a := by
      have : (patchPos4 Z (s₁, y)) 0 - (-a) < a := by linarith
      exact mul_lt_mul_of_pos_left this hΛ_pos
    linarith
  -- Uniform `b_U^4` bound along `[0, s₁]` from Stage-IIa exponential amplification.
  have hb4_bound : ∀ τ ∈ Icc 0 s₁,
      let qτ := patchPos4 Z (τ, y)
      let bτ := - dotProduct (patchFrame4 Z (τ, y) 0) ((g4 qτ).mulVec (admObserverVec4 g4 qτ))
      1 ≤ bτ ∧ bτ ^ 4 ≤ C_boot * (R / (-qτ 0)) ^ ((1 : ℝ) / 10000) := by
    intro τ hτ qτ bτ
    obtain ⟨_, _, hb1, _, _, hb_exp⟩ := hb_all τ hτ
    have hqτ_cone := (hray τ hτ).2
    have hqτ_ge : -a ≤ qτ 0 := hq0_ge_a τ hτ
    have hqτ_lt : qτ 0 < 0 := hqτ_cone.2.1
    obtain ⟨_, hH_nn, _⟩ :=
      continuousOn_windowDeformationMax4 dev W (neg_pos.mpr hqτ_lt) (by linarith [hqτ_cone.1])
    have hint_nn : 0 ≤ ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t :=
      intervalIntegral.integral_nonneg hqτ_ge fun t ht =>
        hH_nn t ⟨by linarith [ht.1], by simpa using ht.2⟩
    have h8K : 8 * Λ ≤ K_extra :=
      le_trans (by linarith : 8 * Λ ≤ 200 * Λ) (le_max_left _ _)
    have hb4_exp : bτ ^ 4 ≤ Real.exp (K_extra * ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t) := by
      have h1 : bτ ^ 4 ≤ (Real.exp (2 * Λ * ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hb_exp 4
      rw [← Real.exp_nat_mul] at h1
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have h8_eq : ((4 : ℕ) : ℝ) * (2 * Λ * ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t) =
          (8 * Λ) * ∫ t in (-a)..(qτ 0), windowDeformationMax4 dev Φ t := by push_cast; ring
      rw [h8_eq]
      exact mul_le_mul_of_nonneg_right h8K hint_nn
    exact ⟨hb1, le_trans hb4_exp (hexp_amp (-a) (qτ 0) (by linarith) hqτ_ge hqτ_lt)⟩
  -- Initial bounds on `J(0, y)` and `K(0, y)` at `s = 0`.
  let J_fn : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ => patchJacobiJ3 g4 Z (τ, y)
  let K_fn : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ => patchJacobiK3 g4 Z (τ, y)
  let R_fn : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ => patchTidalR3 g4 Z (τ, y)
  have hJ0_frob : frobNormSq3 (J_fn 0) ≤ 3 * Λ := by
    have h0_in : ((0 : ℝ), y) ∈ 𝒟_open := (hZ_zero y hy_adm).1
    have hJtJ : (J_fn 0)ᵀ * J_fn 0 = admSpatialBlock4 g4 (mkSpacetimePt4 (-a) y) := by
      dsimp [J_fn]; rw [← hsync_eq (0, y) h0_in, hsync0_y]
    have hcol : ∀ i : Fin 3, ∑ A : Fin 3, (J_fn 0 A i) ^ 2 ≤ Λ := by
      intro i
      let wi : Vec3 := basisVec3 i
      have hwi_norm : ‖wi‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
        · simp [wi]
        · intro j _ hne; simp [wi, hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hsp := (W.spatial_metric_bounds (mkSpacetimePt4 (-a) y) hp0_cone wi).2
      rw [hwi_norm, mul_one, ← hJtJ] at hsp
      have hquad : dotProduct (fun j => wi j) (((J_fn 0)ᵀ * J_fn 0).mulVec (fun j => wi j)) =
          ∑ A : Fin 3, (J_fn 0 A i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          wi, basisVec3_apply_eq, Fin.sum_univ_three]
        fin_cases i <;> simp [sq]
      rwa [hquad] at hsp
    dsimp [frobNormSq3]
    rw [Finset.sum_comm]
    calc ∑ i : Fin 3, ∑ A : Fin 3, (J_fn 0 A i) ^ 2
        ≤ ∑ _i : Fin 3, Λ := Finset.sum_le_sum fun i _ => hcol i
      _ = 3 * Λ := by simp
  have hK0_frob : Real.sqrt (frobNormSq3 (K_fn 0)) ≤ 2 * Λ * windowDeformationMax4 dev Φ (-a) := by
    let p₀ := mkSpacetimePt4 (-a) y
    have h0_in : ((0 : ℝ), y) ∈ 𝒟_open := (hZ_zero y hy_adm).1
    have hsym0 := hvac.lorentzian.symm p₀ hy_adm
    have hh0 : (admSpatialBlock4 g4 p₀).PosDef := W.spatial_posDef p₀ hp0_cone
    have hn0 := (hpt_adm p₀ hy_adm).1
    have hcovec0 := (admObserverCovec4_eq_and_unit g4 p₀ hsym0 hh0 hn0).1
    obtain ⟨_, hF0_det, hF0_FFt, hF0_FtGF, _, hGU_quad0, _⟩ :=
      lorentzOrthonormalFrame_props hvac.lorentzian (hZ_adm (0, y) h0_in)
        (hZ_orth (0, y) h0_in)
    have hp0_eq : patchPos4 Z (0, y) = p₀ := hp0_y
    have hU0_eq : patchFrame4 Z (0, y) 0 = admObserverVec4 g4 p₀ := by
      rw [hfr0_y 0, initLorentzFrame4_zero]
    let F₀ : Matrix (Fin 4) (Fin 4) ℝ := fun μ b => patchFrame4 Z (0, y) b μ
    have hF0_inv : F₀ * F₀⁻¹ = 1 := Matrix.mul_nonsing_inv F₀ hF0_det
    have hGT_eq0 : observerRiemannianMetric4 g4 p₀ = (F₀⁻¹)ᵀ * F₀⁻¹ := by
      have h1 : F₀ᵀ * observerRiemannianMetric4 g4 p₀ * F₀ = 1 := by
        have h := hF0_FtGF
        change F₀ᵀ * unitObserverMetric4 g4 (patchPos4 Z (0, y)) (patchFrame4 Z (0, y) 0) * F₀ = 1 at h
        rw [hp0_eq, hU0_eq, unitObserverMetric4_eq_observerRiemannianMetric4] at h
        exact h
      have hF0_invT : (F₀ᵀ)⁻¹ * F₀ᵀ = 1 := by
        rw [← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul, hF0_inv, Matrix.transpose_one]
      calc observerRiemannianMetric4 g4 p₀
          = ((F₀ᵀ)⁻¹ * F₀ᵀ) * observerRiemannianMetric4 g4 p₀ * (F₀ * F₀⁻¹) := by
              rw [hF0_invT, hF0_inv, Matrix.one_mul, Matrix.mul_one]
        _ = (F₀ᵀ)⁻¹ * (F₀ᵀ * observerRiemannianMetric4 g4 p₀ * F₀) * F₀⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (F₀⁻¹)ᵀ * F₀⁻¹ := by
              rw [h1, Matrix.mul_one, Matrix.transpose_nonsing_inv]
    have hGT_inv_eq0 : observerRiemannianInv4 g4 p₀ = F₀ * F₀ᵀ := by
      have h := hF0_FFt
      change F₀ * F₀ᵀ = unitObserverInv4 g4 (patchPos4 Z (0, y)) (patchFrame4 Z (0, y) 0) at h
      rw [hp0_eq, hU0_eq, unitObserverInv4_eq_observerRiemannianInv4] at h
      exact h.symm
    let NablaT : Matrix (Fin 4) (Fin 4) ℝ :=
      fun μ α => covDerivVec4 g4 (admObserverVec4 g4) p₀ α μ
    let M_mat : Matrix (Fin 4) (Fin 4) ℝ := F₀⁻¹ * NablaT * F₀
    have hM_frob : ∑ b : Fin 4, ∑ c : Fin 4, (M_mat b c) ^ 2 =
        observerDeformationNormSq4 g4 p₀ := by
      calc (∑ b : Fin 4, ∑ c : Fin 4, (M_mat b c) ^ 2)
          = (M_matᵀ * M_mat).trace := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
              exact Finset.sum_comm
        _ = (F₀ᵀ * NablaTᵀ * ((F₀⁻¹)ᵀ * F₀⁻¹) * NablaT * F₀).trace := by
              dsimp [M_mat]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((F₀ * F₀ᵀ) * (NablaTᵀ * observerRiemannianMetric4 g4 p₀ * NablaT)).trace := by
              rw [← hGT_eq0]
              have hcyc := Matrix.trace_mul_comm
                (F₀ᵀ * NablaTᵀ * observerRiemannianMetric4 g4 p₀ * NablaT) F₀
              rw [hcyc]; simp only [Matrix.mul_assoc]
        _ = (observerRiemannianInv4 g4 p₀ *
              (NablaTᵀ * observerRiemannianMetric4 g4 p₀ * NablaT)).trace := by
              rw [hGT_inv_eq0]
        _ = observerDeformationNormSq4 g4 p₀ := by
              have hGT_sym : ∀ μ ν : Fin 4,
                  observerRiemannianMetric4 g4 p₀ ν μ = observerRiemannianMetric4 g4 p₀ μ ν := by
                intro μ ν
                unfold observerRiemannianMetric4
                dsimp only [Matrix.of_apply]
                have hg_sym : g4 p₀ ν μ = g4 p₀ μ ν := congrFun (congrFun hsym0.eq μ) ν
                rw [hg_sym]; ring
              unfold observerDeformationNormSq4
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
                Finset.mul_sum, Finset.sum_mul]
              dsimp only [NablaT]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
              rw [hGT_sym μ ν]; ring
    have hcol_K0 : ∀ i : Fin 3,
        ∑ A : Fin 3, (K_fn 0 A i) ^ 2 ≤ Λ * observerDeformationNormSq4 g4 p₀ := by
      intro i
      let vi : Fin 4 → ℝ := fun α => basisE4 (spatialIdx4 i) α
      let wi : Fin 4 → ℝ := NablaT.mulVec vi
      have hwi_eq : wi = patchCovDerivVar4 g4 Z (0, y) i := by
        ext ρ
        rw [hcov0_y i ρ]
        dsimp [wi, NablaT, Matrix.mulVec, dotProduct, vi]
        rw [Finset.sum_eq_single (spatialIdx4 i)]
        · simp only [basisE4_apply_eq, ↓reduceIte, mul_one]; rfl
        · intro α _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hKA_le : ∑ A : Fin 3, (K_fn 0 A i) ^ 2 ≤
          dotProduct wi ((observerRiemannianMetric4 g4 p₀).mulVec wi) := by
        have hq := hGU_quad0 wi
        change dotProduct wi
            ((unitObserverMetric4 g4 (patchPos4 Z (0, y)) (patchFrame4 Z (0, y) 0)).mulVec wi) =
          (- dotProduct wi ((g4 (patchPos4 Z (0, y))).mulVec (patchFrame4 Z (0, y) 0))) ^ 2 +
            ∑ A : Fin 3,
              (dotProduct wi ((g4 (patchPos4 Z (0, y))).mulVec
                (patchFrame4 Z (0, y) (spatialIdx4 A)))) ^ 2 at hq
        rw [hp0_eq, hU0_eq, unitObserverMetric4_eq_observerRiemannianMetric4] at hq
        have hsum_eq : ∑ A : Fin 3,
            (dotProduct wi ((g4 p₀).mulVec (patchFrame4 Z (0, y) (spatialIdx4 A)))) ^ 2 =
            ∑ A : Fin 3, (K_fn 0 A i) ^ 2 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          congr 1
          dsimp [K_fn, patchJacobiK3]
          rw [hp0_eq, ← hwi_eq]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
          have h1 : g4 p₀ ν μ = g4 p₀ μ ν := congrFun (congrFun hsym0.eq μ) ν
          rw [h1]; ring
        rw [hsum_eq] at hq
        linarith [sq_nonneg (- dotProduct wi ((g4 p₀).mulVec (admObserverVec4 g4 p₀)))]
      have hwi_GT : dotProduct wi ((observerRiemannianMetric4 g4 p₀).mulVec wi) ≤
          dotProduct vi ((observerRiemannianMetric4 g4 p₀).mulVec vi) *
            observerDeformationNormSq4 g4 p₀ := by
        let ci : Fin 4 → ℝ := F₀⁻¹.mulVec vi
        have hvi_norm : dotProduct vi ((observerRiemannianMetric4 g4 p₀).mulVec vi) =
            ∑ c : Fin 4, (ci c) ^ 2 := by
          have hq1 := matrix4_quad_mul_eq F₀⁻¹ 1 vi vi
          rw [Matrix.mul_one] at hq1
          rw [hGT_eq0, ← hq1, Matrix.one_mulVec]
          simp [dotProduct, ci, sq]
        have hwi_norm : dotProduct wi ((observerRiemannianMetric4 g4 p₀).mulVec wi) =
            ∑ b : Fin 4, ((M_mat.mulVec ci) b) ^ 2 := by
          have hMc : M_mat.mulVec ci = F₀⁻¹.mulVec wi := by
            dsimp [M_mat, ci, wi]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hF0_inv, Matrix.mul_one]
          have hq1 := matrix4_quad_mul_eq F₀⁻¹ 1 wi wi
          rw [Matrix.mul_one] at hq1
          rw [hGT_eq0, ← hq1, Matrix.one_mulVec, ← hMc]
          simp [dotProduct, sq]
        rw [hwi_norm, hvi_norm, ← hM_frob]
        calc ∑ b : Fin 4, ((M_mat.mulVec ci) b) ^ 2
            ≤ ∑ b : Fin 4, (∑ c : Fin 4, (M_mat b c) ^ 2) * (∑ c : Fin 4, (ci c) ^ 2) := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [Matrix.mulVec, dotProduct]
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => M_mat b c) ci
          _ = (∑ c : Fin 4, (ci c) ^ 2) * (∑ b : Fin 4, ∑ c : Fin 4, (M_mat b c) ^ 2) := by
              rw [← Finset.sum_mul, mul_comm]
      have hvi_GT_le : dotProduct vi ((observerRiemannianMetric4 g4 p₀).mulVec vi) ≤ Λ := by
        have h1 : dotProduct vi ((observerRiemannianMetric4 g4 p₀).mulVec vi) =
            admSpatialBlock4 g4 p₀ i i := by
          unfold observerRiemannianMetric4 admSpatialBlock4
          have h0 : vi 0 = 0 := by simp [vi, (spatialIdx4_ne_zero i).symm]
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four,
            hcovec0 1, hcovec0 2, hcovec0 3, h0, mul_zero, zero_mul]
          dsimp [vi]
          fin_cases i <;> simp [spatialIdx4]
        rw [h1]
        let bi3 : Vec3 := basisVec3 i
        have hbi_norm : ‖bi3‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
          · simp [bi3]
          · intro j _ hne; simp [bi3, hne]
          · intro h; exact (h (Finset.mem_univ i)).elim
        have hsp := (W.spatial_metric_bounds p₀ hp0_cone bi3).2
        rw [hbi_norm, mul_one] at hsp
        have hdiag : dotProduct (fun j => bi3 j)
            ((admSpatialBlock4 g4 p₀).mulVec (fun j => bi3 j)) = admSpatialBlock4 g4 p₀ i i := by
          simp only [dotProduct, Matrix.mulVec, bi3, basisVec3_apply_eq, Fin.sum_univ_three]
          fin_cases i <;> simp
        rwa [← hdiag]
      exact le_trans hKA_le
        (le_trans hwi_GT (mul_le_mul_of_nonneg_right hvi_GT_le
          (by rw [← hM_frob]; exact Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    have hH_ge0 : observerDeformationNorm4 g4 p₀ ≤ windowDeformationMax4 dev Φ (-a) := by
      unfold windowDeformationMax4
      have hc_slice : ContinuousOn
          (fun x : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 (-a) x))
          (Metric.closedBall (0 : Vec3) (- (-a))) :=
        hdef_cont.comp (contDiff_mkSpacetimePt4_slice (-a)).continuous.continuousOn fun x hx =>
          hcone_sub ⟨by simp; linarith, by simp; linarith,
            by simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hx⟩
      have hbdd : BddAbove ((fun x : Vec3 =>
          observerDeformationNorm4 g4 (mkSpacetimePt4 (-a) x)) ''
            Metric.closedBall (0 : Vec3) (- (-a))) :=
        ((isCompact_closedBall (0 : Vec3) (- (-a))).image_of_continuousOn hc_slice).bddAbove
      exact le_csSup hbdd ⟨y, by simpa using hy_cb, rfl⟩
    have hdef_sq_le : observerDeformationNormSq4 g4 p₀ ≤ (windowDeformationMax4 dev Φ (-a)) ^ 2 := by
      have hnn : 0 ≤ observerDeformationNormSq4 g4 p₀ := by
        rw [← hM_frob]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hH_ge0 2
      rwa [Real.sq_sqrt hnn] at h1
    have hH_nn0 : 0 ≤ windowDeformationMax4 dev Φ (-a) :=
      le_trans (Real.sqrt_nonneg _) hH_ge0
    have hK0_sq_le : frobNormSq3 (K_fn 0) ≤ (2 * Λ * windowDeformationMax4 dev Φ (-a)) ^ 2 := by
      dsimp [frobNormSq3]
      rw [Finset.sum_comm]
      have hsum3 : ∑ i : Fin 3, ∑ A : Fin 3, (K_fn 0 A i) ^ 2 ≤
          3 * Λ * observerDeformationNormSq4 g4 p₀ := by
        calc ∑ i : Fin 3, ∑ A : Fin 3, (K_fn 0 A i) ^ 2
            ≤ ∑ _i : Fin 3, Λ * observerDeformationNormSq4 g4 p₀ :=
              Finset.sum_le_sum fun i _ => hcol_K0 i
          _ = 3 * Λ * observerDeformationNormSq4 g4 p₀ := by simp [mul_assoc]
      have h3le4 : 3 * Λ ≤ 4 * Λ ^ 2 := by nlinarith only [hΛ]
      calc ∑ i : Fin 3, ∑ A : Fin 3, (K_fn 0 A i) ^ 2
          ≤ 3 * Λ * (windowDeformationMax4 dev Φ (-a)) ^ 2 :=
            le_trans hsum3 (mul_le_mul_of_nonneg_left hdef_sq_le (by positivity))
        _ ≤ 4 * Λ ^ 2 * (windowDeformationMax4 dev Φ (-a)) ^ 2 :=
            mul_le_mul_of_nonneg_right h3le4 (sq_nonneg _)
        _ = (2 * Λ * windowDeformationMax4 dev Φ (-a)) ^ 2 := by ring
    exact le_trans (Real.sqrt_le_sqrt hK0_sq_le)
      (by rw [Real.sqrt_sq (mul_nonneg (by positivity) hH_nn0)])
  -- Barrier function `Ψ` along `[0, s₁]`.
  let F_anti : ℝ → ℝ := fun t => - ((100 : ℝ) / 83) * (-t) ^ ((83 : ℝ) / 100)
  let Ψ : ℝ → ℝ := fun τ => F_anti ((patchPos4 Z (τ, y)) 0) - F_anti (-a)
  have hΨ_zero : Ψ 0 = 0 := by
    dsimp [Ψ]; rw [hp0_y, mkSpacetimePt4_zero, sub_self]
  have hΨ_bounds : ∀ τ ∈ Icc 0 s₁, 0 ≤ Ψ τ ∧ Ψ τ ≤ 2 := by
    intro τ hτ
    have hq_ge : -a ≤ (patchPos4 Z (τ, y)) 0 := hq0_ge_a τ hτ
    have hq_lt : (patchPos4 Z (τ, y)) 0 < 0 := (hray τ hτ).2.2.1
    have h_pos1 : 0 < -(patchPos4 Z (τ, y)) 0 := neg_pos.mpr hq_lt
    have h_le_a : -(patchPos4 Z (τ, y)) 0 ≤ a := by linarith
    have hrpow_le : (-(patchPos4 Z (τ, y)) 0) ^ ((83 : ℝ) / 100) ≤ a ^ ((83 : ℝ) / 100) :=
      Real.rpow_le_rpow h_pos1.le h_le_a (by norm_num)
    have ha_pow_le1 : a ^ ((83 : ℝ) / 100) ≤ 1 :=
      Real.rpow_le_one ha_pos.le ha_le_1 (by norm_num)
    have hrpow_nn : 0 ≤ (-(patchPos4 Z (τ, y)) 0) ^ ((83 : ℝ) / 100) :=
      Real.rpow_nonneg h_pos1.le _
    dsimp [Ψ, F_anti]
    rw [neg_neg]
    exact ⟨by linarith, by linarith⟩
  let dΨ_fn : ℝ → ℝ := fun τ =>
    (-(patchPos4 Z (τ, y)) 0) ^ (-(17 : ℝ) / 100) *
      (- dotProduct (patchFrame4 Z (τ, y) 0)
          ((g4 (patchPos4 Z (τ, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (τ, y)))) /
        admLapse4 g4 (patchPos4 Z (τ, y)))
  have hΨ_deriv : ∀ τ ∈ Icc 0 s₁,
      0 ≤ dΨ_fn τ ∧
      HasDerivWithinAt Ψ (dΨ_fn τ) (Icc 0 s₁) τ ∧
      Real.sqrt (frobNormSq3 (R_fn τ)) ≤ C_tidal * dΨ_fn τ := by
    intro τ hτ
    let qτ := patchPos4 Z (τ, y)
    let bτ := - dotProduct (patchFrame4 Z (τ, y) 0) ((g4 qτ).mulVec (admObserverVec4 g4 qτ))
    have hq_cone := (hray τ hτ).2
    have hq_lt : qτ 0 < 0 := hq_cone.2.1
    have hq_ge : -a ≤ qτ 0 := hq0_ge_a τ hτ
    have h_pos1 : 0 < -qτ 0 := neg_pos.mpr hq_lt
    have h_le1 : -qτ 0 ≤ 1 := by linarith [ha_le_1]
    obtain ⟨hb1, hb4⟩ := hb4_bound τ hτ
    have hn_pos := (hpt_adm qτ (hcone_sub hq_cone)).1
    have hdΨ_nn : 0 ≤ dΨ_fn τ := by
      dsimp [dΨ_fn]
      exact mul_nonneg (Real.rpow_nonneg h_pos1.le _)
        (div_nonneg (le_trans zero_le_one hb1) hn_pos.le)
    have hF_d : HasDerivAt F_anti ((-qτ 0) ^ (-(17 : ℝ) / 100)) (qτ 0) := by
      have hneg_id : HasDerivAt (fun t : ℝ => -t) (-1) (qτ 0) := (hasDerivAt_id (qτ 0)).neg
      have hm := (hneg_id.rpow_const
        (p := (83 : ℝ) / 100) (Or.inl h_pos1.ne')).const_mul (- ((100 : ℝ) / 83))
      refine hm.congr_deriv ?_
      have hexp : (83 : ℝ) / 100 - 1 = -(17 : ℝ) / 100 := by norm_num
      rw [hexp]; ring
    have hq0_d := (hb_all τ hτ).2.2.2.2.1
    have hΨ_d : HasDerivWithinAt Ψ (dΨ_fn τ) (Icc 0 s₁) τ :=
      (hF_d.comp_hasDerivWithinAt τ hq0_d).sub_const (F_anti (-a))
    refine ⟨hdΨ_nn, hΨ_d, ?_⟩
    have horth_τ := hZ_orth (τ, y) (hray τ hτ).1
    have hR_frob := patchTidalR3_frob_le dev W hq_cone horth_τ (lt_of_lt_of_le zero_lt_one hb1)
    have hu0_le : sliceCurvMax4 g4 0 (qτ 0) ≤ C_boot * (-qτ 0) ^ (-(16 : ℝ) / 100) := by
      have hsum := hu012 (qτ 0) hq_cone.1 hq_lt
      have h1nn := sliceCurvMax4_nonneg dev W 1 ⟨hq_cone.1, hq_lt⟩
      have h2nn := sliceCurvMax4_nonneg dev W 2 ⟨hq_cone.1, hq_lt⟩
      linarith
    have hdiv_rpow : (R / (-qτ 0)) ^ ((1 : ℝ) / 10000) =
        R ^ ((1 : ℝ) / 10000) * (-qτ 0) ^ (-(1 : ℝ) / 10000) := by
      rw [div_eq_mul_inv, Real.mul_rpow hR.le (inv_nonneg.mpr h_pos1.le),
        Real.inv_rpow h_pos1.le, ← Real.rpow_neg h_pos1.le]
      norm_num
    have hpow_prod : (-qτ 0) ^ (-(1 : ℝ) / 10000) * (-qτ 0) ^ (-(16 : ℝ) / 100) ≤
        (-qτ 0) ^ (-(17 : ℝ) / 100) := by
      rw [← Real.rpow_add h_pos1]
      have hle_one : (-qτ 0) ^ ((99 : ℝ) / 10000) ≤ 1 :=
        Real.rpow_le_one h_pos1.le h_le1 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hle_one
        (Real.rpow_nonneg h_pos1.le (-(17 : ℝ) / 100))
      rw [← Real.rpow_add h_pos1, one_mul] at hmul
      convert hmul using 2; norm_num
    have hn_le : admLapse4 g4 qτ ≤ Λ := (W.lapse_bounds qτ hq_cone).2.2
    have h1_le_speed : 1 ≤ Λ * (bτ / admLapse4 g4 qτ) := by
      have hdiv_ge : Λ⁻¹ ≤ bτ / admLapse4 g4 qτ := by
        rw [inv_eq_one_div]
        exact div_le_div₀ (le_trans zero_le_one hb1) hb1 hn_pos hn_le
      have hm := mul_le_mul_of_nonneg_left hdiv_ge hΛ_pos.le
      rwa [mul_inv_cancel₀ hΛ_pos.ne'] at hm
    have hR_step1 : Real.sqrt (frobNormSq3 (R_fn τ)) ≤
        (16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) * (-qτ 0) ^ (-(17 : ℝ) / 100) := by
      have h1 : 16 * bτ ^ 4 * sliceCurvMax4 g4 0 (qτ 0) ≤
          16 * (C_boot * (R / (-qτ 0)) ^ ((1 : ℝ) / 10000)) *
            (C_boot * (-qτ 0) ^ (-(16 : ℝ) / 100)) := by
        have hm1 := mul_le_mul hb4 hu0_le
          (sliceCurvMax4_nonneg dev W 0 ⟨hq_cone.1, hq_lt⟩) (by positivity)
        linarith
      rw [hdiv_rpow] at h1
      calc Real.sqrt (frobNormSq3 (R_fn τ))
          ≤ 16 * (C_boot * (R ^ ((1 : ℝ) / 10000) * (-qτ 0) ^ (-(1 : ℝ) / 10000))) *
              (C_boot * (-qτ 0) ^ (-(16 : ℝ) / 100)) := le_trans hR_frob h1
        _ = (16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) *
              ((-qτ 0) ^ (-(1 : ℝ) / 10000) * (-qτ 0) ^ (-(16 : ℝ) / 100)) := by ring
        _ ≤ (16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) * (-qτ 0) ^ (-(17 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left hpow_prod (by positivity)
    calc Real.sqrt (frobNormSq3 (R_fn τ))
        ≤ (16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) * (-qτ 0) ^ (-(17 : ℝ) / 100) := hR_step1
      _ ≤ ((16 * C_boot ^ 2 * R ^ ((1 : ℝ) / 10000)) * (-qτ 0) ^ (-(17 : ℝ) / 100)) *
            (Λ * (bτ / admLapse4 g4 qτ)) :=
          le_mul_of_one_le_right (by
            have hpow_nn := Real.rpow_nonneg h_pos1.le (-(17 : ℝ) / 100)
            have hR_nn := Real.rpow_nonneg hR.le ((1 : ℝ) / 10000)
            positivity) h1_le_speed
      _ = C_tidal * dΨ_fn τ := by
          dsimp [C_tidal, dΨ_fn, qτ, bτ]; ring
  -- Invoke standalone `jacobi_lyapunov_matrix3_bounds` on `[0, s₁]`.
  have hJ0_quad : ∀ w : Fin 3 → ℝ,
      Λ⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w (((J_fn 0)ᵀ * J_fn 0).mulVec w) ∧
      dotProduct w (((J_fn 0)ᵀ * J_fn 0).mulVec w) ≤ Λ * (∑ i : Fin 3, (w i) ^ 2) := by
    intro w
    have h0_in : ((0 : ℝ), y) ∈ 𝒟_open := (hZ_zero y hy_adm).1
    have hJtJ : (J_fn 0)ᵀ * J_fn 0 = admSpatialBlock4 g4 (mkSpacetimePt4 (-a) y) := by
      dsimp only [J_fn]; rw [← hsync_eq (0, y) h0_in, hsync0_y]
    rw [hJtJ]
    let w_euc : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm w
    have hw_sq : ‖w_euc‖ ^ 2 = ∑ i : Fin 3, (w i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
    have hbds := W.spatial_metric_bounds (mkSpacetimePt4 (-a) y) hp0_cone w_euc
    rwa [hw_sq] at hbds
  have haH_K : a * windowDeformationMax4 dev Φ (-a) ≤ (256 * Λ ^ 3)⁻¹ := by
    have h256 : 256 * Λ ^ 3 ≤ K_extra := le_max_right _ _
    have hinv : 1 / K_extra ≤ (256 * Λ ^ 3)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) h256
    exact le_trans haH_le hinv
  obtain ⟨hsync_bounds_J, hsync_posDef_J, hJ_unit, hJ_frob_s₁, hJinv_vec, hJinv_frob, hK_frob_s₁⟩ :=
    jacobi_lyapunov_matrix3_bounds hΛ ha_pos hs₁ hs₁_lt hCtidal_pos haH_K ha_tidal_le
      hJ0_frob hJ0_quad hK0_frob hΨ_zero hΨ_bounds hΨ_deriv
      (fun τ hτ A i => hJ_s (τ, y) (hray τ hτ).1 A i)
      (fun τ hτ A i => hK_s (τ, y) (hray τ hτ).1 A i)
  have hp_s₁ := (hray s₁ ⟨hs₁, le_rfl⟩).1
  have hq_s₁_cone := (hray s₁ ⟨hs₁, le_rfl⟩).2
  have hsync_bounds : ∀ w : Fin 3 → ℝ,
      (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤
        dotProduct w ((patchSyncMetric3 g4 Z (s₁, y)).mulVec w) ∧
      dotProduct w ((patchSyncMetric3 g4 Z (s₁, y)).mulVec w) ≤
        4 * Λ * (∑ i : Fin 3, (w i) ^ 2) := by
    intro w; rw [hsync_eq (s₁, y) hp_s₁]; exact hsync_bounds_J w
  have hsync_posDef : (patchSyncMetric3 g4 Z (s₁, y)).PosDef := by
    rw [hsync_eq (s₁, y) hp_s₁]; exact hsync_posDef_J
  -- Invoke standalone `patch_DE_equiv_and_deformation_bound` at `(s₁, y)`.
  obtain ⟨hb1_s₁, hb4_s₁⟩ := hb4_bound s₁ ⟨hs₁, le_rfl⟩
  have hb_s₁_le :
      - dotProduct (patchFrame4 Z (s₁, y) 0)
          ((g4 (patchPos4 Z (s₁, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (s₁, y)))) ≤
        C_boot * (R / (-(patchPos4 Z (s₁, y)) 0)) ^ ((1 : ℝ) / 10000) := by
    let b_val := - dotProduct (patchFrame4 Z (s₁, y) 0)
      ((g4 (patchPos4 Z (s₁, y))).mulVec (admObserverVec4 g4 (patchPos4 Z (s₁, y))))
    have hb1' : 1 ≤ b_val := hb1_s₁
    have h14 : b_val ≤ b_val ^ 4 := by
      have hb2 : 1 ≤ b_val ^ 2 := by nlinarith only [hb1']
      have hb3 : 1 ≤ b_val ^ 3 := by nlinarith only [hb1', hb2]
      nlinarith only [hb1', hb3]
    exact le_trans h14 hb4_s₁
  obtain ⟨hDE_ex, hdef_U_loc⟩ :=
    patch_DE_equiv_and_deformation_bound dev hΛ ha_pos W h𝒟_open hpos_cd hfr_cd
      hZ_ode hZ_orth hcov_orth_U hvar_orth_U hvar_decomp
      hp_s₁ hq_s₁_cone hb1_s₁ hJ_unit hJinv_vec hJinv_frob hK_frob_s₁
  exact ⟨hs₁_lt, hq0_ge_a s₁ ⟨hs₁, le_rfl⟩, hq_s₁_cone.2.1, hb1_s₁, hb_s₁_le,
    hsync_bounds, hsync_posDef, hJ_unit, hJ_frob_s₁, hJinv_frob, hK_frob_s₁,
    hDE_ex, hdef_U_loc⟩

end TruthMines.Results.VacuumCumulativeContinuation
