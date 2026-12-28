module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.OpticalScreenCurrentTransfer
import TruthMines.Results.StrongCosmicCensorship.BoundaryChart
import Mathlib.Topology.Connected.PathConnected

/-!
# Globally Hyperbolic Under-Graph Localization & Component-Confined Cauchy-Horizon Boundary Emptiness

Proves `sphericalComponentFutureBoundary4_eq_empty_of_exitSet_zero`: whenever `(M, g, T)` is
globally hyperbolic (`IsGloballyHyperbolicSpacetime4 g T`) and
`volume (sphericalHorizonExitSet4 B H) = 0` holds for every adapted Lipschitz under-graph future
boundary chart `B : UnderGraphBoundaryChart4 g T g_ext ι` of a proper `C⁰` Lorentzian extension
`(M_ext, g_ext, ι)`, the component-confined Cauchy-horizon future boundary
`sphericalComponentFutureBoundary4 g T H g_ext ι` is empty (`= ∅`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 1: Lorentzian Cone Positivity & Global Hyperbolicity Bridge to `BoundaryChart` -/

/-- Same-cone strict negativity for a future-timelike vector `v₁` (`g(T, v₁) < 0`, `g(v₁, v₁) < 0`)
and a future-causal nonzero vector `v₂` (`g(T, v₂) < 0`, `g(v₂, v₂) ≤ 0`): `g(v₁, v₂) < 0`. -/
lemma timelike_causal_same_cone_neg
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {x : M}
    {t v₁ v₂ : TangentSpace I₄ x}
    (ht : g.form x t t < 0) (hv₁ : g.form x v₁ v₁ < 0) (hv₂ : g.form x v₂ v₂ ≤ 0)
    (htv₁ : g.form x t v₁ < 0) (htv₂ : g.form x t v₂ < 0) :
    g.form x v₁ v₂ < 0 := by
  let α : ℝ := g.form x t v₁ / g.form x t t
  let β : ℝ := g.form x t v₂ / g.form x t t
  have hα_pos : 0 < α := div_pos_of_neg_of_neg htv₁ ht
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg htv₂ ht
  let w₁ : TangentSpace I₄ x := v₁ - α • t
  let w₂ : TangentSpace I₄ x := v₂ - β • t
  have horth₁ : g.form x t w₁ = 0 := by
    dsimp [w₁, α]; simp [smul_eq_mul, div_mul_cancel₀ _ ht.ne]
  have horth₂ : g.form x t w₂ = 0 := by
    dsimp [w₂, β]; simp [smul_eq_mul, div_mul_cancel₀ _ ht.ne]
  let g_c0 : ContinuousLorentzianMetric4 M :=
    { form := g.form
      continuous_form := g.smooth_form.continuous
      symmetric := g.symmetric
      nondegenerate := g.nondegenerate
      index_one := g.index_one }
  have hperp_nn : ∀ w : TangentSpace I₄ x, g.form x t w = 0 → 0 ≤ g.form x w w := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (continuousMetric_positive_perpendicular g_c0 ht hw0 hw).le
  have hw₁_eq : g.form x v₁ v₁ = g.form x w₁ w₁ + α ^ 2 * g.form x t t := by
    have hv : v₁ = w₁ + α • t := by simp [w₁]
    conv_lhs => rw [hv]
    simp [horth₁, g.symmetric x w₁ t, smul_eq_mul]; ring
  have hw₂_eq : g.form x v₂ v₂ = g.form x w₂ w₂ + β ^ 2 * g.form x t t := by
    have hv : v₂ = w₂ + β • t := by simp [w₂]
    conv_lhs => rw [hv]
    simp [horth₂, g.symmetric x w₂ t, smul_eq_mul]; ring
  have hprod_eq : g.form x v₁ v₂ = g.form x w₁ w₂ + α * β * g.form x t t := by
    have hv1 : v₁ = w₁ + α • t := by simp [w₁]
    have hv2 : v₂ = w₂ + β • t := by simp [w₂]
    conv_lhs => rw [hv1, hv2]
    simp [horth₁, horth₂, g.symmetric x w₁ t, smul_eq_mul]; ring
  have hw₁_lt : g.form x w₁ w₁ < α ^ 2 * (-g.form x t t) := by linarith [hv₁, hw₁_eq]
  have hw₂_le : g.form x w₂ w₂ ≤ β ^ 2 * (-g.form x t t) := by linarith [hv₂, hw₂_eq]
  have hw₁_nn : 0 ≤ g.form x w₁ w₁ := hperp_nn w₁ horth₁
  have hw₂_nn : 0 ≤ g.form x w₂ w₂ := hperp_nn w₂ horth₂
  -- Cauchy-Schwarz: g(w₁, w₂) ≤ α * β * (-g(t, t)) with strict inequality since g(w₁, w₁) < α²(-g(t,t))
  have horth_comb : g.form x t (β • w₁ - α • w₂) = 0 := by
    simp [horth₁, horth₂, smul_eq_mul]
  have hcomb_nn : 0 ≤ g.form x (β • w₁ - α • w₂) (β • w₁ - α • w₂) :=
    hperp_nn _ horth_comb
  have hcomb_exp : g.form x (β • w₁ - α • w₂) (β • w₁ - α • w₂) =
      β ^ 2 * g.form x w₁ w₁ - 2 * α * β * g.form x w₁ w₂ + α ^ 2 * g.form x w₂ w₂ := by
    simp [g.symmetric x w₂ w₁, smul_eq_mul]; ring
  rw [hcomb_exp] at hcomb_nn
  have h1 : β ^ 2 * g.form x w₁ w₁ < α ^ 2 * β ^ 2 * (-g.form x t t) := by
    have hb2 : 0 < β ^ 2 := sq_pos_of_pos hβ_pos
    nlinarith [hw₁_lt, hb2]
  have h2 : α ^ 2 * g.form x w₂ w₂ ≤ α ^ 2 * β ^ 2 * (-g.form x t t) := by
    have ha2 : 0 ≤ α ^ 2 := sq_nonneg α
    nlinarith [hw₂_le, ha2]
  have h3 : 2 * α * β * g.form x w₁ w₂ < 2 * α ^ 2 * β ^ 2 * (-g.form x t t) := by
    linarith [hcomb_nn, h1, h2]
  have hab_pos : 0 < 2 * α * β := by positivity
  have hcs : g.form x w₁ w₂ < α * β * (-g.form x t t) := by
    nlinarith [h3, hab_pos]
  linarith [hprod_eq, hcs]

private def toSCMetric4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) :
    TruthMines.StrongCosmicCensorship.ContinuousLorentzianMetric4 M_ext where
  form := g_ext.form
  continuous_form := g_ext.continuous_form
  symmetric := g_ext.symmetric
  nondegenerate := g_ext.nondegenerate
  index_one := g_ext.index_one

private def toSCTimeOrient4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) :
    TruthMines.StrongCosmicCensorship.TimeOrientation4 g where
  vec := T.field
  continuous_vec := T.continuous
  timelike := T.timelike

private lemma joinTimeSpatial4_toSC_eq (t : ℝ) (x : Vec3) :
    TruthMines.StrongCosmicCensorship.joinTimeSpatial4 t x = joinTimeSpatial4 t x := by
  ext a
  refine Fin.cases ?_ (fun i => ?_) a
  · rfl
  · fin_cases i <;> rfl

private lemma toSCProperC0
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι) :
    TruthMines.StrongCosmicCensorship.IsProperC0Extension4 g (toSCMetric4 g_ext) ι where
  smooth_emb := hc0.smooth_emb
  injective := hc0.injective
  isOpenMap := hc0.isOpenMap
  proper_range := hc0.proper_range
  isometry := hc0.isometry

private lemma cMetricInChart4_toSC_eq
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (c : OpenPartialHomeomorph M_ext Vec4)
    (y : Vec4) (a b : Fin 4) :
    TruthMines.StrongCosmicCensorship.cMetricInChart4 (toSCMetric4 g_ext) c y a b =
      cMetricInChart4 g_ext c y a b := by
  dsimp [TruthMines.StrongCosmicCensorship.cMetricInChart4, cMetricInChart4, toSCMetric4]
  rw [← basisVec4_eq_bhu a, ← basisVec4_eq_bhu b]

private lemma minkowskiInvMat4_eq_minkowskiMat4 (a b : Fin 4) :
    TruthMines.StrongCosmicCensorship.minkowskiInvMat4 a b = minkowskiMat4 a b := by
  fin_cases a <;> fin_cases b <;>
    simp [TruthMines.StrongCosmicCensorship.minkowskiInvMat4, minkowskiMat4]

private lemma hasCompactCausalDiamonds4_of_globallyHyperbolic
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T) :
    TruthMines.StrongCosmicCensorship.HasCompactCausalDiamonds4 g (toSCTimeOrient4 T) := by
  intro x₀ x₁
  have hcomp : IsCompact (T.causalDiamond x₀ x₁) := h_gh.compact_diamonds x₀ x₁
  refine hcomp.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ hcomp.isClosed
  rintro z ⟨β, hβ_sm, hβ0, hβ1, htime, t, ht, rfl⟩
  let piece : SmoothCurvePiece I₄ x₀ x₁ :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := β
      start_eq := hβ0
      finish_eq := hβ1
      smooth := fun τ _ => hβ_sm.contMDiffAt }
  have hc : piece.IsFutureCausal T := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := htime τ hτ
    have h1' : g.form (β τ) (curveVelocity (I := I₄) β τ) (curveVelocity (I := I₄) β τ) < 0 := h1
    have h2' : g.form (β τ) (T.field (β τ)) (curveVelocity (I := I₄) β τ) < 0 := h2
    refine ⟨⟨h1'.le, h2'.le⟩, fun h0 => ?_⟩
    change curveVelocity (I := I₄) β τ = 0 at h0
    rw [h0] at h1'
    simp at h1'
  exact piece.causal_between hc ht

/-! ## Section 2: Component-Confined First-Exit `UnderGraphBoundaryChart4` Construction -/

set_option maxHeartbeats 800000 in
/-- At any `p_ext ∈ sphericalComponentFutureBoundary4 g T H g_ext ι` of a globally hyperbolic
spacetime `(M, g, T)`, there exists an adapted `UnderGraphBoundaryChart4 g T g_ext ι` whose open
under-graph region maps under `B.c.symm` into `ι '' {q ∈ H.collarSet | H.u_coord q ≤ u₂}` for some
`u₂ < H.u_f`. -/
lemma exists_component_underGraphBoundaryChart4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (hp_ext : p_ext ∈ sphericalComponentFutureBoundary4 g T H g_ext ι) :
    ∃ (B : UnderGraphBoundaryChart4 g T g_ext ι) (u₂ : ℝ),
      u₂ < H.u_f ∧
      ∀ x ∈ Metric.ball (0 : Vec3) B.r, ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
        B.c.symm (joinTimeSpatial4 t x) ∈ ι '' {q ∈ H.collarSet | H.u_coord q ≤ u₂} := by
  rcases hp_ext with ⟨hp_not_range, γ, U_ext, s₀, u₂, hγ_smooth, hγ1, hU_open, hp_U,
    hs₀, hu₂_lt, hγ_time, hγ_fut, hγ_in_U, hcomp_sub⟩
  have h_diam := hasCompactCausalDiamonds4_of_globallyHyperbolic h_gh
  have hc0_sc := toSCProperC0 hc0
  obtain ⟨c_al, hc_al, ε₀, R₁, σ_γ, hε₀_pos, hR₁_pos, hdisj_U, hp1_src, hc1_zero,
      hcyl_target, _, hM_near, hσ_cd, hσ_0, hσ_deriv_pos, hσ_range, hσ_axis⟩ :=
    exists_alignedNearlyMinkowskiChart4 g_ext hγ_smooth (hγ_time 1 ⟨zero_le_one, le_rfl⟩)
      hU_open.isClosed_compl (by rw [hγ1]; exact fun h => h hp_U) hs₀.2
  have hp_src : p_ext ∈ c_al.source := hγ1 ▸ hp1_src
  have hc_zero : c_al p_ext = 0 := hγ1 ▸ hc1_zero
  have hsrc_sub_U : c_al.source ⊆ U_ext := by
    intro q hq
    by_contra hnot
    exact Set.disjoint_left.mp hdisj_U hq hnot
  let h₀ : ℝ := min (ε₀ / 16) (R₁ / 16)
  have hh₀_pos : 0 < h₀ := lt_min (by positivity) (by positivity)
  have hh₀_ε₀ : 16 * h₀ ≤ ε₀ := by have : h₀ ≤ ε₀ / 16 := min_le_left _ _; linarith
  have hh₀_R₁ : 16 * h₀ ≤ R₁ := by have : h₀ ≤ R₁ / 16 := min_le_right _ _; linarith
  let R_ball : ℝ := 7 * h₀
  have hR_ball_pos : 0 < R_ball := by dsimp [R_ball]; positivity
  have hball_sub_cyl : Metric.ball (0 : Vec4) R_ball ⊆ cylSet4 ε₀ R₁ := by
    intro y hy
    have hyn : ‖y‖ < 7 * h₀ := by simpa [Metric.mem_ball, dist_zero_right, R_ball] using hy
    have hy0 : |y 0| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
    have hys : ‖spatialProj4 y‖ ≤ ‖y‖ := by
      have hsq := norm_sq_vec4_split y
      nlinarith [sq_nonneg (y 0), norm_nonneg y, norm_nonneg (spatialProj4 y)]
    exact ⟨by linarith, by linarith⟩
  have hball_target : Metric.ball (0 : Vec4) R_ball ⊆ c_al.target :=
    hball_sub_cyl.trans hcyl_target
  have hM_near_sc : ∀ y ∈ Metric.ball (0 : Vec4) R_ball, ∀ a b : Fin 4,
      |TruthMines.StrongCosmicCensorship.cMetricInChart4 (toSCMetric4 g_ext) c_al y a b -
        TruthMines.StrongCosmicCensorship.minkowskiInvMat4 a b| ≤ 1 / 500 := by
    intro y hy a b
    rw [cMetricInChart4_toSC_eq, minkowskiInvMat4_eq_minkowskiMat4]
    exact hM_near y (hball_sub_cyl hy) a b
  have hcyl_in_ball : cylSet4 (5 * h₀) (3 * h₀) ⊆ Metric.ball (0 : Vec4) R_ball :=
    cylSet4_subset_ball (by positivity) (by positivity) (by dsimp [R_ball]; nlinarith) hR_ball_pos
  let r_sp : ℝ := h₀ / 64
  have hr_sp_pos : 0 < r_sp := by dsimp [r_sp]; positivity
  -- Stem lifting to M on [-4 h₀, 0)
  have hstem_ex : ∀ y₀ ∈ Set.Ico (-4 * h₀) 0,
      ∃ x_y : M, ι x_y = γ (σ_γ y₀) ∧
        ι x_y ∈ c_al.source ∧
        c_al (ι x_y) = joinTimeSpatial4 y₀ 0 ∧
        g_ext.form (ι x_y) (mfderiv I₄ I₄ ι x_y (T.field x_y))
          (AtlasChart.field c_al (basisVec4 0) (ι x_y)) < 0 := by
    intro y₀ hy₀
    have hy₀_Ico : y₀ ∈ Set.Ico (-ε₀) 0 := ⟨by linarith [hy₀.1], hy₀.2⟩
    have hσ_in : σ_γ y₀ ∈ Set.Ioo s₀ 1 := hσ_range y₀ hy₀_Ico
    have hs_Ico01 : σ_γ y₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨hs₀.1.trans hσ_in.1.le, hσ_in.2⟩
    obtain ⟨x_y, hx_eq, hx_fut⟩ := hγ_fut (σ_γ y₀) hs_Ico01
    obtain ⟨hsrc_γ, hc_γ⟩ := hσ_axis y₀ ⟨hy₀_Ico.1, hy₀_Ico.2.le⟩
    refine ⟨x_y, hx_eq, hx_eq.symm ▸ hsrc_γ, hx_eq.symm ▸ hc_γ, ?_⟩
    have hσ_cdAt : ContDiffAt ℝ (⊤ : ℕ∞) σ_γ y₀ :=
      hσ_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩)
    have hσ_mdAt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ_γ y₀ :=
      (contMDiffAt_iff_contDiffAt.mpr hσ_cdAt).mdifferentiableAt (by simp)
    have hcomp_γσ : curveVelocity (I := I₄) (γ ∘ σ_γ) y₀ =
        (deriv σ_γ y₀) • curveVelocity (I := I₄) γ (σ_γ y₀) := by
      have h_eq := mfderiv_comp y₀ (hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)) hσ_mdAt
      have h_app : curveVelocity (I := I₄) (γ ∘ σ_γ) y₀ =
          mfderiv 𝓘(ℝ, ℝ) I₄ γ (σ_γ y₀) (fderiv ℝ σ_γ y₀ (1 : ℝ)) := by
        dsimp [curveVelocity]; rw [h_eq, mfderiv_eq_fderiv]; rfl
      rw [h_app]
      let one_tg : TangentSpace 𝓘(ℝ, ℝ) (σ_γ y₀) := (1 : ℝ)
      have hd1 : fderiv ℝ σ_γ y₀ (1 : ℝ) = (deriv σ_γ y₀) • one_tg := by
        change fderiv ℝ σ_γ y₀ 1 = deriv σ_γ y₀ * (1 : ℝ); rw [mul_one]; rfl
      rw [hd1, map_smul]; rfl
    have hev_axis : (c_al ∘ (γ ∘ σ_γ)) =ᶠ[𝓝 y₀] fun u : ℝ => joinTimeSpatial4 u 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [hy₀.1], hy₀.2⟩ : y₀ ∈ Set.Ioo (-6 * h₀) 0)]
        with u hu
      exact (hσ_axis u ⟨by linarith [hu.1], hu.2.le⟩).2
    have hpush_vel : mfderiv I₄ I₄ c_al (γ (σ_γ y₀)) (curveVelocity (I := I₄) (γ ∘ σ_γ) y₀) =
        basisVec4 0 := by
      have hc_md : MDifferentiableAt I₄ I₄ c_al (γ (σ_γ y₀)) :=
        (contMDiffAt_of_mem_maximalAtlas hc_al hsrc_γ).mdifferentiableAt (by simp)
      have hγσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ (γ ∘ σ_γ) y₀ :=
        (hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)).comp y₀ hσ_mdAt
      have hcomp := mfderiv_comp y₀ hc_md hγσ_md
      have h1 : mfderiv I₄ I₄ c_al (γ (σ_γ y₀)) (curveVelocity (I := I₄) (γ ∘ σ_γ) y₀) =
          mfderiv 𝓘(ℝ, ℝ) I₄ (c_al ∘ (γ ∘ σ_γ)) y₀ (1 : ℝ) := by
        dsimp [curveVelocity]; rw [hcomp]; rfl
      rw [h1, mfderiv_eq_fderiv]
      change deriv (c_al ∘ (γ ∘ σ_γ)) y₀ = basisVec4 0
      rw [hev_axis.deriv_eq]
      have hlin : HasDerivAt (fun u : ℝ => joinTimeSpatialCLE4 (u, (0 : Vec3)))
          (joinTimeSpatialCLE4 (1, (0 : Vec3))) y₀ :=
        (joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp_hasDerivAt y₀
          ((hasDerivAt_id y₀).prodMk (hasDerivAt_const y₀ (0 : Vec3)))
      change deriv (fun u : ℝ => joinTimeSpatialCLE4 (u, (0 : Vec3))) y₀ = basisVec4 0
      rw [hlin.deriv]
      ext a; refine Fin.cases ?_ (fun i => ?_) a <;>
        simp [joinTimeSpatialCLE4, joinTimeSpatial4, basisVec4_apply]
    have hfield_eq : AtlasChart.field c_al (basisVec4 0) (γ (σ_γ y₀)) =
        curveVelocity (I := I₄) (γ ∘ σ_γ) y₀ := by
      obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c_al hc_al hsrc_γ
      apply Jc.injective
      change Jc.toContinuousLinearMap (AtlasChart.field c_al (basisVec4 0) (γ (σ_γ y₀))) =
        Jc.toContinuousLinearMap (curveVelocity (I := I₄) (γ ∘ σ_γ) y₀)
      rw [hJc]; unfold mvfderiv; simp only [ContinuousLinearMap.comp_apply]; congr 1
      rw [AtlasChart.push_field c_al hc_al (basisVec4 0) hsrc_γ, hpush_vel]
    rw [hx_eq, hfield_eq, hcomp_γσ, map_smul, smul_eq_mul, ← hx_eq]
    exact mul_neg_of_pos_of_neg (hσ_deriv_pos y₀ ⟨hy₀_Ico.1, hy₀_Ico.2.le.trans hε₀_pos.le⟩) hx_fut
  -- Step A: past cone (-h₀ ≤ z₀ < 0, (7/4)‖z'‖ < -z₀) lies in c_al(range ι)
  have h_stepA : ∀ (z₀ : ℝ) (z' : Vec3),
      -h₀ ≤ z₀ → z₀ < 0 → ‖z'‖ ≤ h₀ / 8 → (7 / 4 : ℝ) * ‖z'‖ < -z₀ →
      c_al.symm (joinTimeSpatial4 z₀ z') ∈ Set.range ι := by
    intro z₀ z' hz₀_lo hz₀_hi hz'_bd hcone_z
    let gap : ℝ := -z₀ - (7 / 4 : ℝ) * ‖z'‖
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    let t_top : ℝ := -gap / 4
    have ht_top_neg : t_top < 0 := by dsimp [t_top]; linarith
    have htop_gt_z₀ : z₀ < t_top := by dsimp [t_top, gap]; linarith [norm_nonneg z']
    have hanc_lt_z₀ : -4 * h₀ < z₀ := by linarith
    have hsl1 : ‖z' - (0 : Vec3)‖ ≤ (5 / 8 : ℝ) * (z₀ - (-4 * h₀)) := by rw [sub_zero]; linarith
    have hsl2 : ‖(0 : Vec3) - z'‖ ≤ (5 / 8 : ℝ) * (t_top - z₀) := by
      rw [zero_sub, norm_neg]; dsimp [t_top, gap]; linarith [norm_nonneg z']
    obtain ⟨σ, hσ_smooth, hσ₀, hσ₁, hσ₂, hσ_slope, hσ_approx⟩ :=
      exists_threePoint_spatial_curve4 hanc_lt_z₀ htop_gt_z₀ hh₀_pos hsl1 hsl2
    obtain ⟨α₁, hα₁_def, hα₁_smooth, hα₁_0, hα₁_1, hα₁_mid, hα₁_cone⟩ :=
      TruthMines.StrongCosmicCensorship.reparam_spatial_curve_on_unit4
        (hanc_lt_z₀.trans htop_gt_z₀) hσ_smooth hσ_slope
    obtain ⟨β₀, hβ₀_def, hβ₀_smooth, hβ₀_0, hβ₀_1, _, hβ₀_cone⟩ :=
      TruthMines.StrongCosmicCensorship.reparam_spatial_curve_on_unit4
        (hanc_lt_z₀.trans htop_gt_z₀)
        (contDiff_const (c := (0 : Vec3))) (fun _ => by rw [deriv_const, norm_zero]; norm_num)
    simp only [joinTimeSpatial4_toSC_eq] at hα₁_def hα₁_0 hα₁_1 hα₁_mid hβ₀_def hβ₀_0 hβ₀_1
    obtain ⟨x_anc, _, hx_anc_src, hc_anc, hT_anc⟩ :=
      hstem_ex (-4 * h₀) ⟨le_rfl, by linarith⟩
    obtain ⟨x_top, _, hx_top_src, hc_top, _⟩ :=
      hstem_ex t_top ⟨by dsimp [t_top, gap]; linarith [norm_nonneg z'], ht_top_neg⟩
    have hT_anc_sc : (toSCMetric4 g_ext).form (ι x_anc)
        (mfderiv I₄ I₄ ι x_anc ((toSCTimeOrient4 T).vec x_anc))
        (AtlasChart.field c_al (TruthMines.BlackHoleUniqueness.basisVec4 0) (ι x_anc)) < 0 := by
      rw [← basisVec4_eq_bhu 0]; exact hT_anc
    have hβ₀_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1, β₀ u ∈ Metric.ball (0 : Vec4) R_ball := by
      intro u hu; apply hcyl_in_ball; rw [hβ₀_def u]
      have htu_lo : -4 * h₀ ≤ -4 * h₀ + u * (t_top - (-4 * h₀)) := by
        linarith [mul_nonneg hu.1 (by linarith : 0 ≤ t_top - (-4 * h₀))]
      have htu_hi : -4 * h₀ + u * (t_top - (-4 * h₀)) ≤ t_top := by
        linarith [mul_le_of_le_one_left (by linarith : 0 ≤ t_top - (-4 * h₀)) hu.2]
      refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
        by rw [spatialProj4_joinTimeSpatial4, norm_zero]; positivity⟩
    have hβ₀_range : ∀ u ∈ Set.Icc (0 : ℝ) 1, c_al.symm (β₀ u) ∈ Set.range ι := by
      intro u hu; rw [hβ₀_def u]
      let t_u : ℝ := -4 * h₀ + u * (t_top - (-4 * h₀))
      have htu : t_u ∈ Set.Ico (-4 * h₀) 0 := by
        dsimp [t_u]
        exact ⟨by linarith [mul_nonneg hu.1 (by linarith : 0 ≤ t_top - (-4 * h₀))],
          by linarith [mul_le_of_le_one_left (by linarith : 0 ≤ t_top - (-4 * h₀)) hu.2]⟩
      obtain ⟨x_u, _, hx_u_src, hc_u, _⟩ := hstem_ex t_u htu
      change c_al.symm (joinTimeSpatial4 t_u 0) ∈ Set.range ι
      rw [← hc_u, c_al.left_inv hx_u_src]; exact ⟨x_u, rfl⟩
    have hα₁_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1, α₁ u ∈ Metric.ball (0 : Vec4) R_ball := by
      intro u hu; apply hcyl_in_ball; rw [hα₁_def u]
      let t_u : ℝ := -4 * h₀ + u * (t_top - (-4 * h₀))
      have htu_lo : -4 * h₀ ≤ t_u := by
        dsimp [t_u]; linarith [mul_nonneg hu.1 (by linarith : 0 ≤ t_top - (-4 * h₀))]
      have htu_hi : t_u ≤ t_top := by
        dsimp [t_u]; linarith [mul_le_of_le_one_left (by linarith : 0 ≤ t_top - (-4 * h₀)) hu.2]
      have hL_bd : ‖brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u‖ ≤ 3 * (h₀ / 8) :=
        norm_brokenSpatialLine4_le hanc_lt_z₀ htop_gt_z₀
          (by rw [norm_zero]; positivity) hz'_bd (by rw [norm_zero]; positivity) htu_lo htu_hi
      have hσ_bd : ‖σ t_u‖ < 2 * h₀ := by
        have hap := hσ_approx t_u
        have htri : ‖σ t_u‖ ≤ ‖σ t_u - brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u‖ +
            ‖brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u‖ := by
          have heq : σ t_u = (σ t_u - brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u) +
              brokenSpatialLine4 (-4 * h₀) z₀ t_top 0 z' 0 t_u := by abel
          (conv_lhs => rw [heq]); exact norm_add_le _ _
        linarith
      refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
        by rw [spatialProj4_joinTimeSpatial4]; linarith⟩
    have hall := TruthMines.StrongCosmicCensorship.linear_cone_homotopy_mem_range4
      hc0_sc h_diam hc_al hR_ball_pos hball_target hM_near_sc
      hx_anc_src hx_top_src hT_anc_sc hβ₀_smooth hα₁_smooth
      (by rw [hβ₀_0, hc_anc]) (by rw [hβ₀_1, hc_top])
      (by rw [hα₁_0, hσ₀, hc_anc]) (by rw [hα₁_1, hσ₂, hc_top])
      hβ₀_ball hα₁_ball hβ₀_range (fun u _ => hβ₀_cone u) (fun u _ => hα₁_cone u)
    obtain ⟨hu_mid, hval_mid⟩ := hα₁_mid z₀ ⟨hanc_lt_z₀.le, htop_gt_z₀.le⟩
    have hmem_mid := hall _ hu_mid
    rwa [hval_mid, hσ₁] at hmem_mid
  -- Step B: cone comparison between vertical segments
  obtain ⟨x_base, _, hx_base_src, hc_base, hT_base⟩ :=
    hstem_ex (-h₀) ⟨by linarith, by linarith⟩
  have hT_base_sc : (toSCMetric4 g_ext).form (ι x_base)
      (mfderiv I₄ I₄ ι x_base ((toSCTimeOrient4 T).vec x_base))
      (AtlasChart.field c_al (TruthMines.BlackHoleUniqueness.basisVec4 0) (ι x_base)) < 0 := by
    rw [← basisVec4_eq_bhu 0]; exact hT_base
  have h_stepB : ∀ (z₀ T_hi : ℝ) (y'₁ y'₂ : Vec3),
      -h₀ / 8 ≤ z₀ → z₀ ≤ h₀ / 8 → -h₀ / 8 ≤ T_hi → T_hi ≤ h₀ / 8 →
      ‖y'₁‖ ≤ r_sp → ‖y'₂‖ ≤ r_sp →
      z₀ + (7 / 4 : ℝ) * ‖y'₂ - y'₁‖ < T_hi →
      (∀ t ∈ Set.Icc (-h₀ / 4) T_hi, c_al.symm (joinTimeSpatial4 t y'₂) ∈ Set.range ι) →
      c_al.symm (joinTimeSpatial4 z₀ y'₁) ∈ Set.range ι := by
    intro z₀ T_hi y'₁ y'₂ hz₀_lo hz₀_hi hT_lo hT_hi hy'₁ hy'₂ hcone_T hseg_in
    let cp_b := pullbackChart4 hc0 c_al hc_al x_base
    have hseg_compact : IsCompact ((fun t : ℝ => joinTimeSpatial4 t y'₂) '' Set.Icc (-h₀ / 4) T_hi) :=
      isCompact_Icc.image (continuous_joinTimeSpatial4.comp (continuous_id.prodMk continuous_const))
    have hseg_sub_cp : ((fun t : ℝ => joinTimeSpatial4 t y'₂) '' Set.Icc (-h₀ / 4) T_hi) ⊆
        cp_b.target := by
      rintro _ ⟨t, ht, rfl⟩
      have htc : joinTimeSpatial4 t y'₂ ∈ cylSet4 ε₀ R₁ :=
        ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hy'₂; linarith⟩
      exact ⟨hcyl_target htc, hseg_in t ht⟩
    obtain ⟨ε_seg, hε_seg_pos, hε_seg_sub⟩ :=
      hseg_compact.exists_thickening_subset_open cp_b.open_target hseg_sub_cp
    let ε_tol0 : ℝ := min (ε_seg / 2) (h₀ / 64)
    have hε_tol0_pos : 0 < ε_tol0 := lt_min (half_pos hε_seg_pos) (by positivity)
    have ht0_b : -h₀ < -h₀ / 4 := by linarith
    have ht1_b : -h₀ / 4 < T_hi := by linarith
    have hsl1_b : ‖y'₂ - (0 : Vec3)‖ ≤ (5 / 8 : ℝ) * (-h₀ / 4 - (-h₀)) := by
      rw [sub_zero]; dsimp [r_sp] at hy'₂; linarith
    have hsl2_b : ‖y'₂ - y'₂‖ ≤ (5 / 8 : ℝ) * (T_hi - (-h₀ / 4)) := by
      rw [sub_self, norm_zero]; positivity
    obtain ⟨σ_b, hσ_b_smooth, hσ_b0, _, hσ_b2, hσ_b_slope, hσ_b_approx⟩ :=
      exists_threePoint_spatial_curve4 ht0_b ht1_b hε_tol0_pos hsl1_b hsl2_b
    obtain ⟨β₀, hβ₀_def, hβ₀_smooth, hβ₀_0, hβ₀_1, _, hβ₀_cone⟩ :=
      TruthMines.StrongCosmicCensorship.reparam_spatial_curve_on_unit4
        (ht0_b.trans ht1_b) hσ_b_smooth hσ_b_slope
    simp only [joinTimeSpatial4_toSC_eq] at hβ₀_def hβ₀_0 hβ₀_1
    have hβ₀_in : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        β₀ u ∈ Metric.ball (0 : Vec4) R_ball ∧ c_al.symm (β₀ u) ∈ Set.range ι := by
      intro u hu; rw [hβ₀_def u]
      let t_u : ℝ := -h₀ + u * (T_hi - (-h₀))
      have htu_lo : -h₀ ≤ t_u := by
        dsimp [t_u]; linarith [mul_nonneg hu.1 (by linarith : 0 ≤ T_hi - (-h₀))]
      have htu_hi : t_u ≤ T_hi := by
        dsimp [t_u]; linarith [mul_le_of_le_one_left (by linarith : 0 ≤ T_hi - (-h₀)) hu.2]
      by_cases hmid : t_u ≤ -h₀ / 4
      · have hL_bd : ‖brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u‖ ≤ 3 * r_sp :=
          norm_brokenSpatialLine4_le ht0_b ht1_b (by rw [norm_zero]; exact hr_sp_pos.le)
            hy'₂ hy'₂ htu_lo htu_hi
        have hσ_lt : ‖σ_b t_u‖ < h₀ / 8 := by
          have hap : ‖σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u‖ < h₀ / 64 :=
            (hσ_b_approx t_u).trans_le (min_le_right _ _)
          have htri : ‖σ_b t_u‖ ≤ ‖σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u‖ +
              ‖brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u‖ := by
            have heq : σ_b t_u = (σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u) +
                brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u := by abel
            (conv_lhs => rw [heq]); exact norm_add_le _ _
          dsimp [r_sp] at hL_bd; linarith
        have hball_u : joinTimeSpatial4 t_u (σ_b t_u) ∈ Metric.ball (0 : Vec4) R_ball :=
          hcyl_in_ball ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
            by rw [spatialProj4_joinTimeSpatial4]; linarith⟩
        exact ⟨hball_u, h_stepA t_u (σ_b t_u) htu_lo (by linarith) hσ_lt.le (by linarith)⟩
      · push Not at hmid
        have hL_eq : brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi 0 y'₂ y'₂ t_u = y'₂ := by
          dsimp [brokenSpatialLine4]
          simp only [not_le.mpr hmid, ↓reduceIte, sub_self, smul_zero, add_zero]
        have hap : ‖σ_b t_u - y'₂‖ < ε_seg / 2 := by
          have h1 := hσ_b_approx t_u; rw [hL_eq] at h1
          exact h1.trans_le (min_le_left _ _)
        have hball_u : joinTimeSpatial4 t_u (σ_b t_u) ∈ Metric.ball (0 : Vec4) R_ball := by
          apply hcyl_in_ball
          have h1 : ‖σ_b t_u - y'₂‖ < h₀ / 64 := by
            have h0 := hσ_b_approx t_u; rw [hL_eq] at h0
            exact h0.trans_le (min_le_right _ _)
          have htri : ‖σ_b t_u‖ ≤ ‖σ_b t_u - y'₂‖ + ‖y'₂‖ := by
            have heq : σ_b t_u = (σ_b t_u - y'₂) + y'₂ := by abel
            (conv_lhs => rw [heq]); exact norm_add_le _ _
          refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
            by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hy'₂; linarith⟩
        have hthick : joinTimeSpatial4 t_u (σ_b t_u) ∈ Metric.thickening ε_seg
            ((fun t : ℝ => joinTimeSpatial4 t y'₂) '' Set.Icc (-h₀ / 4) T_hi) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨joinTimeSpatial4 t_u y'₂, ⟨t_u, ⟨hmid.le, htu_hi⟩, rfl⟩, ?_⟩
          rw [dist_eq_norm]
          have hdiff : joinTimeSpatial4 t_u (σ_b t_u) - joinTimeSpatial4 t_u y'₂ =
              joinTimeSpatial4 0 (σ_b t_u - y'₂) := by
            ext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatial4]
          rw [hdiff]
          calc ‖joinTimeSpatial4 0 (σ_b t_u - y'₂)‖
              ≤ |0| + ‖σ_b t_u - y'₂‖ := norm_joinTimeSpatial4_le _ _
            _ < ε_seg := by rw [abs_zero]; linarith
        exact ⟨hball_u, (hε_seg_sub hthick).2⟩
    have hThi_cyl : joinTimeSpatial4 T_hi y'₂ ∈ cylSet4 ε₀ R₁ :=
      ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
        by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hy'₂; linarith⟩
    obtain ⟨x_Thi, hx_Thi_eq⟩ := hseg_in T_hi ⟨by linarith, le_rfl⟩
    have hx_Thi_src : ι x_Thi ∈ c_al.source := by
      rw [hx_Thi_eq]; exact c_al.map_target (hcyl_target hThi_cyl)
    have hc_x_Thi : c_al (ι x_Thi) = joinTimeSpatial4 T_hi y'₂ := by
      rw [hx_Thi_eq, c_al.right_inv (hcyl_target hThi_cyl)]
    have ht0_a : -h₀ < z₀ := by linarith
    have ht1_a : z₀ < T_hi := by linarith [norm_nonneg (y'₂ - y'₁)]
    have hsl1_a : ‖y'₁ - (0 : Vec3)‖ ≤ (5 / 8 : ℝ) * (z₀ - (-h₀)) := by
      rw [sub_zero]; dsimp [r_sp] at hy'₁; linarith
    have hsl2_a : ‖y'₂ - y'₁‖ ≤ (5 / 8 : ℝ) * (T_hi - z₀) := by linarith [norm_nonneg (y'₂ - y'₁)]
    obtain ⟨σ_a, hσ_a_smooth, hσ_a0, hσ_a1, hσ_a2, hσ_a_slope, hσ_a_approx⟩ :=
      exists_threePoint_spatial_curve4 ht0_a ht1_a hh₀_pos hsl1_a hsl2_a
    obtain ⟨α₁, hα₁_def, hα₁_smooth, hα₁_0, hα₁_1, hα₁_mid, hα₁_cone⟩ :=
      TruthMines.StrongCosmicCensorship.reparam_spatial_curve_on_unit4
        (ht0_a.trans ht1_a) hσ_a_smooth hσ_a_slope
    simp only [joinTimeSpatial4_toSC_eq] at hα₁_def hα₁_0 hα₁_1 hα₁_mid
    have hα₁_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1, α₁ u ∈ Metric.ball (0 : Vec4) R_ball := by
      intro u hu; apply hcyl_in_ball; rw [hα₁_def u]
      let t_u : ℝ := -h₀ + u * (T_hi - (-h₀))
      have htu_lo : -h₀ ≤ t_u := by
        dsimp [t_u]; linarith [mul_nonneg hu.1 (by linarith : 0 ≤ T_hi - (-h₀))]
      have htu_hi : t_u ≤ T_hi := by
        dsimp [t_u]; linarith [mul_le_of_le_one_left (by linarith : 0 ≤ T_hi - (-h₀)) hu.2]
      have hL_bd : ‖brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u‖ ≤ 3 * r_sp :=
        norm_brokenSpatialLine4_le ht0_a ht1_a (by rw [norm_zero]; exact hr_sp_pos.le)
          hy'₁ hy'₂ htu_lo htu_hi
      have hσ_bd : ‖σ_a t_u‖ < 2 * h₀ := by
        have hap := hσ_a_approx t_u
        have htri : ‖σ_a t_u‖ ≤ ‖σ_a t_u - brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u‖ +
            ‖brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u‖ := by
          have heq : σ_a t_u = (σ_a t_u - brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u) +
              brokenSpatialLine4 (-h₀) z₀ T_hi 0 y'₁ y'₂ t_u := by abel
          (conv_lhs => rw [heq]); exact norm_add_le _ _
        dsimp [r_sp] at hL_bd; linarith
      refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith, by linarith⟩,
        by rw [spatialProj4_joinTimeSpatial4]; linarith⟩
    have hall := TruthMines.StrongCosmicCensorship.linear_cone_homotopy_mem_range4
      hc0_sc h_diam hc_al hR_ball_pos hball_target hM_near_sc
      hx_base_src hx_Thi_src hT_base_sc hβ₀_smooth hα₁_smooth
      (by rw [hβ₀_0, hσ_b0, hc_base]) (by rw [hβ₀_1, hσ_b2, hc_x_Thi])
      (by rw [hα₁_0, hσ_a0, hc_base]) (by rw [hα₁_1, hσ_a2, hc_x_Thi])
      (fun u hu => (hβ₀_in u hu).1) hα₁_ball (fun u hu => (hβ₀_in u hu).2)
      (fun u _ => hβ₀_cone u) (fun u _ => hα₁_cone u)
    obtain ⟨hu_mid, hval_mid⟩ := hα₁_mid z₀ ⟨ht0_a.le, ht1_a.le⟩
    have hmem_mid := hall _ hu_mid
    rwa [hval_mid, hσ_a1] at hmem_mid
  -- First-exit graph f₀ on closedBall 0 r_sp and McShane extension f
  let cp₀ := pullbackChart4 hc0 c_al hc_al x_base
  let E : Vec3 → Set ℝ := fun z =>
    {t ∈ Set.Icc (-h₀ / 4) (h₀ / 8) | c_al.symm (joinTimeSpatial4 t z) ∉ Set.range ι}
  let f₀ : Vec3 → ℝ := fun z => sInf (E z)
  have hc_symm_zero_not : c_al.symm 0 ∉ Set.range ι := by
    rw [← hc_zero, c_al.left_inv hp_src]; exact hp_not_range
  have hE_props : ∀ z ∈ Metric.closedBall (0 : Vec3) r_sp,
      IsCompact (E z) ∧ (E z).Nonempty ∧
      f₀ z ∈ E z ∧
      -(7 / 4 : ℝ) * ‖z‖ ≤ f₀ z ∧ f₀ z ≤ (7 / 4 : ℝ) * ‖z‖ ∧
      ∀ t ∈ Set.Ico (-h₀ / 4) (f₀ z), c_al.symm (joinTimeSpatial4 t z) ∈ Set.range ι := by
    intro z hz
    have hz_norm : ‖z‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hline_cyl : ∀ t ∈ Set.Icc (-h₀ / 4) (h₀ / 8),
        joinTimeSpatial4 t z ∈ cylSet4 ε₀ R₁ := fun t ht =>
      ⟨by rw [joinTimeSpatial4_zero, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hz_norm; linarith⟩
    have hE_eq_compl : E z =
        Set.Icc (-h₀ / 4) (h₀ / 8) \
          ((fun t : ℝ => joinTimeSpatial4 t z) ⁻¹' cp₀.target) := by
      ext t; simp only [E, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_preimage]
      exact ⟨fun ⟨ht, hnot⟩ => ⟨ht, fun hcp => hnot hcp.2⟩,
        fun ⟨ht, hnot_cp⟩ => ⟨ht, fun hmem => hnot_cp ⟨hcyl_target (hline_cyl t ht), hmem⟩⟩⟩
    have hE_closed : IsClosed (E z) := by
      rw [hE_eq_compl]
      exact isClosed_Icc.sdiff
        (cp₀.open_target.preimage (continuous_joinTimeSpatial4.comp
          (continuous_id.prodMk continuous_const)))
    have hE_comp : IsCompact (E z) := isCompact_Icc.of_isClosed_subset hE_closed fun _ ht => ht.1
    have hE_hit_le : ∀ T_hi : ℝ, (7 / 4 : ℝ) * ‖z‖ < T_hi → T_hi ≤ h₀ / 8 →
        ∃ t ∈ E z, t ≤ T_hi := by
      intro T_hi hT_gt hT_le
      by_contra hno; push Not at hno
      have hseg : ∀ t ∈ Set.Icc (-h₀ / 4) T_hi,
          c_al.symm (joinTimeSpatial4 t z) ∈ Set.range ι := by
        intro t ht; by_contra hnot
        exact not_lt_of_ge ht.2 (hno t ⟨⟨ht.1, ht.2.trans hT_le⟩, hnot⟩)
      have h0_mem := h_stepB 0 T_hi 0 z (by linarith) (by linarith)
        (by linarith [norm_nonneg z]) hT_le (by rw [norm_zero]; exact hr_sp_pos.le) hz_norm
        (by simpa using hT_gt) hseg
      have hj0 : joinTimeSpatial4 0 0 = 0 := by
        ext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatial4]
      rw [hj0] at h0_mem; exact hc_symm_zero_not h0_mem
    have h74_lt : (7 / 4 : ℝ) * ‖z‖ < h₀ / 8 := by dsimp [r_sp] at hz_norm; linarith
    obtain ⟨t_ex, ht_ex_E, _⟩ := hE_hit_le (h₀ / 8) h74_lt le_rfl
    have hE_ne : (E z).Nonempty := ⟨t_ex, ht_ex_E⟩
    have hf_mem : f₀ z ∈ E z := hE_closed.csInf_mem hE_ne hE_comp.bddBelow
    have hf_lo : -(7 / 4 : ℝ) * ‖z‖ ≤ f₀ z := by
      apply le_csInf hE_ne
      intro t ⟨ht_Icc, ht_not⟩
      by_contra hlt; push Not at hlt
      exact ht_not (h_stepA t z (by linarith [ht_Icc.1]) (by linarith [norm_nonneg z])
        (by dsimp [r_sp] at hz_norm; linarith) (by linarith))
    have hf_hi : f₀ z ≤ (7 / 4 : ℝ) * ‖z‖ := by
      by_contra hgt; push Not at hgt
      let T_mid : ℝ := min (h₀ / 8) (((7 / 4 : ℝ) * ‖z‖ + f₀ z) / 2)
      obtain ⟨t_hit, ht_hit_E, ht_hit_le⟩ := hE_hit_le T_mid
        (lt_min h74_lt (by linarith)) (min_le_left _ _)
      have : f₀ z ≤ t_hit := csInf_le hE_comp.bddBelow ht_hit_E
      have : T_mid ≤ ((7 / 4 : ℝ) * ‖z‖ + f₀ z) / 2 := min_le_right _ _
      linarith
    have hbelow_in : ∀ t ∈ Set.Ico (-h₀ / 4) (f₀ z),
        c_al.symm (joinTimeSpatial4 t z) ∈ Set.range ι := by
      intro t ⟨ht1, ht2⟩; by_contra hnot
      exact not_lt_of_ge (csInf_le hE_comp.bddBelow ⟨⟨ht1, ht2.le.trans hf_mem.1.2⟩, hnot⟩) ht2
    exact ⟨hE_comp, hE_ne, hf_mem, hf_lo, hf_hi, hbelow_in⟩
  have hf₀_lip2 : ∀ z₁ ∈ Metric.closedBall (0 : Vec3) r_sp,
      ∀ z₂ ∈ Metric.closedBall (0 : Vec3) r_sp,
      |f₀ z₁ - f₀ z₂| ≤ 2 * ‖z₁ - z₂‖ := by
    have hone_side : ∀ z₁ ∈ Metric.closedBall (0 : Vec3) r_sp,
        ∀ z₂ ∈ Metric.closedBall (0 : Vec3) r_sp,
        f₀ z₂ - f₀ z₁ ≤ (7 / 4 : ℝ) * ‖z₂ - z₁‖ := by
      intro z₁ hz₁ z₂ hz₂
      by_contra hgt; push Not at hgt
      have hz₁_n : ‖z₁‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁
      have hz₂_n : ‖z₂‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₂
      obtain ⟨_, _, hf₁_E, hf₁_lo, hf₁_hi, _⟩ := hE_props z₁ hz₁
      obtain ⟨_, _, _, hf₂_lo, hf₂_hi, hf₂_below⟩ := hE_props z₂ hz₂
      let T_mid : ℝ := (f₀ z₂ + (f₀ z₁ + (7 / 4 : ℝ) * ‖z₂ - z₁‖)) / 2
      have hT_gt : f₀ z₁ + (7 / 4 : ℝ) * ‖z₂ - z₁‖ < T_mid := by dsimp [T_mid]; linarith
      have hT_lt_f2 : T_mid < f₀ z₂ := by dsimp [T_mid]; linarith
      have hf₁_bds : -h₀ / 8 ≤ f₀ z₁ ∧ f₀ z₁ ≤ h₀ / 8 := by
        dsimp [r_sp] at hz₁_n; exact ⟨by linarith, by linarith⟩
      have hf₂_bds : -h₀ / 8 ≤ f₀ z₂ ∧ f₀ z₂ ≤ h₀ / 8 := by
        dsimp [r_sp] at hz₂_n; exact ⟨by linarith, by linarith⟩
      have hT_bds : -h₀ / 8 ≤ T_mid ∧ T_mid ≤ h₀ / 8 :=
        ⟨by linarith [norm_nonneg (z₂ - z₁)], by linarith⟩
      have hq_in := h_stepB (f₀ z₁) T_mid z₁ z₂ hf₁_bds.1 hf₁_bds.2
        hT_bds.1 hT_bds.2 hz₁_n hz₂_n hT_gt
        (fun t ht => hf₂_below t ⟨ht.1, ht.2.trans_lt hT_lt_f2⟩)
      exact hf₁_E.2 hq_in
    intro z₁ hz₁ z₂ hz₂
    have h74 : |f₀ z₁ - f₀ z₂| ≤ (7 / 4 : ℝ) * ‖z₁ - z₂‖ := by
      rw [abs_le]
      have h1 := hone_side z₁ hz₁ z₂ hz₂
      have h2 := hone_side z₂ hz₂ z₁ hz₁
      rw [norm_sub_rev z₂ z₁] at h1
      exact ⟨by linarith, by linarith⟩
    exact h74.trans (by nlinarith [norm_nonneg (z₁ - z₂)])
  obtain ⟨f, hf_lip, hf_eq_f₀⟩ :=
    TruthMines.StrongCosmicCensorship.exists_mcshane_extension_vec3 hr_sp_pos hf₀_lip2
  let ε_B : ℝ := h₀ / 4
  have hε_B_pos : 0 < ε_B := by dsimp [ε_B]; positivity
  have hbox_cyl : ∀ t ∈ Set.Icc (-ε_B) ε_B, ∀ x ∈ Metric.closedBall (0 : Vec3) r_sp,
      joinTimeSpatial4 t x ∈ cylSet4 ε₀ R₁ := by
    intro t ht x hx
    have hx_n : ‖x‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    refine ⟨by rw [joinTimeSpatial4_zero, abs_lt]; dsimp [ε_B] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by rw [spatialProj4_joinTimeSpatial4]; dsimp [r_sp] at hx_n; linarith⟩
  have hf_bounds : ∀ x ∈ Metric.closedBall (0 : Vec3) r_sp,
      -ε_B / 2 ≤ f x ∧ f x ≤ ε_B / 2 := by
    intro x hx
    have hx_n : ‖x‖ ≤ r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    obtain ⟨_, _, _, hlo, hhi, _⟩ := hE_props x hx
    rw [hf_eq_f₀ x hx]
    dsimp [ε_B, r_sp] at hx_n ⊢
    exact ⟨by linarith, by linarith⟩
  have hunder_range : ∀ x ∈ Metric.ball (0 : Vec3) r_sp, ∀ t ∈ Set.Ioo (-ε_B) (f x),
      c_al.symm (joinTimeSpatial4 t x) ∈ Set.range ι := by
    intro x hx t ht
    have hx_cl : x ∈ Metric.closedBall (0 : Vec3) r_sp := Metric.ball_subset_closedBall hx
    obtain ⟨_, _, _, _, _, hbelow⟩ := hE_props x hx_cl
    rw [hf_eq_f₀ x hx_cl] at ht
    exact hbelow t ⟨by dsimp [ε_B] at ht; linarith [ht.1], ht.2⟩
  -- Connectedness of under-graph set V_ug := {w | spatialProj4 w ∈ ball 0 r_sp ∧ -ε_B < w 0 < f (spatialProj4 w)}
  let V_ug : Set Vec4 :=
    {w : Vec4 | spatialProj4 w ∈ Metric.ball (0 : Vec3) r_sp ∧ -ε_B < w 0 ∧ w 0 < f (spatialProj4 w)}
  let t_anc : ℝ := -3 * ε_B / 4
  let w_anc : Vec4 := joinTimeSpatial4 t_anc 0
  have hw_anc_mem : w_anc ∈ V_ug := by
    have h0_cl : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) r_sp := Metric.mem_closedBall_self hr_sp_pos.le
    have hf0 := (hf_bounds 0 h0_cl).1
    refine ⟨by rw [spatialProj4_joinTimeSpatial4]; exact Metric.mem_ball_self hr_sp_pos, ?_, ?_⟩
    · rw [joinTimeSpatial4_zero]; dsimp [t_anc]; linarith
    · rw [joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]; dsimp [t_anc]; linarith
  have hV_ug_pconn : IsPathConnected V_ug := by
    refine ⟨w_anc, hw_anc_mem, ?_⟩
    intro w ⟨hw_x, hw_lo, hw_hi⟩
    let x := spatialProj4 w
    have hx_cl : x ∈ Metric.closedBall (0 : Vec3) r_sp := Metric.ball_subset_closedBall hw_x
    have hfx_lo := (hf_bounds x hx_cl).1
    -- Segment 1: w_anc = (t_anc, 0) to w_mid = (t_anc, x)
    let w_mid : Vec4 := joinTimeSpatial4 t_anc x
    have hp1 : JoinedIn V_ug w_anc w_mid := by
      refine JoinedIn.ofLine (f := fun s : ℝ => (1 - s) • w_anc + s • w_mid)
        ((((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn)
        (by simp) (by simp) ?_
      rintro _ ⟨s, hs, rfl⟩
      have hlin : (1 - s) • w_anc + s • w_mid = joinTimeSpatial4 t_anc (s • x) := by
        ext a; refine Fin.cases ?_ (fun i => ?_) a <;>
          simp [w_anc, w_mid, joinTimeSpatial4]
        ring
      dsimp only
      rw [hlin]
      have hsx : s • x ∈ Metric.ball (0 : Vec3) r_sp := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        have hxn : ‖x‖ < r_sp := by simpa [Metric.mem_ball, dist_zero_right] using hw_x
        exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans_lt hxn
      have hsx_cl := Metric.ball_subset_closedBall hsx
      have hfsx_lo := (hf_bounds (s • x) hsx_cl).1
      refine ⟨by rw [spatialProj4_joinTimeSpatial4]; exact hsx, ?_, ?_⟩
      · rw [joinTimeSpatial4_zero]; dsimp [t_anc]; linarith
      · rw [joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]; dsimp [t_anc]; linarith
    -- Segment 2: w_mid = (t_anc, x) to w = (w 0, x)
    have hp2 : JoinedIn V_ug w_mid w := by
      refine JoinedIn.ofLine (f := fun s : ℝ => (1 - s) • w_mid + s • w)
        ((((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn)
        (by simp) (by simp) ?_
      rintro _ ⟨s, hs, rfl⟩
      have hlin : (1 - s) • w_mid + s • w =
          joinTimeSpatial4 ((1 - s) * t_anc + s * w 0) x := by
        ext a; refine Fin.cases ?_ (fun i => ?_) a <;>
          simp [w_mid, x, joinTimeSpatial4, spatialProj4]
        ring
      dsimp only
      rw [hlin]
      have ht_anc_lo : -ε_B < t_anc := by dsimp [t_anc]; linarith
      have ht_anc_hi : t_anc < f x := by dsimp [t_anc]; linarith
      have hs1_nn : 0 ≤ 1 - s := by linarith [hs.2]
      refine ⟨by rw [spatialProj4_joinTimeSpatial4]; exact hw_x, ?_, ?_⟩
      · rw [joinTimeSpatial4_zero]
        by_cases hs0 : s = 0
        · subst hs0; linarith
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          nlinarith
      · rw [joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]
        by_cases hs0 : s = 0
        · subst hs0; linarith
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          nlinarith
    exact hp1.trans hp2
  have hV_ug_conn : IsConnected V_ug := hV_ug_pconn.isConnected
  have hV_ug_sub_tgt : V_ug ⊆ c_al.target := by
    intro w ⟨hw_x, hw_lo, hw_hi⟩
    have hx_cl := Metric.ball_subset_closedBall hw_x
    have hf_hi := (hf_bounds (spatialProj4 w) hx_cl).2
    have hcyl := hbox_cyl (w 0) ⟨hw_lo.le, by linarith⟩ (spatialProj4 w) hx_cl
    rw [joinTimeSpatial4_eta_local] at hcyl
    exact hcyl_target hcyl
  -- Image c_al.symm '' V_ug lies in connectedComponentIn (U_ext ∩ Set.range ι) (γ s₀)
  have hV_img_sub_UR : c_al.symm '' V_ug ⊆ U_ext ∩ Set.range ι := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hsrc_sub_U (c_al.map_target (hV_ug_sub_tgt hw)), ?_⟩
    have h := hunder_range (spatialProj4 w) hw.1 (w 0) ⟨hw.2.1, hw.2.2⟩
    rwa [joinTimeSpatial4_eta_local] at h
  obtain ⟨x_tanc, hx_tanc_γ, hx_tanc_src, hc_tanc, hT_tanc⟩ :=
    hstem_ex t_anc ⟨by dsimp [t_anc, ε_B]; linarith, by dsimp [t_anc, ε_B]; linarith⟩
  have hw_anc_symm : c_al.symm w_anc = γ (σ_γ t_anc) := by
    dsimp [w_anc]; rw [← hc_tanc, c_al.left_inv hx_tanc_src, hx_tanc_γ]
  have hγ_tanc_in_comp : γ (σ_γ t_anc) ∈ connectedComponentIn (U_ext ∩ Set.range ι) (γ s₀) := by
    have ht_Ico : t_anc ∈ Set.Ico (-ε₀) 0 :=
      ⟨by dsimp [t_anc, ε_B]; linarith, by dsimp [t_anc, ε_B]; linarith⟩
    have hσ_in : σ_γ t_anc ∈ Set.Ioo s₀ 1 := hσ_range t_anc ht_Ico
    have hseg_conn : IsConnected (γ '' Set.Icc s₀ (σ_γ t_anc)) :=
      (isConnected_Icc hσ_in.1.le).image γ hγ_smooth.continuous.continuousOn
    have hseg_sub : γ '' Set.Icc s₀ (σ_γ t_anc) ⊆ U_ext ∩ Set.range ι := by
      rintro _ ⟨s, hs, rfl⟩
      have hs_Ico : s ∈ Set.Ico s₀ 1 := ⟨hs.1, hs.2.trans_lt hσ_in.2⟩
      obtain ⟨x_s, hx_s, _⟩ := hγ_fut s ⟨hs₀.1.trans hs.1, hs_Ico.2⟩
      exact ⟨hγ_in_U s hs_Ico, ⟨x_s, hx_s⟩⟩
    exact hseg_conn.isPreconnected.subset_connectedComponentIn
      ⟨s₀, ⟨le_rfl, hσ_in.1.le⟩, rfl⟩ hseg_sub ⟨σ_γ t_anc, ⟨hσ_in.1.le, le_rfl⟩, rfl⟩
  have hV_img_sub_comp : c_al.symm '' V_ug ⊆ connectedComponentIn (U_ext ∩ Set.range ι) (γ s₀) := by
    have himg_conn : IsConnected (c_al.symm '' V_ug) :=
      hV_ug_conn.image c_al.symm (c_al.continuousOn_symm.mono hV_ug_sub_tgt)
    have hmem_anc : γ (σ_γ t_anc) ∈ c_al.symm '' V_ug :=
      ⟨w_anc, hw_anc_mem, hw_anc_symm⟩
    have hsub1 := himg_conn.isPreconnected.subset_connectedComponentIn hmem_anc hV_img_sub_UR
    have heq_comp : connectedComponentIn (U_ext ∩ Set.range ι) (γ (σ_γ t_anc)) =
        connectedComponentIn (U_ext ∩ Set.range ι) (γ s₀) :=
      (connectedComponentIn_eq hγ_tanc_in_comp).symm
    rwa [heq_comp] at hsub1
  -- Connectedness gives hdt_future everywhere on V_ug
  have hdt_future : ∀ p : M, ι p ∈ c_al.source →
      spatialProj4 (c_al (ι p)) ∈ Metric.ball (0 : Vec3) r_sp →
      -ε_B < c_al (ι p) 0 → c_al (ι p) 0 < f (spatialProj4 (c_al (ι p))) →
      g_ext.form (ι p) (mfderiv I₄ I₄ ι p (T.field p))
        (AtlasChart.field c_al (basisVec4 0) (ι p)) < 0 := by
    intro p hp_src' hp_x hp_lo hp_hi
    have hw_p : c_al (ι p) ∈ V_ug := ⟨hp_x, hp_lo, hp_hi⟩
    let cp_u := pullbackChart4 hc0 c_al hc_al x_tanc
    have hcp_u_atl := pullbackChart4_mem_maximalAtlas hc0 c_al hc_al x_tanc
    have hV_sub_cpu : V_ug ⊆ cp_u.target := fun w hw =>
      ⟨hV_ug_sub_tgt hw, (hV_img_sub_UR ⟨w, hw, rfl⟩).2⟩
    let φ : Vec4 → ℝ := fun w =>
      let q := cp_u.symm w
      g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
        (AtlasChart.field c_al (basisVec4 0) (ι q))
    have hφ_cont : ContinuousOn φ V_ug := by
      have hφ_eq : ∀ w ∈ V_ug,
          φ w = ∑ a : Fin 4,
            cMetricInChart4 g_ext c_al w a 0 *
              (mvfderiv I₄ cp_u (cp_u.symm w) (T.field (cp_u.symm w))) a := by
        intro w hw
        dsimp [φ]
        have hwc : w ∈ cp_u.target := hV_sub_cpu hw
        have hq_src : cp_u.symm w ∈ cp_u.source := cp_u.map_target hwc
        have hι_q : ι (cp_u.symm w) = c_al.symm w :=
          pullbackChart4_symm_ι hc0 c_al hc_al x_tanc hwc
        let v_T : Vec4 := mvfderiv I₄ cp_u (cp_u.symm w) (T.field (cp_u.symm w))
        have hT_fld : T.field (cp_u.symm w) = AtlasChart.field cp_u v_T (cp_u.symm w) := by
          apply (AtlasChart.deriv_invertible cp_u hcp_u_atl hq_src).injective
          exact (AtlasChart.push_field cp_u hcp_u_atl v_T hq_src).symm
        have hpush_T : mfderiv I₄ I₄ ι (cp_u.symm w) (T.field (cp_u.symm w)) =
            AtlasChart.field c_al v_T (ι (cp_u.symm w)) := by
          conv_lhs => rw [hT_fld]
          exact mfderiv_ι_field_pullbackChart4 hc0 c_al hc_al x_tanc hq_src v_T
        rw [hpush_T]
        conv_lhs => rw [hι_q]
        rw [cMetricInChart4_form_field4 g_ext c_al hwc.1 v_T (basisVec4 0)]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [v_T]
        simp [basisVec4_apply]
      refine (continuousOn_finsetSum Finset.univ fun a _ => ?_).congr hφ_eq
      have hMa0 : ContinuousOn (fun w => cMetricInChart4 g_ext c_al w a 0) V_ug :=
        (cMetricInChart4_continuousOn g_ext c_al hc_al a 0).mono hV_ug_sub_tgt
      let secT : M → TangentBundle I₄ M := fun q => TotalSpace.mk' Vec4 q (T.field q)
      have hvT_cont : ContinuousOn
          (fun w => (mvfderiv I₄ cp_u (cp_u.symm w) (T.field (cp_u.symm w))) a) V_ug := by
        have hvT_vec : ContinuousOn
            (fun w : Vec4 => (tangentMap I₄ I₄ cp_u (secT (cp_u.symm w))).2) V_ug := by
          intro w hw
          have hwc : w ∈ cp_u.target := hV_sub_cpu hw
          have hq_src : cp_u.symm w ∈ cp_u.source := cp_u.map_target hwc
          have htm_cont : ContinuousAt (tangentMap I₄ I₄ cp_u) (secT (cp_u.symm w)) :=
            ((contMDiffAt_of_mem_maximalAtlas hcp_u_atl hq_src).contMDiffAt_tangentMap
              (m := 0) (by simp)).continuousAt
          have hsnd_cont : Continuous (fun z : TangentBundle I₄ Vec4 => z.2) :=
            (contMDiff_snd_tangentBundle_modelSpace (n := 1) Vec4 I₄).continuous
          have hsymm_cont : ContinuousAt cp_u.symm w :=
            cp_u.continuousOn_symm.continuousAt (cp_u.open_target.mem_nhds hwc)
          have hsec_cont : ContinuousAt secT (cp_u.symm w) := T.continuous.continuousAt
          have htend : Tendsto (fun w' : Vec4 => (tangentMap I₄ I₄ cp_u (secT (cp_u.symm w'))).2)
              (𝓝 w) (𝓝 (tangentMap I₄ I₄ cp_u (secT (cp_u.symm w))).2) :=
            hsnd_cont.continuousAt.tendsto.comp
              (htm_cont.tendsto.comp (hsec_cont.tendsto.comp hsymm_cont.tendsto))
          exact htend.mono_left nhdsWithin_le_nhds
        exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).comp_continuousOn hvT_vec
      exact hMa0.mul hvT_cont
    have hφ_ne : ∀ w ∈ V_ug, φ w ≠ 0 := by
      intro w hw hzero
      let q := cp_u.symm w
      have hwc : w ∈ cp_u.target := hV_sub_cpu hw
      have hι_q : ι q = c_al.symm w := pullbackChart4_symm_ι hc0 c_al hc_al x_tanc hwc
      have hT_time : g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
          (mfderiv I₄ I₄ ι q (T.field q)) < 0 := by
        rw [hc0.isometry]; exact T.timelike q
      have he0_time : g_ext.form (ι q) (AtlasChart.field c_al (basisVec4 0) (ι q))
          (AtlasChart.field c_al (basisVec4 0) (ι q)) < 0 := by
        conv_lhs => rw [hι_q]
        rw [cMetricInChart4_form_field4 g_ext c_al hwc.1 (basisVec4 0) (basisVec4 0)]
        have hw_cyl : w ∈ cylSet4 (5 * h₀) (3 * h₀) := by
          have hw_lo : -(h₀ / 4) < w 0 := hw.2.1
          have hw_hi : w 0 < f (spatialProj4 w) := hw.2.2
          have hf_hi : f (spatialProj4 w) ≤ (h₀ / 4) / 2 :=
            (hf_bounds (spatialProj4 w) (Metric.ball_subset_closedBall hw.1)).2
          have hxn : ‖spatialProj4 w‖ < h₀ / 64 := by
            simpa [Metric.mem_ball, dist_zero_right, r_sp] using hw.1
          exact ⟨by rw [abs_lt]; exact ⟨by linarith [hh₀_pos], by linarith [hh₀_pos]⟩,
            by linarith [hh₀_pos]⟩
        have hnear0 := (abs_le.mp (hM_near w (hball_sub_cyl (hcyl_in_ball hw_cyl)) 0 0)).2
        have hm00 : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
        have hM00 : cMetricInChart4 g_ext c_al w 0 0 < 0 := by linarith
        simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
      have he0_ne : AtlasChart.field c_al (basisVec4 0) (ι q) ≠ 0 := by
        intro hz; simp [hz] at he0_time
      have hpos := continuousMetric_positive_perpendicular g_ext hT_time he0_ne hzero
      linarith
    have hφ_anc : φ w_anc < 0 := by
      dsimp [φ]
      have hsymm_eq : cp_u.symm w_anc = x_tanc := by
        apply hc0.injective
        rw [pullbackChart4_symm_ι hc0 c_al hc_al x_tanc (hV_sub_cpu hw_anc_mem),
          hw_anc_symm, hx_tanc_γ]
      rwa [hsymm_eq]
    have hφ_wp : φ (c_al (ι p)) < 0 := by
      by_contra hnot
      push Not at hnot
      have hpos : 0 < φ (c_al (ι p)) := lt_of_le_of_ne hnot (hφ_ne _ hw_p).symm
      have hmem0 : (0 : ℝ) ∈ φ '' V_ug :=
        hV_ug_conn.isPreconnected.intermediate_value hw_anc_mem hw_p hφ_cont ⟨hφ_anc.le, hpos.le⟩
      rcases hmem0 with ⟨w₀, hw₀, hφ0⟩
      exact hφ_ne w₀ hw₀ hφ0
    have hp_symm : cp_u.symm (c_al (ι p)) = p := cp_u.left_inv hp_src'
    dsimp [φ] at hφ_wp
    rwa [hp_symm] at hφ_wp
  let B_chart : UnderGraphBoundaryChart4 g T g_ext ι :=
    { c := c_al
      hc_atlas := hc_al
      ε₀ := ε_B
      r := r_sp
      L_lip := 2
      f := f
      hε₀_pos := hε_B_pos
      hr_pos := hr_sp_pos
      hf_lip := hf_lip
      hbox_target := fun t ht x hx => hcyl_target (hbox_cyl t ht x hx)
      hf_bounds := hf_bounds
      hunder_range := hunder_range
      hgraph_exit := fun x hx => by
        have hx_cl := Metric.ball_subset_closedBall hx
        rw [hf_eq_f₀ x hx_cl]
        exact (hE_props x hx_cl).2.2.1.2
      hdt_timelike := fun t ht x hx => by
        have hnear0 := (abs_le.mp (hM_near (joinTimeSpatial4 t x) (hbox_cyl t ht x hx) 0 0)).2
        have hm00 : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
        linarith
      hdt_future := hdt_future }
  refine ⟨B_chart, u₂, hu₂_lt, ?_⟩
  intro x hx t ht
  have hw_mem : joinTimeSpatial4 t x ∈ V_ug :=
    ⟨by rw [spatialProj4_joinTimeSpatial4]; exact hx,
     by rw [joinTimeSpatial4_zero]; exact ht.1,
     by rw [joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]; exact ht.2⟩
  exact hcomp_sub (hV_img_sub_comp ⟨joinTimeSpatial4 t x, hw_mem, rfl⟩)


/-! ## Section 3: Exit-Curve Convergence to `CH⁺` & Empty Component Boundary -/

private lemma tendsto_nhdsWithin_Iio_of_monotoneOn_bddAbove
    {F : ℝ → ℝ} {t₀ t_f : ℝ} (ht : t₀ < t_f)
    (hmono : MonotoneOn F (Set.Ico t₀ t_f))
    (hbdd : BddAbove (F '' Set.Ico t₀ t_f)) :
    Tendsto F (nhdsWithin t_f (Set.Iio t_f)) (nhds (sSup (F '' Set.Ico t₀ t_f))) := by
  let S : Set ℝ := F '' Set.Ico t₀ t_f
  have hS_ne : S.Nonempty := ⟨F t₀, t₀, ⟨le_rfl, ht⟩, rfl⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨_, ⟨s₁, hs₁_mem, rfl⟩, hs₁_gt⟩ := (lt_csSup_iff hbdd hS_ne).mp
    (sub_lt_self (sSup S) hε)
  refine ⟨t_f - s₁, sub_pos.mpr hs₁_mem.2, fun s₂ hs₂_lt hs₂_dist => ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₂_lt)] at hs₂_dist
  have hs₁_le_s₂ : s₁ ≤ s₂ := by linarith
  have hs₂_mem : s₂ ∈ Set.Ico t₀ t_f := ⟨hs₁_mem.1.trans hs₁_le_s₂, hs₂_lt⟩
  have h_le : F s₂ ≤ sSup S := le_csSup hbdd ⟨s₂, hs₂_mem, rfl⟩
  have h_ge : F s₁ ≤ F s₂ := hmono hs₁_mem hs₂_mem hs₁_le_s₂
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_le)]
  linarith

private lemma form_du_and_L_causal
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (hq : q ∈ (collarChart4 H i).source) :
    g.form q (AtlasChart.field (collarChart4 H i) (basisVec4 0) q)
      (AtlasChart.field (collarChart4 H i) (basisVec4 0) q) = 0 ∧
    g.form q (T.field q) (AtlasChart.field (collarChart4 H i) (basisVec4 0) q) < 0 ∧
    g.form q (L_field H i q) (L_field H i q) = 0 ∧
    g.form q (T.field q) (L_field H i q) < 0 := by
  rcases hq with ⟨hq_col, hϑ_i⟩
  obtain ⟨hu, hv, hΦ⟩ := H.hΦ_right_inv q hq_col
  let u := H.u_coord q
  let v := H.v_coord q
  let ϑ := H.ϑ_coord q
  have hΦ' : H.Φ u v ϑ = q := hΦ
  rw [← hΦ']
  have hmet := H.hmetric u hu v hv ϑ
  dsimp at hmet
  have hf0 := collarChart4_field_zero H i hu hv hϑ_i
  have hLf := (frame_eq_statement_at_Φ H i hu hv hϑ_i).1
  rw [hf0, hLf]
  exact ⟨hmet.2.1, hmet.2.2.2.2.2.2, hmet.1, hmet.2.2.2.2.2.1⟩

set_option maxHeartbeats 800000 in
/-- Whenever an adapted `UnderGraphBoundaryChart4` maps its open under-graph region into
`ι '' {q ∈ H.collarSet | H.u_coord q ≤ u₂}` with `u₂ < H.u_f`, every `x ∈ Metric.ball 0 B.r`
belongs to `sphericalHorizonExitSet4 B H`. -/
lemma ball_subset_sphericalHorizonExitSet4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι) {u₂ : ℝ} (hu₂_lt : u₂ < H.u_f)
    (hsub : ∀ x ∈ Metric.ball (0 : Vec3) B.r, ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
      B.c.symm (joinTimeSpatial4 t x) ∈ ι '' {q ∈ H.collarSet | H.u_coord q ≤ u₂}) :
    Metric.ball (0 : Vec3) B.r ⊆ sphericalHorizonExitSet4 B H := by
  intro x hx
  have hx_cl : x ∈ Metric.closedBall (0 : Vec3) B.r := Metric.ball_subset_closedBall hx
  have hf_bds := B.hf_bounds x hx_cl
  have hε₀ := B.hε₀_pos
  let t₀ : ℝ := -(3 / 4 : ℝ) * B.ε₀
  have ht₀_lo : -B.ε₀ < t₀ := by dsimp [t₀]; linarith
  have ht₀_hi : t₀ < B.f x := by dsimp [t₀]; linarith [hf_bds.1]
  obtain ⟨x_base, hx_base⟩ := B.hunder_range x hx t₀ ⟨ht₀_lo, ht₀_hi⟩
  let cp := pullbackChart4 hc0 B.c B.hc_atlas x_base
  have hcp_atl := pullbackChart4_mem_maximalAtlas hc0 B.c B.hc_atlas x_base
  let γ_exit : ℝ → M := fun t => cp.symm (joinTimeSpatial4 t x)
  have hwt_cpu : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x), joinTimeSpatial4 t x ∈ cp.target := by
    intro t ht
    refine ⟨B.hbox_target t ⟨ht.1.le, by linarith [ht.2, hf_bds.2]⟩ x hx_cl, ?_⟩
    exact B.hunder_range x hx t ht
  have hγ_props : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
      γ_exit t ∈ H.collarSet ∧ H.u_coord (γ_exit t) ≤ u₂ ∧
        ι (γ_exit t) = B.c.symm (joinTimeSpatial4 t x) := by
    intro t ht
    have hι : ι (γ_exit t) = B.c.symm (joinTimeSpatial4 t x) :=
      pullbackChart4_symm_ι hc0 B.c B.hc_atlas x_base (hwt_cpu t ht)
    obtain ⟨q, ⟨hq_col, hq_u⟩, hq_eq⟩ := hsub x hx t ht
    have hqe : q = γ_exit t := hc0.injective (hq_eq.trans hι.symm)
    subst hqe
    exact ⟨hq_col, hq_u, hι⟩
  have hγ_cm : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x), ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_exit t := by
    intro t ht
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => joinTimeSpatial4 s x) := by
      have heq : (fun s : ℝ => joinTimeSpatial4 s x) =
          fun s : ℝ => joinTimeSpatial4 0 x + s • basisVec4 0 := by
        ext s μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [joinTimeSpatial4, basisVec4_apply]
      rw [heq]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    exact (contMDiffAt_symm_of_mem_maximalAtlas hcp_atl (hwt_cpu t ht)).comp t
      hlin.contMDiff.contMDiffAt
  have hγ_vel : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
      curveVelocity (I := I₄) γ_exit t = AtlasChart.field cp (basisVec4 0) (γ_exit t) := by
    intro t ht
    have hq_src : γ_exit t ∈ cp.source := cp.map_target (hwt_cpu t ht)
    have hcp_md : MDifferentiableAt I₄ I₄ cp (γ_exit t) :=
      (contMDiffAt_of_mem_maximalAtlas hcp_atl hq_src).mdifferentiableAt (by simp)
    have hpush_vel : mfderiv I₄ I₄ cp (γ_exit t) (curveVelocity (I := I₄) γ_exit t) =
        basisVec4 0 := by
      unfold curveVelocity
      let one_t : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
      have hcomp := mfderiv_comp t hcp_md ((hγ_cm t ht).mdifferentiableAt (by simp))
      have happ := congrArg (fun L => L one_t) hcomp
      change mfderiv 𝓘(ℝ, ℝ) I₄ (cp ∘ γ_exit) t one_t =
        mfderiv I₄ I₄ cp (γ_exit t) (mfderiv 𝓘(ℝ, ℝ) I₄ γ_exit t (1 : ℝ)) at happ
      rw [← happ]
      have hev : (cp ∘ γ_exit) =ᶠ[𝓝 t] fun s : ℝ => joinTimeSpatial4 t x + (s - t) • basisVec4 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        dsimp [γ_exit]
        rw [cp.right_inv (hwt_cpu s hs)]
        ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [joinTimeSpatial4, basisVec4_apply]
      rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
      have hfd : HasFDerivAt (fun s : ℝ => joinTimeSpatial4 t x + (s - t) • basisVec4 0)
          (ContinuousLinearMap.toSpanSingleton ℝ (basisVec4 0)) t := by
        simpa using (((hasDerivAt_id t).sub_const t).smul_const (basisVec4 0)).hasFDerivAt.const_add
          (joinTimeSpatial4 t x)
      change fderiv ℝ (fun s : ℝ => joinTimeSpatial4 t x + (s - t) • basisVec4 0) t (1 : ℝ) = basisVec4 0
      rw [hfd.fderiv]; simp
    have hpush_fld : mfderiv I₄ I₄ cp (γ_exit t)
        (AtlasChart.field cp (basisVec4 0) (γ_exit t)) = basisVec4 0 :=
      AtlasChart.push_field cp hcp_atl (basisVec4 0) hq_src
    exact (AtlasChart.deriv_invertible cp hcp_atl hq_src).injective
      (hpush_vel.trans hpush_fld.symm)
  have hγ_timelike : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
      let q := γ_exit t
      let vel := curveVelocity (I := I₄) γ_exit t
      g.form q vel vel < 0 ∧ g.form q (T.field q) vel < 0 := by
    intro t ht
    dsimp
    have hq_src : γ_exit t ∈ cp.source := cp.map_target (hwt_cpu t ht)
    have hι_q : ι (γ_exit t) = B.c.symm (joinTimeSpatial4 t x) := (hγ_props t ht).2.2
    have hwt_tgt : joinTimeSpatial4 t x ∈ B.c.target := (hwt_cpu t ht).1
    have hι_src : ι (γ_exit t) ∈ B.c.source := by
      rw [hι_q]; exact B.c.map_target hwt_tgt
    have hc_ι : B.c (ι (γ_exit t)) = joinTimeSpatial4 t x := by
      rw [hι_q]; exact B.c.right_inv hwt_tgt
    have hpush : mfderiv I₄ I₄ ι (γ_exit t) (curveVelocity (I := I₄) γ_exit t) =
        AtlasChart.field B.c (basisVec4 0) (ι (γ_exit t)) := by
      rw [hγ_vel t ht]
      exact mfderiv_ι_field_pullbackChart4 hc0 B.c B.hc_atlas x_base hq_src (basisVec4 0)
    constructor
    · rw [← hc0.isometry, hpush]
      conv_lhs => rw [hι_q]
      rw [cMetricInChart4_form_field4 g_ext B.c hwt_tgt (basisVec4 0) (basisVec4 0)]
      have h00 := B.hdt_timelike t ⟨ht.1.le, by linarith [ht.2, hf_bds.2]⟩ x hx_cl
      simpa [Fin.sum_univ_four, basisVec4_apply] using h00
    · rw [← hc0.isometry, hpush]
      refine B.hdt_future (γ_exit t) hι_src ?_ ?_ ?_
      · rw [hc_ι, spatialProj4_joinTimeSpatial4]; exact hx
      · rw [hc_ι, joinTimeSpatial4_zero]; exact ht.1
      · rw [hc_ι, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]; exact ht.2
  let u_fn : ℝ → ℝ := fun t => H.u_coord (γ_exit t)
  let v_fn : ℝ → ℝ := fun t => H.v_coord (γ_exit t)
  let ϑ_fn : ℝ → S2 := fun t => H.ϑ_coord (γ_exit t)
  -- Smoothness and positive derivatives of u_fn, v_fn, plus angular norm inequality in any chart
  have hchart_step : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x), ∀ i : Fin H.k_charts,
      ϑ_fn t ∈ (H.e_chart i).source →
      DifferentiableAt ℝ u_fn t ∧
      DifferentiableAt ℝ v_fn t ∧
      DifferentiableAt ℝ (fun s => H.e_chart i (ϑ_fn s)) t ∧
      0 < deriv u_fn t ∧
      0 < deriv v_fn t ∧
      let z := collarChart4 H i (γ_exit t)
      let y_vel := deriv (fun s => H.e_chart i (ϑ_fn s)) t
      let w_ang : Vec2 := y_vel - (deriv v_fn t) • bv_chart H i z
      (∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * w_ang A * w_ang B) <
        4 * Ω_chart H i z * deriv u_fn t * deriv v_fn t := by
    intro t ht i hϑ_i
    let c_col := collarChart4 H i
    have hc_col_atl := collarChart4_mem_maximalAtlas H i
    have hq_col : γ_exit t ∈ H.collarSet := (hγ_props t ht).1
    have hq_src : γ_exit t ∈ c_col.source := ⟨hq_col, hϑ_i⟩
    have hz_tgt : c_col (γ_exit t) ∈ c_col.target := c_col.map_source hq_src
    obtain ⟨hu_Ioo, hv_Ioo, hΦ_q⟩ := H.hΦ_right_inv (γ_exit t) hq_col
    let C_γ : ℝ → Vec4 := fun s => c_col (γ_exit s)
    have hC_cd : ContDiffAt ℝ (⊤ : ℕ∞) C_γ t := by
      have hcm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ C_γ t :=
        (contMDiffAt_of_mem_maximalAtlas hc_col_atl hq_src).comp t (hγ_cm t ht)
      exact contMDiffAt_iff_contDiffAt.mp hcm
    have hγ_in_src_ev : ∀ᶠ s in 𝓝 t, γ_exit s ∈ c_col.source :=
      (hγ_cm t ht).continuousAt (c_col.open_source.mem_nhds hq_src)
    have hu_ev : u_fn =ᶠ[𝓝 t] fun s => C_γ s 0 := by
      filter_upwards [hγ_in_src_ev] with s _
      rfl
    have hv_ev : v_fn =ᶠ[𝓝 t] fun s => C_γ s 1 := by
      filter_upwards [hγ_in_src_ev] with s _
      rfl
    have hy_ev : (fun s => H.e_chart i (ϑ_fn s)) =ᶠ[𝓝 t] fun s => angProj4 (C_γ s) := by
      filter_upwards [hγ_in_src_ev] with s _
      ext A; fin_cases A <;> rfl
    have hu_diff : DifferentiableAt ℝ u_fn t :=
      (((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp t hC_cd).differentiableAt
        (by simp)).congr_of_eventuallyEq hu_ev
    have hv_diff : DifferentiableAt ℝ v_fn t :=
      (((EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt.comp t hC_cd).differentiableAt
        (by simp)).congr_of_eventuallyEq hv_ev
    have hy_diff : DifferentiableAt ℝ (fun s => H.e_chart i (ϑ_fn s)) t :=
      ((contDiff_angProj4.contDiffAt.comp t hC_cd).differentiableAt
        (by simp)).congr_of_eventuallyEq hy_ev
    let w_vel : Vec4 := mvfderiv I₄ c_col (γ_exit t) (curveVelocity (I := I₄) γ_exit t)
    have hw_eq_deriv : w_vel = deriv C_γ t := by
      have hc_md : MDifferentiableAt I₄ I₄ c_col (γ_exit t) :=
        (contMDiffAt_of_mem_maximalAtlas hc_col_atl hq_src).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp t hc_md ((hγ_cm t ht).mdifferentiableAt (by simp))
      let one_t : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
      have happ := congrArg (fun L => L one_t) hcomp
      change mfderiv 𝓘(ℝ, ℝ) I₄ C_γ t one_t = w_vel at happ
      rw [← happ, mfderiv_eq_fderiv]
      rfl
    have hw0 : deriv u_fn t = w_vel 0 := by
      rw [hu_ev.deriv_eq, hw_eq_deriv]
      have h := ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (hC_cd.differentiableAt (by simp)).hasDerivAt).deriv
      exact h
    have hw1 : deriv v_fn t = w_vel 1 := by
      rw [hv_ev.deriv_eq, hw_eq_deriv]
      have h := ((EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (hC_cd.differentiableAt (by simp)).hasDerivAt).deriv
      exact h
    have hwy : ∀ A : Fin 2, (deriv (fun s => H.e_chart i (ϑ_fn s)) t) A = w_vel (angIdx4 A) := by
      intro A
      have hprojA : (fun s => (H.e_chart i (ϑ_fn s)) A) =ᶠ[𝓝 t] fun s => C_γ s (angIdx4 A) := by
        filter_upwards [hy_ev] with s hs
        rw [hs]; fin_cases A <;> rfl
      have hd1 : (deriv (fun s => H.e_chart i (ϑ_fn s)) t) A =
          deriv (fun s => (H.e_chart i (ϑ_fn s)) A) t := by
        symm
        exact ((EuclideanSpace.proj A : Vec2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          hy_diff.hasDerivAt).deriv
      rw [hd1, hprojA.deriv_eq, hw_eq_deriv]
      exact ((EuclideanSpace.proj (angIdx4 A) : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (hC_cd.differentiableAt (by simp)).hasDerivAt).deriv
    obtain ⟨B_col, hB_eq, hB_repr⟩ := exists_chartBasis4 c_col hc_col_atl hq_src
    let vel := curveVelocity (I := I₄) γ_exit t
    have hvel_decomp : vel = ∑ a : Fin 4, w_vel a • AtlasChart.field c_col (basisVec4 a) (γ_exit t) := by
      conv_lhs => rw [← B_col.sum_repr vel]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hB_eq a, ← B_col.equivFun_apply, hB_repr vel a]
    obtain ⟨hvel_time, hT_vel⟩ := hγ_timelike t ht
    have hT_time : g.form (γ_exit t) (T.field (γ_exit t)) (T.field (γ_exit t)) < 0 :=
      T.timelike (γ_exit t)
    obtain ⟨hdu_null, hT_du, hL_null, hT_L⟩ := form_du_and_L_causal H i hq_src
    have hvel_L_neg : g.form (γ_exit t) (L_field H i (γ_exit t)) vel < 0 := by
      rw [g.symmetric]
      exact timelike_causal_same_cone_neg g hT_time hvel_time hL_null.le hT_vel hT_L
    have hvel_du_neg : g.form (γ_exit t) (AtlasChart.field c_col (basisVec4 0) (γ_exit t)) vel < 0 := by
      rw [g.symmetric]
      exact timelike_causal_same_cone_neg g hT_time hvel_time hdu_null.le hT_vel hT_du
    obtain ⟨hL_b0, hL_b1, hL_b2, hL_b3⟩ := form_L_field_basis H i hq_src
    have hL_vel_val : g.form (γ_exit t) (L_field H i (γ_exit t)) vel =
        -2 * Ω_chart H i (c_col (γ_exit t)) * w_vel 0 := by
      rw [hvel_decomp]
      dsimp only [c_col]
      simp only [Fin.sum_univ_four, map_add, map_smul, smul_eq_mul, hL_b0, hL_b1, hL_b2, hL_b3]
      ring
    have hm_col : ∀ j k : Fin 4,
        g.form (γ_exit t) (AtlasChart.field c_col (basisVec4 j) (γ_exit t))
          (AtlasChart.field c_col (basisVec4 k) (γ_exit t)) =
          sphericalDoubleNullMat4 (Ω_chart H i (c_col (γ_exit t)))
            (γ_chart H i (c_col (γ_exit t))) (bv_chart H i (c_col (γ_exit t))) j k := by
      intro j k
      have h1 := metricInChart4_collarChart4 H i hz_tgt j k
      dsimp [metricInChart4] at h1
      have hsymm : (collarChart4 H i).symm (c_col (γ_exit t)) = γ_exit t := c_col.left_inv hq_src
      rwa [hsymm] at h1
    have hdu_vel_val : g.form (γ_exit t) (AtlasChart.field c_col (basisVec4 0) (γ_exit t)) vel =
        -2 * Ω_chart H i (c_col (γ_exit t)) * w_vel 1 := by
      rw [hvel_decomp]
      simp only [Fin.sum_univ_four, map_add, map_smul, smul_eq_mul, hm_col,
        sphericalDoubleNullMat4_zero_zero, sphericalDoubleNullMat4_zero_one,
        sphericalDoubleNullMat4_zero_two, sphericalDoubleNullMat4_zero_three]
      ring
    have hΩ_pos : 0 < Ω_chart H i (c_col (γ_exit t)) := by
      dsimp [Ω_chart, c_col, collarChart4]
      rw [angProj4_mkCollarVec4, (H.e_chart i).left_inv hϑ_i]
      exact H.hΩ_pos (u_fn t) hu_Ioo (v_fn t) hv_Ioo (ϑ_fn t)
    have hw0_pos : 0 < deriv u_fn t := by
      rw [hw0]; rw [hL_vel_val] at hvel_L_neg; nlinarith
    have hw1_pos : 0 < deriv v_fn t := by
      rw [hw1]; rw [hdu_vel_val] at hvel_du_neg; nlinarith
    -- Quadratic form g(vel, vel) < 0 in collarChart4 H i
    let z_c := c_col (γ_exit t)
    let y_vel := deriv (fun s => H.e_chart i (ϑ_fn s)) t
    let w_ang : Vec2 := y_vel - (deriv v_fn t) • bv_chart H i z_c
    have hvel_quad : g.form (γ_exit t) vel vel =
        -4 * Ω_chart H i z_c * deriv u_fn t * deriv v_fn t +
          ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z_c A B * w_ang A * w_ang B := by
      conv_lhs => rw [hvel_decomp]
      have h2 : y_vel 0 = w_vel 2 := hwy 0
      have h3 : y_vel 1 = w_vel 3 := hwy 1
      have hw_ang0 : w_ang 0 = w_vel 2 - w_vel 1 * bv_chart H i z_c 0 := by
        dsimp [w_ang]; simp [h2, hw1]
      have hw_ang1 : w_ang 1 = w_vel 3 - w_vel 1 * bv_chart H i z_c 1 := by
        dsimp [w_ang]; simp [h3, hw1]
      simp only [Fin.sum_univ_four, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hm_col,
        sphericalDoubleNullMat4_zero_zero, sphericalDoubleNullMat4_zero_one,
        sphericalDoubleNullMat4_one_zero, sphericalDoubleNullMat4_zero_two,
        sphericalDoubleNullMat4_zero_three, sphericalDoubleNullMat4_two_zero,
        sphericalDoubleNullMat4_three_zero, sphericalDoubleNullMat4_one_one, Fin.sum_univ_two]
      have h12 : sphericalDoubleNullMat4 (Ω_chart H i (c_col (γ_exit t)))
          (γ_chart H i (c_col (γ_exit t))) (bv_chart H i (c_col (γ_exit t))) 1 2 =
          -∑ A : Fin 2, γ_chart H i (c_col (γ_exit t)) A 0 * bv_chart H i (c_col (γ_exit t)) A :=
        sphericalDoubleNullMat4_one_ang _ _ _ 0
      have h13 : sphericalDoubleNullMat4 (Ω_chart H i (c_col (γ_exit t)))
          (γ_chart H i (c_col (γ_exit t))) (bv_chart H i (c_col (γ_exit t))) 1 3 =
          -∑ A : Fin 2, γ_chart H i (c_col (γ_exit t)) A 1 * bv_chart H i (c_col (γ_exit t)) A :=
        sphericalDoubleNullMat4_one_ang _ _ _ 1
      have h21 : sphericalDoubleNullMat4 (Ω_chart H i (c_col (γ_exit t)))
          (γ_chart H i (c_col (γ_exit t))) (bv_chart H i (c_col (γ_exit t))) 2 1 =
          -∑ B : Fin 2, γ_chart H i (c_col (γ_exit t)) 0 B * bv_chart H i (c_col (γ_exit t)) B :=
        sphericalDoubleNullMat4_ang_one _ _ _ 0
      have h31 : sphericalDoubleNullMat4 (Ω_chart H i (c_col (γ_exit t)))
          (γ_chart H i (c_col (γ_exit t))) (bv_chart H i (c_col (γ_exit t))) 3 1 =
          -∑ B : Fin 2, γ_chart H i (c_col (γ_exit t)) 1 B * bv_chart H i (c_col (γ_exit t)) B :=
        sphericalDoubleNullMat4_ang_one _ _ _ 1
      have h22 : sphericalDoubleNullMat4 (Ω_chart H i (c_col (γ_exit t)))
          (γ_chart H i (c_col (γ_exit t))) (bv_chart H i (c_col (γ_exit t))) 2 2 =
          γ_chart H i (c_col (γ_exit t)) 0 0 :=
        sphericalDoubleNullMat4_ang _ _ _ 0 0
      have h23 : sphericalDoubleNullMat4 (Ω_chart H i (c_col (γ_exit t)))
          (γ_chart H i (c_col (γ_exit t))) (bv_chart H i (c_col (γ_exit t))) 2 3 =
          γ_chart H i (c_col (γ_exit t)) 0 1 :=
        sphericalDoubleNullMat4_ang _ _ _ 0 1
      have h32 : sphericalDoubleNullMat4 (Ω_chart H i (c_col (γ_exit t)))
          (γ_chart H i (c_col (γ_exit t))) (bv_chart H i (c_col (γ_exit t))) 3 2 =
          γ_chart H i (c_col (γ_exit t)) 1 0 :=
        sphericalDoubleNullMat4_ang _ _ _ 1 0
      have h33 : sphericalDoubleNullMat4 (Ω_chart H i (c_col (γ_exit t)))
          (γ_chart H i (c_col (γ_exit t))) (bv_chart H i (c_col (γ_exit t))) 3 3 =
          γ_chart H i (c_col (γ_exit t)) 1 1 :=
        sphericalDoubleNullMat4_ang _ _ _ 1 1
      simp only [Fin.sum_univ_two] at h12 h13 h21 h31
      dsimp only [z_c] at hw_ang0 hw_ang1 ⊢
      rw [h12, h13, h21, h31, h22, h23, h32, h33, hw0, hw1, hw_ang0, hw_ang1,
        γ_chart_symm H i (c_col (γ_exit t)) 1 0]
      ring
    refine ⟨hu_diff, hv_diff, hy_diff, hw0_pos, hw1_pos, ?_⟩
    change (∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z_c A B * w_ang A * w_ang B) <
      4 * Ω_chart H i z_c * deriv u_fn t * deriv v_fn t
    linarith [hvel_time, hvel_quad]
  have hchart_ex : ∀ ϑ : S2, ∃ i : Fin H.k_charts, ϑ ∈ (H.e_chart i).source := by
    intro ϑ
    have hmem : ϑ ∈ (⋃ i : Fin H.k_charts, (H.e_chart i).source) := by
      rw [H.he_chart_cover]; trivial
    exact Set.mem_iUnion.mp hmem
  have huv_pos : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
      DifferentiableAt ℝ u_fn t ∧ DifferentiableAt ℝ v_fn t ∧
      0 < deriv u_fn t ∧ 0 < deriv v_fn t := by
    intro t ht
    obtain ⟨i, hi⟩ := hchart_ex (ϑ_fn t)
    obtain ⟨h1, h2, _, h4, h5, _⟩ := hchart_step t ht i hi
    exact ⟨h1, h2, h4, h5⟩
  -- Monotonicity and convergence of u_fn and v_fn on [t₀, B.f x)
  have hIco_sub : Set.Ico t₀ (B.f x) ⊆ Set.Ioo (-B.ε₀) (B.f x) :=
    fun t ht => ⟨lt_of_lt_of_le ht₀_lo ht.1, ht.2⟩
  have hu_mono : MonotoneOn u_fn (Set.Ico t₀ (B.f x)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico t₀ (B.f x)) ?_ ?_ ?_
    · intro t ht; exact (huv_pos t (hIco_sub ht)).1.continuousAt.continuousWithinAt
    · intro t ht; exact (huv_pos t (hIco_sub (interior_subset ht))).1.differentiableWithinAt
    · intro t ht; exact (huv_pos t (hIco_sub (interior_subset ht))).2.2.1.le
  have hv_mono : MonotoneOn v_fn (Set.Ico t₀ (B.f x)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico t₀ (B.f x)) ?_ ?_ ?_
    · intro t ht; exact (huv_pos t (hIco_sub ht)).2.1.continuousAt.continuousWithinAt
    · intro t ht; exact (huv_pos t (hIco_sub (interior_subset ht))).2.1.differentiableWithinAt
    · intro t ht; exact (huv_pos t (hIco_sub (interior_subset ht))).2.2.2.le
  have hu_bdd : BddAbove (u_fn '' Set.Ico t₀ (B.f x)) :=
    ⟨u₂, by rintro _ ⟨t, ht, rfl⟩; exact (hγ_props t (hIco_sub ht)).2.1⟩
  have hv_bdd : BddAbove (v_fn '' Set.Ico t₀ (B.f x)) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (H.hΦ_right_inv _ (hγ_props t (hIco_sub ht)).1).2.1.2.le⟩
  let u_lim : ℝ := sSup (u_fn '' Set.Ico t₀ (B.f x))
  let v_lim : ℝ := sSup (v_fn '' Set.Ico t₀ (B.f x))
  have hu_tend : Tendsto u_fn (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds u_lim) :=
    tendsto_nhdsWithin_Iio_of_monotoneOn_bddAbove ht₀_hi hu_mono hu_bdd
  have hv_tend : Tendsto v_fn (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds v_lim) :=
    tendsto_nhdsWithin_Iio_of_monotoneOn_bddAbove ht₀_hi hv_mono hv_bdd
  have ht₀_mem : t₀ ∈ Set.Ico t₀ (B.f x) := ⟨le_rfl, ht₀_hi⟩
  have hu0_Ioo : u_fn t₀ ∈ Set.Ioo H.u_min H.u_f :=
    (H.hΦ_right_inv _ (hγ_props t₀ (hIco_sub ht₀_mem)).1).1
  have hv0_Ioo : v_fn t₀ ∈ Set.Ioo (-H.δ₀) 0 :=
    (H.hΦ_right_inv _ (hγ_props t₀ (hIco_sub ht₀_mem)).1).2.1
  have hu0_le_lim : u_fn t₀ ≤ u_lim := le_csSup hu_bdd ⟨t₀, ht₀_mem, rfl⟩
  have hu_lim_le : u_lim ≤ u₂ :=
    csSup_le ⟨u_fn t₀, t₀, ht₀_mem, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hγ_props t (hIco_sub ht)).2.1)
  have hu_lim_Ioo : u_lim ∈ Set.Ioo H.u_min H.u_f :=
    ⟨lt_of_lt_of_le hu0_Ioo.1 hu0_le_lim, lt_of_le_of_lt hu_lim_le hu₂_lt⟩
  have hv_lim_le0 : v_lim ≤ 0 :=
    csSup_le ⟨v_fn t₀, t₀, ht₀_mem, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact (H.hΦ_right_inv _ (hγ_props t (hIco_sub ht)).1).2.1.2.le)
  -- Compactness of H.Φ([u_fn t₀, u₂] × [v_fn t₀, v_lim] × S2) forces v_lim = 0
  have hv_lim_eq0 : v_lim = 0 := by
    by_contra hne
    have hv_lt0 : v_lim < 0 := lt_of_le_of_ne hv_lim_le0 hne
    let K_param : Set (Vec2 × S2) :=
      ({uv : Vec2 | uv 0 ∈ Set.Icc (u_fn t₀) u₂ ∧ uv 1 ∈ Set.Icc (v_fn t₀) v_lim}) ×ˢ Set.univ
    have hK_uv_eq : {uv : Vec2 | uv 0 ∈ Set.Icc (u_fn t₀) u₂ ∧ uv 1 ∈ Set.Icc (v_fn t₀) v_lim} =
        (fun p : ℝ × ℝ =>
          p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ''
        (Set.Icc (u_fn t₀) u₂ ×ˢ Set.Icc (v_fn t₀) v_lim) := by
      ext uv
      constructor
      · intro ⟨h0, h1⟩
        refine ⟨(uv 0, uv 1), ⟨h0, h1⟩, ?_⟩
        ext A; fin_cases A <;> simp
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        refine ⟨?_, ?_⟩ <;> simpa
    have hK_param_comp : IsCompact K_param := by
      refine IsCompact.prod ?_ isCompact_univ
      rw [hK_uv_eq]
      refine (isCompact_Icc.prod isCompact_Icc).image ?_
      exact ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
    have hK_sub_dom : K_param ⊆
        {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0} ×ˢ Set.univ := by
      rintro ⟨uv, _⟩ ⟨⟨h0, h1⟩, _⟩
      exact ⟨⟨⟨lt_of_lt_of_le hu0_Ioo.1 h0.1, lt_of_le_of_lt h0.2 hu₂_lt⟩,
              ⟨lt_of_lt_of_le hv0_Ioo.1 h1.1, lt_of_le_of_lt h1.2 hv_lt0⟩⟩, trivial⟩
    let Φ_prod : Vec2 × S2 → M := fun p => H.Φ (p.1 0) (p.1 1) p.2
    have hK_ext_comp : IsCompact (ι '' (Φ_prod '' K_param)) :=
      (hK_param_comp.image_of_continuousOn (H.hΦ_smooth.continuousOn.mono hK_sub_dom)).image
        hc0.smooth_emb.continuous
    have hne_bot : (nhdsWithin (B.f x) (Set.Iio (B.f x))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
    have hsymm_tend : Tendsto (fun t : ℝ => B.c.symm (joinTimeSpatial4 t x))
        (nhdsWithin (B.f x) (Set.Iio (B.f x)))
        (nhds (B.c.symm (joinTimeSpatial4 (B.f x) x))) := by
      have hfx_tgt : joinTimeSpatial4 (B.f x) x ∈ B.c.target :=
        B.hbox_target (B.f x) ⟨by linarith [hf_bds.1], by linarith [hf_bds.2]⟩ x hx_cl
      have hsymm_cont : ContinuousAt B.c.symm (joinTimeSpatial4 (B.f x) x) :=
        B.c.continuousOn_symm.continuousAt (B.c.open_target.mem_nhds hfx_tgt)
      have hj_cont : Continuous (fun t : ℝ => joinTimeSpatial4 t x) := by
        have heq : (fun t : ℝ => joinTimeSpatial4 t x) =
            fun t : ℝ => joinTimeSpatial4 0 x + t • basisVec4 0 := by
          ext t μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [joinTimeSpatial4, basisVec4_apply]
        rw [heq]
        exact continuous_const.add (continuous_id.smul continuous_const)
      exact (hsymm_cont.tendsto.comp hj_cont.continuousAt).mono_left nhdsWithin_le_nhds
    have hev_mem : ∀ᶠ t in nhdsWithin (B.f x) (Set.Iio (B.f x)),
        B.c.symm (joinTimeSpatial4 t x) ∈ ι '' (Φ_prod '' K_param) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht₀_hi)] with t ht1 ht2
      have ht_Ico : t ∈ Set.Ico t₀ (B.f x) := ⟨ht2.le, ht1⟩
      have hprops := hγ_props t (hIco_sub ht_Ico)
      rw [← hprops.2.2]
      refine ⟨γ_exit t, ?_, rfl⟩
      let uv_t : Vec2 :=
        u_fn t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v_fn t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      refine ⟨(uv_t, ϑ_fn t), ⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
      · simpa [uv_t] using ⟨hu_mono ht₀_mem ht_Ico ht_Ico.1, hprops.2.1⟩
      · simpa [uv_t] using ⟨hv_mono ht₀_mem ht_Ico ht_Ico.1, le_csSup hv_bdd ⟨t, ht_Ico, rfl⟩⟩
      · dsimp only [Φ_prod]
        have h0 : uv_t 0 = u_fn t := by simp [uv_t]
        have h1 : uv_t 1 = v_fn t := by simp [uv_t]
        rw [h0, h1]
        exact (H.hΦ_right_inv _ hprops.1).2.2
    have hmem_lim : B.c.symm (joinTimeSpatial4 (B.f x) x) ∈ ι '' (Φ_prod '' K_param) :=
      hK_ext_comp.isClosed.mem_of_tendsto hsymm_tend hev_mem
    rcases hmem_lim with ⟨q_lim, _, hq_lim⟩
    exact B.hgraph_exit x hx ⟨q_lim, hq_lim⟩
  rw [hv_lim_eq0] at hv_tend
  -- Finite compact chart cover of S2 gives uniform bound |deriv (ι_S2 ∘ ϑ_fn j) t| ≤ C_arc * (u' + v')
  have hlocal_ball : ∀ q : S2, ∃ (i : Fin H.k_charts) (r_q : ℝ),
      0 < r_q ∧ q ∈ (H.e_chart i).source ∧
      Metric.closedBall (H.e_chart i q) r_q ⊆ (H.e_chart i).target := by
    intro q
    obtain ⟨i, hqi⟩ := hchart_ex q
    have hy_tgt : H.e_chart i q ∈ (H.e_chart i).target := (H.e_chart i).map_source hqi
    obtain ⟨r_q, hr_pos, hr_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp ((H.e_chart i).open_target.mem_nhds hy_tgt)
    exact ⟨i, r_q, hr_pos, hqi, hr_sub⟩
  choose i_cov r_cov hr_cov_pos hq_in_src hcb_sub_tgt using hlocal_ball
  let W_cov : S2 → Set S2 := fun q =>
    (H.e_chart (i_cov q)).source ∩
      (H.e_chart (i_cov q)) ⁻¹' Metric.ball (H.e_chart (i_cov q) q) (r_cov q)
  have hW_open : ∀ q : S2, IsOpen (W_cov q) := fun q =>
    (H.e_chart (i_cov q)).continuousOn.isOpen_inter_preimage
      (H.e_chart (i_cov q)).open_source Metric.isOpen_ball
  have hW_mem : ∀ q : S2, q ∈ W_cov q := fun q =>
    ⟨hq_in_src q, Metric.mem_ball_self (hr_cov_pos q)⟩
  obtain ⟨F_cov, hF_cover⟩ := isCompact_univ.elim_finite_subcover W_cov hW_open
    (fun q _ => Set.mem_iUnion.mpr ⟨q, hW_mem q⟩)
  have hu0_le_u2 : u_fn t₀ ≤ u₂ := (hγ_props t₀ (hIco_sub ht₀_mem)).2.1
  have hpatch_bound : ∀ q : S2, ∃ C_q : ℝ, 0 < C_q ∧
      ∀ t ∈ Set.Ico t₀ (B.f x), ϑ_fn t ∈ W_cov q →
        ‖deriv (fun s => H.ι_S2 (ϑ_fn s)) t‖ ≤ C_q * (deriv u_fn t + deriv v_fn t) := by
    intro q
    let i := i_cov q
    let K_q := Metric.closedBall (H.e_chart i q) (r_cov q)
    have hK_comp : IsCompact K_q := isCompact_closedBall _ _
    have hK_sub : K_q ⊆ (H.e_chart i).target := hcb_sub_tgt q
    obtain ⟨c_0, c_γ, C_H, _, _, hc_γ_pos, hC_H_pos, _, _, _, _, hreg⟩ :=
      H.hchart_regularity i (v_fn t₀) (u_fn t₀) u₂ K_q
        hv0_Ioo.1 hv0_Ioo.2 hu0_Ioo.1 hu0_le_u2 hu₂_lt hK_comp hK_sub
    let ψ_S2 : Vec2 → Vec3 := fun y => H.ι_S2 ((H.e_chart i).symm y)
    have hψ_cd : ∀ y ∈ (H.e_chart i).target, ContDiffAt ℝ (⊤ : ℕ∞) ψ_S2 y := by
      intro y hy
      have hcm : ContMDiffAt I₂ 𝓘(ℝ, Vec3) ∞ ψ_S2 y :=
        H.hS2_round.1.contMDiffAt.comp y
          (contMDiffAt_symm_of_mem_maximalAtlas (H.he_chart_atlas i) hy)
      exact contMDiffAt_iff_contDiffAt.mp hcm
    have hfderiv_cont : ContinuousOn (fun y : Vec2 => ‖fderiv ℝ ψ_S2 y‖) K_q := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) ψ_S2 (H.e_chart i).target :=
        fun y hy => (hψ_cd y hy).contDiffWithinAt
      exact ((h1.continuousOn_fderiv_of_isOpen (H.e_chart i).open_target
        (by simp)).mono hK_sub).norm
    obtain ⟨M_ψ, hM_ψ⟩ := hK_comp.exists_bound_of_continuousOn hfderiv_cont
    let M_pos : ℝ := max M_ψ 1
    have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let C_q : ℝ := M_pos * (Real.sqrt (C_H / c_γ) + C_H) + 1
    have hCq_pos : 0 < C_q := by
      dsimp [C_q]
      have : 0 ≤ Real.sqrt (C_H / c_γ) := Real.sqrt_nonneg _
      positivity
    refine ⟨C_q, hCq_pos, fun t ht hϑW => ?_⟩
    have ht_Ioo := hIco_sub ht
    obtain ⟨hu_d, hv_d, hy_d, hu_pos, hv_pos, hquad_lt⟩ := hchart_step t ht_Ioo i hϑW.1
    let y_t : Vec2 := H.e_chart i (ϑ_fn t)
    have hy_in_K : y_t ∈ K_q := Metric.ball_subset_closedBall hϑW.2
    have hv_in : v_fn t ∈ Set.Ico (v_fn t₀) 0 :=
      ⟨hv_mono ht₀_mem ht ht.1, (H.hΦ_right_inv _ (hγ_props t ht_Ioo).1).2.1.2⟩
    have hu_in : u_fn t ∈ Set.Icc (u_fn t₀) u₂ :=
      ⟨hu_mono ht₀_mem ht ht.1, (hγ_props t ht_Ioo).2.1⟩
    have hreg_pt := hreg (v_fn t) hv_in (u_fn t) hu_in y_t hy_in_K
    let z_t := collarChart4 H i (γ_exit t)
    have hΩ_eq : Ω_chart H i z_t = H.Ω_sq (u_fn t) (v_fn t) ((H.e_chart i).symm y_t) := by
      dsimp [Ω_chart, z_t, collarChart4, y_t]
      rw [angProj4_mkCollarVec4]
    have hbv_eq : bv_chart H i z_t =
        mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y_t)
          (H.b_v (u_fn t) (v_fn t) ((H.e_chart i).symm y_t)) := by
      dsimp [bv_chart, z_t, collarChart4, y_t]
      rw [angProj4_mkCollarVec4]
    have hγ_eq : ∀ A B : Fin 2,
        γ_chart H i z_t A B =
          let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y_t
          H.γ_screen (u_fn t) (v_fn t) ((H.e_chart i).symm y_t)
            (dsymm (EuclideanSpace.single A (1 : ℝ)))
            (dsymm (EuclideanSpace.single B (1 : ℝ))) := by
      intro A B
      dsimp [γ_chart, z_t, collarChart4, y_t]
      rw [angProj4_mkCollarVec4]
    let y_vel : Vec2 := deriv (fun s => H.e_chart i (ϑ_fn s)) t
    let w_ang : Vec2 := y_vel - (deriv v_fn t) • bv_chart H i z_t
    have hcoerc : c_γ * ‖w_ang‖ ^ 2 ≤
        ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z_t A B * w_ang A * w_ang B := by
      simpa [← hγ_eq] using (hreg_pt.2.2.1 w_ang).1
    have hΩ_le : Ω_chart H i z_t ≤ C_H := by
      simpa [← hΩ_eq] using hreg_pt.2.1
    have hbv_le : ‖bv_chart H i z_t‖ ≤ C_H := by
      simpa [← hbv_eq] using hreg_pt.2.2.2.1
    have hprod_le : 4 * Ω_chart H i z_t * deriv u_fn t * deriv v_fn t ≤
        C_H * (deriv u_fn t + deriv v_fn t) ^ 2 := by
      have h4uv : 4 * deriv u_fn t * deriv v_fn t ≤ (deriv u_fn t + deriv v_fn t) ^ 2 := by
        nlinarith [sq_nonneg (deriv u_fn t - deriv v_fn t)]
      have hΩ_nn : 0 ≤ Ω_chart H i z_t := (by simpa [← hΩ_eq] using hreg_pt.1 : c_0 ≤ _).trans' (by linarith [‹0 < c_0›])
      nlinarith [h4uv, hΩ_le, hΩ_nn, sq_nonneg (deriv u_fn t + deriv v_fn t)]
    have hw_sq : ‖w_ang‖ ^ 2 ≤ (C_H / c_γ) * (deriv u_fn t + deriv v_fn t) ^ 2 := by
      have h1 : c_γ * ‖w_ang‖ ^ 2 ≤ C_H * (deriv u_fn t + deriv v_fn t) ^ 2 :=
        (hcoerc.trans hquad_lt.le).trans hprod_le
      rw [div_mul_eq_mul_div, le_div_iff₀' hc_γ_pos]
      exact h1
    have huv_sum_pos : 0 < deriv u_fn t + deriv v_fn t := by linarith
    have hw_norm : ‖w_ang‖ ≤ Real.sqrt (C_H / c_γ) * (deriv u_fn t + deriv v_fn t) := by
      have h1 := Real.sqrt_le_sqrt hw_sq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg hC_H_pos.le hc_γ_pos.le),
        Real.sqrt_sq huv_sum_pos.le] at h1
      exact h1
    have hy_vel_norm : ‖y_vel‖ ≤
        (Real.sqrt (C_H / c_γ) + C_H) * (deriv u_fn t + deriv v_fn t) := by
      have htri : ‖y_vel‖ ≤ ‖w_ang‖ + ‖(deriv v_fn t) • bv_chart H i z_t‖ := by
        have : y_vel = w_ang + (deriv v_fn t) • bv_chart H i z_t := by simp [w_ang]
        conv_lhs => rw [this]
        exact norm_add_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos] at htri
      nlinarith [htri, hw_norm, hbv_le, hu_pos, hv_pos]
    -- Chain rule: H.ι_S2 (ϑ_fn s) = ψ_S2 (H.e_chart i (ϑ_fn s)) near t
    have hϑ_in_ev : ∀ᶠ s in 𝓝 t, ϑ_fn s ∈ (H.e_chart i).source := by
      have hϑ_cont : ContinuousAt ϑ_fn t := by
        have hcol_nhds : H.collarSet ∈ 𝓝 (γ_exit t) :=
          H.hcollar_open.mem_nhds (hγ_props t ht_Ioo).1
        exact (H.hϑ_smooth.continuousOn.continuousAt hcol_nhds).comp (hγ_cm t ht_Ioo).continuousAt
      exact hϑ_cont ((H.e_chart i).open_source.mem_nhds hϑW.1)
    have hι_ev : (fun s => H.ι_S2 (ϑ_fn s)) =ᶠ[𝓝 t]
        fun s => ψ_S2 (H.e_chart i (ϑ_fn s)) := by
      filter_upwards [hϑ_in_ev] with s hs
      dsimp [ψ_S2]
      rw [(H.e_chart i).left_inv hs]
    have hψ_fd : HasFDerivAt ψ_S2 (fderiv ℝ ψ_S2 y_t) y_t :=
      ((hψ_cd y_t (hK_sub hy_in_K)).differentiableAt (by simp)).hasFDerivAt
    have hderiv_ι : deriv (fun s => H.ι_S2 (ϑ_fn s)) t = fderiv ℝ ψ_S2 y_t y_vel := by
      rw [hι_ev.deriv_eq]
      exact (hψ_fd.comp_hasDerivAt t hy_d.hasDerivAt).deriv
    rw [hderiv_ι]
    have hnorm_fd : ‖fderiv ℝ ψ_S2 y_t‖ ≤ M_pos := by
      have h1 := hM_ψ y_t hy_in_K
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    calc
      ‖fderiv ℝ ψ_S2 y_t y_vel‖ ≤ ‖fderiv ℝ ψ_S2 y_t‖ * ‖y_vel‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_pos * ((Real.sqrt (C_H / c_γ) + C_H) * (deriv u_fn t + deriv v_fn t)) :=
        mul_le_mul hnorm_fd hy_vel_norm (norm_nonneg _) hM_pos.le
      _ ≤ C_q * (deriv u_fn t + deriv v_fn t) := by
        dsimp [C_q]; nlinarith [huv_sum_pos]
  choose C_patch hC_patch_pos hC_patch_bd using hpatch_bound
  let C_arc : ℝ := 1 + ∑ q ∈ F_cov, C_patch q
  have hC_arc_pos : 0 < C_arc := by
    have : 0 ≤ ∑ q ∈ F_cov, C_patch q := Finset.sum_nonneg fun q _ => (hC_patch_pos q).le
    dsimp [C_arc]; linarith
  have hι_cm : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
      DifferentiableAt ℝ (fun s => H.ι_S2 (ϑ_fn s)) t := by
    intro t ht
    have hcol_nhds : H.collarSet ∈ 𝓝 (γ_exit t) :=
      H.hcollar_open.mem_nhds (hγ_props t ht).1
    have hcm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ (fun s => H.ι_S2 (ϑ_fn s)) t :=
      H.hS2_round.1.contMDiffAt.comp t
        ((H.hϑ_smooth.contMDiffAt hcol_nhds).comp t (hγ_cm t ht))
    exact (contMDiffAt_iff_contDiffAt.mp hcm).differentiableAt (by simp)
  have hcoord_arc : ∀ (j : Fin 3), ∀ t ∈ Set.Ico t₀ (B.f x),
      |deriv (fun s => H.ι_S2 (ϑ_fn s) j) t| ≤ C_arc * (deriv u_fn t + deriv v_fn t) := by
    intro j t ht
    have hmem_F : ϑ_fn t ∈ ⋃ q ∈ F_cov, W_cov q := hF_cover (Set.mem_univ _)
    rcases Set.mem_iUnion₂.mp hmem_F with ⟨q, hqF, hϑW⟩
    have h1 := hC_patch_bd q t ht hϑW
    have hCq_le : C_patch q ≤ C_arc := by
      have hle_sum : C_patch q ≤ ∑ r ∈ F_cov, C_patch r :=
        Finset.single_le_sum (fun r _ => (hC_patch_pos r).le) hqF
      dsimp [C_arc]; linarith
    have huv_nn : 0 ≤ deriv u_fn t + deriv v_fn t := by
      obtain ⟨_, _, h3, h4⟩ := huv_pos t (hIco_sub ht)
      linarith
    have hdj : deriv (fun s => H.ι_S2 (ϑ_fn s) j) t =
        (deriv (fun s => H.ι_S2 (ϑ_fn s)) t) j := by
      exact ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (hι_cm t (hIco_sub ht)).hasDerivAt).deriv
    rw [hdj]
    have hproj_le : |(deriv (fun s => H.ι_S2 (ϑ_fn s)) t) j| ≤
        ‖deriv (fun s => H.ι_S2 (ϑ_fn s)) t‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (deriv (fun s => H.ι_S2 (ϑ_fn s)) t) j
    exact hproj_le.trans (h1.trans (mul_le_mul_of_nonneg_right hCq_le huv_nn))
  -- Monotone auxiliary functions Φ_plus j (t) = C_arc * (u_fn t + v_fn t) + ι_S2(ϑ_fn t) j
  have hξ_coord_tend : ∀ j : Fin 3, ∃ L_j : ℝ,
      Tendsto (fun t => H.ι_S2 (ϑ_fn t) j) (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds L_j) := by
    intro j
    let Φ_p : ℝ → ℝ := fun t => C_arc * (u_fn t + v_fn t) + H.ι_S2 (ϑ_fn t) j
    have hΦ_diff : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x), DifferentiableAt ℝ Φ_p t := by
      intro t ht
      obtain ⟨hu_d, hv_d, _, _⟩ := huv_pos t ht
      have hj_d : DifferentiableAt ℝ (fun s => H.ι_S2 (ϑ_fn s) j) t :=
        ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).differentiableAt.comp t (hι_cm t ht))
      exact ((hu_d.add hv_d).const_mul C_arc).add hj_d
    have hΦ_mono : MonotoneOn Φ_p (Set.Ico t₀ (B.f x)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico t₀ (B.f x)) ?_ ?_ ?_
      · intro t ht; exact (hΦ_diff t (hIco_sub ht)).continuousAt.continuousWithinAt
      · intro t ht; exact (hΦ_diff t (hIco_sub (interior_subset ht))).differentiableWithinAt
      · intro t ht
        have ht_Ico : t ∈ Set.Ico t₀ (B.f x) := interior_subset ht
        have ht_Ioo := hIco_sub ht_Ico
        obtain ⟨hu_d, hv_d, _, _⟩ := huv_pos t ht_Ioo
        have hj_d : DifferentiableAt ℝ (fun s => H.ι_S2 (ϑ_fn s) j) t :=
          ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).differentiableAt.comp t (hι_cm t ht_Ioo))
        have hderiv_Φ : deriv Φ_p t =
            C_arc * (deriv u_fn t + deriv v_fn t) + deriv (fun s => H.ι_S2 (ϑ_fn s) j) t := by
          have hd := (((hu_d.hasDerivAt.add hv_d.hasDerivAt).const_mul C_arc).add hj_d.hasDerivAt).deriv
          exact hd
        rw [hderiv_Φ]
        have habs := (abs_le.mp (hcoord_arc j t ht_Ico)).1
        linarith
    have hΦ_bdd : BddAbove (Φ_p '' Set.Ico t₀ (B.f x)) := by
      refine ⟨C_arc * u₂ + 1, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hu_le : u_fn t ≤ u₂ := (hγ_props t (hIco_sub ht)).2.1
      have hv_le : v_fn t ≤ 0 := (H.hΦ_right_inv _ (hγ_props t (hIco_sub ht)).1).2.1.2.le
      have hsph : H.ι_S2 (ϑ_fn t) ∈ Metric.sphere (0 : Vec3) 1 := by
        rw [← H.hS2_round.2.2.1]; exact ⟨ϑ_fn t, rfl⟩
      have hnorm1 : ‖H.ι_S2 (ϑ_fn t)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hsph
      have hj_le : H.ι_S2 (ϑ_fn t) j ≤ 1 := by
        have h1 : |H.ι_S2 (ϑ_fn t) j| ≤ ‖H.ι_S2 (ϑ_fn t)‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (H.ι_S2 (ϑ_fn t)) j
        rw [hnorm1] at h1
        exact (abs_le.mp h1).2
      dsimp [Φ_p]
      nlinarith [hC_arc_pos, hu_le, hv_le, hj_le]
    have hΦ_tend := tendsto_nhdsWithin_Iio_of_monotoneOn_bddAbove ht₀_hi hΦ_mono hΦ_bdd
    refine ⟨sSup (Φ_p '' Set.Ico t₀ (B.f x)) - C_arc * (u_lim + 0), ?_⟩
    have hsub_tend := hΦ_tend.sub ((hu_tend.add hv_tend).const_mul C_arc)
    refine hsub_tend.congr fun t => ?_
    dsimp [Φ_p]; ring
  choose L_coord hL_coord using hξ_coord_tend
  let ξ_lim : Vec3 := ∑ j : Fin 3, L_coord j • EuclideanSpace.single j (1 : ℝ)
  have hξ_tend : Tendsto (fun t => H.ι_S2 (ϑ_fn t))
      (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds ξ_lim) := by
    have heq_fn : (fun t => H.ι_S2 (ϑ_fn t)) =
        fun t => ∑ j : Fin 3, (H.ι_S2 (ϑ_fn t) j) • EuclideanSpace.single j (1 : ℝ) := by
      ext t k; fin_cases k <;> simp [Fin.sum_univ_three]
    rw [heq_fn]
    exact tendsto_finsetSum Finset.univ fun j _ => (hL_coord j).smul_const _
  -- Compactness of S2 + injectivity of continuous H.ι_S2 yields Tendsto ϑ_fn (nhds ϑ_lim)
  have hne_bot : (nhdsWithin (B.f x) (Set.Iio (B.f x))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
  have hrange_comp : IsCompact (Set.range H.ι_S2) :=
    isCompact_range H.hS2_round.1.continuous
  have hξ_in_range : ξ_lim ∈ Set.range H.ι_S2 :=
    hrange_comp.isClosed.mem_of_tendsto hξ_tend
      (Eventually.of_forall fun t => ⟨ϑ_fn t, rfl⟩)
  rcases hξ_in_range with ⟨ϑ_lim, hϑ_lim_eq⟩
  have hϑ_tend : Tendsto ϑ_fn (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds ϑ_lim) := by
    rw [tendsto_nhds]
    intro U hU_open hϑ_in_U
    have hUc_comp : IsCompact (H.ι_S2 '' Uᶜ) :=
      hU_open.isClosed_compl.isCompact.image H.hS2_round.1.continuous
    have hnot_in : ξ_lim ∉ H.ι_S2 '' Uᶜ := by
      rintro ⟨q, hq_not_U, hq_eq⟩
      have hq_lim : q = ϑ_lim := H.hS2_round.2.1 (hq_eq.trans hϑ_lim_eq.symm)
      exact hq_not_U (hq_lim ▸ hϑ_in_U)
    have hopen_compl : IsOpen (H.ι_S2 '' Uᶜ)ᶜ := hUc_comp.isClosed.isOpen_compl
    filter_upwards [hξ_tend.eventually (hopen_compl.mem_nhds hnot_in)] with t ht
    by_contra hnot_U
    exact ht ⟨ϑ_fn t, hnot_U, rfl⟩
  refine ⟨hx, t₀, u_lim, ϑ_lim, γ_exit, ht₀_lo, ht₀_hi, hu_lim_Ioo, ?_, hv_tend, hu_tend, hϑ_tend⟩
  intro t ht
  have hprops := hγ_props t (hIco_sub ht)
  exact ⟨hprops.1, hprops.2.2⟩

/-- **Component-Confined Cauchy-Horizon Future Boundary Emptiness**: if `(M, g, T)` is globally
hyperbolic and `volume (sphericalHorizonExitSet4 B H) = 0` holds for every adapted Lipschitz
under-graph future boundary chart `B : UnderGraphBoundaryChart4 g T g_ext ι` of a proper `C⁰`
extension `(M_ext, g_ext, ι)`, then `sphericalComponentFutureBoundary4 g T H g_ext ι = ∅`. -/
public theorem sphericalComponentFutureBoundary4_eq_empty_of_exitSet_zero
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (hzero : ∀ B : UnderGraphBoundaryChart4 g T g_ext ι,
      volume (sphericalHorizonExitSet4 B H) = 0) :
    sphericalComponentFutureBoundary4 g T H g_ext ι = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p_ext hp_ext
  obtain ⟨B, u₂, hu₂_lt, hsub⟩ :=
    exists_component_underGraphBoundaryChart4 h_gh H hc0 hp_ext
  have hball_sub := ball_subset_sphericalHorizonExitSet4 H hc0 B hu₂_lt hsub
  have hvol_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Vec3) B.r) :=
    Metric.measure_ball_pos volume (0 : Vec3) B.hr_pos
  have hvol_le : volume (Metric.ball (0 : Vec3) B.r) ≤ volume (sphericalHorizonExitSet4 B H) :=
    measure_mono hball_sub
  rw [hzero B] at hvol_le
  exact lt_irrefl _ (hvol_pos.trans_le hvol_le)

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
