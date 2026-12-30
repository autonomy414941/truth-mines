module

public import TruthMines.Results.StrongCosmicCensorship.CauchyHorizonScreenCurrentBase

/-!
# Terminal Label Pushforward Domination and Double-Null Screen-Lift Koszul Identities

Terminal label pushforward domination (`exists_pushed_crossing_measure_domination4`) and
double-null screen-lift Koszul velocity derivative bounds (`dnScreenLift_koszul_bounds4`) on
one-sided unpolarized Cauchy-horizon collars.
-/

@[expose] public section

noncomputable section

open MeasureTheory Topology Metric Set Filter
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  joinTimeSpatial4 joinTimeSpatial4_succ continuous_joinTimeSpatial4)

local notation "I₄" => 𝓘(ℝ, Vec4)

section TerminalLabelDomination
set_option backward.isDefEq.respectTransparency false


/-- **Terminal Label Pushforward and 2D Lebesgue Domination (`exists_pushed_crossing_measure_domination4`):**
Along a localized positive-measure vertical crossing family `E₃ ⊆ ball 0 (r_sub / 2)` equipped with
the Volterra null-shift rectification `(Y_ext, Y_0)` on `(u_0, θ_0, δ_u, δ_θ)`, the rectified ray
labels `Y_ext (z 1) (z 0, (z 2, z 3))` converge as `s → 0⁺` to a Borel measurable terminal label
map `Y_inf : Vec3 → ℝ × ℝ` valued in `closedBall θ_0 (2 * δ_θ)` on `E₃` with linear `V`-drift
`dist (Y_ext (z 1) (z 0, (z 2, z 3))) (Y_inf y') ≤ C_drift * (-z 1)`, and the pushforward measure
`ν := (volume.restrict E₃).map Y_inf` is finite, gives positive mass `volume E₃` to
`closedBall θ_0 (2 * δ_θ)`, and is dominated by a constant multiple of 2D Lebesgue measure
`ν ≤ ENNReal.ofReal C_ν • volume`. -/
theorem exists_pushed_crossing_measure_domination4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext)
    {r_sub τ_sub : ℝ} (hr_pos : 0 < r_sub) (hr_le : r_sub ≤ fc.r)
    (_hτ_pos : 0 < τ_sub) (hτ_le : τ_sub ≤ fc.τ₀)
    (hU_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      (pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ}
    {δ_u δ_θ τ_small V_late b_min b_max b_bar_max Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ}
    {E₃ : Set Vec3}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hτ_small_pos : 0 < τ_small) (hτ_small_le : τ_small ≤ τ_sub)
    (hV_late_pos : 0 < V_late) (hV_late_lt : V_late < H.V_0)
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hb_min_pos : 0 < b_min) (hb_lh : b_min ≤ b_max) (hb_bar_max_pos : 0 < b_bar_max)
    (hstrip_box : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K))
    (hE₃_meas : MeasurableSet E₃)
    (hE₃_sub_B : E₃ ⊆ Metric.ball (0 : Vec3) (r_sub / 2))
    (hE₃_pos : 0 < volume E₃) (hE₃_fin : volume E₃ < ⊤)
    (hray_E₃ : ∀ y' ∈ E₃,
      (∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
        let cp := pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def
        let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
        let y := joinTimeSpatial4 (fc.f y' - s) y'
        let z := Φ y
        z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ ∧
        b_min ≤ pderiv4 0 (fun w => Φ w 1) y ∧ pderiv4 0 (fun w => Φ w 1) y ≤ b_max ∧
        2 * (H.Ω_ch z) ^ 2 * pderiv4 0 (fun w => Φ w 0) y ≤ b_bar_max) ∧
      (H.c_ch ((pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def).symm
        (joinTimeSpatial4 (fc.f y' - τ_small) y'))) 1 ≤ -V_late ∧
      Filter.Tendsto
        (fun s : ℝ => (H.c_ch ((pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def).symm
          (joinTimeSpatial4 (fc.f y' - s) y'))) 1)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    {Y_ext : ℝ → (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)} {Y_0 : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)}
    (hY_joint_cont : ContinuousOn (fun p : ℝ × (ℝ × (ℝ × ℝ)) => Y_ext p.1 p.2)
      (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ))
    (hY_lip : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      LipschitzWith (Real.toNNReal (2 * (1 + C_K))) (Y_ext V))
    (hY_drift : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ u : ℝ, ∀ θ : ℝ × ℝ,
      dist (Y_ext V (u, θ)) θ ≤ δ_θ)
    (hY_to_Y0 : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ x : ℝ × (ℝ × ℝ),
      dist (Y_ext V x) (Y_0 x) ≤ -V)
    (hY_colip : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ₁ θ₂ : ℝ × ℝ,
        (1 / 2 : ℝ) * dist θ₁ θ₂ ≤ dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂))) :
    let cp := pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def
    let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
    ∃ (Y_inf : Vec3 → ℝ × ℝ) (C_drift C_ν : ℝ),
      Measurable Y_inf ∧
      0 < C_drift ∧ 0 ≤ C_ν ∧
      (∀ y' ∈ E₃, Y_inf y' ∈ Metric.closedBall θ_0 (2 * δ_θ)) ∧
      (∀ y' ∈ E₃, ∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
        let z := Φ (joinTimeSpatial4 (fc.f y' - s) y')
        dist (Y_ext (z 1) (z 0, (z 2, z 3))) (Y_inf y') ≤ C_drift * (-z 1)) ∧
      (let ν : Measure (ℝ × ℝ) := (volume.restrict E₃).map Y_inf
       ν Set.univ < ⊤ ∧
       0 < ν (Metric.closedBall θ_0 (2 * δ_θ)) ∧
       ν ≤ ENNReal.ofReal C_ν • (volume : Measure (ℝ × ℝ))) := by
  intro cp Φ
  classical
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hb_max_pos : 0 < b_max := lt_of_lt_of_le hb_min_pos hb_lh
  let U_sub : Set Vec4 := underGraphCollar4 fc.f r_sub (2 * τ_sub)
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 fc.hf_lip.continuous r_sub (2 * τ_sub)
  have hU_sub_col : U_sub ⊆ underGraphCollar4 fc.f fc.r (2 * fc.τ₀) := by
    intro y hy
    exact ⟨lt_of_lt_of_le hy.1 hr_le, lt_of_le_of_lt (by linarith only [hτ_le]) hy.2.1, hy.2.2⟩
  obtain ⟨_, hΦ_targ, hΦ_inj, _, _, hΦ_smooth, _, hpull_metric, hpos_time⟩ :=
    transition_metric_pullback4 H hc0 fc hU_open hU_sub_col hU_in_H
  let g_chart : Sym2Field4 := cMetricInChart4 g_ext fc.c
  have hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ) := by
    intro a b q hq
    exact fc.hM_near q
      ((underGraphCollar4_subset_closed fc.f fc.r (2 * fc.τ₀)).trans fc.hK_ball (hU_sub_col hq)) a b
  have hray_in_U : ∀ y' ∈ E₃, ∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
      joinTimeSpatial4 (fc.f y' - s) y' ∈ U_sub := by
    intro y' hy' s hs
    have hyB := hE₃_sub_B hy'
    rw [Metric.mem_ball, dist_zero_right] at hyB
    refine ⟨?_, ?_, ?_⟩
    · simp [dist_zero_right]; linarith only [hyB, hr_pos]
    · simp; linarith only [hs.1, hs.2, hτ_small_le]
    · simp; linarith only [hs.1]
  have hray_box4 : ∀ y' ∈ E₃, ∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
      let z := Φ (joinTimeSpatial4 (fc.f y' - s) y')
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ∧
      z 1 ∈ Set.Ioo (-H.V_0) 0 ∧
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) := by
    intro y' hy' s hs z
    obtain ⟨hu1, hθ1, _⟩ := (hray_E₃ y' hy').1 s hs
    have hz_t : z ∈ H.c_ch.target := hΦ_targ ⟨_, hray_in_U y' hy' s hs, rfl⟩
    rw [H.htarget_eq] at hz_t
    exact ⟨⟨by linarith only [hu1.1, hδ_u_pos], by linarith only [hu1.2, hδ_u_pos]⟩,
      hz_t.2.1,
      Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hθ1⟩
  -- Uniform speed bound M_ray on (u, θ_1, θ_2) along every vertical ray y' ∈ E₃
  let u_speed : ℝ := b_bar_max / (2 * Ω_lo ^ 2)
  let w_speed : ℝ := Real.sqrt ((2 * Ω_hi ^ 2 * b_bar_max * b_max) / (γ_lo * Ω_lo ^ 2))
  let M_ray : ℝ := u_speed + (w_speed + C_K * u_speed)
  have hM_ray_pos : 0 < M_ray := by
    have hu_pos : 0 < u_speed := div_pos hb_bar_max_pos (by positivity)
    have hw_nn : 0 ≤ w_speed := Real.sqrt_nonneg _
    dsimp [M_ray]; positivity
  have hray_deriv : ∀ y' ∈ E₃, ∀ s ∈ Set.Ioc (0 : ℝ) τ_small, ∀ α : Fin 4,
      HasDerivAt (fun t : ℝ => (Φ (joinTimeSpatial4 (fc.f y' - t) y')) α)
        (-pderiv4 0 (fun w => Φ w α) (joinTimeSpatial4 (fc.f y' - s) y')) s := by
    intro y' hy' s hs α
    let γ_t : ℝ → Vec4 := fun t => joinTimeSpatial4 (fc.f y' - t) y'
    have hγ_d : HasDerivAt γ_t (-basisVec4 0) s := by
      have h1 : HasDerivAt (fun t : ℝ => (fc.f y' - t) • basisVec4 0) (-(1 : ℝ) • basisVec4 0) s :=
        ((hasDerivAt_id s).const_sub (fc.f y')).smul_const (basisVec4 0)
      let y_sp : Vec4 := y' 0 • basisVec4 1 + y' 1 • basisVec4 2 + y' 2 • basisVec4 3
      have h2 : HasDerivAt (fun _ : ℝ => y_sp) 0 s := hasDerivAt_const s y_sp
      have hsum := h1.fun_add h2
      have hjeq : (fun t : ℝ => (fc.f y' - t) • basisVec4 0 + y_sp) = γ_t := by
        ext t μ
        refine Fin.cases ?_ (fun i => ?_) μ
        · simp [γ_t, y_sp, basisVec4, EuclideanSpace.single]
        · simp only [γ_t, joinTimeSpatial4_succ]
          fin_cases i <;> simp [y_sp, basisVec4, EuclideanSpace.single]
      rw [hjeq, neg_one_smul, add_zero] at hsum
      exact hsum
    have hΦα_d : DifferentiableAt ℝ (fun w => Φ w α) (γ_t s) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) α).differentiableAt).comp (γ_t s)
        (((hΦ_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds (hray_in_U y' hy' s hs))).differentiableAt
          one_ne_zero)
    have hcomp := hΦα_d.hasFDerivAt.comp_hasDerivAt s hγ_d
    rw [map_neg] at hcomp
    exact hcomp
  have hray_V_bounds : ∀ y' ∈ E₃, ∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
      let z := Φ (joinTimeSpatial4 (fc.f y' - s) y')
      b_min * s ≤ -z 1 ∧ -z 1 ≤ b_max * s := by
    intro y' hy' s hs z
    let fV : ℝ → ℝ := fun t => -(Φ (joinTimeSpatial4 (fc.f y' - t) y')) 1
    have hfV_tend : Filter.Tendsto fV (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 := (hray_E₃ y' hy').2.2.neg
      rw [neg_zero] at h0
      exact h0
    let fV' : ℝ → ℝ := fun t => pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (fc.f y' - t) y')
    have hfV_d : ∀ t ∈ Set.Ioc (0 : ℝ) τ_small, HasDerivAt fV (fV' t) t := by
      intro t ht
      have hn := (hray_deriv y' hy' t ht 1).neg
      rw [neg_neg] at hn
      exact hn
    have hlo_t : ∀ t ∈ Set.Ioo (0 : ℝ) s, fV s - fV t ≥ b_min * (s - t) := by
      intro t ht
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope fV fV' ht.2
        (fun r hr => (hfV_d r ⟨lt_of_lt_of_le ht.1 hr.1, hr.2.trans hs.2⟩).continuousAt.continuousWithinAt)
        (fun r hr => hfV_d r ⟨lt_trans ht.1 hr.1, (le_of_lt hr.2).trans hs.2⟩)
      have hcb := ((hray_E₃ y' hy').1 c ⟨lt_trans ht.1 hc.1, hc.2.le.trans hs.2⟩).2.2.1
      have hpos_st : 0 < s - t := sub_pos.mpr ht.2
      rw [eq_div_iff hpos_st.ne'] at hceq
      dsimp [fV'] at hceq
      nlinarith only [hcb, hceq, hpos_st]
    have hhi_t : ∀ t ∈ Set.Ioo (0 : ℝ) s, fV s - fV t ≤ b_max * (s - t) := by
      intro t ht
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope fV fV' ht.2
        (fun r hr => (hfV_d r ⟨lt_of_lt_of_le ht.1 hr.1, hr.2.trans hs.2⟩).continuousAt.continuousWithinAt)
        (fun r hr => hfV_d r ⟨lt_trans ht.1 hr.1, (le_of_lt hr.2).trans hs.2⟩)
      have hcb := ((hray_E₃ y' hy').1 c ⟨lt_trans ht.1 hc.1, hc.2.le.trans hs.2⟩).2.2.2.1
      have hpos_st : 0 < s - t := sub_pos.mpr ht.2
      rw [eq_div_iff hpos_st.ne'] at hceq
      dsimp [fV'] at hceq
      nlinarith only [hcb, hceq, hpos_st]
    have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
    have hlhs_tend : Filter.Tendsto (fun t => fV s - fV t) (𝓝[>] (0 : ℝ)) (𝓝 (fV s)) := by
      simpa using (tendsto_const_nhds (x := fV s)).sub hfV_tend
    have hrhs_lo : Filter.Tendsto (fun t => b_min * (s - t)) (𝓝[>] (0 : ℝ)) (𝓝 (b_min * s)) := by
      have ht0 : Filter.Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds (x := s)).sub ht0).const_mul b_min
    have hrhs_hi : Filter.Tendsto (fun t => b_max * (s - t)) (𝓝[>] (0 : ℝ)) (𝓝 (b_max * s)) := by
      have ht0 : Filter.Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds (x := s)).sub ht0).const_mul b_max
    exact ⟨le_of_tendsto_of_tendsto hrhs_lo hlhs_tend
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hs.1) hlo_t),
      le_of_tendsto_of_tendsto hlhs_tend hrhs_hi
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hs.1) hhi_t)⟩
  have hray_V_mono : ∀ y' ∈ E₃, ∀ {s₁ s₂ : ℝ},
      0 < s₁ → s₁ ≤ s₂ → s₂ ≤ τ_small →
        -(Φ (joinTimeSpatial4 (fc.f y' - s₁) y') 1) ≤
        -(Φ (joinTimeSpatial4 (fc.f y' - s₂) y') 1) := by
    intro y' hy' s₁ s₂ hs₁ hs₁₂ hs₂
    rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
    · exact le_rfl
    · let fV : ℝ → ℝ := fun t => -(Φ (joinTimeSpatial4 (fc.f y' - t) y')) 1
      let fV' : ℝ → ℝ := fun t => pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (fc.f y' - t) y')
      have hfV_d : ∀ t ∈ Set.Ioc (0 : ℝ) τ_small, HasDerivAt fV (fV' t) t := fun t ht => by
        have hn := (hray_deriv y' hy' t ht 1).neg
        rw [neg_neg] at hn
        exact hn
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope fV fV' hlt
        (fun r hr => (hfV_d r ⟨lt_of_lt_of_le hs₁ hr.1, hr.2.trans hs₂⟩).continuousAt.continuousWithinAt)
        (fun r hr => hfV_d r ⟨lt_trans hs₁ hr.1, hr.2.le.trans hs₂⟩)
      dsimp [fV'] at hceq
      have hcb := ((hray_E₃ y' hy').1 c ⟨lt_trans hs₁ hc.1, hc.2.le.trans hs₂⟩).2.2.1
      have hpos : 0 < s₂ - s₁ := sub_pos.mpr hlt
      rw [eq_div_iff hpos.ne'] at hceq
      have hdiff_nn : 0 ≤ fV s₂ - fV s₁ := by nlinarith only [hcb, hceq, hpos, hb_min_pos]
      dsimp [fV] at hdiff_nn; linarith only [hdiff_nn]
  have hray_x_speed : ∀ y' ∈ E₃, ∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
      let y := joinTimeSpatial4 (fc.f y' - s) y'
      |pderiv4 0 (fun w => Φ w 0) y| ≤ M_ray ∧
      |pderiv4 0 (fun w => Φ w 2) y| ≤ M_ray ∧
      |pderiv4 0 (fun w => Φ w 3) y| ≤ M_ray := by
    intro y' hy' s hs y
    have hyU : y ∈ U_sub := hray_in_U y' hy' s hs
    obtain ⟨c0, c1, c23⟩ := hray_box4 y' hy' s hs
    obtain ⟨hΩ_lo_z, hΩ_hi_z, hγ_z, hb_z⟩ := hstrip_box (Φ y) c0 c1 c23
    have hode := (hray_E₃ y' hy').1 s hs
    have hv0_pos : 0 < pderiv4 0 (fun w => Φ w 0) y := (hpos_time y hyU).1
    have hv1_pos : 0 < pderiv4 0 (fun w => Φ w 1) y := (hpos_time y hyU).2
    have hv0_le : pderiv4 0 (fun w => Φ w 0) y ≤ u_speed := by
      dsimp [u_speed]
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * Ω_lo ^ 2 ≤ 2 * (H.Ω_ch (Φ y)) ^ 2 := by
        nlinarith only [hΩ_lo_z, hΩ_lo_pos]
      exact (mul_le_mul_of_nonneg_left h1 hv0_pos.le).trans
        (by linarith only [hode.2.2.2.2])
    have hg00_lt : g_chart y 0 0 < 0 := by
      have h := (abs_le.mp (hM_near 0 0 y hyU)).2
      have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
      linarith
    let v_s : Fin 4 → ℝ := fun α => pderiv4 0 (fun w => Φ w α) y
    let w_s : Fin 2 → ℝ := fun a =>
      v_s (if a = 0 then 2 else 3) - H.b_shift (Φ y) a * v_s 0
    have hg00_eq : g_chart y 0 0 =
        -4 * (H.Ω_ch (Φ y)) ^ 2 * v_s 0 * v_s 1 +
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * w_s a * w_s b := by
      change cMetricInChart4 g_ext fc.c y 0 0 = _
      rw [hpull_metric y hyU 0 0]
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, oneSidedDoubleNullMetricMat4,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.isValue,
        one_ne_zero]
      dsimp only [v_s, w_s]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero]
      ring
    have hw_sq : w_s 0 ^ 2 + w_s 1 ^ 2 ≤ w_speed ^ 2 := by
      have hγ_lo_w := (hγ_z w_s).1
      have h4_le : 4 * (H.Ω_ch (Φ y)) ^ 2 * v_s 0 * v_s 1 ≤
          4 * Ω_hi ^ 2 * u_speed * b_max := by
        have hΩ2 : (H.Ω_ch (Φ y)) ^ 2 ≤ Ω_hi ^ 2 :=
          pow_le_pow_left₀ (le_trans hΩ_lo_pos.le hΩ_lo_z) hΩ_hi_z 2
        have hm1 : (H.Ω_ch (Φ y)) ^ 2 * v_s 0 ≤ Ω_hi ^ 2 * u_speed :=
          mul_le_mul hΩ2 hv0_le hv0_pos.le (by positivity)
        have hm2 : ((H.Ω_ch (Φ y)) ^ 2 * v_s 0) * v_s 1 ≤ (Ω_hi ^ 2 * u_speed) * b_max :=
          mul_le_mul hm1 hode.2.2.2.1 hv1_pos.le (by positivity)
        linarith only [hm2]
      have hquad_lt : ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * w_s a * w_s b <
          4 * (H.Ω_ch (Φ y)) ^ 2 * v_s 0 * v_s 1 := by linarith only [hg00_lt, hg00_eq]
      have hγw_le : γ_lo * (w_s 0 ^ 2 + w_s 1 ^ 2) ≤ 4 * Ω_hi ^ 2 * u_speed * b_max :=
        hγ_lo_w.trans (hquad_lt.le.trans h4_le)
      have hws_eq : (2 * Ω_hi ^ 2 * b_bar_max * b_max) / (γ_lo * Ω_lo ^ 2) =
          (4 * Ω_hi ^ 2 * u_speed * b_max) / γ_lo := by
        dsimp [u_speed]; field_simp [hγ_lo_pos.ne', hΩ_lo_pos.ne']; ring
      dsimp [w_speed]
      rw [Real.sq_sqrt (by positivity), hws_eq, le_div_iff₀ hγ_lo_pos, mul_comm]
      exact hγw_le
    have hw0_le : |w_s 0| ≤ w_speed := by
      calc |w_s 0| = Real.sqrt (w_s 0 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (w_speed ^ 2) :=
            Real.sqrt_le_sqrt (by linarith only [hw_sq, sq_nonneg (w_s 1)])
        _ = w_speed := Real.sqrt_sq (Real.sqrt_nonneg _)
    have hw1_le : |w_s 1| ≤ w_speed := by
      calc |w_s 1| = Real.sqrt (w_s 1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (w_speed ^ 2) :=
            Real.sqrt_le_sqrt (by linarith only [hw_sq, sq_nonneg (w_s 0)])
        _ = w_speed := Real.sqrt_sq (Real.sqrt_nonneg _)
    have hu_nn : 0 ≤ u_speed := by dsimp [u_speed]; positivity
    have hw_nn : 0 ≤ w_speed := Real.sqrt_nonneg _
    have hv0_abs : |v_s 0| ≤ M_ray := by
      rw [abs_of_pos hv0_pos]; dsimp [M_ray]; nlinarith only [hv0_le, hw_nn, hC_K_nn, hu_nn]
    have hv2_abs : |v_s 2| ≤ M_ray := by
      have hb0 : |H.b_shift (Φ y) 0| ≤ C_K := by
        linarith only [hb_z, abs_nonneg (H.b_shift (Φ y) 1)]
      have htri := abs_add_le (w_s 0) (H.b_shift (Φ y) 0 * v_s 0)
      have hw0_def : w_s 0 + H.b_shift (Φ y) 0 * v_s 0 = v_s 2 := by
        dsimp [w_s]; simp
      rw [hw0_def, abs_mul, abs_of_pos hv0_pos] at htri
      have hm := mul_le_mul hb0 hv0_le hv0_pos.le hC_K_nn
      dsimp [M_ray]; linarith only [htri, hw0_le, hm, hu_nn]
    have hv3_abs : |v_s 3| ≤ M_ray := by
      have hb1 : |H.b_shift (Φ y) 1| ≤ C_K := by
        linarith only [hb_z, abs_nonneg (H.b_shift (Φ y) 0)]
      have htri := abs_add_le (w_s 1) (H.b_shift (Φ y) 1 * v_s 0)
      have hw1_def : w_s 1 + H.b_shift (Φ y) 1 * v_s 0 = v_s 3 := by
        dsimp [w_s]; simp
      rw [hw1_def, abs_mul, abs_of_pos hv0_pos] at htri
      have hm := mul_le_mul hb1 hv0_le hv0_pos.le hC_K_nn
      dsimp [M_ray]; linarith only [htri, hw1_le, hm, hu_nn]
    exact ⟨hv0_abs, hv2_abs, hv3_abs⟩
  have hray_x_lip : ∀ y' ∈ E₃, ∀ {s₁ s₂ : ℝ},
      0 < s₁ → s₁ ≤ s₂ → s₂ ≤ τ_small →
        let z₁ := Φ (joinTimeSpatial4 (fc.f y' - s₁) y')
        let z₂ := Φ (joinTimeSpatial4 (fc.f y' - s₂) y')
        dist (z₁ 0, (z₁ 2, z₁ 3)) (z₂ 0, (z₂ 2, z₂ 3)) ≤ M_ray * (s₂ - s₁) := by
    intro y' hy' s₁ s₂ hs₁ hs₁₂ hs₂ z₁ z₂
    have hcoord : ∀ α : Fin 4, α ≠ 1 → |z₁ α - z₂ α| ≤ M_ray * (s₂ - s₁) := by
      intro α hα
      rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
      · dsimp [z₁, z₂]; simp
      · let fα : ℝ → ℝ := fun t => (Φ (joinTimeSpatial4 (fc.f y' - t) y')) α
        let fα' : ℝ → ℝ := fun t => -pderiv4 0 (fun w => Φ w α) (joinTimeSpatial4 (fc.f y' - t) y')
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope fα fα' hlt
          (fun r hr => (hray_deriv y' hy' r ⟨lt_of_lt_of_le hs₁ hr.1, hr.2.trans hs₂⟩ α).continuousAt.continuousWithinAt)
          (fun r hr => hray_deriv y' hy' r ⟨lt_trans hs₁ hr.1, hr.2.le.trans hs₂⟩ α)
        dsimp [fα'] at hceq
        have hpos : 0 < s₂ - s₁ := sub_pos.mpr hlt
        have hsp := hray_x_speed y' hy' c ⟨lt_trans hs₁ hc.1, hc.2.le.trans hs₂⟩
        have hca : |-pderiv4 0 (fun w => Φ w α) (joinTimeSpatial4 (fc.f y' - c) y')| ≤ M_ray := by
          rw [abs_neg]
          fin_cases α
          · exact hsp.1
          · exact (hα rfl).elim
          · exact hsp.2.1
          · exact hsp.2.2
        have heq2 : fα s₂ - fα s₁ =
            (-pderiv4 0 (fun w => Φ w α) (joinTimeSpatial4 (fc.f y' - c) y')) * (s₂ - s₁) :=
          ((eq_div_iff hpos.ne').mp hceq).symm
        calc |z₁ α - z₂ α| = |fα s₂ - fα s₁| := abs_sub_comm _ _
          _ = |-pderiv4 0 (fun w => Φ w α) (joinTimeSpatial4 (fc.f y' - c) y')| * (s₂ - s₁) := by
              rw [heq2, abs_mul, abs_of_pos hpos]
          _ ≤ M_ray * (s₂ - s₁) := mul_le_mul_of_nonneg_right hca hpos.le
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hcoord 0 (by decide)) (max_le (hcoord 2 (by decide)) (hcoord 3 (by decide)))
  -- Pairwise Cauchy & drift bound for g_ray y' s := Y_ext (z_s 1) (z_s 0, (z_s 2, z_s 3))
  let C_drift : ℝ := 2 + (2 * (1 + C_K) * M_ray) / b_min
  have hC_drift_pos : 0 < C_drift := by dsimp [C_drift]; positivity
  let g_ray : Vec3 → ℝ → (ℝ × ℝ) := fun y' s =>
    let z := Φ (joinTimeSpatial4 (fc.f y' - s) y')
    Y_ext (z 1) (z 0, (z 2, z 3))
  have hg_ray_pair : ∀ y' ∈ E₃, ∀ {s₁ s₂ : ℝ},
      0 < s₁ → s₁ ≤ s₂ → s₂ ≤ τ_small →
        dist (g_ray y' s₁) (g_ray y' s₂) ≤
          C_drift * (-(Φ (joinTimeSpatial4 (fc.f y' - s₂) y') 1)) := by
    intro y' hy' s₁ s₂ hs₁ hs₁₂ hs₂
    let z₁ := Φ (joinTimeSpatial4 (fc.f y' - s₁) y')
    let z₂ := Φ (joinTimeSpatial4 (fc.f y' - s₂) y')
    have hz₁_V : z₁ 1 ∈ Set.Ioo (-H.V_0) 0 := (hray_box4 y' hy' s₁ ⟨hs₁, hs₁₂.trans hs₂⟩).2.1
    have hz₂_V : z₂ 1 ∈ Set.Ioo (-H.V_0) 0 := (hray_box4 y' hy' s₂ ⟨lt_of_lt_of_le hs₁ hs₁₂, hs₂⟩).2.1
    let x₁ : ℝ × (ℝ × ℝ) := (z₁ 0, (z₁ 2, z₁ 3))
    let x₂ : ℝ × (ℝ × ℝ) := (z₂ 0, (z₂ 2, z₂ 3))
    have hdV : dist (Y_ext (z₁ 1) x₁) (Y_ext (z₂ 1) x₁) ≤ 2 * (-z₂ 1) := by
      have h1 := hY_to_Y0 (z₁ 1) hz₁_V x₁
      have h2 := hY_to_Y0 (z₂ 1) hz₂_V x₁
      have hm := hray_V_mono y' hy' hs₁ hs₁₂ hs₂
      have htri := dist_triangle_right (Y_ext (z₁ 1) x₁) (Y_ext (z₂ 1) x₁) (Y_0 x₁)
      change dist (Y_ext (z₁ 1) x₁) (Y_ext (z₂ 1) x₁) ≤ 2 * (-z₂ 1)
      dsimp [z₁, z₂] at *
      linarith only [htri, h1, h2, hm]
    have hdx : dist (Y_ext (z₂ 1) x₁) (Y_ext (z₂ 1) x₂) ≤
        ((2 * (1 + C_K) * M_ray) / b_min) * (-z₂ 1) := by
      have hlip := (hY_lip (z₂ 1) hz₂_V).dist_le_mul x₁ x₂
      rw [Real.coe_toNNReal _ (by positivity)] at hlip
      have hxlip := hray_x_lip y' hy' hs₁ hs₁₂ hs₂
      have hs_le : s₂ - s₁ ≤ (-z₂ 1) / b_min := by
        have hb := (hray_V_bounds y' hy' s₂ ⟨lt_of_lt_of_le hs₁ hs₁₂, hs₂⟩).1
        rw [le_div_iff₀ hb_min_pos]
        nlinarith only [hb, hs₁, hb_min_pos]
      calc dist (Y_ext (z₂ 1) x₁) (Y_ext (z₂ 1) x₂)
          ≤ 2 * (1 + C_K) * dist x₁ x₂ := hlip
        _ ≤ 2 * (1 + C_K) * (M_ray * (s₂ - s₁)) :=
            mul_le_mul_of_nonneg_left hxlip (by positivity)
        _ = (2 * (1 + C_K) * M_ray) * (s₂ - s₁) := by ring
        _ ≤ (2 * (1 + C_K) * M_ray) * ((-z₂ 1) / b_min) :=
            mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ = ((2 * (1 + C_K) * M_ray) / b_min) * (-z₂ 1) := by ring
    calc dist (g_ray y' s₁) (g_ray y' s₂)
        ≤ dist (Y_ext (z₁ 1) x₁) (Y_ext (z₂ 1) x₁) + dist (Y_ext (z₂ 1) x₁) (Y_ext (z₂ 1) x₂) :=
          dist_triangle _ _ _
      _ ≤ 2 * (-z₂ 1) + ((2 * (1 + C_K) * M_ray) / b_min) * (-z₂ 1) := add_le_add hdV hdx
      _ = C_drift * (-z₂ 1) := by dsimp [C_drift]; ring
  -- Sequence s_n = τ_small / (n + 1) and measurable pointwise limit Y_inf
  let s_seq : ℕ → ℝ := fun n => τ_small / ((n : ℝ) + 1)
  have hs_seq_Ioc : ∀ n : ℕ, s_seq n ∈ Set.Ioc (0 : ℝ) τ_small := fun n =>
    ⟨div_pos hτ_small_pos (by positivity),
      div_le_self hτ_small_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hs_seq_anti : Antitone s_seq := fun m n hmn =>
    div_le_div_of_nonneg_left hτ_small_pos.le (by positivity)
      (by linarith [ (Nat.cast_le (α := ℝ)).mpr hmn ])
  have hs_seq_tend0 : Filter.Tendsto s_seq Filter.atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s_seq ?_
      (Filter.Eventually.of_forall fun n => (hs_seq_Ioc n).1)
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [s_seq, div_eq_mul_inv] using h1.const_mul τ_small
  let Y_n : ℕ → Vec3 → (ℝ × ℝ) := fun n y' =>
    if y' ∈ E₃ then g_ray y' (s_seq n) else θ_0
  have hYn_meas : ∀ n : ℕ, Measurable (Y_n n) := by
    intro n
    let map_n : Vec3 → Vec4 := fun y' => joinTimeSpatial4 (fc.f y' - s_seq n) y'
    have hmap_c : Continuous map_n :=
      continuous_joinTimeSpatial4.comp
        ((fc.hf_lip.continuous.sub continuous_const).prodMk continuous_id)
    let split_Φ : Vec4 → ℝ × (ℝ × (ℝ × ℝ)) := fun y =>
      let z := Φ y
      (z 1, (z 0, (z 2, z 3)))
    have hF_c : ContinuousOn (fun y : Vec4 => Y_ext (split_Φ y).1 (split_Φ y).2) U_sub := by
      have hsp_c : ContinuousOn split_Φ U_sub := by
        have h0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hΦ_smooth.continuousOn
        have h1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hΦ_smooth.continuousOn
        have h2 := (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn hΦ_smooth.continuousOn
        have h3 := (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.comp_continuousOn hΦ_smooth.continuousOn
        exact h1.prodMk (h0.prodMk (h2.prodMk h3))
      refine hY_joint_cont.comp hsp_c fun y hy => ?_
      have hzt : Φ y ∈ H.c_ch.target := hΦ_targ ⟨y, hy, rfl⟩
      rw [H.htarget_eq] at hzt
      exact ⟨hzt.2.1, trivial⟩
    have hcomp_c : ContinuousOn (fun y' : Vec3 => g_ray y' (s_seq n)) E₃ :=
      hF_c.comp hmap_c.continuousOn fun y' hy' => hray_in_U y' hy' (s_seq n) (hs_seq_Ioc n)
    refine measurable_of_isOpen fun O hO => ?_
    obtain ⟨W, hW_open, hW_eq⟩ := continuousOn_iff'.mp hcomp_c O hO
    have hpre : Y_n n ⁻¹' O = (W ∩ E₃) ∪ (if θ_0 ∈ O then E₃ᶜ else ∅) := by
      ext y'
      by_cases hy : y' ∈ E₃
      · have hmem : y' ∈ (fun z => g_ray z (s_seq n)) ⁻¹' O ∩ E₃ ↔ y' ∈ W ∩ E₃ :=
          iff_of_eq (congrArg (y' ∈ ·) hW_eq)
        simpa [Y_n, hy] using hmem
      · by_cases hθ : θ_0 ∈ O <;> simp [Y_n, hy, hθ]
    rw [hpre]
    refine (hW_open.measurableSet.inter hE₃_meas).union ?_
    by_cases hθ : θ_0 ∈ O
    · simp only [hθ, ↓reduceIte]; exact hE₃_meas.compl
    · simp only [hθ, ↓reduceIte]; exact MeasurableSet.empty
  have hYn_cauchy : ∀ y' : Vec3, CauchySeq (fun n : ℕ => Y_n n y') := by
    intro y'
    by_cases hy' : y' ∈ E₃
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      have hVn_tend : Filter.Tendsto
          (fun n : ℕ => C_drift * (-(Φ (joinTimeSpatial4 (fc.f y' - s_seq n) y') 1)))
          Filter.atTop (𝓝 (0 : ℝ)) := by
        have h0 := (((hray_E₃ y' hy').2.2.comp hs_seq_tend0).neg).const_mul C_drift
        rw [neg_zero, mul_zero] at h0
        exact h0
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hVn_tend) (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hNm : dist (Y_n m y') (Y_n N y') < ε / 2 := by
        dsimp [Y_n]; simp only [hy', ↓reduceIte]
        have hb := hg_ray_pair y' hy' (hs_seq_Ioc m).1 (hs_seq_anti hm) (hs_seq_Ioc N).2
        have hN0 := hN N le_rfl
        rw [Real.dist_eq, sub_zero,
          abs_of_pos (mul_pos hC_drift_pos (neg_pos.mpr (hray_box4 y' hy' _ (hs_seq_Ioc N)).2.1.2))]
          at hN0
        exact lt_of_le_of_lt hb hN0
      have hNn : dist (Y_n n y') (Y_n N y') < ε / 2 := by
        dsimp [Y_n]; simp only [hy', ↓reduceIte]
        have hb := hg_ray_pair y' hy' (hs_seq_Ioc n).1 (hs_seq_anti hn) (hs_seq_Ioc N).2
        have hN0 := hN N le_rfl
        rw [Real.dist_eq, sub_zero,
          abs_of_pos (mul_pos hC_drift_pos (neg_pos.mpr (hray_box4 y' hy' _ (hs_seq_Ioc N)).2.1.2))]
          at hN0
        exact lt_of_le_of_lt hb hN0
      exact lt_of_le_of_lt (dist_triangle_right _ _ (Y_n N y'))
        (by linarith only [hNm, hNn, add_halves ε])
    · have hconst : (fun n : ℕ => Y_n n y') = fun _ => θ_0 := by
        ext n <;> simp [Y_n, hy']
      rw [hconst]; exact cauchySeq_const θ_0
  let Y_inf : Vec3 → ℝ × ℝ := fun y' => limUnder Filter.atTop (fun n : ℕ => Y_n n y')
  have hY_inf_tend : ∀ y' : Vec3,
      Filter.Tendsto (fun n : ℕ => Y_n n y') Filter.atTop (𝓝 (Y_inf y')) :=
    fun y' => (hYn_cauchy y').tendsto_limUnder
  have hY_inf_meas : Measurable Y_inf :=
    measurable_of_tendsto_metrizable hYn_meas (tendsto_pi_nhds.mpr hY_inf_tend)
  have hY_inf_ball : ∀ y' ∈ E₃, Y_inf y' ∈ Metric.closedBall θ_0 (2 * δ_θ) := by
    intro y' hy'
    refine Metric.isClosed_closedBall.mem_of_tendsto (hY_inf_tend y') ?_
    refine Filter.Eventually.of_forall fun n => ?_
    dsimp [Y_n]; simp only [hy', ↓reduceIte, g_ray]
    let z := Φ (joinTimeSpatial4 (fc.f y' - s_seq n) y')
    have hz_V : z 1 ∈ Set.Ioo (-H.V_0) 0 := (hray_box4 y' hy' (s_seq n) (hs_seq_Ioc n)).2.1
    have hθ_1 : (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ :=
      ((hray_E₃ y' hy').1 (s_seq n) (hs_seq_Ioc n)).2.1
    have hdr := hY_drift (z 1) hz_V (z 0) (z 2, z 3)
    rw [Metric.mem_closedBall] at hθ_1 ⊢
    exact (dist_triangle _ (z 2, z 3) θ_0).trans (by linarith only [hdr, hθ_1])
  have hY_inf_drift : ∀ y' ∈ E₃, ∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
      let z := Φ (joinTimeSpatial4 (fc.f y' - s) y')
      dist (Y_ext (z 1) (z 0, (z 2, z 3))) (Y_inf y') ≤ C_drift * (-z 1) := by
    intro y' hy' s hs z
    obtain ⟨N, hN⟩ := exists_nat_gt (τ_small / s)
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        dist (g_ray y' s) (Y_n n y') ≤ C_drift * (-z 1) := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      dsimp [Y_n]; simp only [hy', ↓reduceIte]
      have hsn_le : s_seq n ≤ s := by
        dsimp [s_seq]
        rw [div_le_iff₀ (by positivity)]
        have h1 : τ_small < (N : ℝ) * s := (div_lt_iff₀ hs.1).mp hN
        have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_le (α := ℝ)).mpr hn]
        nlinarith only [h1, h2, hs.1]
      rw [dist_comm]
      exact hg_ray_pair y' hy' (hs_seq_Ioc n).1 hsn_le hs.2
    exact le_of_tendsto (tendsto_const_nhds.dist (hY_inf_tend y')) hev
  -- Pushforward measure ν and 4D slab domination
  let ν : Measure (ℝ × ℝ) := (volume.restrict E₃).map Y_inf
  have hν_univ : ν Set.univ < ⊤ := by
    rw [Measure.map_apply hY_inf_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact hE₃_fin
  have hν_pos : 0 < ν (Metric.closedBall θ_0 (2 * δ_θ)) := by
    rw [Measure.map_apply hY_inf_meas Metric.isClosed_closedBall.measurableSet,
      Measure.restrict_apply (hY_inf_meas Metric.isClosed_closedBall.measurableSet)]
    have heq : Y_inf ⁻¹' Metric.closedBall θ_0 (2 * δ_θ) ∩ E₃ = E₃ :=
      Set.inter_eq_right.mpr hY_inf_ball
    rw [heq]; exact hE₃_pos
  -- Prove V_late ≤ b_max * τ_small using any element of E₃
  obtain ⟨y₀', hy₀'⟩ := nonempty_of_measure_ne_zero hE₃_pos.ne'
  have hV_late_le_bτ : V_late ≤ b_max * τ_small := by
    have h1 : V_late ≤ -(Φ (joinTimeSpatial4 (fc.f y₀' - τ_small) y₀') 1) := by
      have h : (Φ (joinTimeSpatial4 (fc.f y₀' - τ_small) y₀')) 1 ≤ -V_late := (hray_E₃ y₀' hy₀').2.1
      linarith only [h]
    exact h1.trans (hray_V_bounds y₀' hy₀' τ_small ⟨hτ_small_pos, le_rfl⟩).2
  let c_J : ℝ := (4 * Ω_hi ^ 2 * γ_hi)⁻¹
  have hc_J_pos : 0 < c_J := by dsimp [c_J]; positivity
  let C_ball : ℝ := (512 * δ_u * b_max) / c_J
  have hC_ball_nn : 0 ≤ C_ball := by dsimp [C_ball]; positivity
  have hν_ball : ∀ (x₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      ν (Metric.closedBall x₀ r) ≤ ENNReal.ofReal (C_ball * r ^ 2) := by
    intro x₀ r hr_pos _hr_le1
    let A : Set Vec3 := Y_inf ⁻¹' Metric.closedBall x₀ r ∩ E₃
    have hA_meas : MeasurableSet A :=
      (hY_inf_meas Metric.isClosed_closedBall.measurableSet).inter hE₃_meas
    have hA_fin : volume A < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hE₃_fin
    have hν_eq : ν (Metric.closedBall x₀ r) = volume A := by
      rw [Measure.map_apply hY_inf_meas Metric.isClosed_closedBall.measurableSet,
        Measure.restrict_apply (hY_inf_meas Metric.isClosed_closedBall.measurableSet)]
    let δ : ℝ := min (V_late / 2) (r / (C_drift + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos hV_late_pos) (div_pos hr_pos (by positivity))
    have hδ_lt_V0 : δ < H.V_0 :=
      lt_of_le_of_lt (min_le_left _ _) (lt_trans (half_lt_self hV_late_pos) hV_late_lt)
    have hδ_div_lt_τ : δ / b_max < τ_small := by
      rw [div_lt_iff₀ hb_max_pos]
      have h1 : δ < V_late := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hV_late_pos)
      linarith only [h1, hV_late_le_bτ]
    have hC_drift_δ : C_drift * δ ≤ r := by
      calc C_drift * δ ≤ C_drift * (r / (C_drift + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hC_drift_pos.le
        _ ≤ (C_drift + 1) * (r / (C_drift + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hr_pos.le (by positivity))
        _ = r := mul_div_cancel₀ r (by positivity)
    let hf_meas : Measurable fc.f := fc.hf_lip.continuous.measurable
    let e_sh := graphShearEquiv4 fc.f hf_meas
    let R_sh : Set (ℝ × Vec3) := Set.Ioo (0 : ℝ) (δ / b_max) ×ˢ A
    have hR_meas : MeasurableSet R_sh := isOpen_Ioo.measurableSet.prod hA_meas
    let S_4D : Set Vec4 := e_sh '' R_sh
    have hS_meas : MeasurableSet S_4D :=
      e_sh.measurableEmbedding.measurableSet_image' hR_meas
    have hS_vol : volume S_4D = ENNReal.ofReal (δ / b_max) * volume A := by
      have hmp := measurePreserving_graphShearEquiv4 fc.f hf_meas
      have hpre_eq : e_sh ⁻¹' S_4D = R_sh := Set.preimage_image_eq R_sh e_sh.injective
      rw [← hmp.measure_preimage hS_meas.nullMeasurableSet, hpre_eq]
      change (volume.prod volume) (Set.Ioo (0 : ℝ) (δ / b_max) ×ˢ A) = _
      rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo, sub_zero]
    have hS_sub_U : S_4D ⊆ U_sub := by
      rintro _ ⟨⟨s, y'⟩, ⟨hs, hyA⟩, rfl⟩
      rw [graphShearEquiv4_apply]
      exact hray_in_U y' hyA.2 s ⟨hs.1, (hs.2.trans hδ_div_lt_τ).le⟩
    -- Lower bound on volume (Φ '' S_4D) via Jacobian determinant
    have hjac_lo : ENNReal.ofReal (c_J * (δ / b_max)) * volume A ≤ volume (Φ '' S_4D) := by
      have hΦ_fd : ∀ q ∈ S_4D, HasFDerivWithinAt Φ (fderiv ℝ Φ q) S_4D q := fun q hq =>
        (((hΦ_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds (hS_sub_U hq))).differentiableAt
          one_ne_zero).hasFDerivAt.hasFDerivWithinAt
      rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS_meas hΦ_fd (hΦ_inj.mono hS_sub_U)]
      have hdet_ge : ∀ q ∈ S_4D, ENNReal.ofReal c_J ≤ ENNReal.ofReal |(fderiv ℝ Φ q).det| := by
        rintro _ ⟨⟨s, y'⟩, ⟨hs, hyA⟩, rfl⟩
        rw [graphShearEquiv4_apply]
        have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) τ_small := ⟨hs.1, (hs.2.trans hδ_div_lt_τ).le⟩
        obtain ⟨c0, c1, c23⟩ := hray_box4 y' hyA.2 s hs_Ioc
        obtain ⟨_, hΩ_hi_z, hγ_z, _⟩ :=
          hstrip_box (Φ (joinTimeSpatial4 (fc.f y' - s) y')) c0 c1 c23
        exact ENNReal.ofReal_le_ofReal
          (transition_fderiv_det_lower_bound4 H hU_open hΦ_targ hΦ_smooth hM_near hpull_metric
            hΩ_hi_pos hγ_lo_pos hγ_lh (hray_in_U y' hyA.2 s hs_Ioc) hΩ_hi_z hγ_z)
      calc ENNReal.ofReal (c_J * (δ / b_max)) * volume A
          = ENNReal.ofReal c_J * (ENNReal.ofReal (δ / b_max) * volume A) := by
              rw [ENNReal.ofReal_mul hc_J_pos.le, mul_assoc]
        _ = ∫⁻ _ in S_4D, ENNReal.ofReal c_J ∂volume := by
              rw [MeasureTheory.setLIntegral_const, hS_vol]
        _ ≤ ∫⁻ q in S_4D, ENNReal.ofReal |(fderiv ℝ Φ q).det| ∂volume :=
              MeasureTheory.setLIntegral_mono' hS_meas hdet_ge
    -- Upper bound on volume (Φ '' S_4D) via splitSliceVEquiv4 and (V, u)-Tonelli slicing
    let T_slice : Set (ℝ × (ℝ × (ℝ × ℝ))) :=
      {p | p.1 ∈ Set.Ioo (-δ) 0 ∧
        p.2.1 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
        Y_ext p.1 p.2 ∈ Metric.closedBall x₀ (2 * r)}
    have hT_meas : MeasurableSet T_slice := by
      let O_dom : Set (ℝ × (ℝ × (ℝ × ℝ))) := Set.Ioo (-δ) 0 ×ˢ Set.univ
      have hO_open : IsOpen O_dom := isOpen_Ioo.prod isOpen_univ
      have hO_sub : O_dom ⊆ Set.Ioo (-H.V_0) 0 ×ˢ Set.univ := fun p hp =>
        ⟨⟨lt_of_lt_of_le (neg_lt_neg hδ_lt_V0) hp.1.1.le, hp.1.2⟩, trivial⟩
      have hYc : ContinuousOn (fun p : ℝ × (ℝ × (ℝ × ℝ)) => Y_ext p.1 p.2) O_dom :=
        hY_joint_cont.mono hO_sub
      have hGδ : {p ∈ O_dom | Y_ext p.1 p.2 ∈ Metric.closedBall x₀ (2 * r)} =
          ⋂ n : ℕ, (O_dom ∩ (fun p : ℝ × (ℝ × (ℝ × ℝ)) => Y_ext p.1 p.2) ⁻¹'
            Metric.ball x₀ (2 * r + 1 / ((n : ℝ) + 1))) := by
        ext p
        simp only [Set.mem_sep_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
          Metric.mem_closedBall, Metric.mem_ball]
        constructor
        · rintro ⟨hpO, hle⟩ n
          exact ⟨hpO, lt_of_le_of_lt hle (lt_add_of_pos_right _ (by positivity))⟩
        · intro hall
          refine ⟨(hall 0).1, le_of_forall_pos_le_add fun ε hε => ?_⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
          have h1 : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have h' := (div_lt_iff₀ hε).mp hn
            linarith only [h', hε]
          have hlt := (hall n).2
          linarith only [hlt, h1]
      have hGδ_meas : MeasurableSet {p ∈ O_dom | Y_ext p.1 p.2 ∈ Metric.closedBall x₀ (2 * r)} := by
        rw [hGδ]
        exact MeasurableSet.iInter fun n =>
          (hYc.isOpen_inter_preimage hO_open Metric.isOpen_ball).measurableSet
      have hT_eq : T_slice =
          {p ∈ O_dom | Y_ext p.1 p.2 ∈ Metric.closedBall x₀ (2 * r)} ∩
            (fun p : ℝ × (ℝ × (ℝ × ℝ)) => p.2.1) ⁻¹' Set.Icc (u_0 - δ_u) (u_0 + δ_u) := by
        ext p
        change (p.1 ∈ Set.Ioo (-δ) 0 ∧ p.2.1 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
            Y_ext p.1 p.2 ∈ Metric.closedBall x₀ (2 * r)) ↔
          ((p.1 ∈ Set.Ioo (-δ) 0 ∧ True) ∧ Y_ext p.1 p.2 ∈ Metric.closedBall x₀ (2 * r)) ∧
            p.2.1 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u)
        tauto
      rw [hT_eq]
      exact hGδ_meas.inter
        (isClosed_Icc.measurableSet.preimage (continuous_fst.comp continuous_snd).measurable)
    have hΦS_in_T : Φ '' S_4D ⊆ splitSliceVEquiv4 ⁻¹' T_slice := by
      rintro _ ⟨_, ⟨⟨s, y'⟩, ⟨hs, hyA⟩, rfl⟩, rfl⟩
      rw [Set.mem_preimage, splitSliceVEquiv4_apply, graphShearEquiv4_apply]
      let z := Φ (joinTimeSpatial4 (fc.f y' - s) y')
      have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) τ_small := ⟨hs.1, (hs.2.trans hδ_div_lt_τ).le⟩
      have hVb := (hray_V_bounds y' hyA.2 s hs_Ioc).2
      have hV_gt : -δ < z 1 := by
        have hlt : s * b_max < δ := (lt_div_iff₀ hb_max_pos).mp hs.2
        dsimp [z] at hVb ⊢; linarith only [hVb, hlt]
      have hV_lt0 : z 1 < 0 := (hray_box4 y' hyA.2 s hs_Ioc).2.1.2
      have hu_in : z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) := ((hray_E₃ y' hyA.2).1 s hs_Ioc).1
      have hdr := hY_inf_drift y' hyA.2 s hs_Ioc
      have hy_ball : dist (Y_inf y') x₀ ≤ r := Metric.mem_closedBall.mp hyA.1
      have hdist_2r : dist (Y_ext (z 1) (z 0, (z 2, z 3))) x₀ ≤ 2 * r := by
        have h1 : C_drift * (-z 1) ≤ C_drift * δ :=
          mul_le_mul_of_nonneg_left (by linarith only [hV_gt]) hC_drift_pos.le
        exact (dist_triangle _ (Y_inf y') x₀).trans
          (by dsimp [z] at hdr h1 ⊢; linarith only [hdr, h1, hC_drift_δ, hy_ball])
      exact ⟨⟨hV_gt, hV_lt0⟩, hu_in, Metric.mem_closedBall.mpr hdist_2r⟩
    have hT_vol_le : volume T_slice ≤ ENNReal.ofReal (512 * δ_u * δ * r ^ 2) := by
      change (volume.prod volume) T_slice ≤ _
      rw [MeasureTheory.Measure.prod_apply hT_meas]
      have hslice_V : ∀ V : ℝ,
          volume (Prod.mk V ⁻¹' T_slice) ≤
            (Set.Ioo (-δ) 0).indicator (fun _ => ENNReal.ofReal (512 * δ_u * r ^ 2)) V := by
        intro V
        by_cases hV : V ∈ Set.Ioo (-δ) 0
        · rw [Set.indicator_of_mem hV]
          have hV_col : V ∈ Set.Ioo (-H.V_0) 0 :=
            ⟨lt_of_lt_of_le (neg_lt_neg hδ_lt_V0) hV.1.le, hV.2⟩
          have hfibV_eq : Prod.mk V ⁻¹' T_slice =
              {x : ℝ × (ℝ × ℝ) | x.1 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
                Y_ext V x ∈ Metric.closedBall x₀ (2 * r)} := by
            ext x
            change (V ∈ Set.Ioo (-δ) 0 ∧ x.1 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
                Y_ext V x ∈ Metric.closedBall x₀ (2 * r)) ↔
              (x.1 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧ Y_ext V x ∈ Metric.closedBall x₀ (2 * r))
            simp only [hV, true_and]
          have hfibV_meas : MeasurableSet (Prod.mk V ⁻¹' T_slice) := by
            rw [hfibV_eq]
            exact ((isClosed_Icc.preimage continuous_fst).inter
              (Metric.isClosed_closedBall.preimage (hY_lip V hV_col).continuous)).measurableSet
          change (volume.prod volume) (Prod.mk V ⁻¹' T_slice) ≤ _
          rw [MeasureTheory.Measure.prod_apply hfibV_meas]
          have hslice_u : ∀ u : ℝ,
              volume (Prod.mk u ⁻¹' (Prod.mk V ⁻¹' T_slice)) ≤
                (Set.Icc (u_0 - δ_u) (u_0 + δ_u)).indicator
                  (fun _ => ENNReal.ofReal (256 * r ^ 2)) u := by
            intro u
            by_cases hu : u ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u)
            · rw [Set.indicator_of_mem hu]
              have hu3 : u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) :=
                ⟨by linarith only [hu.1, hδ_u_pos], by linarith only [hu.2, hδ_u_pos]⟩
              let F_u := Prod.mk u ⁻¹' (Prod.mk V ⁻¹' T_slice)
              by_cases hne : F_u.Nonempty
              · obtain ⟨θ_star, hθ_star⟩ := hne
                have hsub_ball : F_u ⊆ Metric.closedBall θ_star (8 * r) := by
                  intro θ hθ
                  have h1 : Y_ext V (u, θ) ∈ Metric.closedBall x₀ (2 * r) := hθ.2.2
                  have h2 : Y_ext V (u, θ_star) ∈ Metric.closedBall x₀ (2 * r) := hθ_star.2.2
                  rw [Metric.mem_closedBall] at h1 h2 ⊢
                  have hco := hY_colip V hV_col u hu3 θ θ_star
                  have htr := (dist_triangle_right _ _ x₀).trans (add_le_add h1 h2)
                  linarith only [hco, htr]
                calc volume F_u ≤ volume (Metric.closedBall θ_star (8 * r)) := measure_mono hsub_ball
                  _ = ENNReal.ofReal (4 * (8 * r) ^ 2) :=
                      volume_closedBall_plane θ_star (by positivity)
                  _ = ENNReal.ofReal (256 * r ^ 2) := by ring_nf
              · change volume F_u ≤ _; rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
            · rw [Set.indicator_of_notMem hu]
              have hemp : Prod.mk u ⁻¹' (Prod.mk V ⁻¹' T_slice) = ∅ := by
                ext θ
                change (V ∈ Set.Ioo (-δ) 0 ∧ u ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
                  Y_ext V (u, θ) ∈ Metric.closedBall x₀ (2 * r)) ↔ False
                simp only [hu, false_and, and_false]
              rw [hemp, measure_empty]
          calc ∫⁻ u : ℝ, volume (Prod.mk u ⁻¹' (Prod.mk V ⁻¹' T_slice)) ∂volume
              ≤ ∫⁻ u : ℝ, (Set.Icc (u_0 - δ_u) (u_0 + δ_u)).indicator
                  (fun _ => ENNReal.ofReal (256 * r ^ 2)) u ∂volume :=
                MeasureTheory.lintegral_mono hslice_u
            _ = ENNReal.ofReal (256 * r ^ 2) * volume (Set.Icc (u_0 - δ_u) (u_0 + δ_u)) :=
                MeasureTheory.lintegral_indicator_const isClosed_Icc.measurableSet _
            _ = ENNReal.ofReal (256 * r ^ 2) * ENNReal.ofReal (2 * δ_u) := by
                rw [Real.volume_Icc]; ring_nf
            _ = ENNReal.ofReal (512 * δ_u * r ^ 2) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
        · rw [Set.indicator_of_notMem hV]
          have hemp : Prod.mk V ⁻¹' T_slice = ∅ := by
            ext x
            change (V ∈ Set.Ioo (-δ) 0 ∧ x.1 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
              Y_ext V x ∈ Metric.closedBall x₀ (2 * r)) ↔ False
            simp only [hV, false_and]
          rw [hemp, measure_empty]
      calc ∫⁻ V : ℝ, volume (Prod.mk V ⁻¹' T_slice) ∂volume
          ≤ ∫⁻ V : ℝ, (Set.Ioo (-δ) 0).indicator
              (fun _ => ENNReal.ofReal (512 * δ_u * r ^ 2)) V ∂volume :=
            MeasureTheory.lintegral_mono hslice_V
        _ = ENNReal.ofReal (512 * δ_u * r ^ 2) * volume (Set.Ioo (-δ) 0) :=
            MeasureTheory.lintegral_indicator_const isOpen_Ioo.measurableSet _
        _ = ENNReal.ofReal (512 * δ_u * r ^ 2) * ENNReal.ofReal δ := by
            rw [Real.volume_Ioo, zero_sub, neg_neg]
        _ = ENNReal.ofReal (512 * δ_u * δ * r ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
    have hboth : ENNReal.ofReal (c_J * (δ / b_max)) * volume A ≤
        ENNReal.ofReal (512 * δ_u * δ * r ^ 2) :=
      hjac_lo.trans ((measure_mono hΦS_in_T).trans
        ((measurePreserving_splitSliceVEquiv4.measure_preimage hT_meas.nullMeasurableSet).le.trans
          hT_vol_le))
    have hc_pos : 0 < c_J * (δ / b_max) := by positivity
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hboth
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
      ENNReal.toReal_ofReal (by positivity)] at htoReal
    have hA_real : (volume A).toReal ≤ C_ball * r ^ 2 := by
      rw [← le_div_iff₀' hc_pos] at htoReal
      refine htoReal.trans_eq ?_
      dsimp [C_ball]
      field_simp [hc_J_pos.ne', hδ_pos.ne', hb_max_pos.ne']
    rw [hν_eq, ← ENNReal.ofReal_toReal hA_fin.ne]
    exact ENNReal.ofReal_le_ofReal hA_real
  exact ⟨Y_inf, C_drift, 25 * C_ball, hY_inf_meas, hC_drift_pos, by positivity,
    hY_inf_ball, hY_inf_drift, hν_univ, hν_pos,
    measure_le_smul_volume_of_closedBall_plane ν hC_ball_nn hν_ball⟩

end TerminalLabelDomination

/-- Explicit `2 × 2` inverse matrix `(det γ)⁻¹ !![γ₁₁, -γ₀₁; -γ₁₀, γ₀₀]`. -/
def mat2Inv (γ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    (γ.det)⁻¹ *
      if i = 0 then (if j = 0 then γ 1 1 else -γ 0 1)
      else (if j = 0 then -γ 1 0 else γ 0 0)

/-- Squared `γ⁻¹`-Frobenius norm `∑_{A,B,C,D} γ^{AC} γ^{BD} M_{AB} M_{CD}` of a `2 × 2` screen matrix. -/
def mat2NormSq (γ M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
    mat2Inv γ a c * mat2Inv γ b d * M a b * M c d

/-- Exported chart-metric derivative `L¹` sum `∑_{σ,μ,ν} |∂_σ g_{μν}(y)|`. -/
def chartMetricDerivSumPub4 (g_chart : Sym2Field4) (y : Vec4) : ℝ :=
  ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, |pderiv4 σ (fun z => g_chart z μ ν) y|

lemma chartMetricDerivSumPub4_nonneg (g_chart : Sym2Field4) (y : Vec4) :
    0 ≤ chartMetricDerivSumPub4 g_chart y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Determinant, inverse, entry, and quadratic form bounds for a symmetric positive-definite `2 × 2`
screen matrix `γ`. -/
lemma mat2Inv_properties
    {γ : Matrix (Fin 2) (Fin 2) ℝ} {γ_lo γ_hi : ℝ}
    (hγ_sym : γ.IsSymm) (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi)
    (hγ_b : ∀ v : Fin 2 → ℝ,
      γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, γ a b * v a * v b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, γ a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) :
    let γi := mat2Inv γ
    γ_lo ≤ γ 0 0 ∧ γ_lo ≤ γ 1 1 ∧
    (∀ a b : Fin 2, |γ a b| ≤ 2 * γ_hi) ∧
    γ_lo ^ 2 ≤ γ.det ∧ γ.det ≤ 4 * γ_hi ^ 2 ∧
    γi.IsSymm ∧ γ * γi = 1 ∧ γi * γ = 1 ∧
    (∀ a b : Fin 2, |γi a b| ≤ 2 * γ_hi / γ_lo ^ 2) ∧
    (∀ w : Fin 2 → ℝ,
      let u : Fin 2 → ℝ := fun a => ∑ b : Fin 2, γi a b * w b
      (∀ a : Fin 2, ∑ b : Fin 2, γ a b * u b = w a) ∧
      (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b =
        ∑ a : Fin 2, ∑ b : Fin 2, γ a b * u a * u b) ∧
      (γ_lo / (16 * γ_hi ^ 2)) * (w 0 ^ 2 + w 1 ^ 2) ≤
        ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b ≤
        γ_lo⁻¹ * (w 0 ^ 2 + w 1 ^ 2) ∧
      u 0 ^ 2 + u 1 ^ 2 ≤ γ_lo⁻¹ * (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b)) := by
  intro γi
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have h10 : γ 1 0 = γ 0 1 := by simpa using congrArg (fun M => M 0 1) hγ_sym
  have he0 := hγ_b ![1, 0]
  have he1 := hγ_b ![0, 1]
  have he11 := (hγ_b ![1, 1]).2
  have he1m := (hγ_b ![1, -1]).2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he0 he1 he11 he1m
  rw [h10] at he11 he1m
  have h00_lo : γ_lo ≤ γ 0 0 := by linarith only [he0.1]
  have h11_lo : γ_lo ≤ γ 1 1 := by linarith only [he1.1]
  have h00_pos : 0 < γ 0 0 := lt_of_lt_of_le hγ_lo_pos h00_lo
  have h_entry : ∀ a b : Fin 2, |γ a b| ≤ 2 * γ_hi := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp <;> rw [abs_le] <;>
      exact ⟨by linarith only [he0.1, he0.2, he1.1, he1.2, he11, he1m, h10, hγ_lo_pos],
             by linarith only [he0.1, he0.2, he1.1, he1.2, he11, he1m, h10, hγ_lo_pos]⟩
  have hdet_eq : γ.det = γ 0 0 * γ 1 1 - (γ 0 1) ^ 2 := by
    rw [Matrix.det_fin_two, h10]; ring
  have hdet_lo : γ_lo ^ 2 ≤ γ.det := by
    have hv := (hγ_b ![-γ 0 1, γ 0 0]).1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    rw [h10] at hv
    have hmul : γ 0 0 * (γ_lo * γ 0 0) ≤ γ 0 0 * γ.det := by
      rw [hdet_eq]; nlinarith only [sq_nonneg (γ 0 1), hv, hγ_lo_pos]
    have h1 : γ_lo * γ 0 0 ≤ γ.det := le_of_mul_le_mul_left hmul h00_pos
    nlinarith only [h1, h00_lo, hγ_lo_pos]
  have hdet_pos : 0 < γ.det := lt_of_lt_of_le (sq_pos_of_pos hγ_lo_pos) hdet_lo
  have hd_ne : γ.det ≠ 0 := hdet_pos.ne'
  have hdet_hi : γ.det ≤ 4 * γ_hi ^ 2 := by
    rw [hdet_eq]
    have h0 := abs_le.mp (h_entry 0 0)
    have h1 := abs_le.mp (h_entry 1 1)
    nlinarith only [h0.1, h0.2, h1.1, h1.2, sq_nonneg (γ 0 1), hγ_hi_pos]
  have hγi_sym : γi.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [γi, mat2Inv, h10]
  have hmul_r : γ * γi = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γi, mat2Inv, Matrix.mul_apply, Fin.sum_univ_two, h10]
    · calc γ 0 0 * ((γ.det)⁻¹ * γ 1 1) - γ 0 1 * ((γ.det)⁻¹ * γ 0 1)
          = (γ.det)⁻¹ * γ.det := by rw [hdet_eq]; ring
        _ = 1 := inv_mul_cancel₀ hd_ne
    · ring
    · ring
    · calc -(γ 0 1 * ((γ.det)⁻¹ * γ 0 1)) + γ 1 1 * ((γ.det)⁻¹ * γ 0 0)
          = (γ.det)⁻¹ * γ.det := by rw [hdet_eq]; ring
        _ = 1 := inv_mul_cancel₀ hd_ne
  have hmul_l : γi * γ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γi, mat2Inv, Matrix.mul_apply, Fin.sum_univ_two, h10]
    · calc (γ.det)⁻¹ * γ 1 1 * γ 0 0 - (γ.det)⁻¹ * γ 0 1 * γ 0 1
          = (γ.det)⁻¹ * γ.det := by rw [hdet_eq]; ring
        _ = 1 := inv_mul_cancel₀ hd_ne
    · ring
    · ring
    · calc -((γ.det)⁻¹ * γ 0 1 * γ 0 1) + (γ.det)⁻¹ * γ 0 0 * γ 1 1
          = (γ.det)⁻¹ * γ.det := by rw [hdet_eq]; ring
        _ = 1 := inv_mul_cancel₀ hd_ne
  have hγi_entry : ∀ a b : Fin 2, |γi a b| ≤ 2 * γ_hi / γ_lo ^ 2 := by
    intro a b
    have hinv_le : (γ.det)⁻¹ ≤ (γ_lo ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hγ_lo_pos) hdet_lo
    fin_cases a <;> fin_cases b <;> dsimp [γi, mat2Inv] <;>
      rw [abs_mul, abs_of_pos (inv_pos.mpr hdet_pos)]
    · calc (γ.det)⁻¹ * |γ 1 1| ≤ (γ_lo ^ 2)⁻¹ * (2 * γ_hi) :=
          mul_le_mul hinv_le (h_entry 1 1) (abs_nonneg _) (by positivity)
        _ = 2 * γ_hi / γ_lo ^ 2 := by ring
    · rw [abs_neg]
      calc (γ.det)⁻¹ * |γ 0 1| ≤ (γ_lo ^ 2)⁻¹ * (2 * γ_hi) :=
          mul_le_mul hinv_le (h_entry 0 1) (abs_nonneg _) (by positivity)
        _ = 2 * γ_hi / γ_lo ^ 2 := by ring
    · rw [abs_neg]
      calc (γ.det)⁻¹ * |γ 1 0| ≤ (γ_lo ^ 2)⁻¹ * (2 * γ_hi) :=
          mul_le_mul hinv_le (h_entry 1 0) (abs_nonneg _) (by positivity)
        _ = 2 * γ_hi / γ_lo ^ 2 := by ring
    · calc (γ.det)⁻¹ * |γ 0 0| ≤ (γ_lo ^ 2)⁻¹ * (2 * γ_hi) :=
          mul_le_mul hinv_le (h_entry 0 0) (abs_nonneg _) (by positivity)
        _ = 2 * γ_hi / γ_lo ^ 2 := by ring
  have hquad : ∀ w : Fin 2 → ℝ,
      let u : Fin 2 → ℝ := fun a => ∑ b : Fin 2, γi a b * w b
      (∀ a : Fin 2, ∑ b : Fin 2, γ a b * u b = w a) ∧
      (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b =
        ∑ a : Fin 2, ∑ b : Fin 2, γ a b * u a * u b) ∧
      (γ_lo / (16 * γ_hi ^ 2)) * (w 0 ^ 2 + w 1 ^ 2) ≤
        ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b ≤
        γ_lo⁻¹ * (w 0 ^ 2 + w 1 ^ 2) ∧
      u 0 ^ 2 + u 1 ^ 2 ≤ γ_lo⁻¹ * (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b) := by
    intro w u
    have hγu : ∀ a : Fin 2, ∑ b : Fin 2, γ a b * u b = w a := by
      intro a
      calc ∑ b : Fin 2, γ a b * (∑ c : Fin 2, γi b c * w c)
          = ∑ c : Fin 2, (γ * γi) a c * w c := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
        _ = w a := by
            rw [hmul_r]
            fin_cases a <;> simp [Matrix.one_apply]
    have hq_eq : ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b =
        ∑ a : Fin 2, ∑ b : Fin 2, γ a b * u a * u b := by
      have hw0 := (hγu 0).symm
      have hw1 := (hγu 1).symm
      have hγi10 : γi 1 0 = γi 0 1 := by simpa using congrArg (fun M => M 0 1) hγi_sym
      conv_lhs =>
        simp only [Fin.sum_univ_two]
        rw [hw0, hw1]
      simp only [Fin.sum_univ_two]
      calc (γi 0 0 * (γ 0 0 * u 0 + γ 0 1 * u 1) * (γ 0 0 * u 0 + γ 0 1 * u 1) +
            γi 0 1 * (γ 0 0 * u 0 + γ 0 1 * u 1) * (γ 1 0 * u 0 + γ 1 1 * u 1)) +
           (γi 1 0 * (γ 1 0 * u 0 + γ 1 1 * u 1) * (γ 0 0 * u 0 + γ 0 1 * u 1) +
            γi 1 1 * (γ 1 0 * u 0 + γ 1 1 * u 1) * (γ 1 0 * u 0 + γ 1 1 * u 1))
          = (γ 0 0 * u 0 + γ 0 1 * u 1) * ((γi * γ) 0 0 * u 0 + (γi * γ) 0 1 * u 1) +
            (γ 1 0 * u 0 + γ 1 1 * u 1) * ((γi * γ) 1 0 * u 0 + (γi * γ) 1 1 * u 1) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two, hγi10, h10]; ring
        _ = (γ 0 0 * u 0 * u 0 + γ 0 1 * u 0 * u 1) +
            (γ 1 0 * u 1 * u 0 + γ 1 1 * u 1 * u 1) := by
            rw [hmul_l]; simp; ring
    have hu_lo := (hγ_b u).1
    have hu_sq_le : u 0 ^ 2 + u 1 ^ 2 ≤
        γ_lo⁻¹ * (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b) := by
      rw [hq_eq, inv_mul_eq_div, le_div_iff₀' hγ_lo_pos]
      exact hu_lo
    have hw_le_u : w 0 ^ 2 + w 1 ^ 2 ≤ 16 * γ_hi ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
      rw [← hγu 0, ← hγu 1]
      simp only [Fin.sum_univ_two]
      have s00 : (γ 0 0) ^ 2 ≤ 4 * γ_hi ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (h_entry 0 0) 2; rw [sq_abs] at h; linarith only [h]
      have s01 : (γ 0 1) ^ 2 ≤ 4 * γ_hi ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (h_entry 0 1) 2; rw [sq_abs] at h; linarith only [h]
      have s10 : (γ 1 0) ^ 2 ≤ 4 * γ_hi ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (h_entry 1 0) 2; rw [sq_abs] at h; linarith only [h]
      have s11 : (γ 1 1) ^ 2 ≤ 4 * γ_hi ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (h_entry 1 1) 2; rw [sq_abs] at h; linarith only [h]
      have m00 := mul_le_mul_of_nonneg_right s00 (sq_nonneg (u 0))
      have m01 := mul_le_mul_of_nonneg_right s01 (sq_nonneg (u 1))
      have m10 := mul_le_mul_of_nonneg_right s10 (sq_nonneg (u 0))
      have m11 := mul_le_mul_of_nonneg_right s11 (sq_nonneg (u 1))
      have q0 : (γ 0 0 * u 0 + γ 0 1 * u 1) ^ 2 ≤
          2 * (γ 0 0) ^ 2 * (u 0) ^ 2 + 2 * (γ 0 1) ^ 2 * (u 1) ^ 2 := by
        linarith only [sq_nonneg (γ 0 0 * u 0 - γ 0 1 * u 1)]
      have q1 : (γ 1 0 * u 0 + γ 1 1 * u 1) ^ 2 ≤
          2 * (γ 1 0) ^ 2 * (u 0) ^ 2 + 2 * (γ 1 1) ^ 2 * (u 1) ^ 2 := by
        linarith only [sq_nonneg (γ 1 0 * u 0 - γ 1 1 * u 1)]
      linarith only [q0, q1, m00, m01, m10, m11]
    have hq_lo : (γ_lo / (16 * γ_hi ^ 2)) * (w 0 ^ 2 + w 1 ^ 2) ≤
        ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b := by
      rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
      calc γ_lo * (w 0 ^ 2 + w 1 ^ 2)
          ≤ γ_lo * (16 * γ_hi ^ 2 * (u 0 ^ 2 + u 1 ^ 2)) :=
            mul_le_mul_of_nonneg_left hw_le_u hγ_lo_pos.le
        _ = 16 * γ_hi ^ 2 * (γ_lo * (u 0 ^ 2 + u 1 ^ 2)) := by ring
        _ ≤ 16 * γ_hi ^ 2 * (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b) :=
            mul_le_mul_of_nonneg_left (hq_eq ▸ hu_lo) (by positivity)
    have hq_hi : ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b ≤
        γ_lo⁻¹ * (w 0 ^ 2 + w 1 ^ 2) := by
      have hwu : ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b = w 0 * u 0 + w 1 * u 1 := by
        dsimp [u]; simp only [Fin.sum_univ_two]; ring
      have hcs : (w 0 * u 0 + w 1 * u 1) ^ 2 ≤ (w 0 ^ 2 + w 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by
        nlinarith only [sq_nonneg (w 0 * u 1 - w 1 * u 0)]
      have hq_nn : 0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b :=
        hq_eq ▸ (le_trans (by positivity) hu_lo)
      by_cases hq0 : ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b = 0
      · rw [hq0]; positivity
      · have hq_pos : 0 < ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b :=
          lt_of_le_of_ne hq_nn (Ne.symm hq0)
        have hsq : (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b) ^ 2 ≤
            ((∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b) *
              (γ_lo⁻¹ * (w 0 ^ 2 + w 1 ^ 2))) := by
          calc (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b) ^ 2
              = (w 0 * u 0 + w 1 * u 1) ^ 2 := by rw [hwu]
            _ ≤ (w 0 ^ 2 + w 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := hcs
            _ ≤ (w 0 ^ 2 + w 1 ^ 2) *
                (γ_lo⁻¹ * (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b)) :=
              mul_le_mul_of_nonneg_left hu_sq_le (by positivity)
            _ = (∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b) *
                (γ_lo⁻¹ * (w 0 ^ 2 + w 1 ^ 2)) := by ring
        rw [sq] at hsq
        exact le_of_mul_le_mul_left hsq hq_pos
    exact ⟨hγu, hq_eq, hq_lo, hq_hi, hu_sq_le⟩
  exact ⟨h00_lo, h11_lo, h_entry, hdet_lo, hdet_hi, hγi_sym, hmul_r, hmul_l,
    hγi_entry, hquad⟩

/-- Frobenius coercivity and `2 × 2` Parseval Cauchy–Schwarz inequality for `mat2NormSq γ C`. -/
lemma mat2NormSq_and_parseval
    {γ : Matrix (Fin 2) (Fin 2) ℝ} {γ_lo γ_hi : ℝ}
    (hγ_sym : γ.IsSymm) (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi)
    (hγ_b : ∀ v : Fin 2 → ℝ,
      γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, γ a b * v a * v b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, γ a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) :
    let γi := mat2Inv γ
    (∀ C : Matrix (Fin 2) (Fin 2) ℝ,
      (γ_lo / (16 * γ_hi ^ 2)) ^ 2 * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2) ≤
        mat2NormSq γ C ∧
      mat2NormSq γ C ≤ (16 * γ_hi ^ 2 / γ_lo ^ 4) * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2)) ∧
    (∀ (C : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ),
      C.IsSymm →
      let u : Fin 2 → ℝ := fun a => ∑ b : Fin 2, γi a b * w b
      let q : ℝ := ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b
      let Cu : Fin 2 → ℝ := fun a => ∑ b : Fin 2, C a b * u b
      (∑ a : Fin 2, ∑ b : Fin 2, γi a b * Cu a * Cu b) ≤ q * mat2NormSq γ C) := by
  intro γi
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have h10 : γ 1 0 = γ 0 1 := by simpa using congrArg (fun M => M 0 1) hγ_sym
  obtain ⟨_, h11_lo, _, hdet_lo, _, hγi_sym, _, _, hγi_entry, hquad⟩ :=
    mat2Inv_properties hγ_sym hγ_lo_pos hγ_lh hγ_b
  have hdet_eq : γ.det = γ 0 0 * γ 1 1 - (γ 0 1) ^ 2 := by
    rw [Matrix.det_fin_two, h10]; ring
  have hdet_pos : 0 < γ.det := lt_of_lt_of_le (sq_pos_of_pos hγ_lo_pos) hdet_lo
  have hnormC : ∀ C : Matrix (Fin 2) (Fin 2) ℝ,
      (γ_lo / (16 * γ_hi ^ 2)) ^ 2 * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2) ≤
        mat2NormSq γ C ∧
      mat2NormSq γ C ≤ (16 * γ_hi ^ 2 / γ_lo ^ 4) * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2) := by
    intro C
    have hγi00_pos : 0 < mat2Inv γ 0 0 := by
      dsimp [mat2Inv]; exact mul_pos (inv_pos.mpr hdet_pos) (lt_of_lt_of_le hγ_lo_pos h11_lo)
    have hγi_det_pos : 0 < mat2Inv γ 0 0 * mat2Inv γ 1 1 - (mat2Inv γ 0 1) ^ 2 := by
      dsimp [mat2Inv]
      have h : ((γ.det)⁻¹ * γ 1 1) * ((γ.det)⁻¹ * γ 0 0) - ((γ.det)⁻¹ * (-γ 0 1)) ^ 2 =
          (γ.det)⁻¹ ^ 2 * γ.det := by rw [hdet_eq]; ring
      rw [h]; positivity
    let L00 : ℝ := Real.sqrt (mat2Inv γ 0 0)
    let L10 : ℝ := mat2Inv γ 0 1 / L00
    let L11 : ℝ := Real.sqrt ((mat2Inv γ 0 0 * mat2Inv γ 1 1 - (mat2Inv γ 0 1) ^ 2) / mat2Inv γ 0 0)
    let L : Fin 2 → Fin 2 → ℝ := fun a l =>
      if a = 0 then (if l = 0 then L00 else 0) else (if l = 0 then L10 else L11)
    have hLL : ∀ a c : Fin 2, mat2Inv γ a c = ∑ l : Fin 2, L a l * L c l := by
      have h00_sq : L00 ^ 2 = mat2Inv γ 0 0 := Real.sq_sqrt hγi00_pos.le
      have h11_sq : L11 ^ 2 =
          (mat2Inv γ 0 0 * mat2Inv γ 1 1 - (mat2Inv γ 0 1) ^ 2) / mat2Inv γ 0 0 :=
        Real.sq_sqrt (div_nonneg hγi_det_pos.le hγi00_pos.le)
      have hL00_ne : L00 ≠ 0 := (Real.sqrt_pos.mpr hγi00_pos).ne'
      have hγi10 : mat2Inv γ 1 0 = mat2Inv γ 0 1 := by
        simpa using congrArg (fun M => M 0 1) hγi_sym
      intro a c
      fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_two, L]
      · linarith only [h00_sq]
      · dsimp [L10]; rw [mul_div_cancel₀ _ hL00_ne]
      · rw [hγi10]; dsimp [L10]; rw [div_mul_cancel₀ _ hL00_ne]
      · dsimp [L10]
        have h1 : (mat2Inv γ 0 1 / L00) * (mat2Inv γ 0 1 / L00) + L11 * L11 =
            (mat2Inv γ 0 1) ^ 2 / L00 ^ 2 + L11 ^ 2 := by ring
        rw [h1, h00_sq, h11_sq]; field_simp [hγi00_pos.ne']; ring
    let c_inv : ℝ := γ_lo / (16 * γ_hi ^ 2)
    have hc_inv_nn : 0 ≤ c_inv := by dsimp [c_inv]; positivity
    have hchol_id : mat2NormSq γ C =
        ∑ l : Fin 2, (∑ a : Fin 2, ∑ c : Fin 2,
          mat2Inv γ a c * (∑ b : Fin 2, C a b * L b l) * (∑ d : Fin 2, C c d * L d l)) := by
      unfold mat2NormSq
      simp only [Fin.sum_univ_two]
      rw [hLL 0 0, hLL 0 1, hLL 1 0, hLL 1 1]
      simp only [Fin.sum_univ_two]
      ring
    have hlo_C : c_inv ^ 2 * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2) ≤ mat2NormSq γ C := by
      rw [hchol_id]
      calc c_inv ^ 2 * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2)
          = c_inv * ∑ a : Fin 2, (c_inv * (C a 0 ^ 2 + C a 1 ^ 2)) := by
            simp only [Fin.sum_univ_two]; ring
        _ ≤ c_inv * ∑ a : Fin 2, (∑ b : Fin 2, ∑ d : Fin 2, mat2Inv γ b d * C a b * C a d) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun a _ => (hquad (fun b => C a b)).2.2.1) hc_inv_nn
        _ = c_inv * ∑ l : Fin 2, ∑ a : Fin 2, (∑ b : Fin 2, C a b * L b l) ^ 2 := by
            congr 1
            simp only [Fin.sum_univ_two]
            rw [hLL 0 0, hLL 0 1, hLL 1 0, hLL 1 1]
            simp only [Fin.sum_univ_two]; ring
        _ = ∑ l : Fin 2, (c_inv * ((∑ b : Fin 2, C 0 b * L b l) ^ 2 +
              (∑ b : Fin 2, C 1 b * L b l) ^ 2)) := by
            simp only [Fin.sum_univ_two]; ring
        _ ≤ ∑ l : Fin 2, (∑ a : Fin 2, ∑ c : Fin 2,
              mat2Inv γ a c * (∑ b : Fin 2, C a b * L b l) * (∑ d : Fin 2, C c d * L d l)) :=
            Finset.sum_le_sum fun l _ => (hquad (fun a => ∑ b : Fin 2, C a b * L b l)).2.2.1
    have hhi_C : mat2NormSq γ C ≤
        (16 * γ_hi ^ 2 / γ_lo ^ 4) * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2) := by
      let M_hi : ℝ := 2 * γ_hi / γ_lo ^ 2
      have hM_nn : 0 ≤ M_hi := by dsimp [M_hi]; positivity
      have hcs4 : (∑ a : Fin 2, ∑ b : Fin 2, |C a b|) ^ 2 ≤
          4 * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2) := by
        simp only [Fin.sum_univ_two]
        rw [← sq_abs (C 0 0), ← sq_abs (C 0 1), ← sq_abs (C 1 0), ← sq_abs (C 1 1)]
        linarith only [sq_nonneg (|C 0 0| - |C 0 1|), sq_nonneg (|C 0 0| - |C 1 0|),
          sq_nonneg (|C 0 0| - |C 1 1|), sq_nonneg (|C 0 1| - |C 1 0|),
          sq_nonneg (|C 0 1| - |C 1 1|), sq_nonneg (|C 1 0| - |C 1 1|)]
      calc mat2NormSq γ C
          ≤ |mat2NormSq γ C| := le_abs_self _
        _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
              |mat2Inv γ a c * mat2Inv γ b d * C a b * C c d| := by
            unfold mat2NormSq
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ =>
                  Finset.abs_sum_le_sum_abs _ _)))
        _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
              M_hi * M_hi * |C a b| * |C c d| := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul, abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul (hγi_entry a c) (hγi_entry b d) (abs_nonneg _) hM_nn)
                (abs_nonneg _)) (abs_nonneg _)
        _ = M_hi ^ 2 * (∑ a : Fin 2, ∑ b : Fin 2, |C a b|) ^ 2 := by
            simp only [Fin.sum_univ_two]; ring
        _ ≤ M_hi ^ 2 * (4 * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs4 (sq_nonneg _)
        _ = (16 * γ_hi ^ 2 / γ_lo ^ 4) * (∑ a : Fin 2, ∑ b : Fin 2, (C a b) ^ 2) := by
            dsimp [M_hi]; ring
    exact ⟨hlo_C, hhi_C⟩
  have hparseval : ∀ (C : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ),
      C.IsSymm →
      let u : Fin 2 → ℝ := fun a => ∑ b : Fin 2, γi a b * w b
      let q : ℝ := ∑ a : Fin 2, ∑ b : Fin 2, γi a b * w a * w b
      let Cu : Fin 2 → ℝ := fun a => ∑ b : Fin 2, C a b * u b
      (∑ a : Fin 2, ∑ b : Fin 2, γi a b * Cu a * Cu b) ≤ q * mat2NormSq γ C := by
    intro C w hC_sym u q Cu
    have hC10 : C 1 0 = C 0 1 := by simpa using congrArg (fun M => M 0 1) hC_sym
    have hqu := hquad w
    let u_perp : Fin 2 → ℝ := ![w 1, -w 0]
    let Cu_perp : Fin 2 → ℝ := fun a => ∑ b : Fin 2, C a b * u_perp b
    have hperp_nn : 0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, γi a b * Cu_perp a * Cu_perp b :=
      le_trans (by positivity) (hquad Cu_perp).2.2.1
    have hdiff_id : q * mat2NormSq γ C - (∑ a : Fin 2, ∑ b : Fin 2, γi a b * Cu a * Cu b) =
        (γ.det)⁻¹ * (∑ a : Fin 2, ∑ b : Fin 2, γi a b * Cu_perp a * Cu_perp b) := by
      have hw0 : w 0 = γ 0 0 * u 0 + γ 0 1 * u 1 := by
        simpa [Fin.sum_univ_two, u, γi] using (hqu.1 0).symm
      have hw1 : w 1 = γ 1 0 * u 0 + γ 1 1 * u 1 := by
        simpa [Fin.sum_univ_two, u, γi] using (hqu.1 1).symm
      have hq_u : q = (γ 0 0 * u 0 * u 0 + γ 0 1 * u 0 * u 1) +
          (γ 1 0 * u 1 * u 0 + γ 1 1 * u 1 * u 1) := by
        simpa [Fin.sum_univ_two, q, u, γi] using hqu.2.1
      dsimp only [Cu, Cu_perp, u_perp, mat2NormSq, γi, mat2Inv]
      rw [hq_u, hw0, hw1]
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp
      rw [h10, hC10, hdet_eq]
      have hd_ne : γ 0 0 * γ 1 1 - (γ 0 1) ^ 2 ≠ 0 := hdet_eq ▸ hdet_pos.ne'
      field_simp [hd_ne]
      ring
    linarith only [hdiff_id, mul_nonneg (inv_nonneg.mpr hdet_pos.le) hperp_nn]
  exact ⟨hnormC, hparseval⟩

/-- Structural double-null identities for `G = oneSidedDoubleNullMetricMat4`:
1. `∑_{α,γ} P_α P_γ ∂_μ G_{αγ}(z) = 0` for every direction `μ : Fin 4`;
2. `∑_{α,γ} P_α P_γ (∂_α G_{γμ} - ∂_γ G_{αμ}) = 0` by `(α, γ)` antisymmetry;
3. For any `U, W : Fin 4 → ℝ` with `U 1 = 0` and `W 1 = 0`, `∑_{α,γ} U_α W_γ ∂_1 G_{αγ}(z)` is
   completely independent of `∂_1 Ω_ch` and given explicitly by `∂_1 γ_ch` and `∂_1 b_shift`. -/
lemma doubleNull_P_quad_pderiv_zero4
    {V_G : Set Vec4} (hVG_open : IsOpen V_G)
    {Ω_ch : Vec4 → ℝ} {γ_ch : Vec4 → Matrix (Fin 2) (Fin 2) ℝ} {b_shift : Vec4 → Fin 2 → ℝ}
    (hΩ : ContDiffOn ℝ 1 Ω_ch V_G)
    (hγ : ∀ a b : Fin 2, ContDiffOn ℝ 1 (fun z => γ_ch z a b) V_G)
    (hb : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => b_shift z a) V_G)
    {z : Vec4} (hz : z ∈ V_G) :
    let G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
      oneSidedDoubleNullMetricMat4 (Ω_ch q) (γ_ch q) (b_shift q)
    let P : Fin 4 → ℝ := ![1, 0, b_shift z 0, b_shift z 1]
    (∀ μ : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, P α * P γ * pderiv4 μ (fun q => G q α γ) z = 0) ∧
    (∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ γ : Fin 4,
        P α * P γ * (pderiv4 α (fun q => G q γ μ) z - pderiv4 γ (fun q => G q α μ) z) = 0) ∧
    (∀ (U W : Fin 4 → ℝ), U 1 = 0 → W 1 = 0 →
      let u_scr : Fin 2 → ℝ := fun A => U (if A = 0 then 2 else 3) - b_shift z A * U 0
      let w_scr : Fin 2 → ℝ := fun B => W (if B = 0 then 2 else 3) - b_shift z B * W 0
      (∑ α : Fin 4, ∑ γ : Fin 4, U α * W γ * pderiv4 1 (fun q => G q α γ) z) =
        (∑ A : Fin 2, ∑ B : Fin 2, pderiv4 1 (fun q => γ_ch q A B) z * u_scr A * w_scr B) -
        U 0 * (∑ A : Fin 2, ∑ B : Fin 2,
          γ_ch z A B * pderiv4 1 (fun q => b_shift q A) z * w_scr B) -
        W 0 * (∑ A : Fin 2, ∑ B : Fin 2,
          γ_ch z A B * u_scr A * pderiv4 1 (fun q => b_shift q B) z)) := by
  intro G P
  have hΩ_d : DifferentiableAt ℝ Ω_ch z :=
    (hΩ.contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hγ_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun q => γ_ch q a b) z := fun a b =>
    ((hγ a b).contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hb_d : ∀ a : Fin 2, DifferentiableAt ℝ (fun q => b_shift q a) z := fun a =>
    ((hb a).contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  let P_fn : Vec4 → Fin 4 → ℝ := fun q => ![1, 0, b_shift q 0, b_shift q 1]
  have hP_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun q => P_fn q α) z := by
    intro α; fin_cases α <;> dsimp [P_fn]
    · exact differentiableAt_const 1
    · exact differentiableAt_const 0
    · exact hb_d 0
    · exact hb_d 1
  have hG_d : ∀ α γ : Fin 4, DifferentiableAt ℝ (fun q => G q α γ) z := by
    intro α γ
    have hθ_d : ∀ (A : Fin 2) (i : Fin 4),
        DifferentiableAt ℝ (fun q =>
          (if A = 0 then ![-b_shift q 0, 0, 1, 0] else ![-b_shift q 1, 0, 0, 1] : Fin 4 → ℝ) i) z := by
      intro A i; fin_cases A <;> fin_cases i <;> simp
      · exact hb_d 0
      · exact hb_d 1
    dsimp [G, oneSidedDoubleNullMetricMat4]
    refine (((hΩ_d.pow 2).const_mul (-2)).mul_const _).add ?_
    exact DifferentiableAt.fun_sum fun A _ => DifferentiableAt.fun_sum fun B _ =>
      ((hγ_d A B).mul (hθ_d A α)).mul (hθ_d B γ)
  have h1 : ∀ μ : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, P α * P γ * pderiv4 μ (fun q => G q α γ) z = 0 := by
    intro μ
    have hzero : (fun q => ∑ α : Fin 4, ∑ γ : Fin 4, P_fn q α * P_fn q γ * G q α γ) =
        fun _ => (0 : ℝ) := by
      ext q
      simp [P_fn, G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two]
      ring
    have hd0 : pderiv4 μ (fun q => ∑ α : Fin 4, ∑ γ : Fin 4, P_fn q α * P_fn q γ * G q α γ) z = 0 := by
      rw [hzero]; exact pderiv4_const μ 0 z
    rw [pderiv4_sum Finset.univ (f := fun α q => ∑ γ : Fin 4, P_fn q α * P_fn q γ * G q α γ)
      (fun α _ => DifferentiableAt.fun_sum fun γ _ =>
        ((hP_d α).fun_mul (hP_d γ)).fun_mul (hG_d α γ)) μ] at hd0
    have hterm : ∀ α γ : Fin 4,
        pderiv4 μ (fun q => P_fn q α * P_fn q γ * G q α γ) z =
          (pderiv4 μ (fun q => P_fn q α) z * P γ + P α * pderiv4 μ (fun q => P_fn q γ) z) * G z α γ +
            P α * P γ * pderiv4 μ (fun q => G q α γ) z := by
      intro α γ
      have h1 := pderiv4_mul (f₁ := fun q => P_fn q α * P_fn q γ) (f₂ := fun q => G q α γ)
        ((hP_d α).fun_mul (hP_d γ)) (hG_d α γ) μ
      have h2 := pderiv4_mul (f₁ := fun q => P_fn q α) (f₂ := fun q => P_fn q γ)
        (hP_d α) (hP_d γ) μ
      rw [h1, h2]
    have hinner : ∀ α : Fin 4,
        pderiv4 μ (fun q => ∑ γ : Fin 4, P_fn q α * P_fn q γ * G q α γ) z =
          ∑ γ : Fin 4, pderiv4 μ (fun q => P_fn q α * P_fn q γ * G q α γ) z :=
      fun α => pderiv4_sum Finset.univ (f := fun γ q => P_fn q α * P_fn q γ * G q α γ)
        (fun γ _ => ((hP_d α).fun_mul (hP_d γ)).fun_mul (hG_d α γ)) μ
    simp_rw [hinner, hterm] at hd0
    have hdP1 : pderiv4 μ (fun q => P_fn q 1) z = 0 := pderiv4_const μ 0 z
    have hGP : ∀ α : Fin 4, ∑ γ : Fin 4, G z α γ * P γ = if α = 1 then -2 * (Ω_ch z) ^ 2 else 0 := by
      intro α; (fin_cases α <;>
        simp [G, P, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two]); all_goals ring
    have hPG : ∀ γ : Fin 4, ∑ α : Fin 4, P α * G z α γ = if γ = 1 then -2 * (Ω_ch z) ^ 2 else 0 := by
      intro γ; (fin_cases γ <;>
        simp [G, P, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two]); all_goals ring
    have hvan : ∑ α : Fin 4, ∑ γ : Fin 4,
        (pderiv4 μ (fun q => P_fn q α) z * P γ + P α * pderiv4 μ (fun q => P_fn q γ) z) * G z α γ = 0 := by
      have hsplit : ∑ α : Fin 4, ∑ γ : Fin 4,
          (pderiv4 μ (fun q => P_fn q α) z * P γ + P α * pderiv4 μ (fun q => P_fn q γ) z) * G z α γ =
          (∑ α : Fin 4, pderiv4 μ (fun q => P_fn q α) z * (∑ γ : Fin 4, G z α γ * P γ)) +
          (∑ γ : Fin 4, pderiv4 μ (fun q => P_fn q γ) z * (∑ α : Fin 4, P α * G z α γ)) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsplit]
      simp [hGP, hPG, hdP1]
    simp_rw [Finset.sum_add_distrib] at hd0
    linarith only [hd0, hvan]
  have h2 : ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ γ : Fin 4,
        P α * P γ * (pderiv4 α (fun q => G q γ μ) z - pderiv4 γ (fun q => G q α μ) z) = 0 := by
    intro μ
    simp only [Fin.sum_univ_four]; ring
  have h3 : ∀ (U W : Fin 4 → ℝ), U 1 = 0 → W 1 = 0 →
      let u_scr : Fin 2 → ℝ := fun A => U (if A = 0 then 2 else 3) - b_shift z A * U 0
      let w_scr : Fin 2 → ℝ := fun B => W (if B = 0 then 2 else 3) - b_shift z B * W 0
      (∑ α : Fin 4, ∑ γ : Fin 4, U α * W γ * pderiv4 1 (fun q => G q α γ) z) =
        (∑ A : Fin 2, ∑ B : Fin 2, pderiv4 1 (fun q => γ_ch q A B) z * u_scr A * w_scr B) -
        U 0 * (∑ A : Fin 2, ∑ B : Fin 2,
          γ_ch z A B * pderiv4 1 (fun q => b_shift q A) z * w_scr B) -
        W 0 * (∑ A : Fin 2, ∑ B : Fin 2,
          γ_ch z A B * u_scr A * pderiv4 1 (fun q => b_shift q B) z) := by
    intro U W hU1 hW1 u_scr w_scr
    have hsum_eq : ∑ α : Fin 4, ∑ γ : Fin 4, U α * W γ * pderiv4 1 (fun q => G q α γ) z =
        pderiv4 1 (fun q => ∑ α : Fin 4, ∑ γ : Fin 4, (U α * W γ) * G q α γ) z := by
      rw [pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun γ _ =>
        (hG_d α γ).const_mul (U α * W γ)) 1]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [pderiv4_sum Finset.univ (fun γ _ => (hG_d α γ).const_mul (U α * W γ)) 1]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [pderiv4_const_mul (hG_d α γ) (U α * W γ) 1]
    rw [hsum_eq]
    have hfn_eq : (fun q => ∑ α : Fin 4, ∑ γ : Fin 4, (U α * W γ) * G q α γ) =
        fun q => ∑ A : Fin 2, ∑ B : Fin 2,
          γ_ch q A B *
            (U (if A = 0 then 2 else 3) - b_shift q A * U 0) *
            (W (if B = 0 then 2 else 3) - b_shift q B * W 0) := by
      ext q
      simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two, hU1, hW1]
      ring
    rw [hfn_eq]
    let fA : Fin 2 → Vec4 → ℝ := fun A q => U (if A = 0 then 2 else 3) - U 0 * b_shift q A
    let fB : Fin 2 → Vec4 → ℝ := fun B q => W (if B = 0 then 2 else 3) - W 0 * b_shift q B
    have hfA_d : ∀ A : Fin 2, DifferentiableAt ℝ (fA A) z := fun A =>
      (differentiableAt_const _).sub ((hb_d A).const_mul _)
    have hfB_d : ∀ B : Fin 2, DifferentiableAt ℝ (fB B) z := fun B =>
      (differentiableAt_const _).sub ((hb_d B).const_mul _)
    have hdfA : ∀ A : Fin 2, pderiv4 1 (fA A) z = -pderiv4 1 (fun q => b_shift q A) z * U 0 := by
      intro A
      dsimp [fA]
      rw [pderiv4_sub (differentiableAt_const _) ((hb_d A).const_mul _) 1,
        pderiv4_const 1 _ z, pderiv4_const_mul (hb_d A) (U 0) 1]
      ring
    have hdfB : ∀ B : Fin 2, pderiv4 1 (fB B) z = -pderiv4 1 (fun q => b_shift q B) z * W 0 := by
      intro B
      dsimp [fB]
      rw [pderiv4_sub (differentiableAt_const _) ((hb_d B).const_mul _) 1,
        pderiv4_const 1 _ z, pderiv4_const_mul (hb_d B) (W 0) 1]
      ring
    have hfn_eq2 : (fun q => ∑ A : Fin 2, ∑ B : Fin 2,
          γ_ch q A B *
            (U (if A = 0 then 2 else 3) - b_shift q A * U 0) *
            (W (if B = 0 then 2 else 3) - b_shift q B * W 0)) =
        fun q => ∑ A : Fin 2, ∑ B : Fin 2, γ_ch q A B * fA A q * fB B q := by
      ext q; dsimp [fA, fB]; simp only [Fin.sum_univ_two]; ring
    rw [hfn_eq2, pderiv4_sum Finset.univ (f := fun A q => ∑ B : Fin 2, γ_ch q A B * fA A q * fB B q)
      (fun A _ => DifferentiableAt.fun_sum fun B _ =>
        ((hγ_d A B).fun_mul (hfA_d A)).fun_mul (hfB_d B)) 1]
    have hterm : ∀ A B : Fin 2,
        pderiv4 1 (fun q => γ_ch q A B * fA A q * fB B q) z =
          pderiv4 1 (fun q => γ_ch q A B) z * u_scr A * w_scr B -
          U 0 * (γ_ch z A B * pderiv4 1 (fun q => b_shift q A) z * w_scr B) -
          W 0 * (γ_ch z A B * u_scr A * pderiv4 1 (fun q => b_shift q B) z) := by
      intro A B
      have m1 := pderiv4_mul (f₁ := fun q => γ_ch q A B * fA A q) (f₂ := fB B)
        ((hγ_d A B).fun_mul (hfA_d A)) (hfB_d B) 1
      have m2 := pderiv4_mul (f₁ := fun q => γ_ch q A B) (f₂ := fA A)
        (hγ_d A B) (hfA_d A) 1
      rw [m1, m2, hdfA A, hdfB B]
      dsimp [fA, fB, u_scr, w_scr]; ring
    have hinner : ∀ A : Fin 2,
        pderiv4 1 (fun q => ∑ B : Fin 2, γ_ch q A B * fA A q * fB B q) z =
          ∑ B : Fin 2, pderiv4 1 (fun q => γ_ch q A B * fA A q * fB B q) z :=
      fun A => pderiv4_sum Finset.univ (f := fun B q => γ_ch q A B * fA A q * fB B q)
        (fun B _ => ((hγ_d A B).fun_mul (hfA_d A)).fun_mul (hfB_d B)) 1
    simp_rw [hinner, hterm]
    simp only [Fin.sum_univ_two]; ring
  exact ⟨h1, h2, h3⟩

/-- Coordinate directional derivative `∑_α X_α ∂_α f(z)` on `Vec4`. -/
def dirDeriv4 (X : Fin 4 → ℝ) (f : Vec4 → ℝ) (z : Vec4) : ℝ :=
  ∑ α : Fin 4, X α * pderiv4 α f z

lemma dirDeriv4_const (X : Fin 4 → ℝ) (c : ℝ) (z : Vec4) :
    dirDeriv4 X (fun _ => c) z = 0 := by
  unfold dirDeriv4; simp [pderiv4_const]

lemma dirDeriv4_add (X : Fin 4 → ℝ) {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    dirDeriv4 X (fun w => f₁ w + f₂ w) z = dirDeriv4 X f₁ z + dirDeriv4 X f₂ z := by
  unfold dirDeriv4
  simp_rw [pderiv4_add h₁ h₂, mul_add, Finset.sum_add_distrib]

lemma dirDeriv4_sub (X : Fin 4 → ℝ) {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    dirDeriv4 X (fun w => f₁ w - f₂ w) z = dirDeriv4 X f₁ z - dirDeriv4 X f₂ z := by
  unfold dirDeriv4
  simp_rw [pderiv4_sub h₁ h₂, mul_sub, Finset.sum_sub_distrib]

lemma dirDeriv4_const_mul (X : Fin 4 → ℝ) {f : Vec4 → ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) (c : ℝ) :
    dirDeriv4 X (fun w => c * f w) z = c * dirDeriv4 X f z := by
  unfold dirDeriv4
  simp_rw [pderiv4_const_mul hf c, ← mul_assoc, mul_comm (X _) c, mul_assoc, ← Finset.mul_sum]

lemma dirDeriv4_mul (X : Fin 4 → ℝ) {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    dirDeriv4 X (fun w => f₁ w * f₂ w) z =
      dirDeriv4 X f₁ z * f₂ z + f₁ z * dirDeriv4 X f₂ z := by
  unfold dirDeriv4
  simp only [Fin.sum_univ_four,
    pderiv4_mul h₁ h₂ 0, pderiv4_mul h₁ h₂ 1, pderiv4_mul h₁ h₂ 2, pderiv4_mul h₁ h₂ 3]
  ring

lemma dirDeriv4_sum (X : Fin 4 → ℝ) {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {z : Vec4}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    dirDeriv4 X (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, dirDeriv4 X (f i) z := by
  unfold dirDeriv4
  have hp : ∀ α : Fin 4, pderiv4 α (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, pderiv4 α (f i) z :=
    fun α => pderiv4_sum s hf α
  simp_rw [hp, Finset.mul_sum]
  exact Finset.sum_comm

lemma pderiv4_div_local {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (h2ne : f₂ z ≠ 0) (α : Fin 4) :
    pderiv4 α (fun w => f₁ w / f₂ w) z =
      (pderiv4 α f₁ z * f₂ z - f₁ z * pderiv4 α f₂ z) / (f₂ z) ^ 2 := by
  have hq_d : DifferentiableAt ℝ (fun w => f₁ w / f₂ w) z := by
    simp only [div_eq_mul_inv]
    exact h₁.fun_mul (h₂.inv h2ne)
  have hev : (fun w => (f₁ w / f₂ w) * f₂ w) =ᶠ[𝓝 z] f₁ := by
    have hne_nhds : ∀ᶠ w in 𝓝 z, f₂ w ≠ 0 := h₂.continuousAt.eventually_ne h2ne
    filter_upwards [hne_nhds] with w hw
    exact div_mul_cancel₀ (f₁ w) hw
  have hprod := pderiv4_eq_of_eventuallyEq hev α
  rw [pderiv4_mul hq_d h₂ α] at hprod
  have hlin : pderiv4 α (fun w => f₁ w / f₂ w) z * f₂ z =
      pderiv4 α f₁ z - (f₁ z / f₂ z) * pderiv4 α f₂ z := by linarith only [hprod]
  field_simp [h2ne] at hlin ⊢
  linarith only [hlin]

lemma dirDeriv4_div (X : Fin 4 → ℝ) {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (h2ne : f₂ z ≠ 0) :
    dirDeriv4 X (fun w => f₁ w / f₂ w) z =
      (dirDeriv4 X f₁ z * f₂ z - f₁ z * dirDeriv4 X f₂ z) / (f₂ z) ^ 2 := by
  unfold dirDeriv4
  simp only [Fin.sum_univ_four,
    pderiv4_div_local h₁ h₂ h2ne 0, pderiv4_div_local h₁ h₂ h2ne 1,
    pderiv4_div_local h₁ h₂ h2ne 2, pderiv4_div_local h₁ h₂ h2ne 3]
  ring

lemma pderiv4_sqrt_local {f : Vec4 → ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) (hpos : 0 < f z) (α : Fin 4) :
    pderiv4 α (fun w => Real.sqrt (f w)) z = pderiv4 α f z / (2 * Real.sqrt (f z)) := by
  unfold pderiv4
  have hd := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hf.hasFDerivAt
  change fderiv ℝ ((fun x => Real.sqrt x) ∘ f) z (basisVec4 α) = _
  rw [hd.fderiv]
  simp [div_eq_inv_mul]

lemma dirDeriv4_sqrt (X : Fin 4 → ℝ) {f : Vec4 → ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) (hpos : 0 < f z) :
    dirDeriv4 X (fun w => Real.sqrt (f w)) z =
      dirDeriv4 X f z / (2 * Real.sqrt (f z)) := by
  unfold dirDeriv4
  simp only [Fin.sum_univ_four,
    pderiv4_sqrt_local hf hpos 0, pderiv4_sqrt_local hf hpos 1,
    pderiv4_sqrt_local hf hpos 2, pderiv4_sqrt_local hf hpos 3]
  ring

/-- Double-null observer velocity `v^α(z) = (∂_0 Φ^α)(Φ⁻¹ z)`. -/
def dnVel4 (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) (α : Fin 4) : ℝ :=
  pderiv4 0 (fun w => Φ w α) (Φ_inv z)

/-- Double-null incoming null lapse `b_T(z) = 2 Ω_ch(z)² v¹(z) = -G_DN(P, v)`. -/
def dnLapseBT4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) : ℝ :=
  2 * (H.Ω_ch z) ^ 2 * dnVel4 Φ Φ_inv z 1

/-- Outgoing null generator `P(z) = ∂_u + b_shift(z) · ∂_θ`. -/
def dnNullP4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (z : Vec4) : Fin 4 → ℝ :=
  ![1, 0, H.b_shift z 0, H.b_shift z 1]

/-- Covariant screen tilt `w_A(z) = G_DN(∂_{θ^A}, v(z))`. -/
def dnCovW4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) (A : Fin 2) : ℝ :=
  ∑ B : Fin 2, H.γ_ch z A B *
    (dnVel4 Φ Φ_inv z (if B = 0 then 2 else 3) - H.b_shift z B * dnVel4 Φ Φ_inv z 0)

/-- Normalized screen boost covector `Z_A(z) = w_A(z) / b_T(z)`. -/
def dnBoostZ4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) (A : Fin 2) : ℝ :=
  dnCovW4 H Φ Φ_inv z A / dnLapseBT4 H Φ Φ_inv z

/-- Squared boost scalar `q(z) = γ^{AB}(z) Z_A(z) Z_B(z) ≥ 0`. -/
def dnBoostQ4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) : ℝ :=
  ∑ A : Fin 2, ∑ B : Fin 2,
    mat2Inv (H.γ_ch z) A B * dnBoostZ4 H Φ Φ_inv z A * dnBoostZ4 H Φ Φ_inv z B

/-- Rest-space screen lift `S̃_A(z) = ∂_{θ^A} + Z_A(z) P(z) ∈ v(z)^⊥ ∩ ker(dV)`. -/
def dnScreenLift4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) (A : Fin 2) :
    Fin 4 → ℝ :=
  fun α => (if α = (if A = 0 then 2 else 3) then 1 else 0) +
    dnBoostZ4 H Φ Φ_inv z A * dnNullP4 H z α

/-- Transverse second fundamental form `C_{AB}(z) = (4 Ω_ch(z)²)⁻¹ ∂_V γ_{AB}(z)`. -/
def dnShearC4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (z : Vec4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun A B => (4 * (H.Ω_ch z) ^ 2)⁻¹ * pderiv4 1 (fun w => H.γ_ch w A B) z

/-- Renormalized shear screen endomorphism `Q₀(z)^A_C = -(γ^{AB} C_{BC}) / √(1 + |C|²)`. -/
def dnEndoQ04
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (z : Vec4) (A C : Fin 2) : ℝ :=
  -(∑ B : Fin 2, mat2Inv (H.γ_ch z) A B * dnShearC4 H z B C) /
    Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))

/-- Boost-damped contravariant tilt `R^C(z) = (γ^{CD} Z_D) / √(1 + q(z))`. -/
def dnBoostR4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) (C : Fin 2) : ℝ :=
  (∑ D : Fin 2, mat2Inv (H.γ_ch z) C D * dnBoostZ4 H Φ Φ_inv z D) /
    Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)

/-- Screen current frame coefficients `ξ^A(z) = ∑_C Q₀(z)^A_C R^C(z)`. -/
def dnCoeffXi4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) (A : Fin 2) : ℝ :=
  ∑ C : Fin 2, dnEndoQ04 H z A C * dnBoostR4 H Φ Φ_inv z C

/-- Unweighted smooth double-null screen current `U(z) = ∑_A ξ^A(z) S̃_A(z)` (`U¹(z) ≡ 0`). -/
def dnCurrentU4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) (α : Fin 4) : ℝ :=
  ∑ A : Fin 2, dnCoeffXi4 H Φ Φ_inv z A * dnScreenLift4 H Φ Φ_inv z A α

/-- Double-null metric volume density `ρ_DN(z) = 2 Ω_ch(z)² √(det γ_ch(z))`. -/
def dnDensity4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (z : Vec4) : ℝ :=
  2 * (H.Ω_ch z) ^ 2 * Real.sqrt (H.γ_ch z).det

lemma dnCurrentU4_one_eq_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4) (z : Vec4) :
    dnCurrentU4 H Φ Φ_inv z 1 = 0 := by
  unfold dnCurrentU4 dnScreenLift4 dnNullP4
  simp [Fin.sum_univ_two]

/-- Tangential derivative bounds on `oneSidedDoubleNullMetricMat4` avoiding `∂_0 b_shift`:
1. For angular directions `c = 2` or `c = 3` and all `i, j : Fin 4`, `|∂_c G_{ij}(z)|` is bounded
   by a fixed polynomial in `(Ω_hi, γ_hi, C_K)`;
2. Whenever `i ≠ 0` and `j ≠ 0`, `G_{ij}` is independent of `b_shift` and `Ω_ch`, so
   `|∂_0 G_{ij}(z)| ≤ C_K`. -/
lemma doubleNull_pderiv_bounds_on_strip4
    {V_G : Set Vec4} (hVG_open : IsOpen V_G)
    {Ω_ch : Vec4 → ℝ} {γ_ch : Vec4 → Matrix (Fin 2) (Fin 2) ℝ} {b_shift : Vec4 → Fin 2 → ℝ}
    (hΩ : ContDiffOn ℝ 1 Ω_ch V_G)
    (hγ : ∀ a b : Fin 2, ContDiffOn ℝ 1 (fun z => γ_ch z a b) V_G)
    (hb : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => b_shift z a) V_G)
    {z : Vec4} (hz : z ∈ V_G)
    {Ω_hi γ_hi C_K : ℝ} (hΩ_hi_nn : 0 ≤ Ω_hi) (hγ_hi_nn : 0 ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hΩ_b : |Ω_ch z| ≤ Ω_hi)
    (hγ_entry : ∀ a b : Fin 2, |γ_ch z a b| ≤ 2 * γ_hi)
    (hb_b : |b_shift z 0| + |b_shift z 1| ≤ C_K)
    (hdΩ_ang : |pderiv4 0 Ω_ch z| + |pderiv4 2 Ω_ch z| + |pderiv4 3 Ω_ch z| ≤ C_K)
    (hdγ_ang : screenMatAbsSum2 (pderivScreenMat4 0 γ_ch z) +
      screenMatAbsSum2 (pderivScreenMat4 2 γ_ch z) +
      screenMatAbsSum2 (pderivScreenMat4 3 γ_ch z) ≤ C_K)
    (hdb_ang : (∑ a : Fin 2, (|pderiv4 1 (fun w => b_shift w a) z| +
      |pderiv4 2 (fun w => b_shift w a) z| +
      |pderiv4 3 (fun w => b_shift w a) z|)) ≤ C_K) :
    let G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
      oneSidedDoubleNullMetricMat4 (Ω_ch q) (γ_ch q) (b_shift q)
    let M_G : ℝ := 8 * Ω_hi * C_K + 4 * C_K * (1 + C_K) ^ 2 + 16 * γ_hi * (1 + C_K) * C_K
    (∀ c : Fin 4, (c = 2 ∨ c = 3) → ∀ i j : Fin 4,
      |pderiv4 c (fun q => G q i j) z| ≤ M_G) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      |pderiv4 0 (fun q => G q i j) z| ≤ C_K) := by
  intro G M_G
  have hΩ_d : DifferentiableAt ℝ Ω_ch z :=
    (hΩ.contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hγ_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun q => γ_ch q a b) z := fun a b =>
    ((hγ a b).contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hb_d : ∀ a : Fin 2, DifferentiableAt ℝ (fun q => b_shift q a) z := fun a =>
    ((hb a).contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hdγ_le : ∀ (c : Fin 4), (c = 0 ∨ c = 2 ∨ c = 3) → ∀ a b : Fin 2,
      |pderiv4 c (fun q => γ_ch q a b) z| ≤ C_K := by
    intro c hc a b
    have hsum_le : screenMatAbsSum2 (pderivScreenMat4 c γ_ch z) ≤ C_K := by
      have h0 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 0 γ_ch z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 2 γ_ch z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h3 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 3 γ_ch z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      rcases hc with rfl | rfl | rfl <;> linarith only [hdγ_ang, h0, h2, h3]
    unfold screenMatAbsSum2 pderivScreenMat4 at hsum_le
    simp only [Fin.sum_univ_two, Matrix.of_apply] at hsum_le
    fin_cases a <;> fin_cases b <;> dsimp <;>
      linarith [hsum_le, abs_nonneg (pderiv4 c (fun w => γ_ch w 0 0) z),
        abs_nonneg (pderiv4 c (fun w => γ_ch w 0 1) z),
        abs_nonneg (pderiv4 c (fun w => γ_ch w 1 0) z),
        abs_nonneg (pderiv4 c (fun w => γ_ch w 1 1) z)]
  have h1 : ∀ c : Fin 4, (c = 2 ∨ c = 3) → ∀ i j : Fin 4,
      |pderiv4 c (fun q => G q i j) z| ≤ M_G := by
    intro c hc i j
    have hdΩ_c : |pderiv4 c Ω_ch z| ≤ C_K := by
      rcases hc with rfl | rfl <;>
        linarith [hdΩ_ang, abs_nonneg (pderiv4 0 Ω_ch z),
          abs_nonneg (pderiv4 2 Ω_ch z), abs_nonneg (pderiv4 3 Ω_ch z)]
    have hdb_c : ∀ a : Fin 2, |pderiv4 c (fun q => b_shift q a) z| ≤ C_K := by
      intro a
      simp only [Fin.sum_univ_two] at hdb_ang
      fin_cases a <;> rcases hc with rfl | rfl <;> dsimp <;>
        linarith [hdb_ang,
          abs_nonneg (pderiv4 1 (fun w => b_shift w 0) z),
          abs_nonneg (pderiv4 2 (fun w => b_shift w 0) z),
          abs_nonneg (pderiv4 3 (fun w => b_shift w 0) z),
          abs_nonneg (pderiv4 1 (fun w => b_shift w 1) z),
          abs_nonneg (pderiv4 2 (fun w => b_shift w 1) z),
          abs_nonneg (pderiv4 3 (fun w => b_shift w 1) z)]
    let θf : Fin 2 → Fin 4 → Vec4 → ℝ := fun A k q =>
      (if A = 0 then ![-b_shift q 0, 0, 1, 0] else ![-b_shift q 1, 0, 0, 1] : Fin 4 → ℝ) k
    have hθ_val : ∀ A k, |θf A k z| ≤ 1 + C_K := by
      intro A k
      fin_cases A <;> fin_cases k <;> simp [θf] <;>
        linarith [hb_b, hC_K_nn, abs_nonneg (b_shift z 0), abs_nonneg (b_shift z 1)]
    have hθ_d : ∀ A k, DifferentiableAt ℝ (θf A k) z := by
      intro A k; fin_cases A <;> fin_cases k <;> simp [θf]
      · exact hb_d 0
      · exact hb_d 1
    have hdθ_c : ∀ A k, |pderiv4 c (θf A k) z| ≤ C_K := by
      intro A k
      fin_cases A <;> fin_cases k <;> dsimp [θf]
      · rw [pderiv4_neg, abs_neg]; exact hdb_c 0
      · rw [pderiv4_const]; simp [hC_K_nn]
      · rw [pderiv4_const]; simp [hC_K_nn]
      · rw [pderiv4_const]; simp [hC_K_nn]
      · rw [pderiv4_neg, abs_neg]; exact hdb_c 1
      · rw [pderiv4_const]; simp [hC_K_nn]
      · rw [pderiv4_const]; simp [hC_K_nn]
      · rw [pderiv4_const]; simp [hC_K_nn]
    let du : Fin 4 → ℝ := ![1, 0, 0, 0]
    let dV : Fin 4 → ℝ := ![0, 1, 0, 0]
    let k_uv : ℝ := du i * dV j + dV i * du j
    have hk_uv : |k_uv| ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp [k_uv, du, dV]
    have hG_eq : (fun q => G q i j) = fun q =>
        ((-2 * k_uv) * (Ω_ch q * Ω_ch q)) +
          ∑ A : Fin 2, ∑ B : Fin 2, γ_ch q A B * θf A i q * θf B j q := by
      ext q; dsimp [G, oneSidedDoubleNullMetricMat4, θf, k_uv, du, dV]; ring
    have hd_uv : DifferentiableAt ℝ (fun q => (-2 * k_uv) * (Ω_ch q * Ω_ch q)) z :=
      (hΩ_d.fun_mul hΩ_d).const_mul _
    have hd_ang : DifferentiableAt ℝ
        (fun q => ∑ A : Fin 2, ∑ B : Fin 2, γ_ch q A B * θf A i q * θf B j q) z :=
      DifferentiableAt.fun_sum fun A _ => DifferentiableAt.fun_sum fun B _ =>
        ((hγ_d A B).fun_mul (hθ_d A i)).fun_mul (hθ_d B j)
    rw [hG_eq, pderiv4_add hd_uv hd_ang c,
      pderiv4_const_mul (hΩ_d.fun_mul hΩ_d) (-2 * k_uv) c, pderiv4_mul hΩ_d hΩ_d c]
    have hpart1 : |(-2 * k_uv) * (pderiv4 c Ω_ch z * Ω_ch z + Ω_ch z * pderiv4 c Ω_ch z)| ≤
        8 * Ω_hi * C_K := by
      have heq : (-2 * k_uv) * (pderiv4 c Ω_ch z * Ω_ch z + Ω_ch z * pderiv4 c Ω_ch z) =
          (-4 * k_uv) * Ω_ch z * pderiv4 c Ω_ch z := by ring
      rw [heq, abs_mul, abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
      have h4k : 4 * |k_uv| ≤ 4 := by linarith only [hk_uv]
      calc 4 * |k_uv| * |Ω_ch z| * |pderiv4 c Ω_ch z|
          ≤ 4 * Ω_hi * C_K :=
            mul_le_mul (mul_le_mul h4k hΩ_b (abs_nonneg _) (by positivity))
              hdΩ_c (abs_nonneg _) (by positivity)
        _ ≤ 8 * Ω_hi * C_K := by have : 0 ≤ Ω_hi * C_K := mul_nonneg hΩ_hi_nn hC_K_nn; linarith only [this]
    rw [pderiv4_sum Finset.univ (f := fun A q => ∑ B : Fin 2, γ_ch q A B * θf A i q * θf B j q)
      (fun A _ => DifferentiableAt.fun_sum fun B _ =>
        ((hγ_d A B).fun_mul (hθ_d A i)).fun_mul (hθ_d B j)) c]
    have hpart2 : |∑ A : Fin 2, pderiv4 c (fun q => ∑ B : Fin 2, γ_ch q A B * θf A i q * θf B j q) z| ≤
        4 * C_K * (1 + C_K) ^ 2 + 16 * γ_hi * (1 + C_K) * C_K := by
      calc |∑ A : Fin 2, pderiv4 c (fun q => ∑ B : Fin 2, γ_ch q A B * θf A i q * θf B j q) z|
          ≤ ∑ A : Fin 2, ∑ B : Fin 2, |pderiv4 c (fun q => γ_ch q A B * θf A i q * θf B j q) z| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
            rw [pderiv4_sum Finset.univ (f := fun B q => γ_ch q A B * θf A i q * θf B j q)
              (fun B _ => ((hγ_d A B).fun_mul (hθ_d A i)).fun_mul (hθ_d B j)) c]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ A : Fin 2, ∑ B : Fin 2,
              (C_K * (1 + C_K) ^ 2 + 4 * γ_hi * (1 + C_K) * C_K) := by
            refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
            have m1 := pderiv4_mul (f₁ := fun q => γ_ch q A B * θf A i q) (f₂ := θf B j)
              ((hγ_d A B).fun_mul (hθ_d A i)) (hθ_d B j) c
            have m2 := pderiv4_mul (f₁ := fun q => γ_ch q A B) (f₂ := θf A i)
              (hγ_d A B) (hθ_d A i) c
            rw [m1, m2]
            have t1 : |pderiv4 c (fun q => γ_ch q A B) z * θf A i z * θf B j z| ≤
                C_K * (1 + C_K) ^ 2 := by
              rw [abs_mul, abs_mul, sq, ← mul_assoc]
              exact mul_le_mul
                (mul_le_mul (hdγ_le c (Or.inr hc) A B) (hθ_val A i) (abs_nonneg _) (by positivity))
                (hθ_val B j) (abs_nonneg _) (by positivity)
            have t2 : |γ_ch z A B * pderiv4 c (θf A i) z * θf B j z| ≤
                2 * γ_hi * C_K * (1 + C_K) := by
              rw [abs_mul, abs_mul]
              exact mul_le_mul
                (mul_le_mul (hγ_entry A B) (hdθ_c A i) (abs_nonneg _) (by positivity))
                (hθ_val B j) (abs_nonneg _) (by positivity)
            have t3 : |(γ_ch z A B * θf A i z) * pderiv4 c (θf B j) z| ≤
                2 * γ_hi * (1 + C_K) * C_K := by
              rw [abs_mul, abs_mul]
              exact mul_le_mul
                (mul_le_mul (hγ_entry A B) (hθ_val A i) (abs_nonneg _) (by positivity))
                (hdθ_c B j) (abs_nonneg _) (by positivity)
            have h12 : |(pderiv4 c (fun q => γ_ch q A B) z * θf A i z +
                γ_ch z A B * pderiv4 c (θf A i) z) * θf B j z| ≤
                C_K * (1 + C_K) ^ 2 + 2 * γ_hi * C_K * (1 + C_K) := by
              rw [add_mul]
              exact (abs_add_le _ _).trans (add_le_add t1 t2)
            have htri := (abs_add_le
              ((pderiv4 c (fun q => γ_ch q A B) z * θf A i z + γ_ch z A B * pderiv4 c (θf A i) z) *
                θf B j z)
              ((γ_ch z A B * θf A i z) * pderiv4 c (θf B j) z)).trans (add_le_add h12 t3)
            linarith only [htri]
        _ = 4 * C_K * (1 + C_K) ^ 2 + 16 * γ_hi * (1 + C_K) * C_K := by
            simp only [Fin.sum_univ_two]; ring
    exact (abs_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp [M_G]; ring))
  have h2 : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      |pderiv4 0 (fun q => G q i j) z| ≤ C_K := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> dsimp at hi hj ⊢ <;> try contradiction
    · have heq : (fun q => G q 1 1) = fun _ => 0 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4]
      rw [heq, pderiv4_const, abs_zero]; exact hC_K_nn
    · have heq : (fun q => G q 1 2) = fun _ => 0 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4]
      rw [heq, pderiv4_const, abs_zero]; exact hC_K_nn
    · have heq : (fun q => G q 1 3) = fun _ => 0 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4]
      rw [heq, pderiv4_const, abs_zero]; exact hC_K_nn
    · have heq : (fun q => G q 2 1) = fun _ => 0 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4]
      rw [heq, pderiv4_const, abs_zero]; exact hC_K_nn
    · have heq : (fun q => G q 2 2) = fun q => γ_ch q 0 0 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; exact hdγ_le 0 (Or.inl rfl) 0 0
    · have heq : (fun q => G q 2 3) = fun q => γ_ch q 0 1 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; exact hdγ_le 0 (Or.inl rfl) 0 1
    · have heq : (fun q => G q 3 1) = fun _ => 0 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4]
      rw [heq, pderiv4_const, abs_zero]; exact hC_K_nn
    · have heq : (fun q => G q 3 2) = fun q => γ_ch q 1 0 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; exact hdγ_le 0 (Or.inl rfl) 1 0
    · have heq : (fun q => G q 3 3) = fun q => γ_ch q 1 1 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; exact hdγ_le 0 (Or.inl rfl) 1 1
  exact ⟨h1, h2⟩

private lemma sum4_quad_rearrange
    (J : Fin 4 → Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) (u w : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, (∑ α : Fin 4, ∑ β : Fin 4, J μ α * M α β * J ν β) * u μ * w ν) =
      ∑ α : Fin 4, ∑ β : Fin 4, M α β * (∑ μ : Fin 4, J μ α * u μ) * (∑ ν : Fin 4, J ν β * w ν) := by
  have h1 : ∀ μ ν : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4, J μ α * M α β * J ν β) * u μ * w ν =
        ∑ α : Fin 4, ∑ β : Fin 4, M α β * (J μ α * u μ) * (J ν β * w ν) := by
    intro μ ν; simp only [Fin.sum_univ_four]; ring
  simp_rw [h1]
  conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_row0_rearrange
    (J : Fin 4 → Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) (v u : Fin 4 → ℝ) :
    (∑ ν : Fin 4, (∑ α : Fin 4, ∑ β : Fin 4, v α * M α β * J ν β) * u ν) =
      ∑ α : Fin 4, ∑ β : Fin 4, M α β * v α * (∑ ν : Fin 4, J ν β * u ν) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_triple_factor_mid
    (P Vm : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, P α * Vm β * P γ * K α β γ) =
      ∑ β : Fin 4, Vm β * (∑ α : Fin 4, ∑ γ : Fin 4, P α * P γ * K α β γ) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_triple_factor_first
    (U P : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, U α * P β * P γ * K α β γ) =
      ∑ α : Fin 4, U α * (∑ β : Fin 4, ∑ γ : Fin 4, P β * P γ * K α β γ) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_triple_bilin12
    (zA v0 : ℝ) (P eA vrem : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        (zA * P α + eA α) * (v0 * P β + vrem β) * P γ * K α β γ) =
      zA * (∑ α, ∑ β, ∑ γ, P α * (v0 * P β + vrem β) * P γ * K α β γ) +
        v0 * (∑ α, ∑ β, ∑ γ, eA α * P β * P γ * K α β γ) +
        (∑ α, ∑ β, ∑ γ, eA α * vrem β * P γ * K α β γ) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_triple_linear3
    (zD : ℝ) (X V eD P : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, X α * V β * (zD * P γ + eD γ) * K α β γ) =
      (∑ α, ∑ β, ∑ γ, X α * V β * eD γ * K α β γ) +
        zD * (∑ α, ∑ β, ∑ γ, X α * V β * P γ * K α β γ) := by
  simp only [Fin.sum_univ_four]; ring


private lemma sum4_swap_mul1
    (A : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ) (X : Fin 4 → ℝ) :
    (∑ μ : Fin 4, A μ * (∑ α : Fin 4, B α μ * X α)) =
      ∑ α : Fin 4, (∑ μ : Fin 4, A μ * B α μ) * X α := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_swap_mul2
    (S : Fin 4 → ℝ) (D : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, S α * (∑ μ : Fin 4, D μ * B α μ)) =
      ∑ μ : Fin 4, (∑ α : Fin 4, B α μ * S α) * D μ := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_swap_mul3
    (U : Fin 4 → ℝ) (V : Fin 4 → ℝ) (J : Fin 4 → Fin 4 → ℝ) :
    (∑ μ : Fin 4, U μ * (∑ α : Fin 4, V α * J μ α)) =
      ∑ α : Fin 4, (∑ μ : Fin 4, J μ α * U μ) * V α := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_kosz3_split
    (u w : Fin 4 → ℝ) (A B C : Fin 4 → Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν * (A μ ν + B μ ν - C μ ν)) =
      (∑ μ, ∑ ν, u μ * w ν * A μ ν) + (∑ μ, ∑ ν, u μ * w ν * B μ ν) -
        (∑ μ, ∑ ν, u μ * w ν * C μ ν) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_quad_split1
    (P : Fin 4 → ℝ) (A B C : Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ γ : Fin 4, P α * P γ * (A α γ + B α γ - C α γ)) =
      (∑ α, ∑ γ, P α * P γ * B α γ) +
        (∑ α, ∑ γ, P α * P γ * (A α γ - C α γ)) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_quad_split2
    (P : Fin 4 → ℝ) (A B C : Fin 4 → Fin 4 → ℝ) :
    (∑ β : Fin 4, ∑ γ : Fin 4, P β * P γ * (A β γ + B β γ - C β γ)) =
      (∑ β, ∑ γ, P β * P γ * A β γ) +
        (∑ β, ∑ γ, P β * P γ * (B β γ - C β γ)) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_quad_split3
    (P : Fin 4 → ℝ) (A B C : Fin 4 → Fin 4 → ℝ) :
    (∑ σ : Fin 4, ∑ α : Fin 4, P σ * P α * (A σ α - B σ α + C σ α)) =
      (∑ σ, ∑ α, P σ * P α * (A σ α - B σ α)) +
        (∑ σ, ∑ α, P σ * P α * C σ α) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_quad_anti_zero
    (P : Fin 4 → ℝ) (A : Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ β : Fin 4, P α * P β * (A α β - A β α)) = 0 := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_lin3_add_sub
    (v : ℝ) (P a b c : Fin 4 → ℝ) :
    (∑ γ : Fin 4, 1 * v * P γ * (a γ + b γ - c γ)) =
      v * ((∑ γ, P γ * a γ) + (∑ γ, P γ * b γ) - (∑ γ, P γ * c γ)) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_lin3_sub_add
    (v : ℝ) (P a b c : Fin 4 → ℝ) :
    (∑ σ : Fin 4, P σ * v * (a σ - b σ + c σ)) =
      v * ((∑ σ, P σ * a σ) - (∑ σ, P σ * b σ) + (∑ σ, P σ * c σ)) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_factor_left
    (D : Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℝ) (P : Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ γ : Fin 4, D α * G α γ * P γ) =
      ∑ α : Fin 4, D α * (∑ γ : Fin 4, G α γ * P γ) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_factor_left_lin
    (zD : ℝ) (D : Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℝ) (P eD : Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ γ : Fin 4, D α * G α γ * (zD * P γ + eD γ)) =
      (∑ α : Fin 4, D α * (∑ γ : Fin 4, G α γ * eD γ)) +
        zD * (∑ α : Fin 4, D α * (∑ γ : Fin 4, G α γ * P γ)) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_kosz_e_to_Tbr
    (X V : Fin 4 → ℝ) (K L : Fin 4 → Fin 4 → ℝ) :
    2 * (∑ α : Fin 4, V α * (∑ σ : Fin 4, X σ * K σ α)) -
      (∑ σ : Fin 4, ∑ α : Fin 4, X σ * V α * (K σ α + K α σ - L σ α)) =
      ∑ σ : Fin 4, ∑ α : Fin 4, X σ * V α * (K σ α - K α σ + L σ α) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_Tbr_lin_right
    (v0 : ℝ) (P vrem : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ) :
    (∑ σ : Fin 4, ∑ α : Fin 4, P σ * (v0 * P α + vrem α) * K σ α) =
      v0 * (∑ σ, ∑ α, P σ * P α * K σ α) +
        (∑ σ, ∑ α, P σ * vrem α * K σ α) := by
  simp only [Fin.sum_univ_four]; ring

private lemma sum4_Tbr_bilin
    (zA v0 : ℝ) (P eA vrem : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ) :
    (∑ σ : Fin 4, ∑ α : Fin 4, (zA * P σ + eA σ) * (v0 * P α + vrem α) * K σ α) =
      zA * v0 * (∑ σ, ∑ α, P σ * P α * K σ α) +
        zA * (∑ σ, ∑ α, P σ * vrem α * K σ α) +
        v0 * (∑ σ, ∑ α, eA σ * P α * K σ α) +
        (∑ σ, ∑ α, eA σ * vrem α * K σ α) := by
  simp only [Fin.sum_univ_four]; ring

set_option maxHeartbeats 1600000 in
/-- Pointwise Koszul derivative bounds for `dnLapseBT4` and `dnBoostZ4` along `dnScreenLift4` and
`dnNullP4` on any compact positive `b_T` window `[bT_lo / 2, 2 * bT_hi]`. -/
lemma dnScreenLift_koszul_bounds4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    {g_chart : Sym2Field4}
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ Ω_lo Ω_hi γ_lo γ_hi C_K bT_lo bT_hi : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hbT_lo_pos : 0 < bT_lo) (hbT_lh : bT_lo ≤ bT_hi)
    (hstrip : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
        (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) ∧
        (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) ∧
        ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
            |pderiv4 2 (fun w => H.b_shift w a) z| +
            |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K)) :
    ∃ C_vel : ℝ, 0 < C_vel ∧
      ∀ y ∈ U_sub,
        let z := Φ y
        z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
        (z 2, z 3) ∈ Metric.closedBall θ_0 (3 * δ_θ) →
          0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
          (∀ A : Fin 2, |dnBoostZ4 H Φ Φ_inv z A| ≤
            C_vel * Real.sqrt (dnBoostQ4 H Φ Φ_inv z)) ∧
          (∀ C : Fin 2, |dnBoostR4 H Φ Φ_inv z C| ≤ C_vel) ∧
          (∀ (χ_y : Vec4 → ℝ), DifferentiableAt ℝ χ_y y → ∀ A : Fin 2,
            |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (χ_y ∘ Φ_inv) z| ≤
              C_vel * (∑ μ : Fin 4, |pderiv4 μ χ_y y|)) ∧
          (dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) →
            dnBoostQ4 H Φ Φ_inv z ≤ C_vel * pderiv4 0 (fun w => Φ w 0) y ∧
            (∀ A : Fin 2,
              |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (dnLapseBT4 H Φ Φ_inv) z| ≤
                C_vel * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) +
                  chartMetricDerivSumPub4 g_chart y)) ∧
            (∀ D : Fin 2,
              |dirDeriv4 (dnNullP4 H z) (fun w => dnBoostZ4 H Φ Φ_inv w D) z| ≤
                C_vel * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) +
                  chartMetricDerivSumPub4 g_chart y)) ∧
            (∀ A D : Fin 2,
              |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z +
                dnShearC4 H z A D| ≤
                C_vel * (1 + dnBoostQ4 H Φ Φ_inv z +
                  chartMetricDerivSumPub4 g_chart y))) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hle2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hbT_hi_pos : 0 < bT_hi := lt_of_lt_of_le hbT_lo_pos hbT_lh
  let M_G : ℝ := 8 * Ω_hi * C_K + 4 * C_K * (1 + C_K) ^ 2 + 16 * γ_hi * (1 + C_K) * C_K + C_K
  let c_Z : ℝ := 4 * γ_hi / Real.sqrt γ_lo
  let c_uZ : ℝ := 1 / Real.sqrt γ_lo
  let c_vrem : ℝ := bT_hi / Ω_lo ^ 2 + 2 * bT_hi * c_uZ
  let c_v0 : ℝ := (4 * bT_hi ^ 2 + 2) / bT_lo
  let c_q0 : ℝ := 16 * bT_hi / bT_lo ^ 2
  let B_u : ℝ := 2 * Real.sqrt γ_hi
  let B_wP : ℝ := 6 * bT_hi
  let C_koszP : ℝ := 36 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) * c_vrem
  let C_dbt : ℝ := (C_koszP + 8 * bT_hi * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo + 3 * B_u * B_wP)
  let C_TPv : ℝ := 36 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) * c_vrem
  let C_TeP : ℝ := 36 * (1 + C_K) * M_G
  let C_Tev : ℝ := 36 * M_G * c_vrem
  let C_dZP : ℝ := (C_TPv + 8 * bT_hi * c_Z * (1 + C_K) * C_K / Ω_lo + 3 * B_wP * B_u) / bT_lo
  let C_dZS : ℝ := (c_Z * C_TPv + c_v0 * C_TeP + C_Tev + c_Z * C_koszP +
      8 * bT_hi * c_Z * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo + 3 * B_u * B_u) / bT_lo
  let C_vel : ℝ := 1 + c_Z + c_uZ + B_u + c_q0 + C_dbt + C_dZP + 2 * C_dZS
  have hM_G_nn : 0 ≤ M_G := by dsimp [M_G]; positivity
  have hc_Z_nn : 0 ≤ c_Z := by dsimp [c_Z]; positivity
  have hc_uZ_nn : 0 ≤ c_uZ := by dsimp [c_uZ]; positivity
  have hc_vrem_nn : 0 ≤ c_vrem := add_nonneg (by positivity) (mul_nonneg (by positivity) hc_uZ_nn)
  have hc_v0_nn : 0 ≤ c_v0 := by dsimp [c_v0]; positivity
  have hc_q0_nn : 0 ≤ c_q0 := by dsimp [c_q0]; positivity
  have hB_u_nn : 0 ≤ B_u := by dsimp [B_u]; positivity
  have hB_wP_nn : 0 ≤ B_wP := by dsimp [B_wP]; positivity
  have hC_koszP_nn : 0 ≤ C_koszP :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg hM_G_nn (by positivity))) hc_vrem_nn
  have hC_dbt_nn : 0 ≤ C_dbt :=
    add_nonneg (add_nonneg hC_koszP_nn
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith only [hc_Z_nn]))
        (by positivity)) hC_K_nn) hΩ_lo_pos.le))
      (mul_nonneg (mul_nonneg (by norm_num) hB_u_nn) hB_wP_nn)
  have hC_TPv_nn : 0 ≤ C_TPv := hC_koszP_nn
  have hC_TeP_nn : 0 ≤ C_TeP := mul_nonneg (by positivity) hM_G_nn
  have hC_Tev_nn : 0 ≤ C_Tev := mul_nonneg (mul_nonneg (by norm_num) hM_G_nn) hc_vrem_nn
  have hC_dZP_nn : 0 ≤ C_dZP :=
    div_nonneg (add_nonneg (add_nonneg hC_TPv_nn
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hbT_hi_pos.le) hc_Z_nn)
        (by positivity)) hC_K_nn) hΩ_lo_pos.le))
      (mul_nonneg (mul_nonneg (by norm_num) hB_wP_nn) hB_u_nn)) hbT_lo_pos.le
  have hC_dZS_nn : 0 ≤ C_dZS :=
    div_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (mul_nonneg hc_Z_nn hC_TPv_nn) (mul_nonneg hc_v0_nn hC_TeP_nn)) hC_Tev_nn)
      (mul_nonneg hc_Z_nn hC_koszP_nn))
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hbT_hi_pos.le) hc_Z_nn)
        (by linarith only [hc_Z_nn])) (by positivity)) hC_K_nn) hΩ_lo_pos.le))
      (mul_nonneg (mul_nonneg (by norm_num) hB_u_nn) hB_u_nn)) hbT_lo_pos.le
  have hC_vel_pos : 0 < C_vel := by
    dsimp [C_vel]
    linarith only [hc_Z_nn, hc_uZ_nn, hB_u_nn, hc_q0_nn, hC_dbt_nn, hC_dZP_nn, hC_dZS_nn]
  refine ⟨C_vel, hC_vel_pos, ?_⟩
  intro y hyU z hz0 hz23
  have hz_im : z ∈ Φ '' U_sub := ⟨y, hyU, rfl⟩
  have hz_t : z ∈ H.c_ch.target := hΦ_targ hz_im
  have hz1 : z 1 ∈ Set.Ioo (-H.V_0) 0 := by
    have ht := hz_t; rw [H.htarget_eq] at ht; exact ht.2.1
  have hz0_4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
    ⟨by linarith only [hz0.1, hδ_u_pos], by linarith only [hz0.2, hδ_u_pos]⟩
  have hz23_4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) :=
    Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hz23
  obtain ⟨hΩ_lo, hΩ_hi, hγ_b, hb_b, hdΩ_ang, hdγ_ang, hdb_ang⟩ :=
    hstrip z hz0_4 hz1 hz23_4
  have hΩ_pos : 0 < H.Ω_ch z := lt_of_lt_of_le hΩ_lo_pos hΩ_lo
  have hγ_sym : (H.γ_ch z).IsSymm := H.hγ_symm z hz_t
  obtain ⟨_, _, hγ_entry, _, _, _, _, _, _, hquad_γ⟩ :=
    mat2Inv_properties hγ_sym hγ_lo_pos hγ_lh hγ_b
  have hv_eq : ∀ α : Fin 4, dnVel4 Φ Φ_inv z α = pderiv4 0 (fun w => Φ w α) y := by
    intro α; dsimp [dnVel4, z]; rw [hΦ_left y hyU]
  have hv0_pos : 0 < dnVel4 Φ Φ_inv z 0 := by rw [hv_eq 0]; exact (hpos_time y hyU).1
  have hv1_pos : 0 < dnVel4 Φ Φ_inv z 1 := by rw [hv_eq 1]; exact (hpos_time y hyU).2
  have hbT_pos : 0 < dnLapseBT4 H Φ Φ_inv z := by
    unfold dnLapseBT4; positivity
  let q : ℝ := dnBoostQ4 H Φ Φ_inv z
  let Z : Fin 2 → ℝ := dnBoostZ4 H Φ Φ_inv z
  let uZ : Fin 2 → ℝ := fun C => ∑ D : Fin 2, mat2Inv (H.γ_ch z) C D * Z D
  have hqu_Z := hquad_γ Z
  have hq_nn : 0 ≤ q :=
    le_trans (by positivity) hqu_Z.2.2.1
  have hZ_sq : Z 0 ^ 2 + Z 1 ^ 2 ≤ (16 * γ_hi ^ 2 / γ_lo) * q := by
    have hlo : (γ_lo / (16 * γ_hi ^ 2)) * (Z 0 ^ 2 + Z 1 ^ 2) ≤ q := hqu_Z.2.2.1
    rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)] at hlo
    rw [div_mul_eq_mul_div, le_div_iff₀' hγ_lo_pos]
    linarith only [hlo]
  have hZ_abs : ∀ A : Fin 2, |Z A| ≤ c_Z * Real.sqrt q := by
    intro A
    have hA_sq : (Z A) ^ 2 ≤ Z 0 ^ 2 + Z 1 ^ 2 := by
      fin_cases A <;> [exact le_add_of_nonneg_right (sq_nonneg _);
        exact le_add_of_nonneg_left (sq_nonneg _)]
    refine abs_le_of_sq_le4 (mul_nonneg hc_Z_nn (Real.sqrt_nonneg q)) ?_
    rw [mul_pow, Real.sq_sqrt hq_nn]
    calc (Z A) ^ 2 ≤ (16 * γ_hi ^ 2 / γ_lo) * q := hA_sq.trans hZ_sq
      _ = c_Z ^ 2 * q := by
          dsimp [c_Z]; rw [div_pow, Real.sq_sqrt hγ_lo_pos.le]; ring
  have hcZ_le_Cvel : c_Z ≤ C_vel := by
    dsimp [C_vel]; linarith only [hc_uZ_nn, hB_u_nn, hc_q0_nn, hC_dbt_nn, hC_dZP_nn, hC_dZS_nn]
  have hZ_vel : ∀ A : Fin 2, |Z A| ≤ C_vel * Real.sqrt q := fun A =>
    (hZ_abs A).trans (mul_le_mul_of_nonneg_right hcZ_le_Cvel (Real.sqrt_nonneg q))
  have huZ_sq : uZ 0 ^ 2 + uZ 1 ^ 2 ≤ γ_lo⁻¹ * q := hqu_Z.2.2.2.2
  have huZ_abs : ∀ C : Fin 2, |uZ C| ≤ c_uZ * Real.sqrt q := by
    intro C
    have hC_sq : (uZ C) ^ 2 ≤ uZ 0 ^ 2 + uZ 1 ^ 2 := by
      fin_cases C <;> [exact le_add_of_nonneg_right (sq_nonneg _);
        exact le_add_of_nonneg_left (sq_nonneg _)]
    refine abs_le_of_sq_le4 (mul_nonneg hc_uZ_nn (Real.sqrt_nonneg q)) ?_
    rw [mul_pow, Real.sq_sqrt hq_nn]
    calc (uZ C) ^ 2 ≤ γ_lo⁻¹ * q := hC_sq.trans huZ_sq
      _ = c_uZ ^ 2 * q := by
          dsimp [c_uZ]; rw [div_pow, Real.sq_sqrt hγ_lo_pos.le]; ring
  have hR_vel : ∀ C : Fin 2, |dnBoostR4 H Φ Φ_inv z C| ≤ C_vel := by
    intro C
    unfold dnBoostR4
    change |uZ C / Real.sqrt (1 + q)| ≤ C_vel
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith only [hq_nn]))]
    have hsq_le : Real.sqrt q ≤ Real.sqrt (1 + q) := Real.sqrt_le_sqrt (by linarith only [hq_nn])
    have h1 : |uZ C| / Real.sqrt (1 + q) ≤ c_uZ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith only [hq_nn]))]
      exact (huZ_abs C).trans (mul_le_mul_of_nonneg_left hsq_le hc_uZ_nn)
    exact h1.trans (by
      dsimp [C_vel]; linarith only [hc_Z_nn, hB_u_nn, hc_q0_nn, hC_dbt_nn, hC_dZP_nn, hC_dZS_nn])
  -- Pullback vector operator u_X(μ) = ∑_α ∂_α(Φ_inv^μ)(z) X_α
  let pullV : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun X μ =>
    ∑ α : Fin 4, pderiv4 α (fun w => Φ_inv w μ) z * X α
  have hΦ_c1 : ContDiffOn ℝ 1 Φ U_sub := hΦ_smooth.of_le hle1
  have hΦ_c2 : ContDiffOn ℝ 2 Φ U_sub := hΦ_smooth.of_le hle2
  have hΦ_inv_c1 : ContDiffOn ℝ 1 Φ_inv (Φ '' U_sub) := hΦ_inv_smooth.of_le hle1
  have hΦ_d : DifferentiableAt ℝ Φ y :=
    (hΦ_c1.contDiffAt (hU_open.mem_nhds hyU)).differentiableAt one_ne_zero
  have hΦ_inv_d : DifferentiableAt ℝ Φ_inv z :=
    (hΦ_inv_c1.contDiffAt (hΦ_open.mem_nhds hz_im)).differentiableAt one_ne_zero
  have hpush_pullV : ∀ (X : Fin 4 → ℝ) (β : Fin 4),
      ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q β) y * pullV X μ = X β := by
    intro X β
    dsimp [pullV]
    calc ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q β) y *
          (∑ α : Fin 4, pderiv4 α (fun w => Φ_inv w μ) z * X α)
        = ∑ α : Fin 4, (∑ μ : Fin 4,
            pderiv4 μ (fun q => Φ q β) y * pderiv4 α (fun w => Φ_inv w μ) (Φ y)) * X α := by
          dsimp [z]; exact sum4_swap_mul1 _ _ _
      _ = ∑ α : Fin 4, (if β = α then 1 else 0) * X α := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [pderiv4_comp_inv_eq_delta4 hU_open hΦ_open hΦ_c1 hΦ_inv_c1
            (Set.mapsTo_image Φ U_sub) hΦ_left hyU β α]
      _ = X β := by fin_cases β <;> simp
  have hpull_form : ∀ X Y : Fin 4 → ℝ,
      ∑ μ : Fin 4, ∑ ν : Fin 4, g_chart y μ ν * pullV X μ * pullV Y ν =
        ∑ α : Fin 4, ∑ β : Fin 4,
          oneSidedDoubleNullMetricMat4 (H.Ω_ch z) (H.γ_ch z) (H.b_shift z) α β * X α * Y β := by
    intro X Y
    have hrew : ∑ μ : Fin 4, ∑ ν : Fin 4, g_chart y μ ν * pullV X μ * pullV Y ν =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 μ (fun w => Φ w α) y *
            oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y)) α β *
            pderiv4 ν (fun w => Φ w β) y) * pullV X μ * pullV Y ν :=
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hpull_metric y hyU μ ν]
    rw [hrew, sum4_quad_rearrange (fun μ α => pderiv4 μ (fun w => Φ w α) y)
      (fun α β => oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y)) α β)
      (pullV X) (pullV Y)]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hpush_pullV X α, hpush_pullV Y β]
  have hpull_row0 : ∀ X : Fin 4 → ℝ,
      ∑ ν : Fin 4, g_chart y 0 ν * pullV X ν =
        ∑ α : Fin 4, ∑ β : Fin 4,
          oneSidedDoubleNullMetricMat4 (H.Ω_ch z) (H.γ_ch z) (H.b_shift z) α β *
            dnVel4 Φ Φ_inv z α * X β := by
    intro X
    have hrew : ∑ ν : Fin 4, g_chart y 0 ν * pullV X ν =
        ∑ ν : Fin 4, (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 0 (fun w => Φ w α) y *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y)) α β *
          pderiv4 ν (fun w => Φ w β) y) * pullV X ν :=
      Finset.sum_congr rfl fun ν _ => by rw [hpull_metric y hyU 0 ν]
    conv_rhs => arg 2; ext α; arg 2; ext β; rw [hv_eq α]
    rw [hrew, sum4_row0_rearrange (fun ν β => pderiv4 ν (fun w => Φ w β) y)
      (fun α β => oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y)) α β)
      (fun α => pderiv4 0 (fun w => Φ w α) y) (pullV X)]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hpush_pullV X β]
  -- Rest-space norm bound for u_A = pullV (dnScreenLift4 z A)
  let G_DN : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
    oneSidedDoubleNullMetricMat4 (H.Ω_ch q) (H.γ_ch q) (H.b_shift q)
  have huA_abs : ∀ (A : Fin 2) (μ : Fin 4), |pullV (dnScreenLift4 H Φ Φ_inv z A) μ| ≤ B_u := by
    intro A μ
    let SA := dnScreenLift4 H Φ Φ_inv z A
    have horth : ∑ ν : Fin 4, g_chart y 0 ν * pullV SA ν = 0 := by
      rw [hpull_row0 SA]
      have hbT_ne : dnLapseBT4 H Φ Φ_inv z ≠ 0 := hbT_pos.ne'
      have h10 : H.γ_ch z 1 0 = H.γ_ch z 0 1 := by simpa using congrArg (fun M => M 0 1) hγ_sym
      have hZ_bT : ∀ B : Fin 2, dnBoostZ4 H Φ Φ_inv z B * (2 * (H.Ω_ch z) ^ 2 * dnVel4 Φ Φ_inv z 1) =
          dnCovW4 H Φ Φ_inv z B := fun B => div_mul_cancel₀ _ hbT_ne
      have hcalc : ∑ α : Fin 4, ∑ β : Fin 4,
          oneSidedDoubleNullMetricMat4 (H.Ω_ch z) (H.γ_ch z) (H.b_shift z) α β *
            dnVel4 Φ Φ_inv z α * SA β =
          dnCovW4 H Φ Φ_inv z A -
            dnBoostZ4 H Φ Φ_inv z A * (2 * (H.Ω_ch z) ^ 2 * dnVel4 Φ Φ_inv z 1) := by
        fin_cases A <;>
          simp only [SA, dnScreenLift4, dnNullP4, dnCovW4,
            oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          dsimp <;> (try rw [h10]) <;> ring
      rw [hcalc, hZ_bT A, sub_self]
    have hnormG : ∑ μ' : Fin 4, ∑ ν' : Fin 4, g_chart y μ' ν' * pullV SA μ' * pullV SA ν' ≤
        2 * γ_hi := by
      rw [hpull_form SA SA]
      have h10 : H.γ_ch z 1 0 = H.γ_ch z 0 1 := by simpa using congrArg (fun M => M 0 1) hγ_sym
      have heq : ∑ α : Fin 4, ∑ β : Fin 4,
          oneSidedDoubleNullMetricMat4 (H.Ω_ch z) (H.γ_ch z) (H.b_shift z) α β * SA α * SA β =
          H.γ_ch z A A := by
        fin_cases A <;>
          simp [SA, dnScreenLift4, dnNullP4, oneSidedDoubleNullMetricMat4,
            Fin.sum_univ_four, Fin.sum_univ_two, h10] <;> ring
      rw [heq]
      exact (le_abs_self _).trans (hγ_entry A A)
    have hrest := (restSpace_vec_norm_le4 (fun a b => hM_near a b y hyU) horth).2
    have hsq_μ : (pullV SA μ) ^ 2 ≤ ∑ a : Fin 4, (pullV SA a) ^ 2 :=
      Finset.single_le_sum (f := fun a : Fin 4 => (pullV SA a) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    refine abs_le_of_sq_le4 hB_u_nn ?_
    dsimp [B_u]
    rw [mul_pow, Real.sq_sqrt hγ_hi_pos.le]
    linarith only [hsq_μ, hrest, hnormG]
  have hχ_comp_bound : ∀ (χ_y : Vec4 → ℝ), DifferentiableAt ℝ χ_y y → ∀ A : Fin 2,
      |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (χ_y ∘ Φ_inv) z| ≤
        C_vel * (∑ μ : Fin 4, |pderiv4 μ χ_y y|) := by
    intro χ_y hχ_d A
    let SA := dnScreenLift4 H Φ Φ_inv z A
    have hχ_at : DifferentiableAt ℝ χ_y (Φ_inv z) := by dsimp [z]; rwa [hΦ_left y hyU]
    have hchain : dirDeriv4 SA (χ_y ∘ Φ_inv) z =
        ∑ μ : Fin 4, pullV SA μ * pderiv4 μ χ_y y := by
      unfold dirDeriv4
      have hp : ∀ α : Fin 4, pderiv4 α (fun w => χ_y (Φ_inv w)) z =
          ∑ μ : Fin 4, pderiv4 μ χ_y y * pderiv4 α (fun w => Φ_inv w μ) z := by
        intro α
        have hc := pderiv4_comp_vec4 hχ_at hΦ_inv_d α
        have hinv_z : Φ_inv z = y := hΦ_left y hyU
        rw [hinv_z] at hc
        rw [hc]
        exact Finset.sum_congr rfl fun μ _ => rfl
      change ∑ α : Fin 4, SA α * pderiv4 α (fun w => χ_y (Φ_inv w)) z = _
      have hrew : ∑ α : Fin 4, SA α * pderiv4 α (fun w => χ_y (Φ_inv w)) z =
          ∑ α : Fin 4, SA α * (∑ μ : Fin 4, pderiv4 μ χ_y y * pderiv4 α (fun w => Φ_inv w μ) z) :=
        Finset.sum_congr rfl fun α _ => by rw [hp α]
      rw [hrew]
      exact sum4_swap_mul2 SA (fun μ => pderiv4 μ χ_y y) (fun α μ => pderiv4 α (fun w => Φ_inv w μ) z)
    rw [hchain]
    have hBu_le : B_u ≤ C_vel := by
      dsimp [C_vel]; linarith only [hc_Z_nn, hc_uZ_nn, hc_q0_nn, hC_dbt_nn, hC_dZP_nn, hC_dZS_nn]
    calc |∑ μ : Fin 4, pullV SA μ * pderiv4 μ χ_y y|
        ≤ ∑ μ : Fin 4, |pullV SA μ * pderiv4 μ χ_y y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ μ : Fin 4, C_vel * |pderiv4 μ χ_y y| := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((huA_abs A μ).trans hBu_le) (abs_nonneg _)
      _ = C_vel * (∑ μ : Fin 4, |pderiv4 μ χ_y y|) := (Finset.mul_sum _ _ _).symm
  refine ⟨hq_nn, hZ_vel, hR_vel, hχ_comp_bound, ?_⟩
  intro hbT_win
  -- On the b_T window [bT_lo / 2, 2 * bT_hi]
  let b_T : ℝ := dnLapseBT4 H Φ Φ_inv z
  have hbT_lo2 : bT_lo / 2 ≤ b_T := hbT_win.1
  have hbT_hi2 : b_T ≤ 2 * bT_hi := hbT_win.2
  let w_scr : Fin 2 → ℝ := fun B =>
    dnVel4 Φ Φ_inv z (if B = 0 then 2 else 3) - H.b_shift z B * dnVel4 Φ Φ_inv z 0
  have hw_eq_uZ : ∀ B : Fin 2, w_scr B = b_T * uZ B := by
    intro B
    have hbT_ne : b_T ≠ 0 := hbT_pos.ne'
    have hZ_def : ∀ A : Fin 2, Z A = (∑ C : Fin 2, H.γ_ch z A C * w_scr C) / b_T :=
      fun _ => rfl
    have h1 : uZ B = ∑ C : Fin 2, (mat2Inv (H.γ_ch z) * H.γ_ch z) B C * (w_scr C / b_T) := by
      dsimp [uZ]
      simp_rw [hZ_def]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    obtain ⟨_, _, _, _, _, _, _, hmul_l, _, _⟩ :=
      mat2Inv_properties hγ_sym hγ_lo_pos hγ_lh hγ_b
    rw [hmul_l] at h1
    have h2 : uZ B = w_scr B / b_T := by
      rw [h1]; fin_cases B <;> simp [Matrix.one_apply]
    rw [h2, mul_div_cancel₀ _ hbT_ne]
  have hg00_id : g_chart y 0 0 = -2 * b_T * dnVel4 Φ Φ_inv z 0 + b_T ^ 2 * q := by
    have hrew00 : g_chart y 0 0 = ∑ α : Fin 4, ∑ β : Fin 4,
        dnVel4 Φ Φ_inv z α *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y)) α β *
          dnVel4 Φ Φ_inv z β := by
      rw [hpull_metric y hyU 0 0]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        rw [hv_eq α, hv_eq β]
    rw [hrew00]
    have hq_u : q = ∑ A : Fin 2, ∑ B : Fin 2, H.γ_ch z A B * uZ A * uZ B := hqu_Z.2.1
    have hw0 := hw_eq_uZ 0
    have hw1 := hw_eq_uZ 1
    have h0 : w_scr 0 = dnVel4 Φ Φ_inv z 2 - H.b_shift z 0 * dnVel4 Φ Φ_inv z 0 := rfl
    have h1 : w_scr 1 = dnVel4 Φ Φ_inv z 3 - H.b_shift z 1 * dnVel4 Φ Φ_inv z 0 := rfl
    have hv2 : dnVel4 Φ Φ_inv z 2 = H.b_shift z 0 * dnVel4 Φ Φ_inv z 0 + b_T * uZ 0 := by
      linarith only [h0, hw0]
    have hv3 : dnVel4 Φ Φ_inv z 3 = H.b_shift z 1 * dnVel4 Φ Φ_inv z 0 + b_T * uZ 1 := by
      linarith only [h1, hw1]
    have hbT_d : b_T = 2 * (H.Ω_ch z) ^ 2 * dnVel4 Φ Φ_inv z 1 := rfl
    rw [hq_u]
    dsimp [z] at hv2 hv3 hbT_d ⊢
    simp only [oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp
    rw [hv2, hv3, hbT_d]
    ring
  have hg00_near := abs_le.mp (hM_near 0 0 y hyU)
  have hm00 : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
  rw [hm00] at hg00_near
  have hq_le_v0 : q ≤ C_vel * pderiv4 0 (fun w => Φ w 0) y := by
    rw [← hv_eq 0]
    have h1 : (bT_lo / 2) ^ 2 * q ≤ b_T ^ 2 * q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbT_lo2 2) hq_nn
    have h2 : b_T ^ 2 * q ≤ 4 * bT_hi * dnVel4 Φ Φ_inv z 0 := by
      have hm : 2 * b_T * dnVel4 Φ Φ_inv z 0 ≤ 4 * bT_hi * dnVel4 Φ Φ_inv z 0 :=
        mul_le_mul_of_nonneg_right (by linarith only [hbT_hi2]) hv0_pos.le
      linarith only [hg00_id, hg00_near.2, hm]
    have h3 : q ≤ c_q0 * dnVel4 Φ Φ_inv z 0 := by
      dsimp [c_q0]
      rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hbT_lo_pos)]
      linarith only [h1, h2]
    exact h3.trans (mul_le_mul_of_nonneg_right
      (by
        dsimp [C_vel]; linarith only [hc_Z_nn, hc_uZ_nn, hB_u_nn, hC_dbt_nn, hC_dZP_nn, hC_dZS_nn])
      hv0_pos.le)
  have hv0_le : dnVel4 Φ Φ_inv z 0 ≤ c_v0 * (1 + q) := by
    have h1 : bT_lo * dnVel4 Φ Φ_inv z 0 ≤ 2 * b_T * dnVel4 Φ Φ_inv z 0 :=
      mul_le_mul_of_nonneg_right (by linarith only [hbT_lo2]) hv0_pos.le
    have h2 : b_T ^ 2 * q ≤ 4 * bT_hi ^ 2 * q := by
      have hs : b_T ^ 2 ≤ (2 * bT_hi) ^ 2 := pow_le_pow_left₀ hbT_pos.le hbT_hi2 2
      have : (2 * bT_hi) ^ 2 = 4 * bT_hi ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right (this ▸ hs) hq_nn
    dsimp [c_v0]
    rw [div_mul_eq_mul_div, le_div_iff₀' hbT_lo_pos]
    have h4q : 0 ≤ 4 * bT_hi ^ 2 := by positivity
    linarith only [h1, h2, hg00_id, hg00_near.1, hq_nn, h4q]
  -- Null vector norm bound for w_P = pullV (dnNullP4 H z)
  let P := dnNullP4 H z
  have hwP_abs : ∀ ν : Fin 4, |pullV P ν| ≤ B_wP := by
    intro ν
    have hnull : ∑ a : Fin 4, ∑ b : Fin 4, g_chart y a b * pullV P a * pullV P b = 0 := by
      rw [hpull_form P P]
      simp [P, dnNullP4, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two]
      ring
    have hrow0 : ∑ b : Fin 4, g_chart y 0 b * pullV P b = -b_T := by
      rw [hpull_row0 P]
      dsimp [b_T, dnLapseBT4]
      simp [P, dnNullP4, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two]
      ring
    have hsq := null_vec_norm_le4 (fun a b => hM_near a b y hyU) hnull
    rw [hrow0, neg_sq] at hsq
    have hν_sq : (pullV P ν) ^ 2 ≤ ∑ a : Fin 4, (pullV P a) ^ 2 :=
      Finset.single_le_sum (f := fun a : Fin 4 => (pullV P a) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ ν)
    refine abs_le_of_sq_le4 hB_wP_nn ?_
    dsimp [B_wP]
    have hb2 : b_T ^ 2 ≤ 4 * bT_hi ^ 2 := by
      have hs := pow_le_pow_left₀ hbT_pos.le hbT_hi2 2
      have : (2 * bT_hi) ^ 2 = 4 * bT_hi ^ 2 := by ring
      linarith only [hs, this]
    have h36 : (6 * bT_hi) ^ 2 = 36 * bT_hi ^ 2 := by ring
    have hbh2 : 0 ≤ bT_hi ^ 2 := sq_nonneg bT_hi
    linarith only [hν_sq, hsq, hb2, h36, hbh2]
  -- Decompose v = v_0 • P + v_rem
  let v_rem : Fin 4 → ℝ := ![0, dnVel4 Φ Φ_inv z 1, w_scr 0, w_scr 1]
  have hv_decomp : ∀ β : Fin 4, dnVel4 Φ Φ_inv z β = dnVel4 Φ Φ_inv z 0 * P β + v_rem β := by
    intro β
    fin_cases β <;> simp [P, dnNullP4, v_rem, w_scr] <;> ring
  have hv_rem_abs : ∀ β : Fin 4, |v_rem β| ≤ c_vrem * (1 + Real.sqrt q) := by
    intro β
    have hsq_nn : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    have hv1_le : |dnVel4 Φ Φ_inv z 1| ≤ bT_hi / Ω_lo ^ 2 := by
      rw [abs_of_pos hv1_pos]
      have hbT_d : b_T = 2 * (H.Ω_ch z) ^ 2 * dnVel4 Φ Φ_inv z 1 := rfl
      have hΩ2 : Ω_lo ^ 2 ≤ (H.Ω_ch z) ^ 2 := pow_le_pow_left₀ hΩ_lo_pos.le hΩ_lo 2
      rw [le_div_iff₀' (sq_pos_of_pos hΩ_lo_pos)]
      have hm := mul_le_mul_of_nonneg_right hΩ2 hv1_pos.le
      linarith only [hbT_d, hbT_hi2, hm]
    have hw_le : ∀ C : Fin 2, |w_scr C| ≤ (2 * bT_hi * c_uZ) * Real.sqrt q := by
      intro C
      rw [hw_eq_uZ C, abs_mul, abs_of_pos hbT_pos, mul_assoc]
      exact mul_le_mul hbT_hi2 (huZ_abs C) (abs_nonneg _) (by positivity)
    have ha_nn : 0 ≤ bT_hi / Ω_lo ^ 2 := by positivity
    have hb_nn : 0 ≤ 2 * bT_hi * c_uZ := mul_nonneg (by positivity) hc_uZ_nn
    have haq : 0 ≤ (bT_hi / Ω_lo ^ 2) * Real.sqrt q := mul_nonneg ha_nn hsq_nn
    have hbq : 0 ≤ (2 * bT_hi * c_uZ) * Real.sqrt q := mul_nonneg hb_nn hsq_nn
    fin_cases β <;> dsimp [v_rem]
    · rw [abs_zero]; exact mul_nonneg hc_vrem_nn (by linarith only [hsq_nn])
    · dsimp [c_vrem]; linarith only [hv1_le, hb_nn, haq, hbq]
    · have h0 := hw_le 0; dsimp [c_vrem]; linarith only [h0, ha_nn, hb_nn, haq]
    · have h1 := hw_le 1; dsimp [c_vrem]; linarith only [h1, ha_nn, hb_nn, haq]
  -- Smoothness and strip derivative bounds on G_DN at z
  have hΩ_c1 := H.hΩ_smooth.of_le hle1
  have hγ_c1 := fun a b => (H.hγ_smooth a b).of_le hle1
  have hb_c1 := fun a => (H.hb_smooth a).of_le hle1
  have hG_c1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun w => G_DN w α β) H.c_ch.target := by
    intro α β
    have hθ_c1 : ∀ (A : Fin 2) (i : Fin 4),
        ContDiffOn ℝ 1 (fun w =>
          (if A = 0 then ![-H.b_shift w 0, 0, 1, 0] else ![-H.b_shift w 1, 0, 0, 1] : Fin 4 → ℝ) i)
          H.c_ch.target := by
      intro A i; fin_cases A <;> fin_cases i <;> simp
      · exact (hb_c1 0).neg
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact (hb_c1 1).neg
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact contDiffOn_const
    dsimp [G_DN, oneSidedDoubleNullMetricMat4]
    refine ContDiffOn.add ((contDiffOn_const.mul (hΩ_c1.pow 2)).mul contDiffOn_const) ?_
    exact ContDiffOn.sum fun A _ => ContDiffOn.sum fun B _ =>
      ((hγ_c1 A B).mul (hθ_c1 A α)).mul (hθ_c1 B β)
  have hG_sym : ∀ w ∈ H.c_ch.target, (G_DN w).IsSymm := fun w hw =>
    oneSidedDoubleNullMetricMat4_isSymm (H.Ω_ch w) (H.hγ_symm w hw) (H.b_shift w)
  obtain ⟨hP_quad1_raw, hP_quad2_raw, hG_d1⟩ :=
    doubleNull_P_quad_pderiv_zero4 H.c_ch.open_target hΩ_c1 hγ_c1 hb_c1 hz_t
  have hP_quad1 : ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ γ : Fin 4, P α * P γ * pderiv4 μ (fun w => G_DN w α γ) z = 0 := by
    intro μ
    have hP_eq : ∀ a : Fin 4, P a = (![1, 0, H.b_shift z 0, H.b_shift z 1] : Fin 4 → ℝ) a := by
      intro a; fin_cases a <;> rfl
    simpa [hP_eq] using hP_quad1_raw μ
  have hP_quad2 : ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ γ : Fin 4, P α * P γ *
        (pderiv4 α (fun w => G_DN w γ μ) z - pderiv4 γ (fun w => G_DN w α μ) z) = 0 := by
    intro μ
    have hP_eq : ∀ a : Fin 4, P a = (![1, 0, H.b_shift z 0, H.b_shift z 1] : Fin 4 → ℝ) a := by
      intro a; fin_cases a <;> rfl
    simpa [hP_eq] using hP_quad2_raw μ
  obtain ⟨hG_ang_le, hG_0_le⟩ :=
    doubleNull_pderiv_bounds_on_strip4 H.c_ch.open_target hΩ_c1 hγ_c1 hb_c1 hz_t
      hΩ_hi_pos.le hγ_hi_pos.le hC_K_nn (by rw [abs_of_pos hΩ_pos]; exact hΩ_hi)
      hγ_entry hb_b hdΩ_ang hdγ_ang hdb_ang
  have hG_ang_MG : ∀ c : Fin 4, (c = 2 ∨ c = 3) → ∀ i j : Fin 4,
      |pderiv4 c (fun q => G_DN q i j) z| ≤ M_G := fun c hc i j =>
    (hG_ang_le c hc i j).trans (by dsimp [M_G]; linarith only [hC_K_nn])
  have hG_0_MG : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      |pderiv4 0 (fun q => G_DN q i j) z| ≤ M_G := fun i j hi hj =>
    (hG_0_le i j hi hj).trans (by
      dsimp [M_G]
      have : 0 ≤ 8 * Ω_hi * C_K + 4 * C_K * (1 + C_K) ^ 2 + 16 * γ_hi * (1 + C_K) * C_K := by
        positivity
      linarith only [this])
  have hP_val : ∀ γ : Fin 4, |P γ| ≤ 1 + C_K := by
    intro γ; fin_cases γ <;> simp [P, dnNullP4] <;>
      linarith [hb_b, hC_K_nn, abs_nonneg (H.b_shift z 0), abs_nonneg (H.b_shift z 1)]
  -- Differentiability of dnVel4, Ω_ch, b_T, dnCovW4, dnBoostZ4 at z
  have hv_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun w => dnVel4 Φ Φ_inv w β) z := by
    intro β
    have hp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => pderiv4 0 (fun r => Φ r β) q) U_sub :=
      contDiffOn_pderiv4_top 0 hU_open
        ((EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.comp_contDiffOn hΦ_smooth)
    have hp_d : DifferentiableAt ℝ (fun q => pderiv4 0 (fun r => Φ r β) q) (Φ_inv z) := by
      have hz_inv : Φ_inv z ∈ U_sub := by dsimp [z]; rw [hΦ_left y hyU]; exact hyU
      exact ((hp_sm.of_le hle1).contDiffAt (hU_open.mem_nhds hz_inv)).differentiableAt one_ne_zero
    exact hp_d.comp z hΦ_inv_d
  have hΩ_d : DifferentiableAt ℝ H.Ω_ch z :=
    (hΩ_c1.contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
  have hG_d : ∀ α γ : Fin 4, DifferentiableAt ℝ (fun w => G_DN w α γ) z := fun α γ =>
    ((hG_c1 α γ).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
  have hbT_d : DifferentiableAt ℝ (dnLapseBT4 H Φ Φ_inv) z := by
    unfold dnLapseBT4
    exact ((hΩ_d.pow 2).const_mul 2).fun_mul (hv_d 1)
  have hpull_dir_vel : ∀ (X : Fin 4 → ℝ) (β : Fin 4),
      ∑ μ : Fin 4, pullV X μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r β) q) y =
        dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w β) z := by
    intro X β
    have hev : (fun q => dnVel4 Φ Φ_inv (Φ q) β) =ᶠ[𝓝 y]
        fun q => pderiv4 0 (fun r => Φ r β) q := by
      filter_upwards [hU_open.mem_nhds hyU] with q hq
      dsimp [dnVel4]; rw [hΦ_left q hq]
    have hp_eq : ∀ μ : Fin 4,
        pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r β) q) y =
          ∑ α : Fin 4, pderiv4 α (fun w => dnVel4 Φ Φ_inv w β) z * pderiv4 μ (fun q => Φ q α) y := by
      intro μ
      rw [← pderiv4_eq_of_eventuallyEq hev μ]
      have hc := pderiv4_comp_vec4 (f := fun w => dnVel4 Φ Φ_inv w β) (hv_d β) hΦ_d μ
      dsimp [z] at hc ⊢
      rw [hc]
      exact Finset.sum_congr rfl fun α _ => rfl
    have hrew : ∑ μ : Fin 4, pullV X μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r β) q) y =
        ∑ μ : Fin 4, pullV X μ *
          (∑ α : Fin 4, pderiv4 α (fun w => dnVel4 Φ Φ_inv w β) z * pderiv4 μ (fun q => Φ q α) y) :=
      Finset.sum_congr rfl fun μ _ => by rw [hp_eq μ]
    rw [hrew]
    calc ∑ μ : Fin 4, pullV X μ *
          (∑ α : Fin 4, pderiv4 α (fun w => dnVel4 Φ Φ_inv w β) z * pderiv4 μ (fun q => Φ q α) y)
        = ∑ α : Fin 4, (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * pullV X μ) *
            pderiv4 α (fun w => dnVel4 Φ Φ_inv w β) z :=
          sum4_swap_mul3 (pullV X) _ _
      _ = dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w β) z := by
          unfold dirDeriv4
          refine Finset.sum_congr rfl fun α _ => by rw [hpush_pullV X α]
  -- Chart RHS bound helper
  have hrhs_bound : ∀ (u w : Fin 4 → ℝ) {Bu Bw : ℝ},
      0 ≤ Bu → 0 ≤ Bw → (∀ μ, |u μ| ≤ Bu) → (∀ ν, |w ν| ≤ Bw) →
      |∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν *
        (pderiv4 μ (fun q => g_chart q 0 ν) y +
          pderiv4 0 (fun q => g_chart q μ ν) y -
          pderiv4 ν (fun q => g_chart q μ 0) y)| ≤
        3 * Bu * Bw * chartMetricDerivSumPub4 g_chart y := by
    intro u w Bu Bw hBu hBw hu hw
    let dg := chartMetricDerivSumPub4 g_chart y
    have hsingle : ∀ σ μ ν : Fin 4, |pderiv4 σ (fun q => g_chart q μ ν) y| ≤
        ∑ σ' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4, |pderiv4 σ' (fun q => g_chart q μ' ν') y| := by
      intro σ μ ν
      exact (Finset.single_le_sum (f := fun ν' => |pderiv4 σ (fun q => g_chart q μ ν') y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)).trans
        ((Finset.single_le_sum (f := fun μ' => ∑ ν', |pderiv4 σ (fun q => g_chart q μ' ν') y|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ μ)).trans
          (Finset.single_le_sum
            (f := fun σ' => ∑ μ', ∑ ν', |pderiv4 σ' (fun q => g_chart q μ' ν') y|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ σ)))
    have h1 : |∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν * pderiv4 μ (fun q => g_chart q 0 ν) y| ≤
        Bu * Bw * dg := by
      calc |∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν * pderiv4 μ (fun q => g_chart q 0 ν) y|
          ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, Bu * Bw * |pderiv4 μ (fun q => g_chart q 0 ν) y| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_))
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hu μ) (hw ν) (abs_nonneg _) hBu) (abs_nonneg _)
        _ ≤ Bu * Bw * dg := by
            have hfac : ∀ f : Fin 4 → Fin 4 → ℝ,
                (∑ a : Fin 4, ∑ b : Fin 4, Bu * Bw * f a b) =
                  Bu * Bw * (∑ a : Fin 4, ∑ b : Fin 4, f a b) := by
              intro f; simp only [Fin.sum_univ_four]; ring
            rw [hfac]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hBu hBw)
            dsimp [dg, chartMetricDerivSumPub4]
            refine Finset.sum_le_sum fun σ _ => ?_
            exact Finset.single_le_sum
              (f := fun μ' : Fin 4 => ∑ ν' : Fin 4, |pderiv4 σ (fun q => g_chart q μ' ν') y|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
    have h2 : |∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν * pderiv4 0 (fun q => g_chart q μ ν) y| ≤
        Bu * Bw * dg := by
      calc |∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν * pderiv4 0 (fun q => g_chart q μ ν) y|
          ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, Bu * Bw * |pderiv4 0 (fun q => g_chart q μ ν) y| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_))
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hu μ) (hw ν) (abs_nonneg _) hBu) (abs_nonneg _)
        _ ≤ Bu * Bw * dg := by
            have hfac : ∀ f : Fin 4 → Fin 4 → ℝ,
                (∑ a : Fin 4, ∑ b : Fin 4, Bu * Bw * f a b) =
                  Bu * Bw * (∑ a : Fin 4, ∑ b : Fin 4, f a b) := by
              intro f; simp only [Fin.sum_univ_four]; ring
            rw [hfac]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hBu hBw)
            dsimp [dg, chartMetricDerivSumPub4]
            exact Finset.single_le_sum
              (f := fun σ' : Fin 4 => ∑ μ' : Fin 4, ∑ ν' : Fin 4,
                |pderiv4 σ' (fun q => g_chart q μ' ν') y|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ 0)
    have h3 : |∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν * pderiv4 ν (fun q => g_chart q μ 0) y| ≤
        Bu * Bw * dg := by
      calc |∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν * pderiv4 ν (fun q => g_chart q μ 0) y|
          ≤ ∑ ν : Fin 4, ∑ μ : Fin 4, Bu * Bw * |pderiv4 ν (fun q => g_chart q μ 0) y| := by
            rw [Finset.sum_comm]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_))
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hu μ) (hw ν) (abs_nonneg _) hBu) (abs_nonneg _)
        _ ≤ Bu * Bw * dg := by
            have hfac : ∀ f : Fin 4 → Fin 4 → ℝ,
                (∑ a : Fin 4, ∑ b : Fin 4, Bu * Bw * f a b) =
                  Bu * Bw * (∑ a : Fin 4, ∑ b : Fin 4, f a b) := by
              intro f; simp only [Fin.sum_univ_four]; ring
            rw [hfac]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hBu hBw)
            dsimp [dg, chartMetricDerivSumPub4]
            refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun μ _ => ?_
            exact Finset.single_le_sum
              (f := fun ν' : Fin 4 => |pderiv4 σ (fun q => g_chart q μ ν') y|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
    have hsplit : (∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν *
          (pderiv4 μ (fun q => g_chart q 0 ν) y +
            pderiv4 0 (fun q => g_chart q μ ν) y -
            pderiv4 ν (fun q => g_chart q μ 0) y)) =
        (∑ μ, ∑ ν, u μ * w ν * pderiv4 μ (fun q => g_chart q 0 ν) y) +
        (∑ μ, ∑ ν, u μ * w ν * pderiv4 0 (fun q => g_chart q μ ν) y) -
        (∑ μ, ∑ ν, u μ * w ν * pderiv4 ν (fun q => g_chart q μ 0) y) :=
      sum4_kosz3_split u w _ _ _
    rw [hsplit]
    have htri := (abs_sub
      ((∑ μ, ∑ ν, u μ * w ν * pderiv4 μ (fun q => g_chart q 0 ν) y) +
        (∑ μ, ∑ ν, u μ * w ν * pderiv4 0 (fun q => g_chart q μ ν) y))
      (∑ μ, ∑ ν, u μ * w ν * pderiv4 ν (fun q => g_chart q μ 0) y)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    linarith only [htri]
  -- Koszul bracket helper kosz(U, V_mid, W)
  let kosz : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun U Vm W =>
    ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      U α * Vm β * W γ *
        (pderiv4 α (fun w => G_DN w γ β) z +
          pderiv4 β (fun w => G_DN w α γ) z -
          pderiv4 γ (fun w => G_DN w α β) z)
  have hG_z_sym : ∀ a b : Fin 4, G_DN z a b = G_DN z b a := fun a b => by
    simpa using congrArg (fun M => M b a) (hG_sym z hz_t)
  have hdG_sym : ∀ (c a b : Fin 4),
      pderiv4 c (fun w => G_DN w a b) z = pderiv4 c (fun w => G_DN w b a) z := by
    intro c a b
    have hev : (fun w => G_DN w a b) =ᶠ[𝓝 z] fun w => G_DN w b a := by
      filter_upwards [H.c_ch.open_target.mem_nhds hz_t] with w hw
      simpa using congrArg (fun M => M b a) (hG_sym w hw)
    exact pderiv4_eq_of_eventuallyEq hev c
  have hkosz_PP : ∀ Vm : Fin 4 → ℝ, kosz P Vm P = 0 := by
    intro Vm
    have hβ : ∀ β : Fin 4,
        ∑ α : Fin 4, ∑ γ : Fin 4, P α * P γ *
          (pderiv4 α (fun w => G_DN w γ β) z +
            pderiv4 β (fun w => G_DN w α γ) z -
            pderiv4 γ (fun w => G_DN w α β) z) = 0 := by
      intro β
      have hsplit : ∑ α : Fin 4, ∑ γ : Fin 4, P α * P γ *
            (pderiv4 α (fun w => G_DN w γ β) z +
              pderiv4 β (fun w => G_DN w α γ) z -
              pderiv4 γ (fun w => G_DN w α β) z) =
          (∑ α, ∑ γ, P α * P γ * pderiv4 β (fun w => G_DN w α γ) z) +
          (∑ α, ∑ γ, P α * P γ *
            (pderiv4 α (fun w => G_DN w γ β) z - pderiv4 γ (fun w => G_DN w α β) z)) :=
        sum4_quad_split1 P _ _ _
      rw [hsplit, hP_quad1 β, hP_quad2 β, add_zero]
    dsimp [kosz]
    calc ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, P α * Vm β * P γ *
          (pderiv4 α (fun w => G_DN w γ β) z +
            pderiv4 β (fun w => G_DN w α γ) z -
            pderiv4 γ (fun w => G_DN w α β) z)
        = ∑ β : Fin 4, Vm β * (∑ α : Fin 4, ∑ γ : Fin 4, P α * P γ *
            (pderiv4 α (fun w => G_DN w γ β) z +
              pderiv4 β (fun w => G_DN w α γ) z -
              pderiv4 γ (fun w => G_DN w α β) z)) :=
          sum4_triple_factor_mid P Vm _
      _ = 0 := by simp [hβ]
  have hkosz_midP : ∀ U : Fin 4 → ℝ, kosz U P P = 0 := by
    intro U
    have hα : ∀ α : Fin 4,
        ∑ β : Fin 4, ∑ γ : Fin 4, P β * P γ *
          (pderiv4 α (fun w => G_DN w γ β) z +
            pderiv4 β (fun w => G_DN w α γ) z -
            pderiv4 γ (fun w => G_DN w α β) z) = 0 := by
      intro α
      have hanti : ∑ β : Fin 4, ∑ γ : Fin 4, P β * P γ *
          (pderiv4 β (fun w => G_DN w α γ) z - pderiv4 γ (fun w => G_DN w α β) z) = 0 :=
        sum4_quad_anti_zero P (fun β γ => pderiv4 β (fun w => G_DN w α γ) z)
      have h1_sym : ∑ β : Fin 4, ∑ γ : Fin 4, P β * P γ * pderiv4 α (fun w => G_DN w γ β) z =
          ∑ γ : Fin 4, ∑ β : Fin 4, P γ * P β * pderiv4 α (fun w => G_DN w γ β) z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => by ring
      have hsplit : ∑ β : Fin 4, ∑ γ : Fin 4, P β * P γ *
            (pderiv4 α (fun w => G_DN w γ β) z +
              pderiv4 β (fun w => G_DN w α γ) z -
              pderiv4 γ (fun w => G_DN w α β) z) =
          (∑ β, ∑ γ, P β * P γ * pderiv4 α (fun w => G_DN w γ β) z) +
          (∑ β, ∑ γ, P β * P γ *
            (pderiv4 β (fun w => G_DN w α γ) z - pderiv4 γ (fun w => G_DN w α β) z)) :=
        sum4_quad_split2 P _ _ _
      rw [hsplit, h1_sym, hP_quad1 α, hanti, add_zero]
    dsimp [kosz]
    calc ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, U α * P β * P γ *
          (pderiv4 α (fun w => G_DN w γ β) z +
            pderiv4 β (fun w => G_DN w α γ) z -
            pderiv4 γ (fun w => G_DN w α β) z)
        = ∑ α : Fin 4, U α * (∑ β : Fin 4, ∑ γ : Fin 4, P β * P γ *
            (pderiv4 α (fun w => G_DN w γ β) z +
              pderiv4 β (fun w => G_DN w α γ) z -
              pderiv4 γ (fun w => G_DN w α β) z)) :=
          sum4_triple_factor_first U P _
      _ = 0 := by simp [hα]
  -- Screen basis vectors e_scr A = ![0, 0, 1, 0] / ![0, 0, 0, 1]
  let e_scr : Fin 2 → Fin 4 → ℝ := fun A α => if α = (if A = 0 then 2 else 3) then 1 else 0
  have hSA_decomp : ∀ (A : Fin 2) (α : Fin 4),
      dnScreenLift4 H Φ Φ_inv z A α = Z A * P α + e_scr A α := by
    intro A α; dsimp [dnScreenLift4, e_scr, Z, P]; ring
  have hkosz_eP_bound : ∀ A : Fin 2,
      |kosz (e_scr A) v_rem P| ≤ C_koszP * (1 + Real.sqrt q) := by
    intro A
    let α₀ : Fin 4 := if A = 0 then 2 else 3
    have hα₀_23 : α₀ = 2 ∨ α₀ = 3 := by fin_cases A <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hα₀_ne0 : α₀ ≠ 0 := by rcases hα₀_23 with h | h <;> rw [h] <;> decide
    have hkosz_eq : kosz (e_scr A) v_rem P =
        ∑ β ∈ ({1, 2, 3} : Finset (Fin 4)),
          v_rem β *
            ((∑ γ : Fin 4, P γ * pderiv4 α₀ (fun w => G_DN w γ β) z) +
              (∑ γ : Fin 4, P γ * pderiv4 β (fun w => G_DN w α₀ γ) z) -
              (∑ γ : Fin 4, P γ * pderiv4 γ (fun w => G_DN w α₀ β) z)) := by
      have hv0 : v_rem 0 = 0 := rfl
      have he_eq : ∀ α : Fin 4, e_scr A α = if α = α₀ then 1 else 0 := fun _ => rfl
      dsimp [kosz]
      rw [Finset.sum_eq_single α₀
        (fun α _ hne => Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun γ _ => by
          rw [he_eq α]; simp only [hne, ↓reduceIte]; ring)
        (fun h => absurd (Finset.mem_univ α₀) h)]
      rw [he_eq α₀]; simp only [↓reduceIte]
      have hset : ({1, 2, 3} : Finset (Fin 4)) = Finset.univ.erase 0 := by decide
      rw [hset, Finset.sum_erase_eq_sub (Finset.mem_univ 0)]
      rw [hv0, zero_mul, sub_zero]
      refine Finset.sum_congr rfl fun β _ => sum4_lin3_add_sub (v_rem β) P _ _ _
    rw [hkosz_eq]
    have hβ_bound : ∀ β ∈ ({1, 2, 3} : Finset (Fin 4)),
        |(∑ γ : Fin 4, P γ * pderiv4 α₀ (fun w => G_DN w γ β) z) +
          (∑ γ : Fin 4, P γ * pderiv4 β (fun w => G_DN w α₀ γ) z) -
          (∑ γ : Fin 4, P γ * pderiv4 γ (fun w => G_DN w α₀ β) z)| ≤
          12 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) := by
      intro β hβ
      have hβ_ne0 : β ≠ 0 := by intro h; subst h; simp at hβ
      have hs1 : |∑ γ : Fin 4, P γ * pderiv4 α₀ (fun w => G_DN w γ β) z| ≤
          4 * (1 + C_K) * M_G := by
        calc |∑ γ : Fin 4, P γ * pderiv4 α₀ (fun w => G_DN w γ β) z|
            ≤ ∑ γ : Fin 4, (1 + C_K) * M_G :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => by
                rw [abs_mul]
                exact mul_le_mul (hP_val γ) (hG_ang_MG α₀ hα₀_23 γ β)
                  (abs_nonneg _) (by positivity))
          _ = 4 * (1 + C_K) * M_G := by simp; ring
      have hs3 : |∑ γ : Fin 4, P γ * pderiv4 γ (fun w => G_DN w α₀ β) z| ≤
          4 * (1 + C_K) * M_G := by
        calc |∑ γ : Fin 4, P γ * pderiv4 γ (fun w => G_DN w α₀ β) z|
            ≤ ∑ γ : Fin 4, (1 + C_K) * M_G :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => by
                rw [abs_mul]
                have h1CK_nn : 0 ≤ 1 + C_K := by linarith only [hC_K_nn]
                by_cases h0 : γ = 0
                · subst h0; exact mul_le_mul (hP_val 0) (hG_0_MG α₀ β hα₀_ne0 hβ_ne0) (abs_nonneg _) h1CK_nn
                · by_cases h1 : γ = 1
                  · subst h1; have hp1 : P 1 = 0 := rfl
                    rw [hp1, abs_zero, zero_mul]; exact mul_nonneg h1CK_nn hM_G_nn
                  · have h23 : γ = 2 ∨ γ = 3 := by fin_cases γ <;> dsimp only at h0 h1 ⊢ <;> simp at h0 h1 ⊢
                    exact mul_le_mul (hP_val γ) (hG_ang_MG γ h23 α₀ β) (abs_nonneg _) h1CK_nn)
          _ = 4 * (1 + C_K) * M_G := by simp; ring
      have hs2 : |∑ γ : Fin 4, P γ * pderiv4 β (fun w => G_DN w α₀ γ) z| ≤
          4 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) := by
        by_cases hβ1 : β = 1
        · subst hβ1
          have hid := hG_d1 (e_scr A) P (by fin_cases A <;> simp [e_scr]) rfl
          have heq1 : ∑ γ : Fin 4, P γ * pderiv4 1 (fun w => G_DN w α₀ γ) z =
              ∑ α : Fin 4, ∑ γ : Fin 4, e_scr A α * P γ * pderiv4 1 (fun w => G_DN w α γ) z := by
            fin_cases A <;> simp [e_scr, α₀, Fin.sum_univ_four]
          rw [heq1, hid]
          have hP_scr : ∀ B : Fin 2, P (if B = 0 then 2 else 3) - H.b_shift z B * P 0 = 0 := by
            intro B; fin_cases B <;> simp [P, dnNullP4]
          have he0 : e_scr A 0 = 0 := by fin_cases A <;> simp [e_scr]
          have hP0 : P 0 = 1 := rfl
          simp_rw [hP_scr, he0, hP0]
          simp only [mul_zero, Finset.sum_const_zero, sub_zero, zero_sub, one_mul, abs_neg]
          have he_scr : ∀ C : Fin 2, |e_scr A (if C = 0 then 2 else 3)| ≤ 1 := by
            intro C; fin_cases A <;> fin_cases C <;> simp [e_scr]
          have hdb1 : ∀ B : Fin 2, |pderiv4 1 (fun q => H.b_shift q B) z| ≤ C_K := by
            intro B; simp only [Fin.sum_univ_two] at hdb_ang
            fin_cases B <;> dsimp <;>
              linarith [hdb_ang,
                abs_nonneg (pderiv4 1 (fun w => H.b_shift w 0) z),
                abs_nonneg (pderiv4 2 (fun w => H.b_shift w 0) z),
                abs_nonneg (pderiv4 3 (fun w => H.b_shift w 0) z),
                abs_nonneg (pderiv4 1 (fun w => H.b_shift w 1) z),
                abs_nonneg (pderiv4 2 (fun w => H.b_shift w 1) z),
                abs_nonneg (pderiv4 3 (fun w => H.b_shift w 1) z)]
          calc |∑ C : Fin 2, ∑ B : Fin 2,
                H.γ_ch z C B * e_scr A (if C = 0 then 2 else 3) *
                  pderiv4 1 (fun q => H.b_shift q B) z|
              ≤ ∑ C : Fin 2, ∑ B : Fin 2, (2 * γ_hi) * 1 * C_K :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => by
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul
                      (mul_le_mul (hγ_entry C B) (he_scr C) (abs_nonneg _) (by positivity))
                      (hdb1 B) (abs_nonneg _) (by positivity)))
            _ = 8 * γ_hi * C_K := by simp; ring
            _ ≤ 4 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) := by
                have h1 : 0 ≤ (1 + C_K) * M_G := mul_nonneg (by linarith only [hC_K_nn]) hM_G_nn
                have h2 : 0 ≤ C_K * (4 * γ_hi * C_K) := by positivity
                have h3 : 0 ≤ 4 * γ_hi * C_K := by positivity
                linarith only [h1, h2, h3]
        · have hβ_23 : β = 2 ∨ β = 3 := by fin_cases β <;> dsimp only at hβ hβ1 ⊢ <;> simp at hβ hβ1 ⊢
          calc |∑ γ : Fin 4, P γ * pderiv4 β (fun w => G_DN w α₀ γ) z|
              ≤ ∑ γ : Fin 4, (1 + C_K) * M_G :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => by
                  rw [abs_mul]
                  exact mul_le_mul (hP_val γ) (hG_ang_MG β hβ_23 α₀ γ)
                    (abs_nonneg _) (by positivity))
            _ = 4 * (1 + C_K) * M_G := by simp; ring
            _ ≤ 4 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) := by
                have h1 : 0 ≤ (1 + C_K) * (4 * γ_hi * C_K) := by positivity
                linarith only [h1]
      have htri := (abs_sub
        ((∑ γ, P γ * pderiv4 α₀ (fun w => G_DN w γ β) z) +
          (∑ γ, P γ * pderiv4 β (fun w => G_DN w α₀ γ) z))
        (∑ γ, P γ * pderiv4 γ (fun w => G_DN w α₀ β) z)).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hs1 hs2)) hs3)
      have h1 : 0 ≤ (1 + C_K) * (4 * γ_hi * C_K) := by positivity
      linarith only [htri, h1]
    calc |∑ β ∈ ({1, 2, 3} : Finset (Fin 4)),
          v_rem β *
            ((∑ γ : Fin 4, P γ * pderiv4 α₀ (fun w => G_DN w γ β) z) +
              (∑ γ : Fin 4, P γ * pderiv4 β (fun w => G_DN w α₀ γ) z) -
              (∑ γ : Fin 4, P γ * pderiv4 γ (fun w => G_DN w α₀ β) z))|
        ≤ ∑ β ∈ ({1, 2, 3} : Finset (Fin 4)),
            (c_vrem * (1 + Real.sqrt q)) * (12 * (1 + C_K) * (M_G + 4 * γ_hi * C_K)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β hβ => by
            rw [abs_mul]
            exact mul_le_mul (hv_rem_abs β) (hβ_bound β hβ) (abs_nonneg _)
              (mul_nonneg hc_vrem_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q))))
      _ = C_koszP * (1 + Real.sqrt q) := by
          have hcard : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; dsimp [C_koszP]; ring
  have hkosz_SAP : ∀ A : Fin 2,
      kosz (dnScreenLift4 H Φ Φ_inv z A) (dnVel4 Φ Φ_inv z) P = kosz (e_scr A) v_rem P := by
    intro A
    have hbilin : kosz (dnScreenLift4 H Φ Φ_inv z A) (dnVel4 Φ Φ_inv z) P =
        Z A * kosz P (fun β => dnVel4 Φ Φ_inv z 0 * P β + v_rem β) P +
          dnVel4 Φ Φ_inv z 0 * kosz (e_scr A) P P +
          kosz (e_scr A) v_rem P := by
      dsimp [kosz]
      simp_rw [hSA_decomp A]
      conv_lhs =>
        arg 2; ext α; arg 2; ext β
        rw [hv_decomp β]
      exact sum4_triple_bilin12 (Z A) (dnVel4 Φ Φ_inv z 0) P (e_scr A) v_rem _
    rw [hbilin, hkosz_PP, hkosz_midP]; ring
  have hkosz_pull : ∀ (X Y : Fin 4 → ℝ),
      2 * (∑ α : Fin 4, ∑ γ : Fin 4,
            dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α γ * Y γ) +
        kosz X (dnVel4 Φ Φ_inv z) Y =
      ∑ μ : Fin 4, ∑ ν : Fin 4, pullV X μ * pullV Y ν *
        (pderiv4 μ (fun q => g_chart q 0 ν) y +
          pderiv4 0 (fun q => g_chart q μ ν) y -
          pderiv4 ν (fun q => g_chart q μ 0) y) := by
    intro X Y
    have hk := koszul_pullback_identity4 hU_open H.c_ch.open_target hΦ_c2
      (fun q hq => hΦ_targ ⟨q, hq, rfl⟩) hG_c1 hG_sym hpull_metric hyU
      (pullV X) (pullV Y)
    dsimp only at hk
    have ht1 : (∑ α : Fin 4, ∑ γ : Fin 4,
          (∑ μ : Fin 4, pullV X μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) *
            G_DN (Φ y) α γ * (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * pullV Y ν)) =
        ∑ α : Fin 4, ∑ γ : Fin 4,
          dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α γ * Y γ :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => by
        rw [hpull_dir_vel X α, hpush_pullV Y γ]
    have ht2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * pullV X μ) *
            pderiv4 0 (fun q => Φ q β) y *
            (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * pullV Y ν) *
            (pderiv4 α (fun w => G_DN w γ β) (Φ y) +
              pderiv4 β (fun w => G_DN w α γ) (Φ y) -
              pderiv4 γ (fun w => G_DN w α β) (Φ y))) =
        kosz X (dnVel4 Φ Φ_inv z) Y :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun γ _ => by
          rw [hpush_pullV X α, ← hv_eq β, hpush_pullV Y γ]
    rw [← ht1, ← ht2]
    exact hk
  -- 1. Bound on dirDeriv4 S_A b_T
  have hdbt_SA : ∀ A : Fin 2,
      |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (dnLapseBT4 H Φ Φ_inv) z| ≤
        C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
    intro A
    let SA := dnScreenLift4 H Φ Φ_inv z A
    have hkosz_id := hkosz_pull SA P
    have hGP : ∀ α : Fin 4, ∑ γ : Fin 4, G_DN z α γ * P γ =
        if α = 1 then -2 * (H.Ω_ch z) ^ 2 else 0 := by
      intro α; (fin_cases α <;>
        simp [G_DN, P, dnNullP4, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two]);
        all_goals ring
    have hfirst : 2 * (∑ α : Fin 4, ∑ γ : Fin 4,
          dirDeriv4 SA (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α γ * P γ) =
        -2 * dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z +
          4 * (dirDeriv4 SA H.Ω_ch z / H.Ω_ch z) * b_T := by
      have h1 : ∑ α : Fin 4, ∑ γ : Fin 4,
            dirDeriv4 SA (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α γ * P γ =
          -2 * (H.Ω_ch z) ^ 2 * dirDeriv4 SA (fun w => dnVel4 Φ Φ_inv w 1) z := by
        calc ∑ α : Fin 4, ∑ γ : Fin 4,
              dirDeriv4 SA (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α γ * P γ
            = ∑ α : Fin 4, dirDeriv4 SA (fun w => dnVel4 Φ Φ_inv w α) z *
                (∑ γ : Fin 4, G_DN z α γ * P γ) :=
              sum4_factor_left _ (G_DN z) P
          _ = -2 * (H.Ω_ch z) ^ 2 * dirDeriv4 SA (fun w => dnVel4 Φ Φ_inv w 1) z := by
              rw [Finset.sum_eq_single 1
                (fun α _ hne => by rw [hGP α]; simp [hne])
                (fun h => absurd (Finset.mem_univ _) h), hGP 1]
              simp only [↓reduceIte]
              ring
      have h2 : dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z =
          4 * H.Ω_ch z * dirDeriv4 SA H.Ω_ch z * dnVel4 Φ Φ_inv z 1 +
            2 * (H.Ω_ch z) ^ 2 * dirDeriv4 SA (fun w => dnVel4 Φ Φ_inv w 1) z := by
        unfold dnLapseBT4
        have hsq_eq : (fun w => 2 * (H.Ω_ch w) ^ 2 * dnVel4 Φ Φ_inv w 1) =
            fun w => (2 * (H.Ω_ch w * H.Ω_ch w)) * dnVel4 Φ Φ_inv w 1 := by ext w; ring
        rw [hsq_eq, dirDeriv4_mul SA ((hΩ_d.fun_mul hΩ_d).const_mul 2) (hv_d 1),
          dirDeriv4_const_mul SA (hΩ_d.fun_mul hΩ_d) 2, dirDeriv4_mul SA hΩ_d hΩ_d]
        ring
      have hbT_d' : b_T = 2 * (H.Ω_ch z) ^ 2 * dnVel4 Φ Φ_inv z 1 := rfl
      rw [h1, h2, hbT_d']
      field_simp [hΩ_pos.ne']
      ring
    rw [hfirst, hkosz_SAP A] at hkosz_id
    have hdΩ_SA : |dirDeriv4 SA H.Ω_ch z| ≤ (1 + c_Z * Real.sqrt q) * (1 + C_K) * C_K := by
      have hsplit : dirDeriv4 SA H.Ω_ch z =
          pderiv4 (if A = 0 then 2 else 3) H.Ω_ch z +
            Z A * (pderiv4 0 H.Ω_ch z + H.b_shift z 0 * pderiv4 2 H.Ω_ch z +
              H.b_shift z 1 * pderiv4 3 H.Ω_ch z) := by
        unfold dirDeriv4
        dsimp only [SA]
        fin_cases A <;> simp [dnScreenLift4, dnNullP4, Fin.sum_univ_four] <;> ring
      rw [hsplit]
      have hd_e : |pderiv4 (if A = 0 then 2 else 3) H.Ω_ch z| ≤ C_K := by
        fin_cases A <;> dsimp <;>
          linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z),
            abs_nonneg (pderiv4 2 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
      have hd_P : |pderiv4 0 H.Ω_ch z + H.b_shift z 0 * pderiv4 2 H.Ω_ch z +
          H.b_shift z 1 * pderiv4 3 H.Ω_ch z| ≤ (1 + C_K) * C_K := by
        have h0 : |pderiv4 0 H.Ω_ch z| ≤ C_K := by
          linarith [hdΩ_ang, abs_nonneg (pderiv4 2 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
        have h2 : |pderiv4 2 H.Ω_ch z| ≤ C_K := by
          linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
        have h3 : |pderiv4 3 H.Ω_ch z| ≤ C_K := by
          linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 2 H.Ω_ch z)]
        have hb02 : |H.b_shift z 0 * pderiv4 2 H.Ω_ch z| ≤ |H.b_shift z 0| * C_K := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        have hb13 : |H.b_shift z 1 * pderiv4 3 H.Ω_ch z| ≤ |H.b_shift z 1| * C_K := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        have htri := (abs_add_le
          (pderiv4 0 H.Ω_ch z + H.b_shift z 0 * pderiv4 2 H.Ω_ch z)
          (H.b_shift z 1 * pderiv4 3 H.Ω_ch z)).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add h0 hb02)) hb13)
        have hmul_b := mul_le_mul_of_nonneg_right hb_b hC_K_nn
        linarith only [htri, hmul_b]
      have hZA_P : |Z A * (pderiv4 0 H.Ω_ch z + H.b_shift z 0 * pderiv4 2 H.Ω_ch z +
          H.b_shift z 1 * pderiv4 3 H.Ω_ch z)| ≤
          (c_Z * Real.sqrt q) * ((1 + C_K) * C_K) := by
        rw [abs_mul]
        exact mul_le_mul (hZ_abs A) hd_P (abs_nonneg _) (mul_nonneg hc_Z_nn (Real.sqrt_nonneg q))
      have htri := (abs_add_le _ _).trans (add_le_add hd_e hZA_P)
      have hck2 : 0 ≤ C_K * C_K := mul_self_nonneg C_K
      linarith only [htri, hck2]
    have hΩ_term : |4 * (dirDeriv4 SA H.Ω_ch z / H.Ω_ch z) * b_T| ≤
        (8 * bT_hi * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (1 + Real.sqrt q) := by
      rw [abs_mul, abs_mul, abs_div, show |(4 : ℝ)| = 4 by norm_num,
        abs_of_pos hΩ_pos, abs_of_pos hbT_pos]
      have hdiv : |dirDeriv4 SA H.Ω_ch z| / H.Ω_ch z ≤
          ((1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (1 + Real.sqrt q) := by
        have h1 : |dirDeriv4 SA H.Ω_ch z| ≤
            ((1 + c_Z) * (1 + C_K) * C_K) * (1 + Real.sqrt q) :=
          hdΩ_SA.trans (by
            have hdiff : ((1 + c_Z) * (1 + C_K) * C_K) * (1 + Real.sqrt q) -
                (1 + c_Z * Real.sqrt q) * (1 + C_K) * C_K =
                (c_Z + Real.sqrt q) * ((1 + C_K) * C_K) := by ring
            have hnn : 0 ≤ (c_Z + Real.sqrt q) * ((1 + C_K) * C_K) :=
              mul_nonneg (add_nonneg hc_Z_nn (Real.sqrt_nonneg q)) (by positivity)
            linarith only [hdiff, hnn])
        calc |dirDeriv4 SA H.Ω_ch z| / H.Ω_ch z
            ≤ |dirDeriv4 SA H.Ω_ch z| / Ω_lo :=
              div_le_div_of_nonneg_left (abs_nonneg _) hΩ_lo_pos hΩ_lo
          _ ≤ (((1 + c_Z) * (1 + C_K) * C_K) * (1 + Real.sqrt q)) / Ω_lo :=
              div_le_div_of_nonneg_right h1 hΩ_lo_pos.le
          _ = ((1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (1 + Real.sqrt q) := by ring
      calc 4 * (|dirDeriv4 SA H.Ω_ch z| / H.Ω_ch z) * b_T
          ≤ 4 * (((1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (1 + Real.sqrt q)) * (2 * bT_hi) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hbT_hi2
              hbT_pos.le (mul_nonneg zero_le_four (mul_nonneg
                (div_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one hc_Z_nn)
                  (add_nonneg zero_le_one hC_K_nn)) hC_K_nn) hΩ_lo_pos.le)
                (add_nonneg zero_le_one (Real.sqrt_nonneg q))))
        _ = (8 * bT_hi * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (1 + Real.sqrt q) := by ring
    have hrhs := hrhs_bound (pullV SA) (pullV P) hB_u_nn hB_wP_nn (huA_abs A) hwP_abs
    have h2dbt : 2 * dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z =
        4 * (dirDeriv4 SA H.Ω_ch z / H.Ω_ch z) * b_T + kosz (e_scr A) v_rem P -
          (∑ μ : Fin 4, ∑ ν : Fin 4, pullV SA μ * pullV P ν *
            (pderiv4 μ (fun q => g_chart q 0 ν) y +
              pderiv4 0 (fun q => g_chart q μ ν) y -
              pderiv4 ν (fun q => g_chart q μ 0) y)) := by
      linarith only [hkosz_id]
    have h2_abs : 2 * |dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z| ≤
        C_dbt * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
      have hl : 2 * |dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z| =
          |2 * dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z| := by
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      rw [hl, h2dbt]
      have htri := (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hΩ_term (hkosz_eP_bound A))) hrhs)
      have hdg_nn := chartMetricDerivSumPub4_nonneg g_chart y
      have hsq_nn := Real.sqrt_nonneg q
      dsimp [C_dbt]
      have hK_nn : 0 ≤ C_koszP + 8 * bT_hi * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo :=
        add_nonneg hC_koszP_nn (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (by linarith only [hc_Z_nn])) (by linarith only [hC_K_nn])) hC_K_nn) hΩ_lo_pos.le)
      have hBuwP_nn : 0 ≤ 3 * B_u * B_wP := mul_nonneg (mul_nonneg (by norm_num) hB_u_nn) hB_wP_nn
      have hm1 : 0 ≤ (C_koszP + 8 * bT_hi * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo) *
          chartMetricDerivSumPub4 g_chart y := mul_nonneg hK_nn hdg_nn
      have hm2 : 0 ≤ (3 * B_u * B_wP) * (1 + Real.sqrt q) :=
        mul_nonneg hBuwP_nn (by linarith only [hsq_nn])
      linarith only [htri, hm1, hm2]
    have hCdbt_le : C_dbt ≤ C_vel := by
      dsimp [C_vel]; linarith only [hc_Z_nn, hc_uZ_nn, hB_u_nn, hc_q0_nn, hC_dZP_nn, hC_dZS_nn]
    have h1_nn : 0 ≤ 1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y := by
      linarith [Real.sqrt_nonneg q, chartMetricDerivSumPub4_nonneg g_chart y]
    have hvel_mul := mul_le_mul_of_nonneg_right hCdbt_le h1_nn
    linarith only [h2_abs, hvel_mul, abs_nonneg (dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z)]
  -- Bilinear bracket T_D(U, V) for D ∈ Fin 2
  let idxScr : Fin 2 → Fin 4 := fun D => if D = 0 then 2 else 3
  let T_br : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun D U Vm =>
    ∑ σ : Fin 4, ∑ α : Fin 4, U σ * Vm α *
      (pderiv4 σ (fun w => G_DN w α (idxScr D)) z -
        pderiv4 α (fun w => G_DN w σ (idxScr D)) z +
        pderiv4 (idxScr D) (fun w => G_DN w σ α) z)
  have hT_PP : ∀ D : Fin 2, T_br D P P = 0 := by
    intro D
    have hsplit : T_br D P P =
        (∑ σ : Fin 4, ∑ α : Fin 4, P σ * P α *
          (pderiv4 σ (fun w => G_DN w α (idxScr D)) z -
            pderiv4 α (fun w => G_DN w σ (idxScr D)) z)) +
        (∑ σ : Fin 4, ∑ α : Fin 4, P σ * P α *
          pderiv4 (idxScr D) (fun w => G_DN w σ α) z) :=
      sum4_quad_split3 P _ _ _
    have hanti : ∑ σ : Fin 4, ∑ α : Fin 4, P σ * P α *
        (pderiv4 σ (fun w => G_DN w α (idxScr D)) z -
          pderiv4 α (fun w => G_DN w σ (idxScr D)) z) = 0 :=
      sum4_quad_anti_zero P (fun σ α => pderiv4 σ (fun w => G_DN w α (idxScr D)) z)
    rw [hsplit, hanti, hP_quad1 (idxScr D), add_zero]
  have hT_Pv_bound : ∀ D : Fin 2, |T_br D P v_rem| ≤ C_TPv * (1 + Real.sqrt q) := by
    intro D
    have hD_23 : idxScr D = 2 ∨ idxScr D = 3 := by
      fin_cases D <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hD_ne0 : idxScr D ≠ 0 := by rcases hD_23 with h | h <;> rw [h] <;> decide
    have hv0 : v_rem 0 = 0 := rfl
    have heq : T_br D P v_rem =
        ∑ α ∈ ({1, 2, 3} : Finset (Fin 4)),
          v_rem α *
            ((∑ σ : Fin 4, P σ * pderiv4 σ (fun w => G_DN w α (idxScr D)) z) -
              (∑ σ : Fin 4, P σ * pderiv4 α (fun w => G_DN w σ (idxScr D)) z) +
              (∑ σ : Fin 4, P σ * pderiv4 (idxScr D) (fun w => G_DN w σ α) z)) := by
      dsimp [T_br]
      rw [Finset.sum_comm]
      have hset : ({1, 2, 3} : Finset (Fin 4)) = Finset.univ.erase 0 := by decide
      rw [hset, Finset.sum_erase_eq_sub (Finset.mem_univ 0), hv0, zero_mul, sub_zero]
      refine Finset.sum_congr rfl fun α _ => sum4_lin3_sub_add (v_rem α) P _ _ _
    rw [heq]
    have hα_b : ∀ α ∈ ({1, 2, 3} : Finset (Fin 4)),
        |(∑ σ : Fin 4, P σ * pderiv4 σ (fun w => G_DN w α (idxScr D)) z) -
          (∑ σ : Fin 4, P σ * pderiv4 α (fun w => G_DN w σ (idxScr D)) z) +
          (∑ σ : Fin 4, P σ * pderiv4 (idxScr D) (fun w => G_DN w σ α) z)| ≤
          12 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) := by
      intro α hα
      have hα_ne0 : α ≠ 0 := by intro h; subst h; simp at hα
      have s1 : |∑ σ : Fin 4, P σ * pderiv4 σ (fun w => G_DN w α (idxScr D)) z| ≤
          4 * (1 + C_K) * M_G := by
        calc |∑ σ : Fin 4, P σ * pderiv4 σ (fun w => G_DN w α (idxScr D)) z|
            ≤ ∑ σ : Fin 4, (1 + C_K) * M_G :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => by
                rw [abs_mul]
                have h1CK_nn : 0 ≤ 1 + C_K := by linarith only [hC_K_nn]
                by_cases h0 : σ = 0
                · subst h0; exact mul_le_mul (hP_val 0) (hG_0_MG α (idxScr D) hα_ne0 hD_ne0) (abs_nonneg _) h1CK_nn
                · by_cases h1 : σ = 1
                  · subst h1; have hp1 : P 1 = 0 := rfl
                    rw [hp1, abs_zero, zero_mul]; exact mul_nonneg h1CK_nn hM_G_nn
                  · have h23 : σ = 2 ∨ σ = 3 := by fin_cases σ <;> dsimp only at h0 h1 ⊢ <;> simp at h0 h1 ⊢
                    exact mul_le_mul (hP_val σ) (hG_ang_MG σ h23 α (idxScr D)) (abs_nonneg _) h1CK_nn)
          _ = 4 * (1 + C_K) * M_G := by simp; ring
      have s3 : |∑ σ : Fin 4, P σ * pderiv4 (idxScr D) (fun w => G_DN w σ α) z| ≤
          4 * (1 + C_K) * M_G := by
        calc |∑ σ : Fin 4, P σ * pderiv4 (idxScr D) (fun w => G_DN w σ α) z|
            ≤ ∑ σ : Fin 4, (1 + C_K) * M_G :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => by
                rw [abs_mul]
                exact mul_le_mul (hP_val σ) (hG_ang_MG (idxScr D) hD_23 σ α)
                  (abs_nonneg _) (by positivity))
          _ = 4 * (1 + C_K) * M_G := by simp; ring
      have s2 : |∑ σ : Fin 4, P σ * pderiv4 α (fun w => G_DN w σ (idxScr D)) z| ≤
          4 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) := by
        by_cases hα1 : α = 1
        · subst hα1
          have hid := hG_d1 P (e_scr D) rfl (by fin_cases D <;> simp [e_scr])
          have heq1 : ∑ σ : Fin 4, P σ * pderiv4 1 (fun w => G_DN w σ (idxScr D)) z =
              ∑ σ : Fin 4, ∑ γ : Fin 4, P σ * e_scr D γ * pderiv4 1 (fun w => G_DN w σ γ) z := by
            fin_cases D <;> simp [e_scr, idxScr, Fin.sum_univ_four]
          rw [heq1, hid]
          have hP_scr : ∀ B : Fin 2, P (if B = 0 then 2 else 3) - H.b_shift z B * P 0 = 0 := by
            intro B; fin_cases B <;> simp [P, dnNullP4]
          have he0 : e_scr D 0 = 0 := by fin_cases D <;> simp [e_scr]
          have hP0 : P 0 = 1 := rfl
          simp_rw [hP_scr, he0, hP0]
          simp only [mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, zero_sub, one_mul, abs_neg]
          have he_scr : ∀ B : Fin 2, |e_scr D (if B = 0 then 2 else 3)| ≤ 1 := by
            intro B; fin_cases D <;> fin_cases B <;> simp [e_scr]
          have hdb1 : ∀ A' : Fin 2, |pderiv4 1 (fun q => H.b_shift q A') z| ≤ C_K := by
            intro A'; simp only [Fin.sum_univ_two] at hdb_ang
            fin_cases A' <;> dsimp <;>
              linarith [hdb_ang,
                abs_nonneg (pderiv4 1 (fun w => H.b_shift w 0) z),
                abs_nonneg (pderiv4 2 (fun w => H.b_shift w 0) z),
                abs_nonneg (pderiv4 3 (fun w => H.b_shift w 0) z),
                abs_nonneg (pderiv4 1 (fun w => H.b_shift w 1) z),
                abs_nonneg (pderiv4 2 (fun w => H.b_shift w 1) z),
                abs_nonneg (pderiv4 3 (fun w => H.b_shift w 1) z)]
          calc |∑ A' : Fin 2, ∑ B : Fin 2,
                H.γ_ch z A' B * pderiv4 1 (fun q => H.b_shift q A') z *
                  e_scr D (if B = 0 then 2 else 3)|
              ≤ ∑ A' : Fin 2, ∑ B : Fin 2, (2 * γ_hi) * C_K * 1 :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A' _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => by
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul
                      (mul_le_mul (hγ_entry A' B) (hdb1 A') (abs_nonneg _) (by positivity))
                      (he_scr B) (abs_nonneg _) (by positivity)))
            _ = 8 * γ_hi * C_K := by simp; ring
            _ ≤ 4 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) := by
                have h1 : 0 ≤ (1 + C_K) * M_G := mul_nonneg (by linarith only [hC_K_nn]) hM_G_nn
                have h2 : 0 ≤ C_K * (4 * γ_hi * C_K) := by positivity
                have h3 : 0 ≤ 4 * γ_hi * C_K := by positivity
                linarith only [h1, h2, h3]
        · have hα_23 : α = 2 ∨ α = 3 := by fin_cases α <;> dsimp only at hα hα1 ⊢ <;> simp at hα hα1 ⊢
          calc |∑ σ : Fin 4, P σ * pderiv4 α (fun w => G_DN w σ (idxScr D)) z|
              ≤ ∑ σ : Fin 4, (1 + C_K) * M_G :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => by
                  rw [abs_mul]
                  exact mul_le_mul (hP_val σ) (hG_ang_MG α hα_23 σ (idxScr D))
                    (abs_nonneg _) (by positivity))
            _ = 4 * (1 + C_K) * M_G := by simp; ring
            _ ≤ 4 * (1 + C_K) * (M_G + 4 * γ_hi * C_K) := by
                have h1 : 0 ≤ (1 + C_K) * (4 * γ_hi * C_K) := by positivity
                linarith only [h1]
      have htri := (abs_add_le
        ((∑ σ, P σ * pderiv4 σ (fun w => G_DN w α (idxScr D)) z) -
          (∑ σ, P σ * pderiv4 α (fun w => G_DN w σ (idxScr D)) z))
        (∑ σ, P σ * pderiv4 (idxScr D) (fun w => G_DN w σ α) z)).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add s1 s2)) s3)
      have h1 : 0 ≤ (1 + C_K) * (4 * γ_hi * C_K) := by positivity
      linarith only [htri, h1]
    calc |∑ α ∈ ({1, 2, 3} : Finset (Fin 4)),
          v_rem α *
            ((∑ σ : Fin 4, P σ * pderiv4 σ (fun w => G_DN w α (idxScr D)) z) -
              (∑ σ : Fin 4, P σ * pderiv4 α (fun w => G_DN w σ (idxScr D)) z) +
              (∑ σ : Fin 4, P σ * pderiv4 (idxScr D) (fun w => G_DN w σ α) z))|
        ≤ ∑ α ∈ ({1, 2, 3} : Finset (Fin 4)),
            (c_vrem * (1 + Real.sqrt q)) * (12 * (1 + C_K) * (M_G + 4 * γ_hi * C_K)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => by
            rw [abs_mul]
            exact mul_le_mul (hv_rem_abs α) (hα_b α hα) (abs_nonneg _)
              (mul_nonneg hc_vrem_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q))))
      _ = C_TPv * (1 + Real.sqrt q) := by
          have hcard : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; dsimp [C_TPv]; ring
  have hT_eP_bound : ∀ A D : Fin 2, |T_br D (e_scr A) P| ≤ C_TeP := by
    intro A D
    have hA_23 : idxScr A = 2 ∨ idxScr A = 3 := by
      fin_cases A <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hD_23 : idxScr D = 2 ∨ idxScr D = 3 := by
      fin_cases D <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hA_ne0 : idxScr A ≠ 0 := by rcases hA_23 with h | h <;> rw [h] <;> decide
    have hD_ne0 : idxScr D ≠ 0 := by rcases hD_23 with h | h <;> rw [h] <;> decide
    have heq : T_br D (e_scr A) P =
        ∑ α : Fin 4, P α *
          (pderiv4 (idxScr A) (fun w => G_DN w α (idxScr D)) z -
            pderiv4 α (fun w => G_DN w (idxScr A) (idxScr D)) z +
            pderiv4 (idxScr D) (fun w => G_DN w (idxScr A) α) z) := by
      have heA : ∀ σ : Fin 4, e_scr A σ = if σ = idxScr A then 1 else 0 := fun _ => rfl
      dsimp [T_br]
      rw [Finset.sum_eq_single (idxScr A)
        (fun σ _ hne => Finset.sum_eq_zero fun α _ => by
          rw [heA σ]; simp only [hne, ↓reduceIte, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [heA (idxScr A)]; simp only [↓reduceIte, one_mul]
    rw [heq]
    calc |∑ α : Fin 4, P α *
          (pderiv4 (idxScr A) (fun w => G_DN w α (idxScr D)) z -
            pderiv4 α (fun w => G_DN w (idxScr A) (idxScr D)) z +
            pderiv4 (idxScr D) (fun w => G_DN w (idxScr A) α) z)|
        ≤ ∑ α : Fin 4, (1 + C_K) * (3 * M_G) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => by
            have h1 := hG_ang_MG (idxScr A) hA_23 α (idxScr D)
            have h3 := hG_ang_MG (idxScr D) hD_23 (idxScr A) α
            have h1CK_nn : 0 ≤ 1 + C_K := by linarith only [hC_K_nn]
            by_cases hα1 : α = 1
            · subst hα1
              have hp1 : P 1 = 0 := rfl
              rw [hp1, zero_mul, abs_zero]
              exact mul_nonneg h1CK_nn (by linarith only [hM_G_nn])
            · rw [abs_mul]
              have h2 : |pderiv4 α (fun w => G_DN w (idxScr A) (idxScr D)) z| ≤ M_G := by
                by_cases hα0 : α = 0
                · subst hα0; exact hG_0_MG (idxScr A) (idxScr D) hA_ne0 hD_ne0
                · have h23 : α = 2 ∨ α = 3 := by fin_cases α <;> dsimp only at hα0 hα1 ⊢ <;> simp at hα0 hα1 ⊢
                  exact hG_ang_MG α h23 (idxScr A) (idxScr D)
              have htri := (abs_add_le _ _).trans
                (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
              exact mul_le_mul (hP_val α) (by linarith only [htri]) (abs_nonneg _) h1CK_nn)
      _ = 12 * (1 + C_K) * M_G := by simp; ring
      _ ≤ C_TeP := by
          dsimp [C_TeP]
          have h1 : 0 ≤ (1 + C_K) * M_G := mul_nonneg (by linarith only [hC_K_nn]) hM_G_nn
          linarith only [h1]
  have hT_ev_bound : ∀ A D : Fin 2,
      |T_br D (e_scr A) v_rem + 2 * b_T * dnShearC4 H z A D| ≤
        C_Tev * (1 + Real.sqrt q) := by
    intro A D
    have hA_23 : idxScr A = 2 ∨ idxScr A = 3 := by
      fin_cases A <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hD_23 : idxScr D = 2 ∨ idxScr D = 3 := by
      fin_cases D <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hv0 : v_rem 0 = 0 := rfl
    have hd1_G : pderiv4 1 (fun w => G_DN w (idxScr A) (idxScr D)) z =
        pderiv4 1 (fun w => H.γ_ch w A D) z := by
      have heq_G : (fun w => G_DN w (idxScr A) (idxScr D)) = fun w => H.γ_ch w A D := by
        ext w; fin_cases A <;> fin_cases D <;>
          simp [G_DN, idxScr, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq_G]
    have hv1_shear : v_rem 1 * pderiv4 1 (fun w => G_DN w (idxScr A) (idxScr D)) z =
        2 * b_T * dnShearC4 H z A D := by
      rw [hd1_G]
      dsimp [v_rem, b_T, dnLapseBT4, dnShearC4]
      field_simp [hΩ_pos.ne']
      ring
    have heq : T_br D (e_scr A) v_rem + 2 * b_T * dnShearC4 H z A D =
        v_rem 1 * (pderiv4 (idxScr A) (fun w => G_DN w 1 (idxScr D)) z +
          pderiv4 (idxScr D) (fun w => G_DN w (idxScr A) 1) z) +
        v_rem 2 * (pderiv4 (idxScr A) (fun w => G_DN w 2 (idxScr D)) z -
          pderiv4 2 (fun w => G_DN w (idxScr A) (idxScr D)) z +
          pderiv4 (idxScr D) (fun w => G_DN w (idxScr A) 2) z) +
        v_rem 3 * (pderiv4 (idxScr A) (fun w => G_DN w 3 (idxScr D)) z -
          pderiv4 3 (fun w => G_DN w (idxScr A) (idxScr D)) z +
          pderiv4 (idxScr D) (fun w => G_DN w (idxScr A) 3) z) := by
      rw [← hv1_shear]
      have heA : ∀ σ : Fin 4, e_scr A σ = if σ = idxScr A then 1 else 0 := fun _ => rfl
      dsimp [T_br]
      rw [Finset.sum_eq_single (idxScr A)
        (fun σ _ hne => Finset.sum_eq_zero fun α _ => by
          rw [heA σ]; simp only [hne, ↓reduceIte, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [heA (idxScr A)]; simp only [↓reduceIte, one_mul]
      rw [Fin.sum_univ_four]
      simp only [hv0, zero_mul, zero_add]
      ring
    rw [heq]
    have b1 : |v_rem 1 * (pderiv4 (idxScr A) (fun w => G_DN w 1 (idxScr D)) z +
        pderiv4 (idxScr D) (fun w => G_DN w (idxScr A) 1) z)| ≤
        (c_vrem * (1 + Real.sqrt q)) * (2 * M_G) := by
      rw [abs_mul]
      exact mul_le_mul (hv_rem_abs 1)
        ((abs_add_le _ _).trans
          ((add_le_add (hG_ang_MG (idxScr A) hA_23 1 (idxScr D))
            (hG_ang_MG (idxScr D) hD_23 (idxScr A) 1)).trans_eq (by ring)))
        (abs_nonneg _) (mul_nonneg hc_vrem_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q)))
    have b2 : |v_rem 2 * (pderiv4 (idxScr A) (fun w => G_DN w 2 (idxScr D)) z -
        pderiv4 2 (fun w => G_DN w (idxScr A) (idxScr D)) z +
        pderiv4 (idxScr D) (fun w => G_DN w (idxScr A) 2) z)| ≤
        (c_vrem * (1 + Real.sqrt q)) * (3 * M_G) := by
      rw [abs_mul]
      exact mul_le_mul (hv_rem_abs 2)
        ((abs_add_le _ _).trans
          ((add_le_add ((abs_sub _ _).trans (add_le_add
            (hG_ang_MG (idxScr A) hA_23 2 (idxScr D))
            (hG_ang_MG 2 (Or.inl rfl) (idxScr A) (idxScr D))))
            (hG_ang_MG (idxScr D) hD_23 (idxScr A) 2)).trans_eq (by ring)))
        (abs_nonneg _) (mul_nonneg hc_vrem_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q)))
    have b3 : |v_rem 3 * (pderiv4 (idxScr A) (fun w => G_DN w 3 (idxScr D)) z -
        pderiv4 3 (fun w => G_DN w (idxScr A) (idxScr D)) z +
        pderiv4 (idxScr D) (fun w => G_DN w (idxScr A) 3) z)| ≤
        (c_vrem * (1 + Real.sqrt q)) * (3 * M_G) := by
      rw [abs_mul]
      exact mul_le_mul (hv_rem_abs 3)
        ((abs_add_le _ _).trans
          ((add_le_add ((abs_sub _ _).trans (add_le_add
            (hG_ang_MG (idxScr A) hA_23 3 (idxScr D))
            (hG_ang_MG 3 (Or.inr rfl) (idxScr A) (idxScr D))))
            (hG_ang_MG (idxScr D) hD_23 (idxScr A) 3)).trans_eq (by ring)))
        (abs_nonneg _) (mul_nonneg hc_vrem_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q)))
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)
    have h1 : 0 ≤ M_G * (c_vrem * (1 + Real.sqrt q)) :=
      mul_nonneg hM_G_nn (mul_nonneg hc_vrem_nn (by linarith [Real.sqrt_nonneg q]))
    dsimp [C_Tev]
    linarith only [htri, h1]
  -- Master identity for 2 * b_T * dirDeriv4 X (dnBoostZ4 · D) z for any X : Fin 4 → ℝ
  have hdZ_master : ∀ (X : Fin 4 → ℝ) (D : Fin 2),
      2 * b_T * dirDeriv4 X (fun w => dnBoostZ4 H Φ Φ_inv w D) z =
        (∑ μ : Fin 4, ∑ ν : Fin 4, pullV X μ * pullV (dnScreenLift4 H Φ Φ_inv z D) ν *
          (pderiv4 μ (fun q => g_chart q 0 ν) y +
            pderiv4 0 (fun q => g_chart q μ ν) y -
            pderiv4 ν (fun q => g_chart q μ 0) y)) +
        T_br D X (dnVel4 Φ Φ_inv z) -
        Z D * kosz X (dnVel4 Φ Φ_inv z) P -
        4 * Z D * (dirDeriv4 X H.Ω_ch z / H.Ω_ch z) * b_T := by
    intro X D
    let SD := dnScreenLift4 H Φ Φ_inv z D
    have hkosz_SD := hkosz_pull X SD

    have hwD_ev : (fun w => dnCovW4 H Φ Φ_inv w D) =ᶠ[𝓝 z]
        fun w => ∑ α : Fin 4, dnVel4 Φ Φ_inv w α * G_DN w α (idxScr D) := by
      filter_upwards [H.c_ch.open_target.mem_nhds hz_t] with w hw
      have h10w : H.γ_ch w 1 0 = H.γ_ch w 0 1 := by
        simpa using congrArg (fun M => M 0 1) (H.hγ_symm w hw)
      fin_cases D <;>
        simp [dnCovW4, G_DN, idxScr, oneSidedDoubleNullMetricMat4,
          Fin.sum_univ_four, Fin.sum_univ_two, h10w] <;> ring
    have hwD_d : DifferentiableAt ℝ (fun w => dnCovW4 H Φ Φ_inv w D) z :=
      (DifferentiableAt.fun_sum fun α _ => (hv_d α).fun_mul (hG_d α (idxScr D))).congr_of_eventuallyEq
        hwD_ev
    have hdwD : dirDeriv4 X (fun w => dnCovW4 H Φ Φ_inv w D) z =
        (∑ α : Fin 4, dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α (idxScr D)) +
        (∑ α : Fin 4, dnVel4 Φ Φ_inv z α * dirDeriv4 X (fun w => G_DN w α (idxScr D)) z) := by
      have heq_p : ∀ σ : Fin 4,
          pderiv4 σ (fun w => dnCovW4 H Φ Φ_inv w D) z =
            pderiv4 σ (fun w => ∑ α : Fin 4, dnVel4 Φ Φ_inv w α * G_DN w α (idxScr D)) z :=
        fun σ => pderiv4_eq_of_eventuallyEq hwD_ev σ
      have hlhs : dirDeriv4 X (fun w => dnCovW4 H Φ Φ_inv w D) z =
          dirDeriv4 X (fun w => ∑ α : Fin 4, dnVel4 Φ Φ_inv w α * G_DN w α (idxScr D)) z := by
        unfold dirDeriv4; simp_rw [heq_p]
      rw [hlhs, dirDeriv4_sum X Finset.univ (fun α _ => (hv_d α).fun_mul (hG_d α (idxScr D)))]
      simp_rw [dirDeriv4_mul X (hv_d _) (hG_d _ (idxScr D)), Finset.sum_add_distrib]
    have hdZ_quot : 2 * b_T * dirDeriv4 X (fun w => dnBoostZ4 H Φ Φ_inv w D) z =
        2 * dirDeriv4 X (fun w => dnCovW4 H Φ Φ_inv w D) z -
          2 * Z D * dirDeriv4 X (dnLapseBT4 H Φ Φ_inv) z := by
      unfold dnBoostZ4
      rw [dirDeriv4_div X hwD_d hbT_d hbT_pos.ne']
      dsimp [b_T, Z, dnBoostZ4]
      field_simp [hbT_pos.ne']
    have hdbt_X : dirDeriv4 X (dnLapseBT4 H Φ Φ_inv) z =
        2 * (dirDeriv4 X H.Ω_ch z / H.Ω_ch z) * b_T +
          2 * (H.Ω_ch z) ^ 2 * dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w 1) z := by
      unfold dnLapseBT4
      have hsq_eq : (fun w => 2 * (H.Ω_ch w) ^ 2 * dnVel4 Φ Φ_inv w 1) =
          fun w => (2 * (H.Ω_ch w * H.Ω_ch w)) * dnVel4 Φ Φ_inv w 1 := by ext w; ring
      rw [hsq_eq, dirDeriv4_mul X ((hΩ_d.fun_mul hΩ_d).const_mul 2) (hv_d 1),
        dirDeriv4_const_mul X (hΩ_d.fun_mul hΩ_d) 2, dirDeriv4_mul X hΩ_d hΩ_d]
      have hbT_d' : b_T = 2 * (H.Ω_ch z) ^ 2 * dnVel4 Φ Φ_inv z 1 := rfl
      rw [hbT_d']
      field_simp [hΩ_pos.ne']
      ring
    have hGP : ∀ α : Fin 4, ∑ γ : Fin 4, G_DN z α γ * P γ =
        if α = 1 then -2 * (H.Ω_ch z) ^ 2 else 0 := by
      intro α; (fin_cases α <;>
        simp [G_DN, P, dnNullP4, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two]);
        all_goals ring
    have hGSD : ∑ α : Fin 4, ∑ γ : Fin 4,
          dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α γ * SD γ =
        (∑ α : Fin 4, dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α (idxScr D)) -
          Z D * (2 * (H.Ω_ch z) ^ 2 * dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w 1) z) := by
      have h1 : ∑ α : Fin 4, ∑ γ : Fin 4,
            dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α γ * SD γ =
          (∑ α : Fin 4, dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z *
            (∑ γ : Fin 4, G_DN z α γ * e_scr D γ)) +
          Z D * (∑ α : Fin 4, dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z *
            (∑ γ : Fin 4, G_DN z α γ * P γ)) := by
        have hrew : ∑ α : Fin 4, ∑ γ : Fin 4,
            dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α γ * SD γ =
            ∑ α : Fin 4, ∑ γ : Fin 4,
              dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α γ *
                (Z D * P γ + e_scr D γ) :=
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => by
            dsimp [SD]; rw [hSA_decomp D γ]
        rw [hrew]
        exact sum4_factor_left_lin (Z D) _ (G_DN z) P (e_scr D)
      have he : ∀ α : Fin 4, ∑ γ : Fin 4, G_DN z α γ * e_scr D γ = G_DN z α (idxScr D) := by
        intro α; fin_cases D <;> simp [e_scr, idxScr]
      rw [h1]
      have hs1 : ∑ α : Fin 4, dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z *
          (∑ γ : Fin 4, G_DN z α γ * e_scr D γ) =
          ∑ α : Fin 4, dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z * G_DN z α (idxScr D) :=
        Finset.sum_congr rfl fun α _ => by rw [he α]
      have hs2 : ∑ α : Fin 4, dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w α) z *
          (∑ γ : Fin 4, G_DN z α γ * P γ) =
          -2 * (H.Ω_ch z) ^ 2 * dirDeriv4 X (fun w => dnVel4 Φ Φ_inv w 1) z := by
        rw [Finset.sum_eq_single 1
          (fun α _ hne => by rw [hGP α]; simp [hne])
          (fun h => absurd (Finset.mem_univ _) h), hGP 1]
        simp only [↓reduceIte]
        ring
      rw [hs1, hs2]; ring
    have hkosz_split : kosz X (dnVel4 Φ Φ_inv z) SD =
        kosz X (dnVel4 Φ Φ_inv z) (e_scr D) + Z D * kosz X (dnVel4 Φ Φ_inv z) P := by
      dsimp [kosz, SD]
      simp_rw [hSA_decomp D]
      exact sum4_triple_linear3 (Z D) X (dnVel4 Φ Φ_inv z) (e_scr D) P _
    have hT_id : 2 * (∑ α : Fin 4, dnVel4 Φ Φ_inv z α *
          dirDeriv4 X (fun w => G_DN w α (idxScr D)) z) -
        kosz X (dnVel4 Φ Φ_inv z) (e_scr D) = T_br D X (dnVel4 Φ Φ_inv z) := by
      have heD : ∀ γ : Fin 4, e_scr D γ = if γ = idxScr D then 1 else 0 := fun _ => rfl
      have hk_e : kosz X (dnVel4 Φ Φ_inv z) (e_scr D) =
          ∑ α : Fin 4, ∑ β : Fin 4, X α * dnVel4 Φ Φ_inv z β *
            (pderiv4 α (fun w => G_DN w (idxScr D) β) z +
              pderiv4 β (fun w => G_DN w α (idxScr D)) z -
              pderiv4 (idxScr D) (fun w => G_DN w α β) z) := by
        dsimp [kosz]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_eq_single (idxScr D)
          (fun γ _ hne => by rw [heD γ]; simp only [hne, ↓reduceIte]; ring)
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [heD (idxScr D)]; simp only [↓reduceIte]; ring
      rw [hk_e]
      dsimp [T_br, dirDeriv4]
      have hrew : ∑ α : Fin 4, ∑ β : Fin 4, X α * dnVel4 Φ Φ_inv z β *
            (pderiv4 α (fun w => G_DN w (idxScr D) β) z +
              pderiv4 β (fun w => G_DN w α (idxScr D)) z -
              pderiv4 (idxScr D) (fun w => G_DN w α β) z) =
          ∑ α : Fin 4, ∑ β : Fin 4, X α * dnVel4 Φ Φ_inv z β *
            (pderiv4 α (fun w => G_DN w β (idxScr D)) z +
              pderiv4 β (fun w => G_DN w α (idxScr D)) z -
              pderiv4 (idxScr D) (fun w => G_DN w α β) z) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
          rw [hdG_sym α (idxScr D) β]
      rw [hrew]
      exact sum4_kosz_e_to_Tbr X (dnVel4 Φ Φ_inv z)
        (fun σ α => pderiv4 σ (fun w => G_DN w α (idxScr D)) z)
        (fun σ α => pderiv4 (idxScr D) (fun w => G_DN w σ α) z)
    rw [hdZ_quot, hdwD, hdbt_X]
    linarith only [hkosz_SD, hGSD, hkosz_split, hT_id]
  -- 2. Bound on dirDeriv4 P Z_D
  have hdZ_P : ∀ D : Fin 2,
      |dirDeriv4 P (fun w => dnBoostZ4 H Φ Φ_inv w D) z| ≤
        C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
    intro D
    have hmast := hdZ_master P D
    have hTP : T_br D P (dnVel4 Φ Φ_inv z) = T_br D P v_rem := by
      have hlin : T_br D P (dnVel4 Φ Φ_inv z) =
          dnVel4 Φ Φ_inv z 0 * T_br D P P + T_br D P v_rem := by
        dsimp [T_br]
        have hrew : ∑ σ : Fin 4, ∑ α : Fin 4, P σ * dnVel4 Φ Φ_inv z α *
            (pderiv4 σ (fun w => G_DN w α (idxScr D)) z -
              pderiv4 α (fun w => G_DN w σ (idxScr D)) z +
              pderiv4 (idxScr D) (fun w => G_DN w σ α) z) =
          ∑ σ : Fin 4, ∑ α : Fin 4, P σ * (dnVel4 Φ Φ_inv z 0 * P α + v_rem α) *
            (pderiv4 σ (fun w => G_DN w α (idxScr D)) z -
              pderiv4 α (fun w => G_DN w σ (idxScr D)) z +
              pderiv4 (idxScr D) (fun w => G_DN w σ α) z) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => by rw [hv_decomp α]
        rw [hrew]
        exact sum4_Tbr_lin_right (dnVel4 Φ Φ_inv z 0) P v_rem _
      rw [hlin, hT_PP D, mul_zero, zero_add]
    rw [hTP, hkosz_PP, mul_zero, sub_zero] at hmast
    have hrhs := hrhs_bound (pullV P) (pullV (dnScreenLift4 H Φ Φ_inv z D))
      hB_wP_nn hB_u_nn hwP_abs (huA_abs D)
    have hdΩ_P : |dirDeriv4 P H.Ω_ch z| ≤ (1 + C_K) * C_K := by
      have heq_P : dirDeriv4 P H.Ω_ch z =
          pderiv4 0 H.Ω_ch z + H.b_shift z 0 * pderiv4 2 H.Ω_ch z +
            H.b_shift z 1 * pderiv4 3 H.Ω_ch z := by
        unfold dirDeriv4; simp [P, dnNullP4, Fin.sum_univ_four]
      rw [heq_P]
      have h0 : |pderiv4 0 H.Ω_ch z| ≤ C_K := by
        linarith [hdΩ_ang, abs_nonneg (pderiv4 2 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
      have h2 : |pderiv4 2 H.Ω_ch z| ≤ C_K := by
        linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
      have h3 : |pderiv4 3 H.Ω_ch z| ≤ C_K := by
        linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 2 H.Ω_ch z)]
      have hb02 : |H.b_shift z 0 * pderiv4 2 H.Ω_ch z| ≤ |H.b_shift z 0| * C_K := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have hb13 : |H.b_shift z 1 * pderiv4 3 H.Ω_ch z| ≤ |H.b_shift z 1| * C_K := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      have htri := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add h0 hb02)) hb13)
      have hmul_b := mul_le_mul_of_nonneg_right hb_b hC_K_nn
      linarith only [htri, hmul_b]
    have hΩ_term : |4 * Z D * (dirDeriv4 P H.Ω_ch z / H.Ω_ch z) * b_T| ≤
        (8 * bT_hi * c_Z * (1 + C_K) * C_K / Ω_lo) * Real.sqrt q := by
      rw [abs_mul, abs_mul, abs_mul, abs_div, show |(4 : ℝ)| = 4 by norm_num,
        abs_of_pos hΩ_pos, abs_of_pos hbT_pos]
      have hdiv : |dirDeriv4 P H.Ω_ch z| / H.Ω_ch z ≤ (1 + C_K) * C_K / Ω_lo :=
        (div_le_div_of_nonneg_left (abs_nonneg _) hΩ_lo_pos hΩ_lo).trans
          (div_le_div_of_nonneg_right hdΩ_P hΩ_lo_pos.le)
      have hczq_nn : 0 ≤ 4 * (c_Z * Real.sqrt q) :=
        mul_nonneg zero_le_four (mul_nonneg hc_Z_nn (Real.sqrt_nonneg q))
      have hck_div_nn : 0 ≤ (1 + C_K) * C_K / Ω_lo :=
        div_nonneg (mul_nonneg (add_nonneg zero_le_one hC_K_nn) hC_K_nn) hΩ_lo_pos.le
      calc 4 * |Z D| * (|dirDeriv4 P H.Ω_ch z| / H.Ω_ch z) * b_T
          ≤ 4 * (c_Z * Real.sqrt q) * ((1 + C_K) * C_K / Ω_lo) * (2 * bT_hi) :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul_of_nonneg_left (hZ_abs D) zero_le_four)
                hdiv (div_nonneg (abs_nonneg _) hΩ_pos.le) hczq_nn)
              hbT_hi2 hbT_pos.le (mul_nonneg hczq_nn hck_div_nn)
        _ = (8 * bT_hi * c_Z * (1 + C_K) * C_K / Ω_lo) * Real.sqrt q := by ring
    have h2bT_abs : bT_lo * |dirDeriv4 P (fun w => dnBoostZ4 H Φ Φ_inv w D) z| ≤
        |2 * b_T * dirDeriv4 P (fun w => dnBoostZ4 H Φ Φ_inv w D) z| := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hbT_pos]
      exact mul_le_mul_of_nonneg_right (by linarith only [hbT_lo2]) (abs_nonneg _)
    rw [hmast] at h2bT_abs
    have htri := (abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hrhs (hT_Pv_bound D))) hΩ_term)
    have h1 : |dirDeriv4 P (fun w => dnBoostZ4 H Φ Φ_inv w D) z| ≤
        C_dZP * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
      dsimp [C_dZP]
      rw [div_mul_eq_mul_div, le_div_iff₀' hbT_lo_pos]
      have hdg_nn := chartMetricDerivSumPub4_nonneg g_chart y
      have hsq_nn := Real.sqrt_nonneg q
      have h8_nn : 0 ≤ 8 * bT_hi * c_Z * (1 + C_K) * C_K / Ω_lo :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hbT_hi_pos.le) hc_Z_nn)
          (by linarith only [hC_K_nn])) hC_K_nn) hΩ_lo_pos.le
      have hBwPu : 0 ≤ 3 * B_wP * B_u := mul_nonneg (mul_nonneg (by norm_num) hB_wP_nn) hB_u_nn
      have hm1 : 0 ≤ (C_TPv + 8 * bT_hi * c_Z * (1 + C_K) * C_K / Ω_lo) *
          chartMetricDerivSumPub4 g_chart y :=
        mul_nonneg (add_nonneg hC_TPv_nn h8_nn) hdg_nn
      have hm2 : 0 ≤ (3 * B_wP * B_u) * (1 + Real.sqrt q) :=
        mul_nonneg hBwPu (by linarith only [hsq_nn])
      linarith only [h2bT_abs, htri, h8_nn, hm1, hm2]
    have hCdZP_le : C_dZP ≤ C_vel := by
      dsimp [C_vel]; linarith only [hc_Z_nn, hc_uZ_nn, hB_u_nn, hc_q0_nn, hC_dbt_nn, hC_dZS_nn]
    exact h1.trans (mul_le_mul_of_nonneg_right hCdZP_le
      (by linarith [Real.sqrt_nonneg q, chartMetricDerivSumPub4_nonneg g_chart y]))
  -- 3. Bound on dirDeriv4 S_A Z_D + C_AD
  have hdZ_SA : ∀ A D : Fin 2,
      |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z +
        dnShearC4 H z A D| ≤
        C_vel * (1 + q + chartMetricDerivSumPub4 g_chart y) := by
    intro A D
    let SA := dnScreenLift4 H Φ Φ_inv z A
    have hmast := hdZ_master SA D
    have hTSA : T_br D SA (dnVel4 Φ Φ_inv z) =
        Z A * T_br D P v_rem + dnVel4 Φ Φ_inv z 0 * T_br D (e_scr A) P +
          T_br D (e_scr A) v_rem := by
      have hlin : T_br D SA (dnVel4 Φ Φ_inv z) =
          Z A * dnVel4 Φ Φ_inv z 0 * T_br D P P + Z A * T_br D P v_rem +
            dnVel4 Φ Φ_inv z 0 * T_br D (e_scr A) P + T_br D (e_scr A) v_rem := by
        dsimp [T_br, SA]
        have hrew : ∑ σ : Fin 4, ∑ α : Fin 4,
            dnScreenLift4 H Φ Φ_inv z A σ * dnVel4 Φ Φ_inv z α *
              (pderiv4 σ (fun w => G_DN w α (idxScr D)) z -
                pderiv4 α (fun w => G_DN w σ (idxScr D)) z +
                pderiv4 (idxScr D) (fun w => G_DN w σ α) z) =
          ∑ σ : Fin 4, ∑ α : Fin 4,
            (Z A * P σ + e_scr A σ) * (dnVel4 Φ Φ_inv z 0 * P α + v_rem α) *
              (pderiv4 σ (fun w => G_DN w α (idxScr D)) z -
                pderiv4 α (fun w => G_DN w σ (idxScr D)) z +
                pderiv4 (idxScr D) (fun w => G_DN w σ α) z) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => by
            rw [hSA_decomp A σ, hv_decomp α]
        rw [hrew]
        exact sum4_Tbr_bilin (Z A) (dnVel4 Φ Φ_inv z 0) P (e_scr A) v_rem _
      rw [hlin, hT_PP D]; ring
    rw [hTSA, hkosz_SAP A] at hmast
    have hadd_C : 2 * b_T *
        (dirDeriv4 SA (fun w => dnBoostZ4 H Φ Φ_inv w D) z + dnShearC4 H z A D) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, pullV SA μ * pullV (dnScreenLift4 H Φ Φ_inv z D) ν *
          (pderiv4 μ (fun q => g_chart q 0 ν) y +
            pderiv4 0 (fun q => g_chart q μ ν) y -
            pderiv4 ν (fun q => g_chart q μ 0) y)) +
        Z A * T_br D P v_rem +
        dnVel4 Φ Φ_inv z 0 * T_br D (e_scr A) P +
        (T_br D (e_scr A) v_rem + 2 * b_T * dnShearC4 H z A D) -
        Z D * kosz (e_scr A) v_rem P -
        4 * Z D * (dirDeriv4 SA H.Ω_ch z / H.Ω_ch z) * b_T := by
      linarith only [hmast]
    have hsq_le_1q : Real.sqrt q ≤ 1 + q := by
      have h1 : (Real.sqrt q - 1) ^ 2 ≥ 0 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hq_nn] at h1
      linarith only [h1, Real.sqrt_nonneg q]
    have hsq_mul_1q : Real.sqrt q * (1 + Real.sqrt q) ≤ 1 + 2 * q := by
      rw [mul_add, mul_one, ← sq, Real.sq_sqrt hq_nn]
      linarith only [hsq_le_1q]
    -- Wait: check c_Z * C_TPv * (1 + q) vs 1 + 2 * q! Let's check 1 + 2 * q ≤ 2 * (1 + q)!
    -- Actually check C_dZS definition above: let's make sure constants have factor 2 if needed!
    have hrhs := hrhs_bound (pullV SA) (pullV (dnScreenLift4 H Φ Φ_inv z D))
      hB_u_nn hB_u_nn (huA_abs A) (huA_abs D)
    have hb_ZAT : |Z A * T_br D P v_rem| ≤ c_Z * C_TPv * (2 * (1 + q)) := by
      rw [abs_mul]
      calc |Z A| * |T_br D P v_rem|
          ≤ (c_Z * Real.sqrt q) * (C_TPv * (1 + Real.sqrt q)) :=
            mul_le_mul (hZ_abs A) (hT_Pv_bound D) (abs_nonneg _) (mul_nonneg hc_Z_nn (Real.sqrt_nonneg q))
        _ = c_Z * C_TPv * (Real.sqrt q * (1 + Real.sqrt q)) := by ring
        _ ≤ c_Z * C_TPv * (2 * (1 + q)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsq_mul_1q])
              (mul_nonneg hc_Z_nn hC_TPv_nn)
    have hb_v0T : |dnVel4 Φ Φ_inv z 0 * T_br D (e_scr A) P| ≤ c_v0 * C_TeP * (1 + q) := by
      rw [abs_mul, abs_of_pos hv0_pos]
      calc dnVel4 Φ Φ_inv z 0 * |T_br D (e_scr A) P|
          ≤ (c_v0 * (1 + q)) * C_TeP :=
            mul_le_mul hv0_le (hT_eP_bound A D) (abs_nonneg _) (mul_nonneg hc_v0_nn (add_nonneg zero_le_one hq_nn))
        _ = c_v0 * C_TeP * (1 + q) := by ring
    have hb_Tev : |T_br D (e_scr A) v_rem + 2 * b_T * dnShearC4 H z A D| ≤
        C_Tev * (2 * (1 + q)) :=
      (hT_ev_bound A D).trans (mul_le_mul_of_nonneg_left (by linarith only [hsq_le_1q, hq_nn])
        hC_Tev_nn)
    have hb_Zkosz : |Z D * kosz (e_scr A) v_rem P| ≤ c_Z * C_koszP * (2 * (1 + q)) := by
      rw [abs_mul]
      calc |Z D| * |kosz (e_scr A) v_rem P|
          ≤ (c_Z * Real.sqrt q) * (C_koszP * (1 + Real.sqrt q)) :=
            mul_le_mul (hZ_abs D) (hkosz_eP_bound A) (abs_nonneg _) (mul_nonneg hc_Z_nn (Real.sqrt_nonneg q))
        _ = c_Z * C_koszP * (Real.sqrt q * (1 + Real.sqrt q)) := by ring
        _ ≤ c_Z * C_koszP * (2 * (1 + q)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsq_mul_1q])
              (mul_nonneg hc_Z_nn hC_koszP_nn)
    have hdΩ_SA : |dirDeriv4 SA H.Ω_ch z| ≤ (1 + c_Z * Real.sqrt q) * (1 + C_K) * C_K := by
      have hsplit : dirDeriv4 SA H.Ω_ch z =
          pderiv4 (if A = 0 then 2 else 3) H.Ω_ch z +
            Z A * (pderiv4 0 H.Ω_ch z + H.b_shift z 0 * pderiv4 2 H.Ω_ch z +
              H.b_shift z 1 * pderiv4 3 H.Ω_ch z) := by
        unfold dirDeriv4
        dsimp only [SA]
        fin_cases A <;> simp [dnScreenLift4, dnNullP4, Fin.sum_univ_four] <;> ring
      rw [hsplit]
      have hd_e : |pderiv4 (if A = 0 then 2 else 3) H.Ω_ch z| ≤ C_K := by
        fin_cases A <;> dsimp <;>
          linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z),
            abs_nonneg (pderiv4 2 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
      have hd_P : |pderiv4 0 H.Ω_ch z + H.b_shift z 0 * pderiv4 2 H.Ω_ch z +
          H.b_shift z 1 * pderiv4 3 H.Ω_ch z| ≤ (1 + C_K) * C_K := by
        have h0 : |pderiv4 0 H.Ω_ch z| ≤ C_K := by
          linarith [hdΩ_ang, abs_nonneg (pderiv4 2 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
        have h2 : |pderiv4 2 H.Ω_ch z| ≤ C_K := by
          linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
        have h3 : |pderiv4 3 H.Ω_ch z| ≤ C_K := by
          linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 2 H.Ω_ch z)]
        have hb02 : |H.b_shift z 0 * pderiv4 2 H.Ω_ch z| ≤ |H.b_shift z 0| * C_K := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        have hb13 : |H.b_shift z 1 * pderiv4 3 H.Ω_ch z| ≤ |H.b_shift z 1| * C_K := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        have htri := (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add h0 hb02)) hb13)
        have hmul_b := mul_le_mul_of_nonneg_right hb_b hC_K_nn
        linarith only [htri, hmul_b]
      have hZA_P : |Z A * (pderiv4 0 H.Ω_ch z + H.b_shift z 0 * pderiv4 2 H.Ω_ch z +
          H.b_shift z 1 * pderiv4 3 H.Ω_ch z)| ≤
          (c_Z * Real.sqrt q) * ((1 + C_K) * C_K) := by
        rw [abs_mul]
        exact mul_le_mul (hZ_abs A) hd_P (abs_nonneg _) (mul_nonneg hc_Z_nn (Real.sqrt_nonneg q))
      have htri := (abs_add_le _ _).trans (add_le_add hd_e hZA_P)
      have hck2 : 0 ≤ C_K * C_K := mul_self_nonneg C_K
      linarith only [htri, hck2]
    have hb_ZΩ : |4 * Z D * (dirDeriv4 SA H.Ω_ch z / H.Ω_ch z) * b_T| ≤
        (8 * bT_hi * c_Z * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (2 * (1 + q)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_div, show |(4 : ℝ)| = 4 by norm_num,
        abs_of_pos hΩ_pos, abs_of_pos hbT_pos]
      have hdiv : |dirDeriv4 SA H.Ω_ch z| / H.Ω_ch z ≤
          ((1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (1 + Real.sqrt q) := by
        have h1 : |dirDeriv4 SA H.Ω_ch z| ≤
            ((1 + c_Z) * (1 + C_K) * C_K) * (1 + Real.sqrt q) :=
          hdΩ_SA.trans (by
            have hdiff : ((1 + c_Z) * (1 + C_K) * C_K) * (1 + Real.sqrt q) -
                (1 + c_Z * Real.sqrt q) * (1 + C_K) * C_K =
                (c_Z + Real.sqrt q) * ((1 + C_K) * C_K) := by ring
            have hnn : 0 ≤ (c_Z + Real.sqrt q) * ((1 + C_K) * C_K) :=
              mul_nonneg (add_nonneg hc_Z_nn (Real.sqrt_nonneg q)) (by positivity)
            linarith only [hdiff, hnn])
        calc |dirDeriv4 SA H.Ω_ch z| / H.Ω_ch z
            ≤ |dirDeriv4 SA H.Ω_ch z| / Ω_lo :=
              div_le_div_of_nonneg_left (abs_nonneg _) hΩ_lo_pos hΩ_lo
          _ ≤ (((1 + c_Z) * (1 + C_K) * C_K) * (1 + Real.sqrt q)) / Ω_lo :=
              div_le_div_of_nonneg_right h1 hΩ_lo_pos.le
          _ = ((1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (1 + Real.sqrt q) := by ring
      have hczq_nn : 0 ≤ 4 * (c_Z * Real.sqrt q) :=
        mul_nonneg zero_le_four (mul_nonneg hc_Z_nn (Real.sqrt_nonneg q))
      have hfac_nn : 0 ≤ ((1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (1 + Real.sqrt q) :=
        mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one hc_Z_nn)
          (add_nonneg zero_le_one hC_K_nn)) hC_K_nn) hΩ_lo_pos.le)
          (add_nonneg zero_le_one (Real.sqrt_nonneg q))
      have hcoef8_nn : 0 ≤ 8 * bT_hi * c_Z * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) hbT_hi_pos.le) hc_Z_nn)
          (add_nonneg zero_le_one hc_Z_nn)) (add_nonneg zero_le_one hC_K_nn)) hC_K_nn) hΩ_lo_pos.le
      calc 4 * |Z D| * (|dirDeriv4 SA H.Ω_ch z| / H.Ω_ch z) * b_T
          ≤ 4 * (c_Z * Real.sqrt q) *
              (((1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (1 + Real.sqrt q)) * (2 * bT_hi) :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul_of_nonneg_left (hZ_abs D) zero_le_four)
                hdiv (div_nonneg (abs_nonneg _) hΩ_pos.le) hczq_nn)
              hbT_hi2 hbT_pos.le (mul_nonneg hczq_nn hfac_nn)
        _ = (8 * bT_hi * c_Z * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo) *
              (Real.sqrt q * (1 + Real.sqrt q)) := by ring
        _ ≤ (8 * bT_hi * c_Z * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo) * (2 * (1 + q)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsq_mul_1q]) hcoef8_nn
    have h2bT_abs : bT_lo *
        |dirDeriv4 SA (fun w => dnBoostZ4 H Φ Φ_inv w D) z + dnShearC4 H z A D| ≤
        |2 * b_T * (dirDeriv4 SA (fun w => dnBoostZ4 H Φ Φ_inv w D) z + dnShearC4 H z A D)| := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hbT_pos]
      exact mul_le_mul_of_nonneg_right (by linarith only [hbT_lo2]) (abs_nonneg _)
    rw [hadd_C] at h2bT_abs
    have htri1 := (abs_add_le _ _).trans (add_le_add hrhs hb_ZAT)
    have htri2 := (abs_add_le _ _).trans (add_le_add htri1 hb_v0T)
    have htri3 := (abs_add_le _ _).trans (add_le_add htri2 hb_Tev)
    have htri4 := (abs_sub _ _).trans (add_le_add htri3 hb_Zkosz)
    have htri5 := (abs_sub _ _).trans (add_le_add htri4 hb_ZΩ)
    have h1 : |dirDeriv4 SA (fun w => dnBoostZ4 H Φ Φ_inv w D) z + dnShearC4 H z A D| ≤
        (2 * C_dZS) * (1 + q + chartMetricDerivSumPub4 g_chart y) := by
      dsimp [C_dZS]
      rw [show 2 * ((c_Z * C_TPv + c_v0 * C_TeP + C_Tev + c_Z * C_koszP +
          8 * bT_hi * c_Z * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo + 3 * B_u * B_u) / bT_lo) *
          (1 + q + chartMetricDerivSumPub4 g_chart y) =
        (2 * (c_Z * C_TPv + c_v0 * C_TeP + C_Tev + c_Z * C_koszP +
          8 * bT_hi * c_Z * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo + 3 * B_u * B_u) *
          (1 + q + chartMetricDerivSumPub4 g_chart y)) / bT_lo by ring,
        le_div_iff₀' hbT_lo_pos]
      have hdg_nn := chartMetricDerivSumPub4_nonneg g_chart y
      have hBu2 : 0 ≤ 3 * B_u * B_u := mul_nonneg (mul_nonneg (by norm_num) hB_u_nn) hB_u_nn
      have hc0_nn : 0 ≤ c_v0 * C_TeP := mul_nonneg hc_v0_nn hC_TeP_nn
      have hA1 : 0 ≤ c_Z * C_TPv := mul_nonneg hc_Z_nn hC_TPv_nn
      have hA3 : 0 ≤ c_Z * C_koszP := mul_nonneg hc_Z_nn hC_koszP_nn
      have hA4 : 0 ≤ 8 * bT_hi * c_Z * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) hbT_hi_pos.le) hc_Z_nn)
          (add_nonneg zero_le_one hc_Z_nn)) (add_nonneg zero_le_one hC_K_nn)) hC_K_nn) hΩ_lo_pos.le
      have hm_dg : 0 ≤ (c_Z * C_TPv + c_v0 * C_TeP + C_Tev + c_Z * C_koszP +
          8 * bT_hi * c_Z * (1 + c_Z) * (1 + C_K) * C_K / Ω_lo) *
          chartMetricDerivSumPub4 g_chart y :=
        mul_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hA1 hc0_nn) hC_Tev_nn) hA3) hA4)
          hdg_nn
      have hm_c0 : 0 ≤ (c_v0 * C_TeP) * (1 + q) :=
        mul_nonneg hc0_nn (by linarith only [hq_nn])
      have hm_Bu : 0 ≤ (3 * B_u * B_u) * (1 + q) :=
        mul_nonneg hBu2 (by linarith only [hq_nn])
      have hm_Bu_dg : 0 ≤ (3 * B_u * B_u) * chartMetricDerivSumPub4 g_chart y :=
        mul_nonneg hBu2 hdg_nn
      linarith only [h2bT_abs, htri5, hm_dg, hm_c0, hm_Bu, hm_Bu_dg]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by
        dsimp [C_vel]; linarith only [hc_Z_nn, hc_uZ_nn, hB_u_nn, hc_q0_nn, hC_dbt_nn, hC_dZP_nn])
      (by linarith [hq_nn, chartMetricDerivSumPub4_nonneg g_chart y]))
  exact ⟨hq_le_v0, hdbt_SA, hdZ_P, hdZ_SA⟩

end TruthMines.StrongCosmicCensorship
