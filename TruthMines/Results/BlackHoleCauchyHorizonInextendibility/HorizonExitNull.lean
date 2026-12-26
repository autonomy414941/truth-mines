module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.OpticalScreenCurrentFlux

/-!
# Null Measure of the Spherical Cauchy-Horizon Exit Set (`1 < s ≤ ∞`)

Completes Part 2 of `BlackHoleCauchyHorizonInextendibility` (`volume_sphericalHorizonExitSet4_eq_zero`
and `sphericalComponentFutureBoundary4_eq_empty`) by combining:
1. Terminal angular pushforward `Y_inf` on the localized exit tube `E₃` and 4D slab Jacobian
   domination `ν ≤ C_ν • volume` (`exists_limiting_ang_measure_and_density_spot4`);
2. Clamped base-generator incoming shear `F₀(v, y)` and smooth `u`-Gronwall transport along
   `e_3 = ∂_u` in the `b_v dv` double-null gauge (`clampedBaseShearF0_and_u_gronwall4`);
3. `L^p` (`p = min s 2 ∈ (1, 2]`) collar error integrability on `U_i_conn`
   (`integrable_sph_collar_error_Lp4`);
4. Vitali–Li sub-quadratic angular cone transfer (`angularCone2_vitali_transfer_le`) balanced
   against slice Rademacher integration by parts (`sph_slice_rademacher_ibp3`) and the
   pointwise `A_p(φ_v) / √(1 + |C|²) ≤ K_exp C_bdiv` cancellation.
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
open TruthMines.StrongCosmicCensorship hiding ContinuousLorentzianMetric4 Vec3
  joinTimeSpatial4 spatialProj4

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 4: Helpers & Terminal Angular Pushforward Domination -/

lemma scc_joinTimeSpatial4_eq (t : ℝ) (x : Vec3) :
    StrongCosmicCensorship.joinTimeSpatial4 t x = joinTimeSpatial4 t x := by
  ext μ; fin_cases μ <;> rfl

/-- Global domination `angularCone2 J (Λ * M) F₀ η ≤ F₀ η` when `F₀ ≥ 0` is globally
`(c₀ * M)`-Lipschitz on `ℝ × ℝ` with `c₀ ≤ Λ` and `0 ≤ M`. -/
lemma angularCone2_le_self_of_global_lip4
    {J : Set (ℝ × ℝ)} (hJ_ne : J.Nonempty)
    {c₀ Λ M : ℝ} (hc₀_le : c₀ ≤ Λ) (hM_nn : 0 ≤ M)
    {F₀ : (ℝ × ℝ) → ℝ} (hF₀_nn : ∀ y, 0 ≤ F₀ y)
    (hF₀_lip : ∀ y₁ y₂ : ℝ × ℝ, |F₀ y₁ - F₀ y₂| ≤ c₀ * M * dist y₁ y₂)
    (η : ℝ × ℝ) :
    angularCone2 J (Λ * M) F₀ η ≤ F₀ η := by
  have _ : Nonempty ↥J := hJ_ne.to_subtype
  unfold angularCone2
  refine ciSup_le fun a => max_le ?_ (hF₀_nn η)
  have hlip := (abs_le.mp (hF₀_lip (a : ℝ × ℝ) η)).2
  have hslope : c₀ * M * dist (a : ℝ × ℝ) η ≤ Λ * M * dist (a : ℝ × ℝ) η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₀_le hM_nn) dist_nonneg
  linarith only [hlip, hslope]

open scoped Classical in
/-- Extending any `ContinuousOn f U` map into a Borel space `Y` by a constant `y₀` outside an open
set `U` yields a globally Borel measurable map `X → Y`. -/
lemma measurable_pw_of_continuousOn_open4
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (y₀ : Y) {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U) :
    Measurable (fun x => if x ∈ U then f x else y₀) := by
  rw [BorelSpace.measurable_eq (α := Y)]
  refine measurable_generateFrom fun O hO => ?_
  have hopen_part : IsOpen (U ∩ f ⁻¹' O) := hf.isOpen_inter_preimage hU hO
  have hpre : (fun x => if x ∈ U then f x else y₀) ⁻¹' O =
      (U ∩ f ⁻¹' O) ∪ (if y₀ ∈ O then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U <;> by_cases h0 : y₀ ∈ O <;> simp [hx, h0]
  rw [hpre]
  refine hopen_part.measurableSet.union ?_
  by_cases h0 : y₀ ∈ O
  · simp only [h0, ↓reduceIte]; exact hU.measurableSet.compl
  · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty

/-- 1D IVT surjectivity along a vertical boundary ray on `(0, s_top] ⊆ (0, τ_small]`. -/
lemma ray_ivt_slab_subset_image4
    {s_top V_top ε : ℝ} (hs_top_pos : 0 < s_top) (hε_pos : 0 < ε)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ioc (0 : ℝ) s_top))
    (hψ_bot : ψ s_top ≤ -V_top)
    (hψ_lim0 : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    Set.Ioo (-V_top) (-ε) ⊆ ψ '' Set.Ioo (0 : ℝ) s_top := by
  let ψ0 : ℝ → ℝ := fun s => if s ≤ 0 then 0 else ψ s
  have hψ0_cont : ContinuousOn ψ0 (Set.Icc (0 : ℝ) s_top) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      rw [Metric.tendsto_nhdsWithin_nhds] at hψ_lim0
      obtain ⟨r, hr_pos, hr_ball⟩ := hψ_lim0 δ hδ
      refine ⟨r, hr_pos, fun t ht_Icc ht_dist => ?_⟩
      have h0 : ψ0 0 = 0 := by simp [ψ0]
      rw [h0]
      by_cases ht0 : t ≤ 0
      · have heq0 : ψ0 t = 0 := by simp [ψ0, ht0]
        rw [heq0, dist_self]; exact hδ
      · push Not at ht0
        have heq_t : ψ0 t = ψ t := by simp [ψ0, not_le.mpr ht0]
        rw [heq_t]; exact hr_ball ht0 ht_dist
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hψ_w : ContinuousWithinAt ψ (Set.Ioc (0 : ℝ) s_top) s := hψ_cont s ⟨hs_pos, hs.2⟩
      have hsub : Set.Ioi (0 : ℝ) ∩ Set.Icc (0 : ℝ) s_top ⊆ Set.Ioc (0 : ℝ) s_top :=
        fun t ht => ⟨ht.1, ht.2.2⟩
      have hψ_w2 : ContinuousWithinAt ψ (Set.Icc (0 : ℝ) s_top) s := by
        rw [ContinuousWithinAt] at hψ_w ⊢
        have hnhds : 𝓝[Set.Icc (0 : ℝ) s_top] s ≤ 𝓝[Set.Ioc (0 : ℝ) s_top] s := by
          rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hs_pos))]
          exact nhdsWithin_mono s hsub
        exact hψ_w.mono_left hnhds
      have hev : ψ0 =ᶠ[𝓝[Set.Icc (0 : ℝ) s_top] s] ψ := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hs_pos)] with t (ht : 0 < t)
        simp [ψ0, not_le.mpr ht]
      exact hψ_w2.congr_of_eventuallyEq hev (by simp [ψ0, not_le.mpr hs_pos])
  have hivt := intermediate_value_Ioo' hs_top_pos.le hψ0_cont
  have h0_eq : ψ0 0 = 0 := by simp [ψ0]
  have htop_eq : ψ0 s_top = ψ s_top := by simp [ψ0, not_le.mpr hs_top_pos]
  rw [h0_eq, htop_eq] at hivt
  intro v hv
  have hv_in : v ∈ Set.Ioo (ψ s_top) 0 :=
    ⟨lt_of_le_of_lt hψ_bot hv.1, lt_trans hv.2 (neg_lt_zero.mpr hε_pos)⟩
  obtain ⟨s, hs, hs_eq⟩ := hivt hv_in
  have hs_val : ψ0 s = ψ s := by simp [ψ0, not_le.mpr hs.1]
  exact ⟨s, hs, hs_val ▸ hs_eq⟩

open scoped Classical in
/-- Along the compact localized exit tube `E₃`, the angular coordinates `((Φ w) 2, (Φ w) 3)` along
`t = B.f x - s_d` converge as `s_d → 0⁺` to a Borel measurable limiting angular map
`Y_inf : Vec3 → ℝ × ℝ` valued in `closedBall θ_0 (δ_y / 2)` with linear `v`-drift
`dist ((z 2, z 3)) (Y_inf x) ≤ K_k ^ 2 * (-z 1)`, whose pushforward
`ν := (volume.restrict E₃).map Y_inf` satisfies `ν ≤ ENNReal.ofReal C_ν • volume` and admits a
compact positive-measure lower-density subset `J ⊆ closedBall θ_0 (δ_y / 2)`. -/
lemma exists_limiting_ang_measure_and_density_spot4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u_0 δ_u : ℝ} {θ_0 : ℝ × ℝ} {δ_y τ_small K_k c_jac : ℝ} {E₃ : Set Vec3}
    (hδ_u_pos : 0 < δ_u) (_hδ_y_pos : 0 < δ_y) (hτ_pos : 0 < τ_small)
    (hKk_ge1 : 1 ≤ K_k) (hc_jac_pos : 0 < c_jac)
    (hE₃_comp : IsCompact E₃) (hE₃_pos : 0 < volume E₃)
    (hray : ∀ x ∈ E₃, ∀ s_d ∈ Set.Ioc (0 : ℝ) τ_small,
      let w := joinTimeSpatial4 (B.f x - s_d) x
      let z := collarTransitionPhi4 B H i w
      w ∈ collarUnderGraphOpen4 B H i ∧
      c_jac ≤ |(fderiv ℝ (collarTransitionPhi4 B H i) w).det| ∧
      z 0 ∈ Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ∧
      (z 2, z 3) ∈ Metric.closedBall θ_0 (δ_y / 2) ∧
      |sphVel4 B H i z 2| ≤ K_k ∧
      |sphVel4 B H i z 3| ≤ K_k ∧
      -(K_k * s_d) ≤ z 1 ∧ z 1 ≤ -(K_k⁻¹ * s_d)) :
    ∃ (Y_inf : Vec3 → ℝ × ℝ) (C_ν : ℝ) (J : Set (ℝ × ℝ)) (d₀ r₀ : ℝ),
      Measurable Y_inf ∧ 0 ≤ C_ν ∧
      (∀ x ∈ E₃, Y_inf x ∈ Metric.closedBall θ_0 (δ_y / 2)) ∧
      (∀ x ∈ E₃, ∀ s_d ∈ Set.Ioc (0 : ℝ) τ_small,
        let z := collarTransitionPhi4 B H i (joinTimeSpatial4 (B.f x - s_d) x)
        dist (z 2, z 3) (Y_inf x) ≤ K_k ^ 2 * (-z 1)) ∧
      (let ν : Measure (ℝ × ℝ) := (volume.restrict E₃).map Y_inf
       ν Set.univ < ⊤ ∧ ν ≤ ENNReal.ofReal C_ν • (volume : Measure (ℝ × ℝ)) ∧
       IsCompact J ∧ J ⊆ Metric.closedBall θ_0 (δ_y / 2) ∧ 0 < volume J ∧
       0 < d₀ ∧ 0 < r₀ ∧
       ∀ y ∈ J, ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
         ENNReal.ofReal d₀ * volume (Metric.closedBall y r) ≤ ν (Metric.closedBall y r)) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hKk_pos : 0 < K_k := lt_of_lt_of_le zero_lt_one hKk_ge1
  have hE₃_meas : MeasurableSet E₃ := hE₃_comp.isClosed.measurableSet
  have hE₃_fin : volume E₃ < ⊤ := hE₃_comp.measure_lt_top
  let Φ := collarTransitionPhi4 B H i
  obtain ⟨hU_open, _, _, _, hbij, hleft, _, _, hΦ_smooth, _, _, _⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  have hray_deriv : ∀ x ∈ E₃, ∀ s ∈ Set.Ioc (0 : ℝ) τ_small, ∀ α : Fin 4,
      HasDerivAt (fun t : ℝ => (Φ (joinTimeSpatial4 (B.f x - t) x)) α)
        (-pderiv4 0 (fun r => Φ r α) (joinTimeSpatial4 (B.f x - s) x)) s := by
    intro x hx s hs α
    have hw_U : joinTimeSpatial4 (B.f x - s) x ∈ collarUnderGraphOpen4 B H i :=
      (hray x hx s hs).1
    have hd : DifferentiableAt ℝ (fun r => Φ r α) (joinTimeSpatial4 (B.f x - s) x) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) α).differentiableAt).comp _
        (((hΦ_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero)
    have hγ_eq : (fun t : ℝ => joinTimeSpatial4 (B.f x - t) x) =
        fun t : ℝ => joinTimeSpatial4 0 x + (B.f x - t) • basisVec4 0 := by
      ext t μ; fin_cases μ <;> simp [joinTimeSpatial4, basisVec4_apply] <;> rfl
    have hγ_hd : HasDerivAt (fun t : ℝ => joinTimeSpatial4 (B.f x - t) x) (-basisVec4 0) s := by
      rw [hγ_eq]
      have h1 := (((hasDerivAt_id s).const_sub (B.f x)).smul_const (basisVec4 0)).const_add
        (joinTimeSpatial4 0 x)
      simpa using h1
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt s hγ_hd
    rw [map_neg] at hcomp
    exact hcomp
  let g_ray : Vec3 → ℝ → ℝ × ℝ := fun x s =>
    let z := Φ (joinTimeSpatial4 (B.f x - s) x)
    (z 2, z 3)
  have hg_ray_lip : ∀ x ∈ E₃, ∀ {s₁ s₂ : ℝ},
      0 < s₁ → s₁ ≤ s₂ → s₂ ≤ τ_small →
        dist (g_ray x s₁) (g_ray x s₂) ≤ K_k * (s₂ - s₁) := by
    intro x hx s₁ s₂ hs₁ hs₁₂ hs₂
    have hcoord : ∀ α : Fin 4, (α = 2 ∨ α = 3) →
        |(Φ (joinTimeSpatial4 (B.f x - s₁) x)) α -
          (Φ (joinTimeSpatial4 (B.f x - s₂) x)) α| ≤ K_k * (s₂ - s₁) := by
      intro α hα
      rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
      · simp
      · let fα : ℝ → ℝ := fun t => (Φ (joinTimeSpatial4 (B.f x - t) x)) α
        let fα' : ℝ → ℝ := fun t => -pderiv4 0 (fun r => Φ r α) (joinTimeSpatial4 (B.f x - t) x)
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope fα fα' hlt
          (fun r hr => (hray_deriv x hx r ⟨lt_of_lt_of_le hs₁ hr.1, hr.2.trans hs₂⟩ α).continuousAt.continuousWithinAt)
          (fun r hr => hray_deriv x hx r ⟨lt_trans hs₁ hr.1, hr.2.le.trans hs₂⟩ α)
        have hc_Ioc : c ∈ Set.Ioc (0 : ℝ) τ_small := ⟨lt_trans hs₁ hc.1, hc.2.le.trans hs₂⟩
        obtain ⟨hwc_U, _, _, _, hv2_c, hv3_c, _, _⟩ := hray x hx c hc_Ioc
        have hvel_eq : pderiv4 0 (fun r => Φ r α) (joinTimeSpatial4 (B.f x - c) x) =
            sphVel4 B H i (Φ (joinTimeSpatial4 (B.f x - c) x)) α := by
          dsimp [sphVel4, Φ]; rw [hleft _ hwc_U]
        have hca : |fα' c| ≤ K_k := by
          dsimp [fα']; rw [abs_neg, hvel_eq]
          rcases hα with rfl | rfl
          · exact hv2_c
          · exact hv3_c
        have hpos : 0 < s₂ - s₁ := sub_pos.mpr hlt
        have heq2 : fα s₂ - fα s₁ = fα' c * (s₂ - s₁) := ((eq_div_iff hpos.ne').mp hceq).symm
        calc |fα s₁ - fα s₂| = |fα s₂ - fα s₁| := abs_sub_comm _ _
          _ = |fα' c| * (s₂ - s₁) := by rw [heq2, abs_mul, abs_of_pos hpos]
          _ ≤ K_k * (s₂ - s₁) := mul_le_mul_of_nonneg_right hca hpos.le
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hcoord 2 (Or.inl rfl)) (hcoord 3 (Or.inr rfl))
  let s_seq : ℕ → ℝ := fun n => τ_small / ((n : ℝ) + 1)
  have hs_seq_Ioc : ∀ n : ℕ, s_seq n ∈ Set.Ioc (0 : ℝ) τ_small := fun n =>
    ⟨div_pos hτ_pos (by positivity),
      div_le_self hτ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hs_seq_anti : Antitone s_seq := fun m n hmn =>
    div_le_div_of_nonneg_left hτ_pos.le (by positivity)
      (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn])
  have hs_seq_tend0 : Tendsto s_seq atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [s_seq, div_eq_mul_inv] using h1.const_mul τ_small
  let Y_n : ℕ → Vec3 → ℝ × ℝ := fun n x =>
    if x ∈ E₃ then g_ray x (s_seq n) else θ_0
  have hYn_meas : ∀ n : ℕ, Measurable (Y_n n) := by
    intro n
    let map_n : Vec3 → Vec4 := fun x => joinTimeSpatial4 (B.f x - s_seq n) x
    have hmap_c : Continuous map_n :=
      AsymptoticallyKasnerInextendibility.joinTimeSpatialCLE4.continuous.comp
        ((B.hf_lip.continuous.sub continuous_const).prodMk continuous_id)
    have h23_c : ContinuousOn (fun w : Vec4 => ((Φ w) 2, (Φ w) 3))
        (collarUnderGraphOpen4 B H i) :=
      (((EuclideanSpace.proj (2 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn
        hΦ_smooth.continuousOn).prodMk
        ((EuclideanSpace.proj (3 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn
          hΦ_smooth.continuousOn))
    have hcomp_c : ContinuousOn (fun x : Vec3 => g_ray x (s_seq n)) E₃ :=
      h23_c.comp hmap_c.continuousOn fun x hx => (hray x hx (s_seq n) (hs_seq_Ioc n)).1
    refine measurable_of_isOpen fun O hO => ?_
    obtain ⟨W, hW_open, hW_eq⟩ := continuousOn_iff'.mp hcomp_c O hO
    have hpre : Y_n n ⁻¹' O = (W ∩ E₃) ∪ (if θ_0 ∈ O then E₃ᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ E₃
      · have hmem : x ∈ (fun z => g_ray z (s_seq n)) ⁻¹' O ∩ E₃ ↔ x ∈ W ∩ E₃ :=
          iff_of_eq (congrArg (x ∈ ·) hW_eq)
        simpa [Y_n, hx] using hmem
      · by_cases hθ : θ_0 ∈ O <;> simp [Y_n, hx, hθ]
    rw [hpre]
    refine (hW_open.measurableSet.inter hE₃_meas).union ?_
    by_cases hθ : θ_0 ∈ O
    · simp only [hθ, ↓reduceIte]; exact hE₃_meas.compl
    · simp only [hθ, ↓reduceIte]; exact MeasurableSet.empty
  have hYn_cauchy : ∀ x : Vec3, CauchySeq (fun n : ℕ => Y_n n x) := by
    intro x
    by_cases hx : x ∈ E₃
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hs_seq_tend0.const_mul K_k))
        (ε / 2) (by simpa using half_pos hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hN0 : K_k * s_seq N < ε / 2 := by
        have h := hN N le_rfl
        rw [Real.dist_eq, mul_zero, sub_zero, abs_of_pos (mul_pos hKk_pos (hs_seq_Ioc N).1)] at h
        exact h
      have hNm : dist (Y_n m x) (Y_n N x) < ε / 2 := by
        dsimp [Y_n]; simp only [hx, ↓reduceIte]
        have hb := hg_ray_lip x hx (hs_seq_Ioc m).1 (hs_seq_anti hm) (hs_seq_Ioc N).2
        have hle : K_k * (s_seq N - s_seq m) ≤ K_k * s_seq N :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (hs_seq_Ioc m).1.le) hKk_pos.le
        exact lt_of_le_of_lt (hb.trans hle) hN0
      have hNn : dist (Y_n n x) (Y_n N x) < ε / 2 := by
        dsimp [Y_n]; simp only [hx, ↓reduceIte]
        have hb := hg_ray_lip x hx (hs_seq_Ioc n).1 (hs_seq_anti hn) (hs_seq_Ioc N).2
        have hle : K_k * (s_seq N - s_seq n) ≤ K_k * s_seq N :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (hs_seq_Ioc n).1.le) hKk_pos.le
        exact lt_of_le_of_lt (hb.trans hle) hN0
      exact lt_of_le_of_lt (dist_triangle_right _ _ (Y_n N x))
        (by linarith only [hNm, hNn])
    · have hconst : (fun n : ℕ => Y_n n x) = fun _ => θ_0 := by ext n <;> simp [Y_n, hx]
      rw [hconst]; exact cauchySeq_const θ_0
  let Y_inf : Vec3 → ℝ × ℝ := fun x => limUnder atTop (fun n : ℕ => Y_n n x)
  have hY_inf_tend : ∀ x : Vec3, Tendsto (fun n : ℕ => Y_n n x) atTop (nhds (Y_inf x)) :=
    fun x => (hYn_cauchy x).tendsto_limUnder
  have hY_inf_meas : Measurable Y_inf :=
    measurable_of_tendsto_metrizable hYn_meas (tendsto_pi_nhds.mpr hY_inf_tend)
  have hY_inf_ball : ∀ x ∈ E₃, Y_inf x ∈ Metric.closedBall θ_0 (δ_y / 2) := by
    intro x hx
    refine Metric.isClosed_closedBall.mem_of_tendsto (hY_inf_tend x) ?_
    refine Eventually.of_forall fun n => ?_
    dsimp [Y_n]; simp only [hx, ↓reduceIte, g_ray]
    exact (hray x hx (s_seq n) (hs_seq_Ioc n)).2.2.2.1
  have hY_inf_s_drift : ∀ x ∈ E₃, ∀ s_d ∈ Set.Ioc (0 : ℝ) τ_small,
      dist (g_ray x s_d) (Y_inf x) ≤ K_k * s_d := by
    intro x hx s_d hs_d
    obtain ⟨N, hN⟩ := exists_nat_gt (τ_small / s_d)
    have hev : ∀ᶠ n : ℕ in atTop, dist (g_ray x s_d) (Y_n n x) ≤ K_k * s_d := by
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp [Y_n]; simp only [hx, ↓reduceIte]
      have hsn_le : s_seq n ≤ s_d := by
        dsimp [s_seq]
        rw [div_le_iff₀ (by positivity)]
        have h1 : τ_small < (N : ℝ) * s_d := (div_lt_iff₀ hs_d.1).mp hN
        have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_le (α := ℝ)).mpr hn]
        nlinarith only [h1, h2, hs_d.1]
      rw [dist_comm]
      exact (hg_ray_lip x hx (hs_seq_Ioc n).1 hsn_le hs_d.2).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ (hs_seq_Ioc n).1.le) hKk_pos.le)
    exact le_of_tendsto (tendsto_const_nhds.dist (hY_inf_tend x)) hev
  have hY_inf_v_drift : ∀ x ∈ E₃, ∀ s_d ∈ Set.Ioc (0 : ℝ) τ_small,
      let z := Φ (joinTimeSpatial4 (B.f x - s_d) x)
      dist (z 2, z 3) (Y_inf x) ≤ K_k ^ 2 * (-z 1) := by
    intro x hx s_d hs_d z
    have hsd_le : s_d ≤ K_k * (-z 1) := by
      have hv_hi := (hray x hx s_d hs_d).2.2.2.2.2.2.2
      have h1 : K_k⁻¹ * s_d ≤ -z 1 := by linarith only [hv_hi]
      calc s_d = K_k * (K_k⁻¹ * s_d) := by field_simp [hKk_pos.ne']
        _ ≤ K_k * (-z 1) := mul_le_mul_of_nonneg_left h1 hKk_pos.le
    calc dist (z 2, z 3) (Y_inf x)
        ≤ K_k * s_d := hY_inf_s_drift x hx s_d hs_d
      _ ≤ K_k * (K_k * (-z 1)) := mul_le_mul_of_nonneg_left hsd_le hKk_pos.le
      _ = K_k ^ 2 * (-z 1) := by ring
  -- Fixed-depth 4D slab Jacobian pushforward bound `ν ≤ C_ν • volume`
  let ν : Measure (ℝ × ℝ) := (volume.restrict E₃).map Y_inf
  have hν_univ : ν Set.univ < ⊤ := by
    rw [Measure.map_apply hY_inf_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact hE₃_fin
  have hν_pos : 0 < ν (Metric.closedBall θ_0 (δ_y / 2)) := by
    rw [Measure.map_apply hY_inf_meas Metric.isClosed_closedBall.measurableSet,
      Measure.restrict_apply (hY_inf_meas Metric.isClosed_closedBall.measurableSet)]
    have heq : Y_inf ⁻¹' Metric.closedBall θ_0 (δ_y / 2) ∩ E₃ = E₃ :=
      Set.inter_eq_right.mpr hY_inf_ball
    rw [heq]; exact hE₃_pos
  let C_ball : ℝ := (16 * K_k * δ_u) / c_jac
  have hC_ball_nn : 0 ≤ C_ball := by dsimp [C_ball]; positivity
  have hν_ball : ∀ (x₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      ν (Metric.closedBall x₀ r) ≤ ENNReal.ofReal (C_ball * r ^ 2) := by
    intro x₀ r hr_pos hr_le1
    let A : Set Vec3 := Y_inf ⁻¹' Metric.closedBall x₀ r ∩ E₃
    have hA_meas : MeasurableSet A :=
      (hY_inf_meas Metric.isClosed_closedBall.measurableSet).inter hE₃_meas
    have hν_eq : ν (Metric.closedBall x₀ r) = volume A := by
      rw [Measure.map_apply hY_inf_meas Metric.isClosed_closedBall.measurableSet,
        Measure.restrict_apply (hY_inf_meas Metric.isClosed_closedBall.measurableSet)]
    let c_depth : ℝ := min (τ_small / 2) (1 / K_k)
    have hc_depth_pos : 0 < c_depth := lt_min (half_pos hτ_pos) (by positivity)
    let s_r : ℝ := c_depth * r
    have hsr_pos : 0 < s_r := mul_pos hc_depth_pos hr_pos
    have hsr_le_τ : s_r ≤ τ_small := by
      calc s_r ≤ (τ_small / 2) * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le
        _ ≤ (τ_small / 2) * 1 := mul_le_mul_of_nonneg_left hr_le1 (by positivity)
        _ ≤ τ_small := by linarith only [hτ_pos]
    have hKk_sr_le : K_k * s_r ≤ r := by
      calc K_k * s_r ≤ K_k * ((1 / K_k) * r) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le) hKk_pos.le
        _ = r := by field_simp [hKk_pos.ne']
    have hf_meas : Measurable B.f := B.hf_lip.continuous.measurable
    let e_sh := graphShearEquiv4 B.f hf_meas
    let R_sh : Set (ℝ × Vec3) := Set.Ioo (0 : ℝ) s_r ×ˢ A
    have hR_meas : MeasurableSet R_sh := isOpen_Ioo.measurableSet.prod hA_meas
    let S_4D : Set Vec4 := e_sh '' R_sh
    have hS_meas : MeasurableSet S_4D :=
      e_sh.measurableEmbedding.measurableSet_image' hR_meas
    have hS_vol : volume S_4D = ENNReal.ofReal s_r * volume A := by
      have hmp := measurePreserving_graphShearEquiv4 B.f hf_meas
      have hpre_eq : e_sh ⁻¹' S_4D = R_sh := Set.preimage_image_eq R_sh e_sh.injective
      rw [← hmp.measure_preimage hS_meas.nullMeasurableSet, hpre_eq]
      change (volume.prod volume) (Set.Ioo (0 : ℝ) s_r ×ˢ A) = _
      rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo, sub_zero]
    have hS_sub_U : S_4D ⊆ collarUnderGraphOpen4 B H i := by
      rintro _ ⟨⟨s, x⟩, ⟨hs, hxA⟩, rfl⟩
      rw [graphShearEquiv4_apply, scc_joinTimeSpatial4_eq]
      exact (hray x hxA.2 s ⟨hs.1, hs.2.le.trans hsr_le_τ⟩).1
    have hjac_lo : ENNReal.ofReal (c_jac * s_r) * volume A ≤ volume (Φ '' S_4D) := by
      have hΦ_fd : ∀ q ∈ S_4D, HasFDerivWithinAt Φ (fderiv ℝ Φ q) S_4D q := fun q hq =>
        (((hΦ_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds (hS_sub_U hq))).differentiableAt
          one_ne_zero).hasFDerivAt.hasFDerivWithinAt
      rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS_meas hΦ_fd (hbij.mono hS_sub_U)]
      have hdet_ge : ∀ q ∈ S_4D, ENNReal.ofReal c_jac ≤ ENNReal.ofReal |(fderiv ℝ Φ q).det| := by
        rintro _ ⟨⟨s, x⟩, ⟨hs, hxA⟩, rfl⟩
        rw [graphShearEquiv4_apply, scc_joinTimeSpatial4_eq]
        exact ENNReal.ofReal_le_ofReal (hray x hxA.2 s ⟨hs.1, hs.2.le.trans hsr_le_τ⟩).2.1
      calc ENNReal.ofReal (c_jac * s_r) * volume A
          = ENNReal.ofReal c_jac * (ENNReal.ofReal s_r * volume A) := by
              rw [ENNReal.ofReal_mul hc_jac_pos.le, mul_assoc]
        _ = ∫⁻ _ in S_4D, ENNReal.ofReal c_jac ∂volume := by
              rw [setLIntegral_const, hS_vol]
        _ ≤ ∫⁻ q in S_4D, ENNReal.ofReal |(fderiv ℝ Φ q).det| ∂volume :=
              setLIntegral_mono' hS_meas hdet_ge
    let Box_r : Set (ℝ × (ℝ × (ℝ × ℝ))) :=
      Set.Icc (-(K_k * s_r)) 0 ×ˢ
        (Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ×ˢ Metric.closedBall x₀ (2 * r))
    have hBox_meas : MeasurableSet Box_r :=
      isClosed_Icc.measurableSet.prod
        (isClosed_Icc.measurableSet.prod Metric.isClosed_closedBall.measurableSet)
    have himg_sub : Φ '' S_4D ⊆ splitSliceVEquiv4 ⁻¹' Box_r := by
      rintro _ ⟨_, ⟨⟨s, x⟩, ⟨hs, hxA⟩, rfl⟩, rfl⟩
      rw [graphShearEquiv4_apply, scc_joinTimeSpatial4_eq]
      have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) τ_small := ⟨hs.1, hs.2.le.trans hsr_le_τ⟩
      obtain ⟨_, _, hu_z, _, _, _, hv_lo, hv_hi⟩ := hray x hxA.2 s hs_Ioc
      let z := Φ (joinTimeSpatial4 (B.f x - s) x)
      have hz_eq : splitSliceVEquiv4 z = (z 1, (z 0, (z 2, z 3))) := rfl
      change splitSliceVEquiv4 z ∈ Box_r
      rw [hz_eq]
      have hv_in : z 1 ∈ Set.Icc (-(K_k * s_r)) 0 := by
        have h1 : -(K_k * s_r) ≤ -(K_k * s) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hs.2.le hKk_pos.le)
        have h2 : -(K_k⁻¹ * s) ≤ (0 : ℝ) :=
          neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hKk_pos.le) hs.1.le)
        exact ⟨h1.trans hv_lo, hv_hi.trans h2⟩
      have hy_in : (z 2, z 3) ∈ Metric.closedBall x₀ (2 * r) := by
        rw [Metric.mem_closedBall]
        calc dist (z 2, z 3) x₀
            ≤ dist (g_ray x s) (Y_inf x) + dist (Y_inf x) x₀ := dist_triangle _ _ _
          _ ≤ K_k * s + r := add_le_add (hY_inf_s_drift x hxA.2 s hs_Ioc)
              (Metric.mem_closedBall.mp hxA.1)
          _ ≤ K_k * s_r + r :=
              add_le_add (mul_le_mul_of_nonneg_left hs.2.le hKk_pos.le) le_rfl
          _ ≤ r + r := add_le_add hKk_sr_le le_rfl
          _ = 2 * r := by ring
      exact ⟨hv_in, hu_z, hy_in⟩
    have hvol_hi : volume (Φ '' S_4D) ≤
        ENNReal.ofReal (c_jac * s_r) * ENNReal.ofReal (C_ball * r ^ 2) := by
      calc volume (Φ '' S_4D)
          ≤ volume (splitSliceVEquiv4 ⁻¹' Box_r) := measure_mono himg_sub
        _ = volume Box_r :=
            measurePreserving_splitSliceVEquiv4.measure_preimage hBox_meas.nullMeasurableSet
        _ = volume (Set.Icc (-(K_k * s_r)) 0) *
              (volume (Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2)) *
                volume (Metric.closedBall x₀ (2 * r))) := by
            change ((volume : Measure ℝ).prod (volume : Measure (ℝ × (ℝ × ℝ)))) Box_r = _
            rw [MeasureTheory.Measure.prod_prod]
            congr 1
            change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) _ = _
            exact MeasureTheory.Measure.prod_prod _ _
        _ = ENNReal.ofReal (c_jac * s_r) * ENNReal.ofReal (C_ball * r ^ 2) := by
            rw [Real.volume_Icc, Real.volume_Icc,
              volume_closedBall_plane x₀ (by positivity : (0 : ℝ) ≤ 2 * r)]
            have hd1 : (0 : ℝ) - -(K_k * s_r) = K_k * s_r := by ring
            have hd2 : (u_0 + δ_u / 2) - (u_0 - δ_u / 2) = δ_u := by ring
            rw [hd1, hd2, ← ENNReal.ofReal_mul hδ_u_pos.le,
              ← ENNReal.ofReal_mul (mul_pos hKk_pos hsr_pos).le,
              ← ENNReal.ofReal_mul (mul_pos hc_jac_pos hsr_pos).le]
            congr 1
            dsimp [C_ball]
            field_simp [hc_jac_pos.ne']
            ring
    have hc_ne0 : ENNReal.ofReal (c_jac * s_r) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos hc_jac_pos hsr_pos)).ne'
    have hc_netop : ENNReal.ofReal (c_jac * s_r) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ν (Metric.closedBall x₀ r) = volume A := hν_eq
      _ = (ENNReal.ofReal (c_jac * s_r))⁻¹ * (ENNReal.ofReal (c_jac * s_r) * volume A) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
      _ ≤ (ENNReal.ofReal (c_jac * s_r))⁻¹ *
            (ENNReal.ofReal (c_jac * s_r) * ENNReal.ofReal (C_ball * r ^ 2)) :=
          mul_le_mul_right (hjac_lo.trans hvol_hi) _
      _ = ENNReal.ofReal (C_ball * r ^ 2) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
  have hν_le := measure_le_smul_volume_of_closedBall_plane ν hC_ball_nn hν_ball
  let : IsFiniteMeasure ν := ⟨hν_univ⟩
  obtain ⟨J, d₀, r₀, hJ_comp, hJ_sub, hJ_vol_pos, hd₀_pos, hr₀_pos, hdens⟩ :=
    exists_compact_lower_density_subset_plane ν (isCompact_closedBall θ_0 (δ_y / 2)) hν_le hν_pos
  exact ⟨Y_inf, 25 * C_ball, J, d₀, r₀, hY_inf_meas, by positivity, hY_inf_ball, hY_inf_v_drift,
    hν_univ, hν_le, hJ_comp, hJ_sub, hJ_vol_pos, hd₀_pos, hr₀_pos, hdens⟩

/-! ## Section 5: Clamped Base Incoming Shear `F₀`, Smooth `u`-Gronwall & `L^p` Collar Error -/

private lemma sq_one_add_four_le_five (a b c d : ℝ) :
    (1 + ((a + b) + (c + d))) ^ 2 ≤ 5 * (1 + ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2))) := by
  nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (1 - c), sq_nonneg (1 - d),
    sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma sq_one_add_four_abs_le_five (a b c d : ℝ) :
    (1 + ((|a| + |b|) + (|c| + |d|))) ^ 2 ≤ 5 * (1 + ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2))) := by
  have h := sq_one_add_four_le_five |a| |b| |c| |d|
  rwa [sq_abs, sq_abs, sq_abs, sq_abs] at h

private lemma sq_four_le_five_one_add_sq (a b c d : ℝ) :
    ((a + b) + (c + d)) ^ 2 ≤ 5 * (1 + ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2))) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma sq_four_abs_le_five_one_add_sq (a b c d : ℝ) :
    ((|a| + |b|) + (|c| + |d|)) ^ 2 ≤ 5 * (1 + ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2))) := by
  have h := sq_four_le_five_one_add_sq |a| |b| |c| |d|
  rwa [sq_abs, sq_abs, sq_abs, sq_abs] at h

private lemma one_add_four_sq_le_sq_abs (a b c d : ℝ) :
    1 + ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)) ≤ (1 + ((|a| + |b|) + (|c| + |d|))) ^ 2 := by
  have ha := abs_nonneg a; have hb := abs_nonneg b
  have hc := abs_nonneg c; have hd := abs_nonneg d
  have h : 1 + ((|a| ^ 2 + |b| ^ 2) + (|c| ^ 2 + |d| ^ 2)) ≤
      (1 + ((|a| + |b|) + (|c| + |d|))) ^ 2 := by nlinarith
  rwa [sq_abs, sq_abs, sq_abs, sq_abs] at h

/-- Longitudinal comparison on any compact interval in the collar. -/
lemma longitudinal_comparison
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u_0 u v lo hi δ_u C_H : ℝ} {y : ℝ × ℝ}
    (hCH_pos : 0 < C_H) (hu0_3 : u_0 ∈ Set.Icc lo hi) (hu : u ∈ Set.Icc lo hi)
    (hdu_abs : |u_0 - u| ≤ 3 * δ_u)
    (htar : ∀ t ∈ Set.Icc lo hi, mkNullVec4 t v y ∈ (collarChart4 H i).target)
    (hbound : ∀ t ∈ Set.Icc lo hi, ∀ A D : Fin 2,
      |pderiv4 0 (fun r => χ_chart H i r A D) (mkNullVec4 t v y)| ≤
        C_H * (1 + ∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i (mkNullVec4 t v y) E F|)) :
    (∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u_0 v y) A D|) ≤
      3 * Real.exp (15 * C_H * δ_u) *
        (1 + ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v y) A D|) := by
    let I_u3 := Set.Icc lo hi
    let K_exp := 3 * Real.exp (15 * C_H * δ_u)
    let F₀ := fun w z => ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u_0 w z) A D|
    have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    let S_sq : ℝ → ℝ := fun u' =>
      1 + ∑ A : Fin 2, ∑ D : Fin 2, (χ_chart H i (mkNullVec4 u' v y) A D) ^ 2
    have hS_ge1 : ∀ u' : ℝ, 1 ≤ S_sq u' := fun u' => by
      dsimp [S_sq]
      linarith [Finset.sum_nonneg fun A (_ : A ∈ Finset.univ) =>
        Finset.sum_nonneg fun D (_ : D ∈ Finset.univ) =>
          sq_nonneg (χ_chart H i (mkNullVec4 u' v y) A D)]
    let S_sq' : ℝ → ℝ := fun u' =>
      ∑ A : Fin 2, ∑ D : Fin 2,
        2 * χ_chart H i (mkNullVec4 u' v y) A D *
          pderiv4 0 (fun r => χ_chart H i r A D) (mkNullVec4 u' v y)
    let g_log : ℝ → ℝ := fun u' => Real.log (S_sq u')
    let g_log' : ℝ → ℝ := fun u' => S_sq' u' / S_sq u'
    have hg_hd : ∀ u' ∈ I_u3, HasDerivAt g_log (g_log' u') u' := by
      intro u' hu'
      have hγ_eq : (fun t : ℝ => mkNullVec4 t v y) =
          fun t : ℝ => mkNullVec4 0 v y + t • basisVec4 0 := by
        ext t μ; fin_cases μ <;> simp [mkNullVec4_0, mkNullVec4_1, mkNullVec4_2, mkNullVec4_3,
          basisVec4_apply]
      have hγ_hd : HasDerivAt (fun t : ℝ => mkNullVec4 t v y) (basisVec4 0) u' := by
        rw [hγ_eq]
        simpa using ((hasDerivAt_id u').smul_const (basisVec4 0)).const_add (mkNullVec4 0 v y)
      have hAD_hd : ∀ A D : Fin 2,
          HasDerivAt (fun t : ℝ => (χ_chart H i (mkNullVec4 t v y) A D) ^ 2)
            (2 * χ_chart H i (mkNullVec4 u' v y) A D *
              pderiv4 0 (fun r => χ_chart H i r A D) (mkNullVec4 u' v y)) u' := by
        intro A D
        have hd_z : DifferentiableAt ℝ (fun r => χ_chart H i r A D) (mkNullVec4 u' v y) :=
          ((contDiffAt_χ_chart H i (htar u' hu') A D).of_le hle1).differentiableAt
            one_ne_zero
        have hc : HasDerivAt (fun t : ℝ => χ_chart H i (mkNullVec4 t v y) A D)
            (pderiv4 0 (fun r => χ_chart H i r A D) (mkNullVec4 u' v y)) u' := by
          have hcomp := hd_z.hasFDerivAt.comp_hasDerivAt u' hγ_hd
          exact hcomp
        have hmul := hc.mul hc
        refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by ring)
        dsimp; ring
      have hsum_hd : HasDerivAt S_sq (S_sq' u') u' := by
        have h4 := ((hAD_hd 0 0).add (hAD_hd 0 1)).add ((hAD_hd 1 0).add (hAD_hd 1 1))
        have h5 := (hasDerivAt_const u' (1 : ℝ)).add h4
        refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
        · dsimp [S_sq]; simp only [Fin.sum_univ_two]
        · dsimp [S_sq']; simp only [Fin.sum_univ_two]; ring
      exact hsum_hd.log (by linarith only [hS_ge1 u'])
    have hg_bound : ∀ u' ∈ I_u3, |g_log' u'| ≤ 10 * C_H := by
      intro u' hu'
      let z := mkNullVec4 u' v y
      let F_u : ℝ := ∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|
      have hdu_bd : ∀ A D : Fin 2,
          |pderiv4 0 (fun r => χ_chart H i r A D) z| ≤ C_H * (1 + F_u) := fun A D =>
        hbound u' hu' A D
      have hcs5 : (1 + F_u) ^ 2 ≤ 5 * S_sq u' := by
        dsimp [F_u, S_sq, z]
        simp only [Fin.sum_univ_two]
        exact sq_one_add_four_abs_le_five _ _ _ _
      have hS'_le : |S_sq' u'| ≤ 10 * C_H * S_sq u' := by
        have h1 : |S_sq' u'| ≤
            ∑ A : Fin 2, ∑ D : Fin 2, 2 * |χ_chart H i z A D| * (C_H * (1 + F_u)) := by
          dsimp [S_sq', z]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D _ => ?_)
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
          exact mul_le_mul_of_nonneg_left (hdu_bd A D) (mul_nonneg zero_le_two (abs_nonneg _))
        have h2 : (∑ A : Fin 2, ∑ D : Fin 2, 2 * |χ_chart H i z A D| * (C_H * (1 + F_u))) =
            2 * C_H * F_u * (1 + F_u) := by
          dsimp [F_u]; simp only [Fin.sum_univ_two]; ring
        have hFu_nn : 0 ≤ F_u :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h3 : 2 * C_H * F_u * (1 + F_u) ≤ 2 * C_H * (1 + F_u) ^ 2 := by
          nlinarith only [hCH_pos, hFu_nn]
        nlinarith only [h1, h2, h3, hcs5, hCH_pos]
      dsimp [g_log']
      rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (hS_ge1 u')),
        div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hS_ge1 u'))]
      exact hS'_le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u' hu' => (hg_hd u' hu').hasDerivWithinAt)
      (fun u' hu' => by rw [Real.norm_eq_abs]; exact hg_bound u' hu')
      (convex_Icc _ _) hu hu0_3
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hlog_diff : Real.log (S_sq u_0) ≤ Real.log (S_sq u) + 30 * C_H * δ_u := by
      have h1 : g_log u_0 - g_log u ≤ |g_log u_0 - g_log u| := le_abs_self _
      have h2 : 10 * C_H * |u_0 - u| ≤ 30 * C_H * δ_u := by nlinarith only [hCH_pos, hdu_abs]
      dsimp [g_log] at h1 hmvt
      linarith only [h1, hmvt, h2]
    have hS_exp : S_sq u_0 ≤ Real.exp (30 * C_H * δ_u) * S_sq u := by
      have hexp := Real.exp_le_exp.mpr hlog_diff
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (hS_ge1 u_0)),
        Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one (hS_ge1 u)), mul_comm] at hexp
      exact hexp
    have hF0_sq : (F₀ v y) ^ 2 ≤ 5 * S_sq u_0 := by
      dsimp [F₀]
      dsimp [S_sq]; simp only [Fin.sum_univ_two]
      exact sq_four_abs_le_five_one_add_sq _ _ _ _
    let R_u : ℝ := 1 + ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v y) A D|
    have hRu_pos : 0 < R_u := by
      dsimp [R_u]
      linarith [Finset.sum_nonneg fun A (_ : A ∈ Finset.univ) =>
        Finset.sum_nonneg fun D (_ : D ∈ Finset.univ) =>
          abs_nonneg (χ_chart H i (mkNullVec4 u v y) A D)]
    have hSu_le_Ru : S_sq u ≤ R_u ^ 2 := by
      dsimp [S_sq, R_u]; simp only [Fin.sum_univ_two]
      exact one_add_four_sq_le_sq_abs _ _ _ _
    have hK_sq : K_exp ^ 2 = 9 * Real.exp (30 * C_H * δ_u) := by
      dsimp [K_exp]
      have hexp2 : Real.exp (15 * C_H * δ_u) * Real.exp (15 * C_H * δ_u) =
          Real.exp (30 * C_H * δ_u) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith only [hexp2]
    have hsq_all : (F₀ v y) ^ 2 ≤ (K_exp * R_u) ^ 2 := by
      have hexp_pos : 0 < Real.exp (30 * C_H * δ_u) := Real.exp_pos _
      calc (F₀ v y) ^ 2 ≤ 5 * S_sq u_0 := hF0_sq
        _ ≤ 5 * (Real.exp (30 * C_H * δ_u) * S_sq u) :=
            mul_le_mul_of_nonneg_left hS_exp (by norm_num)
        _ ≤ 9 * (Real.exp (30 * C_H * δ_u) * R_u ^ 2) := by
            nlinarith only [hexp_pos, hSu_le_Ru, hS_ge1 u]
        _ = (K_exp * R_u) ^ 2 := by nlinarith only [hK_sq]
    have hF0_nn_pt : 0 ≤ F₀ v y := by dsimp [F₀]; positivity
    have hKR_pos : 0 < K_exp * R_u := mul_pos (by dsimp [K_exp]; positivity) hRu_pos
    nlinarith only [hsq_all, hF0_nn_pt, hKR_pos]

set_option maxHeartbeats 400000 in
/-- Clamped base-generator incoming shear `F₀(v, y)` on `(-H.δ₀ / 2, 0) × ℝ²` together with the
smooth `u`-Gronwall comparison `F₀(v, y) ≤ K_exp * (1 + ∑ |χ_chart(u, v, y)|)` along `e_3 = ∂_u`
in the `b_v dv` double-null gauge. -/
lemma clampedBaseShearF0_and_u_gronwall4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u_0 δ_u : ℝ} {θ_0 : ℝ × ℝ} {δ_y C_H : ℝ} {h_env : ℝ → ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_y_pos : 0 < δ_y) (hCH_pos : 0 < C_H)
    (hu_box : Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ Set.Ioo H.u_min H.u_f)
    (hθ_box : Metric.closedBall (prodToVec2 θ_0) (8 * δ_y) ⊆ (H.e_chart i).target)
    (hh_ge1 : ∀ v ∈ Set.Ico (-(H.δ₀ / 2)) 0, 1 ≤ h_env v)
    (hχ_strip : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_y) →
        ∀ A D : Fin 2,
          |χ_chart H i z A D| ≤ h_env (z 1) ∧
          (∀ E : Fin 2, |pderiv4 (angIdx4 E) (fun r => χ_chart H i r A D) z| ≤ h_env (z 1)) ∧
          |pderiv4 0 (fun r => χ_chart H i r A D) z| ≤
            C_H * (1 + ∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|)) :
    let c₀ : ℝ := 8
    let K_exp : ℝ := 3 * Real.exp (15 * C_H * δ_u)
    ∃ F₀ : ℝ → (ℝ × ℝ) → ℝ,
      0 < c₀ ∧ 0 < K_exp ∧
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => F₀ p.1 p.2)
        (Set.Ioo (-(H.δ₀ / 2)) 0 ×ˢ Set.univ) ∧
      (∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, Measurable (F₀ v)) ∧
      (∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y : ℝ × ℝ, 0 ≤ F₀ v y) ∧
      (∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y : ℝ × ℝ, F₀ v y ≤ c₀ * h_env v) ∧
      (∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y₁ y₂ : ℝ × ℝ,
        |F₀ v y₁ - F₀ v y₂| ≤ c₀ * h_env v * dist y₁ y₂) ∧
      (∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y ∈ Metric.closedBall θ_0 (3 * δ_y),
        F₀ v y = ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u_0 v y) A D|) ∧
      (∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0,
        ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
        ∀ y ∈ Metric.closedBall θ_0 (2 * δ_y),
          F₀ v y ≤ K_exp * (1 + ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v y) A D|)) := by
  intro c₀ K_exp
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let cl1 : ℝ → ℝ → ℝ → ℝ := fun c r a => max (c - r) (min (c + r) a)
  let cl2 : (ℝ × ℝ) → (ℝ × ℝ) := fun y => (cl1 θ_0.1 (3 * δ_y) y.1, cl1 θ_0.2 (3 * δ_y) y.2)
  have hcl2_cont : Continuous cl2 :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hcl1_dist : ∀ (c r a b : ℝ), |cl1 c r a - cl1 c r b| ≤ |a - b| := by
    intro c r a b; dsimp [cl1]
    have hmin : |min (c + r) a - min (c + r) b| ≤ |a - b| := by
      rcases le_total (c + r) a with ha | ha <;> rcases le_total (c + r) b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_right hb]
    let ma := min (c + r) a
    let mb := min (c + r) b
    change |max (c - r) ma - max (c - r) mb| ≤ |a - b|
    refine le_trans ?_ hmin
    rcases le_total (c - r) ma with ha | ha <;> rcases le_total (c - r) mb with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left ha, max_eq_left hb]
  have hcl2_dist : ∀ y₁ y₂ : ℝ × ℝ, dist (cl2 y₁) (cl2 y₂) ≤ dist y₁ y₂ := by
    intro y₁ y₂
    simp only [Prod.dist_eq, Real.dist_eq, cl2]
    exact max_le ((hcl1_dist _ _ _ _).trans (le_max_left _ _))
      ((hcl1_dist _ _ _ _).trans (le_max_right _ _))
  have hcl2_mem : ∀ y : ℝ × ℝ, cl2 y ∈ Metric.closedBall θ_0 (3 * δ_y) := by
    intro y; rw [Metric.mem_closedBall, Prod.dist_eq]
    have h1 : ∀ c x : ℝ, |cl1 c (3 * δ_y) x - c| ≤ 3 * δ_y := by
      intro c x; dsimp [cl1]; rw [abs_le]
      refine ⟨by linarith [le_max_left (c - 3 * δ_y) (min (c + 3 * δ_y) x)], ?_⟩
      have hm : max (c - 3 * δ_y) (min (c + 3 * δ_y) x) ≤ c + 3 * δ_y :=
        max_le (by linarith only [hδ_y_pos]) (min_le_left _ _)
      linarith only [hm]
    exact max_le (by simpa [Real.dist_eq] using h1 θ_0.1 y.1)
      (by simpa [Real.dist_eq] using h1 θ_0.2 y.2)
  have hcl2_id : ∀ y ∈ Metric.closedBall θ_0 (3 * δ_y), cl2 y = y := by
    intro y hy; rw [Metric.mem_closedBall, Prod.dist_eq] at hy
    have hy1 := abs_le.mp
      (show |y.1 - θ_0.1| ≤ 3 * δ_y by simpa [Real.dist_eq] using le_trans (le_max_left _ _) hy)
    have hy2 := abs_le.mp
      (show |y.2 - θ_0.2| ≤ 3 * δ_y by simpa [Real.dist_eq] using le_trans (le_max_right _ _) hy)
    ext <;> dsimp [cl2, cl1] <;> rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  let F₀ : ℝ → (ℝ × ℝ) → ℝ := fun v y =>
    ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u_0 v (cl2 y)) A D|
  have hu0_4 : u_0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
    ⟨by linarith only [hδ_u_pos], by linarith only [hδ_u_pos]⟩
  have hmk_targ : ∀ u' ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u),
      ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ q ∈ Metric.closedBall θ_0 (4 * δ_y),
      mkNullVec4 u' v q ∈ (collarChart4 H i).target := by
    intro u' hu' v hv q hq
    rw [← mkCollarVec4_eq_mkNullVec4]
    have hv_ioo : v ∈ Set.Ioo (-H.δ₀) 0 := ⟨by linarith [hv.1, H.hδ₀_pos], hv.2⟩
    have hq_tgt : prodToVec2 q ∈ (H.e_chart i).target := by
      refine hθ_box ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖prodToVec2 q - prodToVec2 θ_0‖ ≤ 2 * dist q θ_0 := norm_prodToVec2_sub_le q θ_0
        _ ≤ 2 * (4 * δ_y) := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hq) zero_le_two
        _ = 8 * δ_y := by ring
    exact ⟨hu_box hu', hv_ioo, hq_tgt⟩
  have hF_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => F₀ p.1 p.2)
      (Set.Ioo (-(H.δ₀ / 2)) 0 ×ˢ Set.univ) := by
    have hmk_c : Continuous (fun p : ℝ × (ℝ × ℝ) => mkNullVec4 u_0 p.1 (cl2 p.2)) :=
      continuous_mkNullVec4.comp
        ((continuous_const (y := u_0)).prodMk (continuous_fst.prodMk (hcl2_cont.comp continuous_snd)))
    rintro ⟨v, y⟩ ⟨hv, _⟩
    have hz_t : mkNullVec4 u_0 v (cl2 y) ∈ (collarChart4 H i).target :=
      hmk_targ u_0 hu0_4 v hv (cl2 y)
        (Metric.closedBall_subset_closedBall (by linarith only [hδ_y_pos]) (hcl2_mem y))
    have hca : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => F₀ p.1 p.2) (v, y) := by
      dsimp only [F₀]
      refine tendsto_finsetSum Finset.univ fun A _ =>
        tendsto_finsetSum Finset.univ fun D _ => ?_
      exact (contDiffAt_χ_chart H i hz_t A D).continuousAt.abs.tendsto.comp
        (hmk_c.tendsto (v, y))
    exact hca.continuousWithinAt
  have hF_meas : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, Measurable (F₀ v) := by
    intro v hv
    have hc : Continuous (F₀ v) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have hmem : (v, y) ∈ Set.Ioo (-(H.δ₀ / 2)) 0 ×ˢ (Set.univ : Set (ℝ × ℝ)) := ⟨hv, trivial⟩
      have hopen : IsOpen (Set.Ioo (-(H.δ₀ / 2)) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
        isOpen_Ioo.prod isOpen_univ
      exact ContinuousAt.comp (g := fun p : ℝ × (ℝ × ℝ) => F₀ p.1 p.2)
        (f := fun y' : ℝ × ℝ => (v, y'))
        (hF_cont.continuousAt (hopen.mem_nhds hmem))
        ((continuous_const.prodMk continuous_id).continuousAt (x := y))
    exact hc.measurable
  have hF_nn : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y : ℝ × ℝ, 0 ≤ F₀ v y := fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF_bdd : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y : ℝ × ℝ, F₀ v y ≤ c₀ * h_env v := by
    intro v hv y
    have hv_ico : v ∈ Set.Ico (-(H.δ₀ / 2)) 0 := ⟨hv.1.le, hv.2⟩
    have hq4 : cl2 y ∈ Metric.closedBall θ_0 (4 * δ_y) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_y_pos]) (hcl2_mem y)
    let z := mkNullVec4 u_0 v (cl2 y)
    obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply u_0 v (cl2 y)
    have hst := fun A D => (hχ_strip z (by dsimp [z]; rwa [m0]) (by dsimp [z]; rwa [m1])
      (by dsimp [z]; rw [m2, m3, Prod.mk.eta]; exact hq4) A D).1
    have hge1 := hh_ge1 v hv_ico
    dsimp [F₀, c₀]
    simp only [Fin.sum_univ_two]
    have h00 := hst 0 0; have h01 := hst 0 1; have h10 := hst 1 0; have h11 := hst 1 1
    dsimp [z] at h00 h01 h10 h11
    rw [m1] at h00 h01 h10 h11
    linarith only [h00, h01, h10, h11, hge1]
  have hF_lip : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y₁ y₂ : ℝ × ℝ,
      |F₀ v y₁ - F₀ v y₂| ≤ c₀ * h_env v * dist y₁ y₂ := by
    intro v hv y₁ y₂
    have hv_ico : v ∈ Set.Ico (-(H.δ₀ / 2)) 0 := ⟨hv.1.le, hv.2⟩
    have hge1 := hh_ge1 v hv_ico
    let q₁ := cl2 y₁
    let q₂ := cl2 y₂
    let v_seg : Vec4 := (q₂.1 - q₁.1) • basisVec4 2 + (q₂.2 - q₁.2) • basisVec4 3
    let seg : ℝ → Vec4 := fun t => mkNullVec4 u_0 v q₁ + t • v_seg
    have hseg_eq : ∀ t : ℝ, seg t = mkNullVec4 u_0 v (q₁ + t • (q₂ - q₁)) := by
      intro t; ext μ
      fin_cases μ <;> simp [seg, v_seg, mkNullVec4_0, mkNullVec4_1, mkNullVec4_2, mkNullVec4_3,
        basisVec4_apply]
    have hseg_mem4 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        q₁ + t • (q₂ - q₁) ∈ Metric.closedBall θ_0 (4 * δ_y) := by
      intro t ht
      have hconv := convex_closedBall θ_0 (3 * δ_y) (hcl2_mem y₁) (hcl2_mem y₂)
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hpt : (1 - t) • q₁ + t • q₂ = q₁ + t • (q₂ - q₁) := by ext <;> simp <;> ring
      rw [hpt] at hconv
      exact Metric.closedBall_subset_closedBall (by linarith only [hδ_y_pos]) hconv
    have hseg_targ : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ (collarChart4 H i).target := by
      intro t ht; rw [hseg_eq t]; exact hmk_targ u_0 hu0_4 v hv _ (hseg_mem4 t ht)
    have hseg_deriv : ∀ t : ℝ, HasDerivAt seg v_seg t := fun t => by
      simpa [seg] using ((hasDerivAt_id t).smul_const v_seg).const_add (mkNullVec4 u_0 v q₁)
    have heach_AD : ∀ A D : Fin 2,
        |(|χ_chart H i (mkNullVec4 u_0 v q₂) A D| - |χ_chart H i (mkNullVec4 u_0 v q₁) A D|)| ≤
          2 * h_env v * dist y₁ y₂ := by
      intro A D
      let g_fn : ℝ → ℝ := fun t => χ_chart H i (seg t) A D
      let dg_fn : ℝ → ℝ := fun t =>
        (q₂.1 - q₁.1) * pderiv4 2 (fun r => χ_chart H i r A D) (seg t) +
        (q₂.2 - q₁.2) * pderiv4 3 (fun r => χ_chart H i r A D) (seg t)
      have hg_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g_fn (dg_fn t) t := by
        intro t ht
        have hd_z : DifferentiableAt ℝ (fun r => χ_chart H i r A D) (seg t) :=
          (((contDiffAt_χ_chart H i (hseg_targ t ht) A D).of_le hle1).differentiableAt one_ne_zero)
        have hcomp := hd_z.hasFDerivAt.comp_hasDerivAt t (hseg_deriv t)
        have hval : (fderiv ℝ (fun r => χ_chart H i r A D) (seg t)) v_seg = dg_fn t := by
          dsimp [v_seg, dg_fn]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
        rwa [hval] at hcomp
      have hdg_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |dg_fn t| ≤ 2 * h_env v * dist y₁ y₂ := by
        intro t ht
        obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply u_0 v (q₁ + t • (q₂ - q₁))
        have hst_y := (hχ_strip (seg t) (by rw [hseg_eq t, m0]; exact hu0_4)
          (by rw [hseg_eq t, m1]; exact hv_ico)
          (by rw [hseg_eq t, m2, m3, Prod.mk.eta]; exact hseg_mem4 t ht) A D).2.1
        have hp2 := hst_y 0; have hp3 := hst_y 1
        simp only [angIdx4_zero, angIdx4_one] at hp2 hp3
        rw [hseg_eq t, m1] at hp2 hp3
        rw [← hseg_eq t] at hp2 hp3
        have hd1 : |q₂.1 - q₁.1| ≤ dist y₁ y₂ := by
          calc |q₂.1 - q₁.1| = dist q₁.1 q₂.1 := by rw [Real.dist_eq, abs_sub_comm]
            _ ≤ dist q₁ q₂ := le_max_left _ _
            _ ≤ dist y₁ y₂ := hcl2_dist y₁ y₂
        have hd2 : |q₂.2 - q₁.2| ≤ dist y₁ y₂ := by
          calc |q₂.2 - q₁.2| = dist q₁.2 q₂.2 := by rw [Real.dist_eq, abs_sub_comm]
            _ ≤ dist q₁ q₂ := le_max_right _ _
            _ ≤ dist y₁ y₂ := hcl2_dist y₁ y₂
        have m_a : |(q₂.1 - q₁.1) * pderiv4 2 (fun r => χ_chart H i r A D) (seg t)| ≤
            dist y₁ y₂ * h_env v := by
          rw [abs_mul]; exact mul_le_mul hd1 hp2 (abs_nonneg _) dist_nonneg
        have m_b : |(q₂.2 - q₁.2) * pderiv4 3 (fun r => χ_chart H i r A D) (seg t)| ≤
            dist y₁ y₂ * h_env v := by
          rw [abs_mul]; exact mul_le_mul hd2 hp3 (abs_nonneg _) dist_nonneg
        have htri := (abs_add_le _ _).trans (add_le_add m_a m_b)
        dsimp [dg_fn]; linarith only [htri]
      have hlip_g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hg_hd t ht).hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs]; exact hdg_le t ht)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hg0 : g_fn 0 = χ_chart H i (mkNullVec4 u_0 v q₁) A D := by simp [g_fn, seg]
      have hg1 : g_fn 1 = χ_chart H i (mkNullVec4 u_0 v q₂) A D := by
        dsimp [g_fn]; rw [hseg_eq 1]; congr 1; ext; simp
      rw [hg1, hg0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hlip_g
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans hlip_g
    rw [abs_sub_comm]
    have hF_diff : F₀ v y₂ - F₀ v y₁ =
        ∑ A : Fin 2, ∑ D : Fin 2,
          (|χ_chart H i (mkNullVec4 u_0 v q₂) A D| - |χ_chart H i (mkNullVec4 u_0 v q₁) A D|) := by
      dsimp [F₀, q₁, q₂]; simp only [Fin.sum_univ_two]; ring
    rw [hF_diff]
    calc |∑ A : Fin 2, ∑ D : Fin 2,
            (|χ_chart H i (mkNullVec4 u_0 v q₂) A D| - |χ_chart H i (mkNullVec4 u_0 v q₁) A D|)|
        ≤ ∑ A : Fin 2, ∑ D : Fin 2,
            |(|χ_chart H i (mkNullVec4 u_0 v q₂) A D| - |χ_chart H i (mkNullVec4 u_0 v q₁) A D|)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun A _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _A : Fin 2, ∑ _D : Fin 2, (2 * h_env v * dist y₁ y₂) :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun D _ => heach_AD A D
      _ = c₀ * h_env v * dist y₁ y₂ := by dsimp [c₀]; simp only [Fin.sum_univ_two]; ring
  -- Smooth `u`-Gronwall via `S_sq u' = 1 + ∑ χ_{AD}(u', v, y)^2` and 1D MVT on `log S_sq`
  have hu_gron : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0,
      ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ y ∈ Metric.closedBall θ_0 (2 * δ_y),
        F₀ v y ≤ K_exp * (1 + ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v y) A D|) := by
    intro v hv u hu y hy
    have hv_ico : v ∈ Set.Ico (-(H.δ₀ / 2)) 0 := ⟨hv.1.le, hv.2⟩
    have hy3 : y ∈ Metric.closedBall θ_0 (3 * δ_y) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_y_pos]) hy
    have hy4 : y ∈ Metric.closedBall θ_0 (4 * δ_y) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_y_pos]) hy
    let I_u3 : Set ℝ := Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u)
    have hu0_3 : u_0 ∈ I_u3 := ⟨by linarith only [hδ_u_pos], by linarith only [hδ_u_pos]⟩
    have hdu_abs : |u_0 - u| ≤ 3 * δ_u :=
      abs_le.mpr ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
    dsimp [F₀]
    rw [hcl2_id y hy3]
    refine longitudinal_comparison H i hCH_pos hu0_3 hu hdu_abs ?_ ?_
    · intro t ht
      exact hmk_targ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ v hv y hy4
    · intro t ht A D
      obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply t v y
      exact (hχ_strip (mkNullVec4 t v y)
        (by rw [m0]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (by rwa [m1]) (by rw [m2, m3, Prod.mk.eta]; exact hy4) A D).2.2
  exact ⟨F₀, by positivity, by dsimp [K_exp]; positivity, hF_cont, hF_meas, hF_nn, hF_bdd, hF_lip,
    fun v _ y hy => by dsimp [F₀]; rw [hcl2_id y hy], hu_gron⟩

open scoped Classical in
/-- `L^p` (`p = (min s 2).toReal ∈ (1, 2]`) integrability on `U_i_conn` of the windowed collar
error `E_w(w) = (1 + C_χy) (1 + √q + extMetricDerivSum4)`. -/
lemma integrable_sph_collar_error_Lp4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {U_i_conn : Set Vec4} (hUi_open : IsOpen U_i_conn)
    (hUi_sub : U_i_conn ⊆ collarUnderGraphOpen4 B H i)
    (hint_pd0 : IntegrableOn (fun w => pderiv4 0 (fun r => collarTransitionPhi4 B H i r 0) w)
      U_i_conn volume)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_y bT_lo bT_hi C_bdiv C_χy : ℝ}
    (hC_bdiv_pos : 0 < C_bdiv) (hC_χy_nn : 0 ≤ C_χy)
    (hq_bound : ∀ w ∈ U_i_conn,
      let z := collarTransitionPhi4 B H i w
      z 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 →
      z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_y) →
      sphLapseBT4 B H i z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) →
      0 ≤ sphBoostQ4 B H i z ∧
      sphBoostQ4 B H i z ≤ C_bdiv * pderiv4 0 (fun r => collarTransitionPhi4 B H i r 0) w) :
    let p : ℝ := (min s 2).toReal
    let Φ := collarTransitionPhi4 B H i
    let E_w : Vec4 → ℝ := fun w =>
      if w ∈ U_i_conn ∧
          (Φ w) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 ∧
          (Φ w) 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          ((Φ w) 2, (Φ w) 3) ∈ Metric.closedBall θ_0 (2 * δ_y) ∧
          sphLapseBT4 B H i (Φ w) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) then
        (1 + C_χy) * (1 + Real.sqrt (sphBoostQ4 B H i (Φ w)) + extMetricDerivSum4 g_ext B.c w)
      else 0
    Measurable E_w ∧
    (∀ w : Vec4, 0 ≤ E_w w) ∧
    Integrable (fun w => (E_w w) ^ p) (volume.restrict U_i_conn) := by
  intro p Φ E_w
  have hc0 : IsProperC0Extension4 g g_ext ι := h_ext.toProperC0
  obtain ⟨hp1, hp2, hdg_p_ug, _⟩ := integrableOn_extMetricDerivSum_rpow hs h_ext B
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  obtain ⟨hU_open, _, _, _, _, _, _, _, hΦ_smooth, _, _, hpos_time⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  have hUi_ug : U_i_conn ⊆ underGraphOpen4 B := fun w hw => (hUi_sub hw).1
  have hUi_box : U_i_conn ⊆ underGraphBox4 B :=
    hUi_ug.trans (underGraphOpen4_subset_box B)
  have hUi_fin : volume U_i_conn < ⊤ :=
    lt_of_le_of_lt (measure_mono hUi_box) (isCompact_underGraphBox4 B).measure_lt_top
  -- Continuity on `U_i_conn` of `Φ`, `b_T ∘ Φ`, `q ∘ Φ`, and `extMetricDerivSum4`
  have hΦ_c : ContinuousOn Φ U_i_conn := hΦ_smooth.continuousOn.mono hUi_sub
  have hbT_c : ContinuousOn (fun w => sphLapseBT4 B H i (Φ w)) U_i_conn := fun w hw =>
    (((contDiffAt_sphCurrent_fields4 hc0 B H i ⟨w, hUi_sub hw, rfl⟩).2.1.continuousAt.comp
      (hΦ_smooth.contDiffAt (hU_open.mem_nhds (hUi_sub hw))).continuousAt)).continuousWithinAt
  have hq_c : ContinuousOn (fun w => sphBoostQ4 B H i (Φ w)) U_i_conn := fun w hw =>
    (((contDiffAt_sphCurrent_fields4 hc0 B H i ⟨w, hUi_sub hw, rfl⟩).2.2.2.1.continuousAt.comp
      (hΦ_smooth.contDiffAt (hU_open.mem_nhds (hUi_sub hw))).continuousAt)).continuousWithinAt
  obtain ⟨hg_sm, _⟩ := underGraph_metric_smooth_and_coercive hc0 B
  have hdg_c : ContinuousOn (extMetricDerivSum4 g_ext B.c) U_i_conn := by
    unfold extMetricDerivSum4
    refine (continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_finsetSum Finset.univ fun μ _ =>
        continuousOn_finsetSum Finset.univ fun ν _ => ?_).mono hUi_ug
    intro w hw
    exact (contDiffAt_pderiv4_top
      ((hg_sm μ ν).contDiffAt ((isOpen_underGraphOpen4 B).mem_nhds hw))).continuousAt.abs.continuousWithinAt
  -- Measurability of `E_w`
  let Φ0_i := U_i_conn.indicator (fun w => (Φ w) 0)
  let Φ1_i := U_i_conn.indicator (fun w => (Φ w) 1)
  let Φ2_i := U_i_conn.indicator (fun w => (Φ w) 2)
  let Φ3_i := U_i_conn.indicator (fun w => (Φ w) 3)
  let bT_i := U_i_conn.indicator (fun w => sphLapseBT4 B H i (Φ w))
  have hΦ0_m := measurable_indicator_of_continuousOn_open4 hUi_open
    ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn hΦ_c)
  have hΦ1_m := measurable_indicator_of_continuousOn_open4 hUi_open
    ((EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn hΦ_c)
  have hΦ2_m := measurable_indicator_of_continuousOn_open4 hUi_open
    ((EuclideanSpace.proj (2 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn hΦ_c)
  have hΦ3_m := measurable_indicator_of_continuousOn_open4 hUi_open
    ((EuclideanSpace.proj (3 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn hΦ_c)
  have hbT_m := measurable_indicator_of_continuousOn_open4 hUi_open hbT_c
  let W_sub : Set Vec4 :=
    U_i_conn ∩ (Φ1_i ⁻¹' Set.Ico (-(H.δ₀ / 2)) 0) ∩
      (Φ0_i ⁻¹' Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u)) ∩
      ((fun w => (Φ2_i w, Φ3_i w)) ⁻¹' Metric.closedBall θ_0 (2 * δ_y)) ∩
      (bT_i ⁻¹' Set.Icc (bT_lo / 2) (2 * bT_hi))
  have hW_meas : MeasurableSet W_sub :=
    ((((hUi_open.measurableSet.inter (hΦ1_m measurableSet_Ico)).inter
      (hΦ0_m isClosed_Icc.measurableSet)).inter
      ((hΦ2_m.prodMk hΦ3_m) Metric.isClosed_closedBall.measurableSet)).inter
      (hbT_m isClosed_Icc.measurableSet))
  let body_fn : Vec4 → ℝ := fun w =>
    (1 + C_χy) * (1 + Real.sqrt (sphBoostQ4 B H i (Φ w)) + extMetricDerivSum4 g_ext B.c w)
  have hbody_ind_m : Measurable (U_i_conn.indicator body_fn) :=
    measurable_indicator_of_continuousOn_open4 hUi_open
      (continuousOn_const.mul ((continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn hq_c)).add hdg_c))
  have hEw_eq : E_w = W_sub.indicator (U_i_conn.indicator body_fn) := by
    ext w; dsimp only [E_w]
    split_ifs with hc
    · obtain ⟨hwU, h1, h0, h23, hbT⟩ := hc
      have hw : w ∈ W_sub := by
        refine ⟨⟨⟨⟨hwU, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · simpa only [Set.mem_preimage, Φ1_i, Set.indicator_of_mem hwU] using h1
        · simpa only [Set.mem_preimage, Φ0_i, Set.indicator_of_mem hwU] using h0
        · simpa only [Set.mem_preimage, Φ2_i, Φ3_i, Set.indicator_of_mem hwU] using h23
        · simpa only [Set.mem_preimage, bT_i, Set.indicator_of_mem hwU] using hbT
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hwU]
    · have hw : w ∉ W_sub := by
        rintro ⟨⟨⟨⟨hwU, h1⟩, h0⟩, h23⟩, hbT⟩
        simp only [Set.mem_preimage, Φ1_i, Φ0_i, Φ2_i, Φ3_i, bT_i, Set.indicator_of_mem hwU] at h1 h0 h23 hbT
        exact hc ⟨hwU, h1, h0, h23, hbT⟩
      rw [Set.indicator_of_notMem hw]
  have hEw_meas : Measurable E_w := by rw [hEw_eq]; exact hbody_ind_m.indicator hW_meas
  have hEw_nn : ∀ w : Vec4, 0 ≤ E_w w := by
    intro w; dsimp [E_w]
    split_ifs
    · exact mul_nonneg (by linarith only [hC_χy_nn])
        (add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _))
          (extMetricDerivSum4_nonneg g_ext B.c w))
    · exact le_rfl
  let : IsFiniteMeasure (volume.restrict U_i_conn) := ⟨by simpa using hUi_fin⟩
  let C_dom : ℝ := (1 + C_χy) ^ p * 4
  let dom_fn : Vec4 → ℝ := fun w =>
    C_dom * (2 + 2 * C_bdiv * pderiv4 0 (fun r => Φ r 0) w + (extMetricDerivSum4 g_ext B.c w) ^ p)
  have hdom_int : Integrable dom_fn (volume.restrict U_i_conn) :=
    (((integrable_const (2 : ℝ)).add (hint_pd0.integrable.const_mul (2 * C_bdiv))).add
      (hdg_p_ug.mono_set hUi_ug).integrable).const_mul C_dom
  refine ⟨hEw_meas, hEw_nn, hdom_int.mono' ((hEw_meas.pow_const p).aestronglyMeasurable) ?_⟩
  rw [ae_restrict_iff' hUi_open.measurableSet]
  refine Eventually.of_forall fun w hwU => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hEw_nn w) p)]
  have hpd_nn : 0 ≤ pderiv4 0 (fun r => Φ r 0) w := (hpos_time w (hUi_sub hwU)).1.le
  have hdom_nn : 0 ≤ dom_fn w := by
    dsimp [dom_fn, C_dom]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hC_χy_nn]) p) (by norm_num))
      (add_nonneg (add_nonneg zero_le_two (mul_nonneg (by positivity) hpd_nn))
        (Real.rpow_nonneg (extMetricDerivSum4_nonneg g_ext B.c w) p))
  dsimp [E_w]
  split_ifs with hcond
  · obtain ⟨_, h1, h0, h23, hbT⟩ := hcond
    obtain ⟨hq_nn, hq_le⟩ := hq_bound w hwU h1 h0 h23 hbT
    let u_a : ℝ := 1 + Real.sqrt (sphBoostQ4 B H i (Φ w))
    let v_b : ℝ := extMetricDerivSum4 g_ext B.c w
    have hu_ge1 : 1 ≤ u_a := by dsimp [u_a]; linarith [Real.sqrt_nonneg (sphBoostQ4 B H i (Φ w))]
    have hv_nn : 0 ≤ v_b := extMetricDerivSum4_nonneg g_ext B.c w
    have huv_rpow : (u_a + v_b) ^ p ≤ 4 * (u_a ^ p + v_b ^ p) := by
      let m := max u_a v_b
      have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (hu_ge1.trans (le_max_left _ _))
      have h2p_le4 : (2 : ℝ) ^ p ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2).trans_eq (by norm_num)
      have hmp_le : m ^ p ≤ u_a ^ p + v_b ^ p := by
        dsimp [m]
        rcases le_total u_a v_b with huv | huv
        · rw [max_eq_right huv]; linarith [Real.rpow_nonneg (zero_le_one.trans hu_ge1) p]
        · rw [max_eq_left huv]; linarith [Real.rpow_nonneg hv_nn p]
      calc (u_a + v_b) ^ p ≤ (2 * m) ^ p :=
            Real.rpow_le_rpow (by linarith only [hu_ge1, hv_nn])
              (by linarith [le_max_left u_a v_b, le_max_right u_a v_b]) hp_pos.le
        _ = (2 : ℝ) ^ p * m ^ p := Real.mul_rpow zero_le_two hm_pos.le
        _ ≤ 4 * (u_a ^ p + v_b ^ p) :=
            mul_le_mul h2p_le4 hmp_le (Real.rpow_nonneg hm_pos.le p) (by norm_num)
    have hup_le : u_a ^ p ≤ 2 + 2 * C_bdiv * pderiv4 0 (fun r => Φ r 0) w := by
      have hexp : u_a ^ p ≤ u_a ^ 2 :=
        (Real.rpow_le_rpow_of_exponent_le hu_ge1 hp2).trans_eq (Real.rpow_two u_a)
      have hsq_q : (Real.sqrt (sphBoostQ4 B H i (Φ w))) ^ 2 = sphBoostQ4 B H i (Φ w) :=
        Real.sq_sqrt hq_nn
      have h2sq : u_a ^ 2 ≤ 2 + 2 * sphBoostQ4 B H i (Φ w) := by
        dsimp [u_a]
        nlinarith [sq_nonneg (Real.sqrt (sphBoostQ4 B H i (Φ w)) - 1), hsq_q]
      linarith only [hexp, h2sq, hq_le]
    calc ((1 + C_χy) * (u_a + v_b)) ^ p
        = (1 + C_χy) ^ p * (u_a + v_b) ^ p :=
          Real.mul_rpow (by linarith only [hC_χy_nn]) (by linarith only [hu_ge1, hv_nn])
      _ ≤ (1 + C_χy) ^ p * (4 * (u_a ^ p + v_b ^ p)) :=
          mul_le_mul_of_nonneg_left huv_rpow (Real.rpow_nonneg (by linarith only [hC_χy_nn]) p)
      _ = C_dom * (u_a ^ p + v_b ^ p) := by dsimp [C_dom]; ring
      _ ≤ dom_fn w :=
          mul_le_mul_of_nonneg_left (add_le_add hup_le le_rfl)
            (mul_nonneg (Real.rpow_nonneg (by linarith only [hC_χy_nn]) p) (by norm_num))
  · rw [Real.zero_rpow hp_pos.ne']; exact hdom_nn

/-! ## Section 6: Slab Balance, Ray-to-Vitali Lower Bound & Null Horizon Exit Set -/

/-- Safe globally defined screen-current principal coercivity integrand in `(u, v, y⁰, y¹)`
coordinates, agreeing with the raw divergence principal term wherever `Wb z = 0` or
`0 ≤ mat2NormSq` and `0 ≤ sphBoostQ4`. -/
def sphCoercZ4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    (Wb : Vec4 → ℝ) (p : ℝ) (φ : ℝ → (ℝ × ℝ) → ℝ) (z : Vec4) : ℝ :=
  (Wb z *
    (Real.sqrt (1 + max (mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) 0) - 1) /
    ((1 + max (sphBoostQ4 B H i z) 0) *
      Real.sqrt (1 + max (sphBoostQ4 B H i z) 0))) *
    screenWeightAp p (φ (z 1) (z 2, z 3))

lemma sphCoercZ4_nonneg
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {Wb : Vec4 → ℝ} (p : ℝ) (φ : ℝ → (ℝ × ℝ) → ℝ) {z : Vec4} (hW : 0 ≤ Wb z) :
    0 ≤ sphCoercZ4 B H i Wb p φ z := by
  unfold sphCoercZ4
  have h1 : 1 ≤ Real.sqrt (1 + max (mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) 0) :=
    Real.one_le_sqrt.mpr (by linarith [le_max_right (mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) 0])
  have h2 : 0 ≤ 1 + max (sphBoostQ4 B H i z) 0 := by
    linarith [le_max_right (sphBoostQ4 B H i z) 0]
  exact mul_nonneg
    (div_nonneg (mul_nonneg hW (sub_nonneg.mpr h1))
      (mul_nonneg h2 (Real.sqrt_nonneg _)))
    (screenWeightAp_nonneg _ _)

lemma sphCoercZ4_eq_raw
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    (Wb : Vec4 → ℝ) (p : ℝ) (φ : ℝ → (ℝ × ℝ) → ℝ) {z : Vec4}
    (h : Wb z = 0 ∨
      (0 ≤ sphBoostQ4 B H i z ∧ 0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))) :
    sphCoercZ4 B H i Wb p φ z =
      (Wb z *
        (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
        ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z))) *
        screenWeightAp p (φ (z 1) (z 2, z 3)) := by
  unfold sphCoercZ4
  rcases h with h0 | ⟨hq, hn⟩
  · simp [h0]
  · rw [max_eq_left hn, max_eq_left hq]

lemma continuousOn_sphCoercZ4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {χ_ug : Vec4 → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_ug)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_y bT_lo bT_hi p : ℝ}
    (hδ_u : 0 < δ_u) (hδ_y : 0 < δ_y) (hp1 : 1 < p) (hp2 : p ≤ 2)
    {φ : ℝ → (ℝ × ℝ) → ℝ}
    (hφ_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => φ q.1 q.2)
      (Set.Ioo (-(H.δ₀ / 2)) 0 ×ˢ Set.univ))
    {W_img : Set Vec4}
    (hW_sub : W_img ⊆ collarTransitionPhi4 B H i '' collarUnderGraphOpen4 B H i) :
    let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y bT_lo bT_hi
    ContinuousOn (sphCoercZ4 B H i Wb p φ)
      {z ∈ W_img | z 1 ∈ Set.Ioo (-(H.δ₀ / 2)) 0} := by
  intro Wb
  obtain ⟨_, _, _, hV_sub, _, _, _, _, _, _, _, _⟩ := collarTransitionPhi4_properties hc0 B H i
  obtain ⟨_, hAp_lip⟩ := screenWeightAp_mono_and_lipschitz hp1 hp2
  let S_open : Set Vec4 := {z ∈ W_img | z 1 ∈ Set.Ioo (-(H.δ₀ / 2)) 0}
  have hN_ca : ∀ z ∈ S_open,
      ContinuousAt (fun r => mat2NormSq (γ_mat2 H i r) (sphShearC4 H i r)) z := by
    intro z hz
    have hz_img : z ∈ collarTransitionPhi4 B H i '' collarUnderGraphOpen4 B H i := hW_sub hz.1
    have hz_t : z ∈ (collarChart4 H i).target := hV_sub hz_img
    have hdet_pos : 0 < (γ_mat2 H i z).det := (sph_mat2Inv_pos_semidef H i hz_t).1
    have hγ_ca : ∀ a b : Fin 2, ContinuousAt (fun r => γ_chart H i r a b) z :=
      fun a b => (contDiffAt_γ_chart H i a b hz_t).continuousAt
    have hC_ca : ∀ a b : Fin 2, ContinuousAt (fun r => sphShearC4 H i r a b) z :=
      fun a b => ((contDiffAt_sphCurrent_fields4 hc0 B H i hz_img).2.2.2.2.2.1 a b).continuousAt
    have hdet_eq : (fun r => (γ_mat2 H i r).det) =
        fun r => γ_chart H i r 0 0 * γ_chart H i r 1 1 -
          γ_chart H i r 0 1 * γ_chart H i r 1 0 := by
      ext r; exact Matrix.det_fin_two (γ_mat2 H i r)
    have hdet_ca : ContinuousAt (fun r => (γ_mat2 H i r).det) z := by
      have h : ContinuousAt (fun r => γ_chart H i r 0 0 * γ_chart H i r 1 1 -
          γ_chart H i r 0 1 * γ_chart H i r 1 0) z :=
        ((hγ_ca 0 0).mul (hγ_ca 1 1)).sub ((hγ_ca 0 1).mul (hγ_ca 1 0))
      rwa [← hdet_eq] at h
    have hinv_ca : ∀ a c : Fin 2, ContinuousAt (fun r => mat2Inv (γ_mat2 H i r) a c) z := by
      intro a c
      fin_cases a <;> fin_cases c
      · change ContinuousAt (fun r => ((γ_mat2 H i r).det)⁻¹ * γ_chart H i r 1 1) z
        exact (hdet_ca.inv₀ hdet_pos.ne').mul (hγ_ca 1 1)
      · change ContinuousAt (fun r => ((γ_mat2 H i r).det)⁻¹ * (-γ_chart H i r 0 1)) z
        exact (hdet_ca.inv₀ hdet_pos.ne').mul (hγ_ca 0 1).neg
      · change ContinuousAt (fun r => ((γ_mat2 H i r).det)⁻¹ * (-γ_chart H i r 1 0)) z
        exact (hdet_ca.inv₀ hdet_pos.ne').mul (hγ_ca 1 0).neg
      · change ContinuousAt (fun r => ((γ_mat2 H i r).det)⁻¹ * γ_chart H i r 0 0) z
        exact (hdet_ca.inv₀ hdet_pos.ne').mul (hγ_ca 0 0)
    unfold mat2NormSq
    exact tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun b _ =>
        tendsto_finsetSum Finset.univ fun c _ =>
          tendsto_finsetSum Finset.univ fun d _ =>
            ((((hinv_ca a c).mul (hinv_ca b d)).mul (hC_ca a b)).mul (hC_ca c d)).tendsto
  have hW_c : ContinuousOn Wb S_open := fun z hz =>
    (contDiffAt_sphBoxedWeightW4_mul_sphCurrentU4 hc0 B H i hχ_cd hδ_u hδ_y
      (hW_sub hz.1)).1.continuousAt.continuousWithinAt
  have hQ_c : ContinuousOn (sphBoostQ4 B H i) S_open := fun z hz =>
    (contDiffAt_sphCurrent_fields4 hc0 B H i (hW_sub hz.1)).2.2.2.1.continuousAt.continuousWithinAt
  have hN_c : ContinuousOn (fun r => mat2NormSq (γ_mat2 H i r) (sphShearC4 H i r)) S_open :=
    fun z hz => (hN_ca z hz).continuousWithinAt
  have hproj_c : Continuous (fun r : Vec4 => (r 1, (r 2, r 3))) :=
    (EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.prodMk
      ((EuclideanSpace.proj (2 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.prodMk
        (EuclideanSpace.proj (3 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous)
  have hAp_c : ContinuousOn (fun r : Vec4 => screenWeightAp p (φ (r 1) (r 2, r 3))) S_open :=
    hAp_lip.continuous.comp_continuousOn
      (hφ_cont.comp hproj_c.continuousOn fun r hr => ⟨hr.2, trivial⟩)
  have hqmax_c : ContinuousOn (fun r => 1 + max (sphBoostQ4 B H i r) 0) S_open :=
    continuousOn_const.add (continuous_max.comp_continuousOn (hQ_c.prodMk continuousOn_const))
  have hnmax_c : ContinuousOn
      (fun r => 1 + max (mat2NormSq (γ_mat2 H i r) (sphShearC4 H i r)) 0) S_open :=
    continuousOn_const.add (continuous_max.comp_continuousOn (hN_c.prodMk continuousOn_const))
  have hden_ne : ∀ r ∈ S_open,
      (1 + max (sphBoostQ4 B H i r) 0) * Real.sqrt (1 + max (sphBoostQ4 B H i r) 0) ≠ 0 := by
    intro r _
    have hpos : 0 < 1 + max (sphBoostQ4 B H i r) 0 := by
      linarith [le_max_right (sphBoostQ4 B H i r) 0]
    exact (mul_pos hpos (Real.sqrt_pos.mpr hpos)).ne'
  exact ((hW_c.mul ((Real.continuous_sqrt.comp_continuousOn hnmax_c).sub continuousOn_const)).div
    (hqmax_c.mul (Real.continuous_sqrt.comp_continuousOn hqmax_c)) hden_ne).mul hAp_c

set_option maxHeartbeats 600000 in
open scoped Classical in
/-- **4D Slab IBP + Young Upper Bound (`1 < p ≤ 2`)**: integrates the slice divergence inequality
and Rademacher integration by parts over `v ∈ (-V_late, -ε)` and pulls the `L^p` collar error back
to `U_i_conn` via `Φ`. -/
lemma sph_slab_ibp_young_upper_bound4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {U_i_conn : Set Vec4} (hUi_open : IsOpen U_i_conn)
    (hUi_sub : U_i_conn ⊆ collarUnderGraphOpen4 B H i)
    (hΦUi_open : IsOpen (collarTransitionPhi4 B H i '' U_i_conn))
    {u_0 : ℝ} {θ_0 : ℝ × ℝ}
    {δ_u δ_y bT_lo bT_hi C_H C_jac C_Q0 C_bdiv C_χy K_exp c₀ Λ p δ_Y V_late ε : ℝ}
    {χ_ug : Vec4 → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_ug)
    (_hχ_01 : ∀ w, 0 ≤ χ_ug w ∧ χ_ug w ≤ 1)
    (hχ_deriv : ∀ w ∈ U_i_conn, (∑ μ : Fin 4, |pderiv4 μ χ_ug w|) ≤ C_χy)
    {h_env : ℝ → ℝ} {J : Set (ℝ × ℝ)} {F₀ : ℝ → (ℝ × ℝ) → ℝ} {E_w : Vec4 → ℝ}
    (hδ_u : 0 < δ_u) (hδ_y : 0 < δ_y) (hCH_pos : 0 < C_H) (hC_jac_pos : 0 < C_jac)
    (hCQ0_pos : 0 < C_Q0) (hC_bdiv_pos : 0 < C_bdiv) (hK_exp_pos : 0 < K_exp)
    (hc₀_le_Λ : c₀ ≤ Λ) (hΛ_pos : 0 < Λ)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hδ_Y_pos : 0 < δ_Y)
    (_hV_late_pos : 0 < V_late) (hV_late_lt : V_late ≤ 3 * H.δ₀ / 8)
    (hε_pos : 0 < ε) (_hε_lt : ε < V_late)
    (hJ_comp : IsCompact J) (hJ_ne : J.Nonempty)
    (hh_cont : ContinuousOn h_env (Set.Ico (-(H.δ₀ / 2)) 0))
    (hh_l1 : IntegrableOn h_env (Set.Ico (-(H.δ₀ / 2)) 0))
    (hh_ge1 : ∀ v ∈ Set.Ico (-(H.δ₀ / 2)) 0, 1 ≤ h_env v)
    (hF₀_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F₀ q.1 q.2)
      (Set.Ioo (-(H.δ₀ / 2)) 0 ×ˢ Set.univ))
    (hF₀_nn : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y, 0 ≤ F₀ v y)
    (hF₀_bdd : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y, F₀ v y ≤ c₀ * h_env v)
    (hF₀_lip : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y₁ y₂,
      |F₀ v y₁ - F₀ v y₂| ≤ c₀ * h_env v * dist y₁ y₂)
    (hF₀_gron : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0,
      ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ y ∈ Metric.closedBall θ_0 (2 * δ_y),
        F₀ v y ≤ K_exp * (1 + ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v y) A D|))
    (hQ0_win : ∀ w ∈ U_i_conn,
      let z := collarTransitionPhi4 B H i w
      z 1 ∈ Set.Ioo (-(H.δ₀ / 2)) 0 →
      z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_y) →
      0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) ∧
      1 + (∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|) ≤
        C_Q0 * Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) ∧
      |(fderiv ℝ (collarTransitionPhi4 B H i) w).det| ≤ C_jac)
    (hdiv_U : ∀ w ∈ U_i_conn,
      let Φ := collarTransitionPhi4 B H i
      let z := Φ w
      let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y bT_lo bT_hi
      let inWin : Prop :=
        z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_y) ∧
        sphLapseBT4 B H i z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)
      z 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 →
      0 ≤ Wb z ∧
      (Wb z ≠ 0 →
        Wb z ≤ 4 * C_H ^ 2 ∧
        z 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y) ∧
        0 ≤ sphBoostQ4 B H i z ∧
        0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) ∧
        (∀ A : Fin 2, |sphCoeffXi4 B H i z A| ≤ C_bdiv)) ∧
      (Wb z *
          (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
          ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) -
        C_bdiv *
          (if inWin then
            (1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
              (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
            h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))
          else 0) ≤
        pderiv4 0 (fun r => Wb r * sphCurrentU4 B H i r 0) z +
          pderiv4 2 (fun r => Wb r * sphCurrentU4 B H i r 2) z +
          pderiv4 3 (fun r => Wb r * sphCurrentU4 B H i r 3) z))
    (hK_supp : ∀ v ∈ Set.Ioo (-(3 * H.δ₀ / 8)) 0,
      let Φ := collarTransitionPhi4 B H i
      let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y bT_lo bT_hi
      let O_v := {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn}
      (∀ w ∈ U_i_conn, (Φ w) 1 = v → Wb (Φ w) ≠ 0 →
        (Φ w) 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
        ((Φ w) 2, (Φ w) 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y)) →
      ∃ K_supp : Set (ℝ × (ℝ × ℝ)),
        IsCompact K_supp ∧ K_supp ⊆ O_v ∧
        ∀ x ∈ O_v, x ∉ K_supp → Wb (mkNullVec4 x.1 v x.2) = 0)
    (hEw_meas : Measurable E_w) (hEw_nn : ∀ w, 0 ≤ E_w w)
    (hEw_int : Integrable (fun w => (E_w w) ^ p) (volume.restrict U_i_conn))
    (hEw_eq : ∀ w,
      E_w w =
        if w ∈ U_i_conn ∧
            (collarTransitionPhi4 B H i w) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 ∧
            (collarTransitionPhi4 B H i w) 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
            ((collarTransitionPhi4 B H i w) 2, (collarTransitionPhi4 B H i w) 3) ∈
              Metric.closedBall θ_0 (2 * δ_y) ∧
            sphLapseBT4 B H i (collarTransitionPhi4 B H i w) ∈
              Set.Icc (bT_lo / 2) (2 * bT_hi) then
          (1 + C_χy) * (1 + Real.sqrt (sphBoostQ4 B H i (collarTransitionPhi4 B H i w)) +
            extMetricDerivSum4 g_ext B.c w)
        else 0) :
    let Φ := collarTransitionPhi4 B H i
    let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y bT_lo bT_hi
    let φ : ℝ → (ℝ × ℝ) → ℝ := fun v y => angularCone2 J (Λ * h_env v) (F₀ v) y
    let I_h1 : ℝ := ∫ v in Set.Ico (-(H.δ₀ / 2)) 0, h_env v
    let I_Ep : ℝ := ∫ w in U_i_conn, (E_w w) ^ p
    let C_ibp : ℝ := Λ * (8 * C_H ^ 2 * C_bdiv) * (96 * δ_u * δ_y ^ 2)
    let C_err2 : ℝ := (C_bdiv * K_exp * C_Q0) * (96 * δ_u * δ_y ^ 2)
    (∫⁻ v in Set.Ioo (-V_late) (-ε),
      ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
        ENNReal.ofReal (sphCoercZ4 B H i Wb p φ (mkNullVec4 x.1 v x.2))) ≤
      ENNReal.ofReal ((C_ibp + C_err2) * I_h1 +
        C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ep) +
      ENNReal.ofReal (δ_Y * (6 * δ_u)) *
        (∫⁻ v in Set.Ioo (-V_late) (-ε),
          ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
  intro Φ Wb φ I_h1 I_Ep C_ibp C_err2
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  obtain ⟨hU_open, hV_open, _, _, hbij, hleft, _, _, hΦ_smooth, hΦ_inv_smooth, _, _⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  have hW_sub_V : Φ '' U_i_conn ⊆ Φ '' collarUnderGraphOpen4 B H i :=
    Set.image_mono hUi_sub
  let Φ_inv_m : Vec4 → Vec4 := fun z =>
    if z ∈ Φ '' U_i_conn then collarTransitionPhiInv4 B H i z else 0
  have hΦ_inv_m_meas : Measurable Φ_inv_m :=
    measurable_pw_of_continuousOn_open4 (0 : Vec4) hΦUi_open
      (hΦ_inv_smooth.continuousOn.mono hW_sub_V)
  have hΦ_inv_m_eq : ∀ w ∈ U_i_conn, Φ_inv_m (Φ w) = w := by
    intro w hw
    have hmem : Φ w ∈ Φ '' U_i_conn := ⟨w, hw, rfl⟩
    dsimp [Φ_inv_m]; simp only [hmem, ↓reduceIte]; exact hleft w (hUi_sub hw)
  have hIoo_38 : Set.Ioo (-V_late) (-ε) ⊆ Set.Ioo (-(3 * H.δ₀ / 8)) 0 :=
    fun v hv => ⟨lt_of_le_of_lt (neg_le_neg hV_late_lt) hv.1,
      lt_trans hv.2 (neg_lt_zero.mpr hε_pos)⟩
  have hIoo_sub : Set.Ioo (-V_late) (-ε) ⊆ Set.Ioo (-(H.δ₀ / 2)) 0 :=
    fun v hv => ⟨lt_of_lt_of_le (by linarith [H.hδ₀_pos]) (hIoo_38 hv).1.le, (hIoo_38 hv).2⟩
  have hIoo_ico : Set.Ioo (-V_late) (-ε) ⊆ Set.Ico (-(H.δ₀ / 2)) 0 :=
    fun v hv => ⟨(hIoo_sub hv).1.le, (hIoo_sub hv).2⟩
  let I_V0 : Set ℝ := Set.Ioo (-(H.δ₀ / 2)) 0
  have hφ_joint_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => φ q.1 q.2) (I_V0 ×ˢ Set.univ) :=
    continuousOn_angularCone2_joint hJ_comp hJ_ne hΛ_pos
      (hh_cont.mono Set.Ioo_subset_Ico_self)
      (fun v hv => lt_of_lt_of_le zero_lt_one (hh_ge1 v ⟨hv.1.le, hv.2⟩))
      (hF₀_cont.mono (Set.prod_mono_right (Set.subset_univ J)))
  obtain ⟨_, hAp_lip⟩ := screenWeightAp_mono_and_lipschitz hp1 hp2
  let B_slice : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ×ˢ Metric.closedBall θ_0 (2 * δ_y)
  have hB_slice_meas : MeasurableSet B_slice :=
    isClosed_Icc.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hB_slice_vol : volume B_slice = ENNReal.ofReal (96 * δ_u * δ_y ^ 2) := by
    change (volume.prod volume)
      (Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ×ˢ Metric.closedBall θ_0 (2 * δ_y)) = _
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc,
      volume_closedBall_plane θ_0 (by positivity : 0 ≤ 2 * δ_y),
      ← ENNReal.ofReal_mul (by linarith only [hδ_u])]
    congr 1; ring
  let R1a_z : Vec4 → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (δ_Y ^ (-(p - 1)) * (C_bdiv * E_w (Φ_inv_m z)) ^ p)
  have hR1a_z_meas : Measurable R1a_z :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_const.mul (hEw_meas.comp hΦ_inv_m_meas)).pow_const p))
  -- 1. Slice-by-slice balance for every v ∈ Set.Ioo (-V_late) (-ε)
  have hslice_all : ∀ v ∈ Set.Ioo (-V_late) (-ε),
      (∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
        ENNReal.ofReal (sphCoercZ4 B H i Wb p φ (mkNullVec4 x.1 v x.2))) ≤
      ENNReal.ofReal ((C_ibp + C_err2) * h_env v) +
      (∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
        R1a_z (mkNullVec4 x.1 v x.2)) +
      ENNReal.ofReal (δ_Y * (6 * δ_u)) *
        (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
    intro v hv_sl
    have hv : v ∈ I_V0 := hIoo_sub hv_sl
    have hv_ico : v ∈ Set.Ico (-(H.δ₀ / 2)) 0 := hIoo_ico hv_sl
    have hv_pos : 0 < h_env v := lt_of_lt_of_le zero_lt_one (hh_ge1 v hv_ico)
    let O_v : Set (ℝ × (ℝ × ℝ)) := {x | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn}
    let ι_v : (ℝ × (ℝ × ℝ)) → Vec4 := fun x => mkNullVec4 x.1 v x.2
    have hι_eq_split : ι_v = fun x => splitSliceVEquiv4.symm (v, x) := by
      ext x μ; rw [splitSliceVEquiv4_symm_eq_mkNullVec4_local v x]
    have hι_cont : Continuous ι_v := by
      rw [hι_eq_split]
      exact continuous_splitSliceVEquiv4_symm_local.comp
        ((continuous_const (y := v)).prodMk continuous_id)
    have hOv_open : IsOpen O_v := hΦUi_open.preimage hι_cont
    obtain ⟨hφv_nn, _, _, _, _, hφv_lip⟩ :=
      angularCone2_properties hJ_comp hJ_ne (mul_pos hΛ_pos hv_pos)
        (hF₀_nn v hv) (fun x _ => hF₀_bdd v hv x)
    let Ψ_v : (ℝ × ℝ) → ℝ := fun y => screenWeightAp p (φ v y)
    have hΨ_lip : LipschitzWith (1 * Real.toNNReal (Λ * h_env v)) Ψ_v :=
      hAp_lip.comp hφv_lip
    obtain ⟨K_supp, hK_comp, hK_sub, hW_out⟩ := hK_supp v (hIoo_38 hv_sl) (by
      intro w hw hΦ1 hW_ne
      have hd := (hdiv_U w hw (hΦ1.symm ▸ hv_ico)).2.1 hW_ne
      exact ⟨hd.2.1, hd.2.2.1⟩)
    have hWU_cd : ∀ α : Fin 4, ∀ x ∈ O_v,
        ContDiffAt ℝ 1 (fun r => Wb r * sphCurrentU4 B H i r α) (ι_v x) := by
      intro α x hxO
      exact ((contDiffAt_sphBoxedWeightW4_mul_sphCurrentU4 hc0 B H i hχ_cd hδ_u hδ_y
        (hW_sub_V hxO)).2 α).of_le hle1
    have hW_cont_Ov : ContinuousOn (fun x => Wb (ι_v x)) O_v := fun x hxO =>
      (ContinuousAt.comp (g := Wb) (f := ι_v)
        (contDiffAt_sphBoxedWeightW4_mul_sphCurrentU4 hc0 B H i hχ_cd hδ_u hδ_y
          (hW_sub_V hxO)).1.continuousAt
        (hι_cont.continuousAt (x := x))).continuousWithinAt
    have hXi_cont_Ov : ∀ A : Fin 2,
        ContinuousOn (fun x => sphCoeffXi4 B H i (ι_v x) A) O_v := fun A x hxO =>
      (ContinuousAt.comp (g := fun r => sphCoeffXi4 B H i r A) (f := ι_v)
        ((contDiffAt_sphCurrent_fields4 hc0 B H i
          (hW_sub_V hxO)).2.2.2.2.2.2.2.1 A).continuousAt
        (hι_cont.continuousAt (x := x))).continuousWithinAt
    obtain ⟨hDV_int, hDV_abs⟩ := sph_slice_rademacher_ibp3 B H i Wb v hOv_open hK_comp hK_sub
      hΨ_lip hWU_cd hW_cont_Ov hXi_cont_Ov hW_out
    let L_v : (ℝ × (ℝ × ℝ)) → ℝ := fun x => sphCoercZ4 B H i Wb p φ (ι_v x)
    let D_v : (ℝ × (ℝ × ℝ)) → ℝ := fun x =>
      (pderiv4 0 (fun r => Wb r * sphCurrentU4 B H i r 0) (ι_v x) +
       pderiv4 2 (fun r => Wb r * sphCurrentU4 B H i r 2) (ι_v x) +
       pderiv4 3 (fun r => Wb r * sphCurrentU4 B H i r 3) (ι_v x)) * Ψ_v x.2
    have hLv_nn : ∀ x ∈ O_v, 0 ≤ L_v x := by
      intro x ⟨w, hw, hw_eq⟩
      have hv_w : (Φ w) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 := by
        rw [hw_eq, (mkNullVec4_apply x.1 v x.2).2.1]; exact hv_ico
      have hW_nn_w : 0 ≤ Wb (Φ w) := (hdiv_U w hw hv_w).1
      have hι_eq : ι_v x = Φ w := hw_eq.symm
      dsimp only [L_v]; rw [hι_eq]
      exact sphCoercZ4_nonneg B H i p φ hW_nn_w
    have hLv_cont : ContinuousOn L_v O_v :=
      (continuousOn_sphCoercZ4 hc0 B H i hχ_cd hδ_u hδ_y hp1 hp2 hφ_joint_cont hW_sub_V).comp
        hι_cont.continuousOn fun x hxO =>
          ⟨hxO, by rw [(mkNullVec4_apply x.1 v x.2).2.1]; exact hv⟩
    have hLv_int : IntegrableOn L_v O_v := by
      obtain ⟨M_L, hM_L⟩ := hK_comp.exists_bound_of_continuousOn (hLv_cont.mono hK_sub)
      let B_L := max M_L 0
      have hdom_K : IntegrableOn (K_supp.indicator fun _ => B_L) O_v :=
        ((integrable_indicator_iff hK_comp.isClosed.measurableSet).mpr
          (integrableOn_const (hs := hK_comp.measure_lt_top.ne))).integrableOn
      refine hdom_K.mono' (hLv_cont.aestronglyMeasurable hOv_open.measurableSet)
        ((ae_restrict_iff' hOv_open.measurableSet).mpr (Eventually.of_forall fun x hxO => ?_))
      by_cases hxK : x ∈ K_supp
      · rw [Set.indicator_of_mem hxK]; exact (hM_L x hxK).trans (le_max_left _ _)
      · have h0 : Wb (ι_v x) = 0 := hW_out x hxO hxK
        have hL0 : L_v x = 0 := by dsimp [L_v, sphCoercZ4]; rw [h0]; ring
        rw [hL0, norm_zero, Set.indicator_of_notMem hxK]
    -- Bound the IBP RHS integral on O_v
    have hDV_le_ibp : (∫ x in O_v, D_v x) ≤ C_ibp * h_env v := by
      have hibp_int_le :
          (∫ x in O_v, |Wb (ι_v x)| *
            (|sphCoeffXi4 B H i (ι_v x) 0| + |sphCoeffXi4 B H i (ι_v x) 1|)) ≤
          (8 * C_H ^ 2 * C_bdiv) * (96 * δ_u * δ_y ^ 2) := by
        let g_ibp : (ℝ × (ℝ × ℝ)) → ℝ := fun x =>
          |Wb (ι_v x)| * (|sphCoeffXi4 B H i (ι_v x) 0| + |sphCoeffXi4 B H i (ι_v x) 1|)
        have hg_cont : ContinuousOn g_ibp O_v :=
          hW_cont_Ov.abs.mul ((hXi_cont_Ov 0).abs.add (hXi_cont_Ov 1).abs)
        have hg_int : IntegrableOn g_ibp O_v := by
          obtain ⟨M_g, hM_g⟩ := hK_comp.exists_bound_of_continuousOn (hg_cont.mono hK_sub)
          have hdom_g : IntegrableOn (K_supp.indicator fun _ => max M_g 0) O_v :=
            ((integrable_indicator_iff hK_comp.isClosed.measurableSet).mpr
              (integrableOn_const (hs := hK_comp.measure_lt_top.ne))).integrableOn
          refine hdom_g.mono' (hg_cont.aestronglyMeasurable hOv_open.measurableSet)
            ((ae_restrict_iff' hOv_open.measurableSet).mpr (Eventually.of_forall fun x hxO => ?_))
          by_cases hxK : x ∈ K_supp
          · rw [Set.indicator_of_mem hxK]; exact (hM_g x hxK).trans (le_max_left _ _)
          · have h0 : Wb (ι_v x) = 0 := hW_out x hxO hxK
            have hg0 : g_ibp x = 0 := by dsimp [g_ibp]; rw [h0]; simp
            rw [hg0, norm_zero, Set.indicator_of_notMem hxK]
        have hdom_B : Integrable (B_slice.indicator fun _ => (8 * C_H ^ 2 * C_bdiv)) volume :=
          (integrable_indicator_iff hB_slice_meas).mpr
            (integrableOn_const (hs := by rw [hB_slice_vol]; exact ENNReal.ofReal_ne_top))
        have hpt_B : ∀ x ∈ O_v, g_ibp x ≤
            B_slice.indicator (fun _ => 8 * C_H ^ 2 * C_bdiv) x := by
          intro x ⟨w, hw, hw_eq⟩
          by_cases hW0 : Wb (ι_v x) = 0
          · have hg0 : g_ibp x = 0 := by dsimp [g_ibp]; rw [hW0]; simp
            rw [hg0]
            exact Set.indicator_apply_nonneg fun _ => by positivity
          · have hv_w : (Φ w) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 := by
              rw [hw_eq, (mkNullVec4_apply x.1 v x.2).2.1]; exact hv_ico
            have hι_eq : ι_v x = Φ w := hw_eq.symm
            have hW_nn : 0 ≤ Wb (Φ w) := (hdiv_U w hw hv_w).1
            have hW_ne_w : Wb (Φ w) ≠ 0 := by rwa [← hι_eq]
            have hd := (hdiv_U w hw hv_w).2.1 hW_ne_w
            obtain ⟨m0, _, m2, m3⟩ := mkNullVec4_apply x.1 v x.2
            have hx_B : x ∈ B_slice := by
              have h0 : (Φ w) 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) := hd.2.1
              have h23 : ((Φ w) 2, (Φ w) 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y) := hd.2.2.1
              rw [hw_eq, m0] at h0; rw [hw_eq, m2, m3, Prod.mk.eta] at h23
              exact ⟨⟨by linarith only [h0.1, hδ_u], by linarith only [h0.2, hδ_u]⟩,
                Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) h23⟩
            rw [Set.indicator_of_mem hx_B]
            dsimp only [g_ibp]
            rw [hι_eq, abs_of_nonneg hW_nn]
            have hxi0 := hd.2.2.2.2.2 0; have hxi1 := hd.2.2.2.2.2 1
            have hxi_sum : |sphCoeffXi4 B H i (Φ w) 0| + |sphCoeffXi4 B H i (Φ w) 1| ≤
                2 * C_bdiv := by linarith only [hxi0, hxi1]
            calc Wb (Φ w) * (|sphCoeffXi4 B H i (Φ w) 0| + |sphCoeffXi4 B H i (Φ w) 1|)
                ≤ (4 * C_H ^ 2) * (2 * C_bdiv) :=
                  mul_le_mul hd.1 hxi_sum (by positivity) (by positivity)
              _ = 8 * C_H ^ 2 * C_bdiv := by ring
        calc (∫ x in O_v, g_ibp x)
            ≤ ∫ x in O_v, B_slice.indicator (fun _ => 8 * C_H ^ 2 * C_bdiv) x :=
              setIntegral_mono_on hg_int hdom_B.integrableOn hOv_open.measurableSet hpt_B
          _ ≤ ∫ x : ℝ × (ℝ × ℝ), B_slice.indicator (fun _ => 8 * C_H ^ 2 * C_bdiv) x :=
              setIntegral_le_integral hdom_B
                (Eventually.of_forall fun _ =>
                  Set.indicator_apply_nonneg fun _ => by positivity)
          _ = (8 * C_H ^ 2 * C_bdiv) * (96 * δ_u * δ_y ^ 2) := by
              rw [integral_indicator hB_slice_meas, setIntegral_const, smul_eq_mul,
                Measure.real, hB_slice_vol,
                ENNReal.toReal_ofReal (by positivity : 0 ≤ 96 * δ_u * δ_y ^ 2), mul_comm]
      have hCΨ_eq : ((1 * Real.toNNReal (Λ * h_env v) : ℝ≥0) : ℝ) = Λ * h_env v := by
        simp [Real.coe_toNNReal _ (mul_pos hΛ_pos hv_pos).le]
      have h1 : (∫ x in O_v, D_v x) ≤ |∫ x in O_v, D_v x| := le_abs_self _
      have h2 : |∫ x in O_v, D_v x| ≤ (Λ * h_env v) *
          ((8 * C_H ^ 2 * C_bdiv) * (96 * δ_u * δ_y ^ 2)) := by
        have habs := hDV_abs
        rw [hCΨ_eq] at habs
        exact habs.trans (mul_le_mul_of_nonneg_left hibp_int_le (mul_pos hΛ_pos hv_pos).le)
      dsimp [C_ibp]; linarith only [h1, h2]
    -- Pointwise balance max (L_v - D_v) 0 ≤ R1a + R1b + R2
    let R1a_v : (ℝ × (ℝ × ℝ)) → ℝ := fun x =>
      δ_Y ^ (-(p - 1)) * (C_bdiv * E_w (Φ_inv_m (ι_v x))) ^ p
    let R1b_v : (ℝ × (ℝ × ℝ)) → ℝ :=
      B_slice.indicator fun x => δ_Y * (Ψ_v x.2) ^ (p / (p - 1))
    let R2_v : (ℝ × (ℝ × ℝ)) → ℝ :=
      B_slice.indicator fun _ => (C_bdiv * K_exp * C_Q0) * h_env v
    have hR1a_nn : ∀ x, 0 ≤ R1a_v x := fun _ =>
      mul_nonneg (Real.rpow_nonneg hδ_Y_pos.le _)
        (Real.rpow_nonneg (mul_nonneg hC_bdiv_pos.le (hEw_nn _)) p)
    have hR1b_nn : ∀ x, 0 ≤ R1b_v x := fun _ =>
      Set.indicator_apply_nonneg fun _ =>
        mul_nonneg hδ_Y_pos.le (Real.rpow_nonneg (screenWeightAp_nonneg _ _) _)
    have hR2_nn : ∀ x, 0 ≤ R2_v x := fun _ =>
      Set.indicator_apply_nonneg fun _ => by positivity
    have hpt_slice : ∀ x ∈ O_v, max (L_v x - D_v x) 0 ≤ R1a_v x + R1b_v x + R2_v x := by
      intro x ⟨w, hw, hw_eq⟩
      have hΨ_nn : 0 ≤ Ψ_v x.2 := screenWeightAp_nonneg _ _
      refine max_le ?_ (add_nonneg (add_nonneg (hR1a_nn x) (hR1b_nn x)) (hR2_nn x))
      obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply x.1 v x.2
      have hι_eq : ι_v x = Φ w := hw_eq.symm
      have hΦ1 : (Φ w) 1 = v := by rw [hw_eq, m1]
      have hΦ23 : ((Φ w) 2, (Φ w) 3) = x.2 := by rw [hw_eq, m2, m3, Prod.mk.eta]
      have hv_w : (Φ w) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 := hΦ1.symm ▸ hv_ico
      have hd := hdiv_U w hw hv_w
      have hcoerc_eq : L_v x =
          (Wb (Φ w) *
            (Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w))) - 1) /
            ((1 + sphBoostQ4 B H i (Φ w)) * Real.sqrt (1 + sphBoostQ4 B H i (Φ w)))) *
            Ψ_v x.2 := by
        dsimp only [L_v]
        rw [hι_eq]
        rw [sphCoercZ4_eq_raw B H i Wb p φ (by
          by_cases hW0 : Wb (Φ w) = 0
          · exact Or.inl hW0
          · exact Or.inr ⟨(hd.2.1 hW0).2.2.2.1, (hd.2.1 hW0).2.2.2.2.1⟩)]
        rw [hΦ1, hΦ23]
      have hmult := mul_le_mul_of_nonneg_right hd.2.2 hΨ_nn
      have hLD_le : L_v x - D_v x ≤
          C_bdiv *
            (if ((Φ w) 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
                ((Φ w) 2, (Φ w) 3) ∈ Metric.closedBall θ_0 (2 * δ_y) ∧
                sphLapseBT4 B H i (Φ w) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)) then
              (1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
                (1 + Real.sqrt (sphBoostQ4 B H i (Φ w)) + extMetricDerivSum4 g_ext B.c w) +
              h_env ((Φ w) 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w)))
            else 0) * Ψ_v x.2 := by
        dsimp only [D_v]; rw [hcoerc_eq, hι_eq]
        dsimp only [Φ, Wb] at hmult ⊢
        linarith only [hmult]
      by_cases hwin : (Φ w) 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          ((Φ w) 2, (Φ w) 3) ∈ Metric.closedBall θ_0 (2 * δ_y) ∧
          sphLapseBT4 B H i (Φ w) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)
      · simp only [hwin, and_self, ↓reduceIte] at hLD_le
        have hx_B : x ∈ B_slice := by
          have h0 := hwin.1; have h23 := hwin.2.1
          rw [hw_eq, m0] at h0; rw [hΦ23] at h23; exact ⟨h0, h23⟩
        have hEw_ge : (1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
            (1 + Real.sqrt (sphBoostQ4 B H i (Φ w)) + extMetricDerivSum4 g_ext B.c w) ≤ E_w w := by
          rw [hEw_eq w]
          have hc_true : w ∈ U_i_conn ∧
              (collarTransitionPhi4 B H i w) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 ∧
              (collarTransitionPhi4 B H i w) 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
              ((collarTransitionPhi4 B H i w) 2, (collarTransitionPhi4 B H i w) 3) ∈
                Metric.closedBall θ_0 (2 * δ_y) ∧
              sphLapseBT4 B H i (collarTransitionPhi4 B H i w) ∈
                Set.Icc (bT_lo / 2) (2 * bT_hi) := ⟨hw, hv_w, hwin.1, hwin.2.1, hwin.2.2⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hc_true h)]
          exact mul_le_mul_of_nonneg_right (by linarith [hχ_deriv w hw])
            (add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _))
              (extMetricDerivSum4_nonneg g_ext B.c w))
        have hyoung := young_ineq_conjugate_p hp1 hδ_Y_pos
          (mul_nonneg hC_bdiv_pos.le (hEw_nn w)) hΨ_nn
        have h1 : C_bdiv *
            ((1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
              (1 + Real.sqrt (sphBoostQ4 B H i (Φ w)) + extMetricDerivSum4 g_ext B.c w)) *
            Ψ_v x.2 ≤ R1a_v x + R1b_v x := by
          have hm1 : C_bdiv *
              ((1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
                (1 + Real.sqrt (sphBoostQ4 B H i (Φ w)) + extMetricDerivSum4 g_ext B.c w)) *
              Ψ_v x.2 ≤ (C_bdiv * E_w w) * Ψ_v x.2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEw_ge hC_bdiv_pos.le) hΨ_nn
          refine hm1.trans (hyoung.trans ?_)
          dsimp only [R1a_v, R1b_v]
          rw [hι_eq, hΦ_inv_m_eq w hw, Set.indicator_of_mem hx_B]
        have h2 : C_bdiv *
            (h_env ((Φ w) 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w)))) *
            Ψ_v x.2 ≤ R2_v x := by
          dsimp [R2_v]
          rw [Set.indicator_of_mem hx_B, hΦ1]
          obtain ⟨hN_nn, hQ0_sh, _⟩ := hQ0_win w hw (hΦ1.symm ▸ hv) hwin.1 hwin.2.1
          have hΨ_le_F0 : Ψ_v x.2 ≤ F₀ v x.2 :=
            (screenWeightAp_le_self hp2 (hφv_nn x.2)).trans
              (angularCone2_le_self_of_global_lip4 hJ_ne hc₀_le_Λ hv_pos.le
                (hF₀_nn v hv) (hF₀_lip v hv) x.2)
          have hF0_le : F₀ v x.2 ≤ K_exp * C_Q0 *
              Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w))) := by
            have hg := hF₀_gron v hv x.1 hx_B.1 x.2 hx_B.2
            rw [← hw_eq] at hg
            calc F₀ v x.2 ≤ K_exp * (1 + ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (Φ w) A D|) := hg
              _ ≤ K_exp * (C_Q0 *
                    Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w)))) :=
                  mul_le_mul_of_nonneg_left hQ0_sh hK_exp_pos.le
              _ = K_exp * C_Q0 *
                    Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w))) := by ring
          have hsq_pos : 0 < Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w))) :=
            Real.sqrt_pos.mpr (by linarith only [hN_nn])
          calc C_bdiv *
                (h_env v / Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w)))) *
                Ψ_v x.2
              ≤ C_bdiv *
                (h_env v / Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w)))) *
                (K_exp * C_Q0 *
                  Real.sqrt (1 + mat2NormSq (γ_mat2 H i (Φ w)) (sphShearC4 H i (Φ w)))) :=
                mul_le_mul_of_nonneg_left (hΨ_le_F0.trans hF0_le)
                  (mul_nonneg hC_bdiv_pos.le (div_nonneg hv_pos.le hsq_pos.le))
            _ = (C_bdiv * K_exp * C_Q0) * h_env v := by
                field_simp [hsq_pos.ne']
        linarith only [hLD_le, h1, h2]
      · simp only [hwin, ↓reduceIte, mul_zero, zero_mul] at hLD_le
        linarith only [hLD_le, hR1a_nn x, hR1b_nn x, hR2_nn x]
    have hsub_int : IntegrableOn (fun x => L_v x - D_v x) O_v := hLv_int.sub hDV_int
    have hmax_int : IntegrableOn (fun x => max (L_v x - D_v x) 0) O_v :=
      hsub_int.sup integrableOn_zero
    have hLv_real_le : (∫ x in O_v, L_v x) ≤
        C_ibp * h_env v + ∫ x in O_v, max (L_v x - D_v x) 0 := by
      have hdecomp : (∫ x in O_v, L_v x) =
          (∫ x in O_v, (L_v x - D_v x)) + (∫ x in O_v, D_v x) := by
        rw [← integral_add hsub_int hDV_int]
        exact setIntegral_congr_fun hOv_open.measurableSet fun _ _ => by ring
      have hle_max : (∫ x in O_v, (L_v x - D_v x)) ≤ ∫ x in O_v, max (L_v x - D_v x) 0 :=
        setIntegral_mono hsub_int hmax_int fun _ => le_max_left _ _
      linarith only [hdecomp, hle_max, hDV_le_ibp]
    have hLv_lint : (∫⁻ x in O_v, ENNReal.ofReal (L_v x)) = ENNReal.ofReal (∫ x in O_v, L_v x) :=
      (ofReal_integral_eq_lintegral_ofReal hLv_int
        ((ae_restrict_iff' hOv_open.measurableSet).mpr (Eventually.of_forall hLv_nn))).symm
    have hmax_lint : ENNReal.ofReal (∫ x in O_v, max (L_v x - D_v x) 0) =
        ∫⁻ x in O_v, ENNReal.ofReal (max (L_v x - D_v x) 0) :=
      ofReal_integral_eq_lintegral_ofReal hmax_int (Eventually.of_forall fun _ => le_max_right _ _)
    have hR1a_m : Measurable (fun x => ENNReal.ofReal (R1a_v x)) := hR1a_z_meas.comp hι_cont.measurable
    have hR1b_m : Measurable (fun x => ENNReal.ofReal (R1b_v x)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.mul ((hΨ_lip.continuous.measurable.comp measurable_snd).pow_const _)).indicator
          hB_slice_meas)
    have hR1b_le : (∫⁻ x in O_v, ENNReal.ofReal (R1b_v x)) ≤
        ENNReal.ofReal (δ_Y * (6 * δ_u)) *
          (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
      let I_u3 : Set ℝ := Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u)
      let g_y : (ℝ × ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (screenWeightGp p (φ v y))
      have hgy_m : Measurable g_y :=
        ENNReal.measurable_ofReal.comp
          ((screenWeightGp_properties hp1 hp2).1.measurable.comp hφv_lip.continuous.measurable)
      have hdom_x : ∀ x : ℝ × (ℝ × ℝ),
          ENNReal.ofReal (R1b_v x) ≤
            ENNReal.ofReal δ_Y * ((I_u3.indicator (fun _ => (1 : ℝ≥0∞)) x.1) * g_y x.2) := by
        intro x
        by_cases hx : x ∈ B_slice
        · dsimp [R1b_v, g_y]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1, one_mul,
            ENNReal.ofReal_mul hδ_Y_pos.le]
          exact mul_le_mul_right
            (ENNReal.ofReal_le_ofReal (screenWeightAp_rpow_conj_le_Gp hp1 hp2 (hφv_nn x.2))) _
        · dsimp [R1b_v]; rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]; exact zero_le
      have hprod_eq :
          (∫⁻ x : ℝ × (ℝ × ℝ), (I_u3.indicator (fun _ => (1 : ℝ≥0∞)) x.1) * g_y x.2) =
          ENNReal.ofReal (6 * δ_u) * ∫⁻ y : ℝ × ℝ, g_y y := by
        have hm_p : Measurable (fun x : ℝ × (ℝ × ℝ) =>
            (I_u3.indicator (fun _ => (1 : ℝ≥0∞)) x.1) * g_y x.2) :=
          ((measurable_const.indicator isClosed_Icc.measurableSet).comp measurable_fst).mul
            (hgy_m.comp measurable_snd)
        change (∫⁻ x, _ ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))) = _
        rw [lintegral_prod _ hm_p.aemeasurable]
        have h_in : ∀ u : ℝ,
            (∫⁻ y : ℝ × ℝ, I_u3.indicator (fun _ => (1 : ℝ≥0∞)) u * g_y y) =
            I_u3.indicator (fun _ => (1 : ℝ≥0∞)) u * ∫⁻ y : ℝ × ℝ, g_y y :=
          fun u => lintegral_const_mul _ hgy_m
        simp_rw [h_in]
        rw [lintegral_mul_const _ (measurable_const.indicator isClosed_Icc.measurableSet),
          lintegral_indicator isClosed_Icc.measurableSet, setLIntegral_one, Real.volume_Icc]
        ring_nf
      calc (∫⁻ x in O_v, ENNReal.ofReal (R1b_v x))
          ≤ ∫⁻ x : ℝ × (ℝ × ℝ), ENNReal.ofReal (R1b_v x) := setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ x : ℝ × (ℝ × ℝ),
              ENNReal.ofReal δ_Y * ((I_u3.indicator (fun _ => (1 : ℝ≥0∞)) x.1) * g_y x.2) :=
            lintegral_mono hdom_x
        _ = ENNReal.ofReal δ_Y *
              ∫⁻ x : ℝ × (ℝ × ℝ), (I_u3.indicator (fun _ => (1 : ℝ≥0∞)) x.1) * g_y x.2 := by
            refine lintegral_const_mul _ ?_
            exact ((measurable_const.indicator isClosed_Icc.measurableSet).comp measurable_fst).mul
              (hgy_m.comp measurable_snd)
        _ = ENNReal.ofReal (δ_Y * (6 * δ_u)) * ∫⁻ y : ℝ × ℝ, g_y y := by
            rw [hprod_eq, ← mul_assoc, ← ENNReal.ofReal_mul hδ_Y_pos.le]
    have hR2_le : (∫⁻ x in O_v, ENNReal.ofReal (R2_v x)) ≤ ENNReal.ofReal (C_err2 * h_env v) := by
      calc (∫⁻ x in O_v, ENNReal.ofReal (R2_v x))
          ≤ ∫⁻ x : ℝ × (ℝ × ℝ), ENNReal.ofReal (R2_v x) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ _ in B_slice, ENNReal.ofReal ((C_bdiv * K_exp * C_Q0) * h_env v) := by
            rw [← lintegral_indicator hB_slice_meas]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ B_slice <;> simp [R2_v, hx]
        _ = ENNReal.ofReal (C_err2 * h_env v) := by
            rw [setLIntegral_const, hB_slice_vol, ← ENNReal.ofReal_mul (by positivity)]
            dsimp [C_err2]; ring_nf
    have hmax_le : (∫⁻ x in O_v, ENNReal.ofReal (max (L_v x - D_v x) 0)) ≤
        (∫⁻ x in O_v, R1a_z (ι_v x)) +
        (∫⁻ x in O_v, ENNReal.ofReal (R1b_v x)) +
        (∫⁻ x in O_v, ENNReal.ofReal (R2_v x)) := by
      calc (∫⁻ x in O_v, ENNReal.ofReal (max (L_v x - D_v x) 0))
          ≤ ∫⁻ x in O_v, (ENNReal.ofReal (R1a_v x) + ENNReal.ofReal (R1b_v x) +
              ENNReal.ofReal (R2_v x)) := by
            refine setLIntegral_mono' hOv_open.measurableSet fun x hx => ?_
            have hpt := ENNReal.ofReal_le_ofReal (hpt_slice x hx)
            rwa [ENNReal.ofReal_add (add_nonneg (hR1a_nn x) (hR1b_nn x)) (hR2_nn x),
              ENNReal.ofReal_add (hR1a_nn x) (hR1b_nn x)] at hpt
        _ = (∫⁻ x in O_v, R1a_z (ι_v x)) +
              (∫⁻ x in O_v, ENNReal.ofReal (R1b_v x)) +
              (∫⁻ x in O_v, ENNReal.ofReal (R2_v x)) := by
            have h12_m : Measurable (fun x => ENNReal.ofReal (R1a_v x) + ENNReal.ofReal (R1b_v x)) :=
              hR1a_m.add hR1b_m
            rw [lintegral_add_left h12_m, lintegral_add_left hR1a_m]
    calc (∫⁻ x in O_v, ENNReal.ofReal (L_v x))
        = ENNReal.ofReal (∫ x in O_v, L_v x) := hLv_lint
      _ ≤ ENNReal.ofReal (C_ibp * h_env v + ∫ x in O_v, max (L_v x - D_v x) 0) :=
          ENNReal.ofReal_le_ofReal hLv_real_le
      _ = ENNReal.ofReal (C_ibp * h_env v) +
            ∫⁻ x in O_v, ENNReal.ofReal (max (L_v x - D_v x) 0) := by
          rw [ENNReal.ofReal_add (by dsimp [C_ibp]; positivity)
            (setIntegral_nonneg hOv_open.measurableSet fun _ _ => le_max_right _ (0 : ℝ)),
            hmax_lint]
      _ ≤ ENNReal.ofReal (C_ibp * h_env v) +
            ((∫⁻ x in O_v, R1a_z (ι_v x)) +
              ENNReal.ofReal (δ_Y * (6 * δ_u)) *
                (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) +
              ENNReal.ofReal (C_err2 * h_env v)) :=
          add_le_add le_rfl (hmax_le.trans (add_le_add (add_le_add le_rfl hR1b_le) hR2_le))
      _ = ENNReal.ofReal ((C_ibp + C_err2) * h_env v) +
            (∫⁻ x in O_v, R1a_z (ι_v x)) +
            ENNReal.ofReal (δ_Y * (6 * δ_u)) *
              (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
          have hadd_env : ENNReal.ofReal (C_ibp * h_env v) + ENNReal.ofReal (C_err2 * h_env v) =
              ENNReal.ofReal ((C_ibp + C_err2) * h_env v) := by
            rw [← ENNReal.ofReal_add (by dsimp [C_ibp]; positivity) (by dsimp [C_err2]; positivity)]
            congr 1; ring
          rw [← hadd_env]; ac_rfl
  -- 2. Integrate over v ∈ Set.Ioo (-V_late) (-ε) and pull back R1a_z via Φ
  have hhenv_int_le :
      (∫⁻ v in Set.Ioo (-V_late) (-ε), ENNReal.ofReal ((C_ibp + C_err2) * h_env v)) ≤
      ENNReal.ofReal ((C_ibp + C_err2) * I_h1) := by
    calc (∫⁻ v in Set.Ioo (-V_late) (-ε), ENNReal.ofReal ((C_ibp + C_err2) * h_env v))
        ≤ ∫⁻ v in Set.Ico (-(H.δ₀ / 2)) 0, ENNReal.ofReal ((C_ibp + C_err2) * h_env v) :=
          lintegral_mono_set hIoo_ico
      _ = ENNReal.ofReal (∫ v in Set.Ico (-(H.δ₀ / 2)) 0, (C_ibp + C_err2) * h_env v) := by
          symm
          exact ofReal_integral_eq_lintegral_ofReal
            (hh_l1.const_mul (C_ibp + C_err2))
            ((ae_restrict_iff' measurableSet_Ico).mpr
              (Eventually.of_forall fun v hv =>
                mul_nonneg (by dsimp [C_ibp, C_err2]; positivity)
                  (le_trans zero_le_one (hh_ge1 v hv))))
      _ = ENNReal.ofReal ((C_ibp + C_err2) * I_h1) := by rw [integral_const_mul]
  have hR1a_pull_le :
      (∫⁻ v in Set.Ioo (-V_late) (-ε),
        ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
          R1a_z (mkNullVec4 x.1 v x.2)) ≤
      ENNReal.ofReal (C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ep) := by
    rw [← slab_tonelli_splitSliceVEquiv4_local hΦUi_open (-V_late) ε hR1a_z_meas]
    let U_slab : Set Vec4 := U_i_conn ∩ (fun w : Vec4 => (Φ w) 1) ⁻¹' Set.Ioo (-V_late) (-ε)
    have hU_slab_sub : U_slab ⊆ U_i_conn := fun _ hw => hw.1
    have hΦ1_cont : ContinuousOn (fun w : Vec4 => (Φ w) 1) U_i_conn :=
      (EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn
        (hΦ_smooth.continuousOn.mono hUi_sub)
    have hU_slab_open : IsOpen U_slab :=
      hΦ1_cont.isOpen_inter_preimage hUi_open isOpen_Ioo
    have hΦ_img_slab : Φ '' U_slab = {z ∈ Φ '' U_i_conn | z 1 ∈ Set.Ioo (-V_late) (-ε)} := by
      ext z; constructor
      · rintro ⟨w, ⟨hwU, hwV⟩, rfl⟩; exact ⟨⟨w, hwU, rfl⟩, hwV⟩
      · rintro ⟨⟨w, hwU, rfl⟩, hwV⟩; exact ⟨w, ⟨hwU, hwV⟩, rfl⟩
    have hΦ_fd_slab : ∀ w ∈ U_slab, HasFDerivWithinAt Φ (fderiv ℝ Φ w) U_slab w := fun w hw =>
      (((hΦ_smooth.of_le hle1).contDiffAt
        (hU_open.mem_nhds (hUi_sub hw.1))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    rw [← hΦ_img_slab,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_slab_open.measurableSet
        hΦ_fd_slab (hbij.mono (hU_slab_sub.trans hUi_sub)) R1a_z]
    have hpt_w : ∀ w ∈ U_slab,
        ENNReal.ofReal |(fderiv ℝ Φ w).det| * R1a_z (Φ w) ≤
        ENNReal.ofReal (C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * (E_w w) ^ p) := by
      intro w ⟨hwU, hwV⟩
      dsimp only [R1a_z]
      rw [hΦ_inv_m_eq w hwU]
      by_cases hE0 : E_w w = 0
      · simp [hE0, Real.zero_rpow hp_pos.ne']
      · have hwin : (Φ w) 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
            ((Φ w) 2, (Φ w) 3) ∈ Metric.closedBall θ_0 (2 * δ_y) := by
          by_contra hnw
          apply hE0
          rw [hEw_eq w]
          have hnot : ¬(w ∈ U_i_conn ∧
              (collarTransitionPhi4 B H i w) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 ∧
              (collarTransitionPhi4 B H i w) 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
              ((collarTransitionPhi4 B H i w) 2, (collarTransitionPhi4 B H i w) 3) ∈
                Metric.closedBall θ_0 (2 * δ_y) ∧
              sphLapseBT4 B H i (collarTransitionPhi4 B H i w) ∈
                Set.Icc (bT_lo / 2) (2 * bT_hi)) :=
            fun h => hnw ⟨h.2.2.1, h.2.2.2.1⟩
          exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
        have hdet_up := (hQ0_win w hwU (hIoo_sub hwV) hwin.1 hwin.2).2.2
        rw [← ENNReal.ofReal_mul (abs_nonneg _), Real.mul_rpow hC_bdiv_pos.le (hEw_nn w)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hm := mul_le_mul_of_nonneg_right hdet_up
          (mul_nonneg (Real.rpow_nonneg hδ_Y_pos.le (-(p - 1)))
            (mul_nonneg (Real.rpow_nonneg hC_bdiv_pos.le p)
              (Real.rpow_nonneg (hEw_nn w) p)))
        linarith only [hm]
    calc (∫⁻ w in U_slab, ENNReal.ofReal |(fderiv ℝ Φ w).det| * R1a_z (Φ w))
        ≤ ∫⁻ w in U_slab,
            ENNReal.ofReal (C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * (E_w w) ^ p) :=
          setLIntegral_mono' hU_slab_open.measurableSet hpt_w
      _ ≤ ∫⁻ w in U_i_conn,
            ENNReal.ofReal (C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * (E_w w) ^ p) :=
          lintegral_mono_set hU_slab_sub
      _ = ENNReal.ofReal
            (∫ w in U_i_conn, (C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p) * (E_w w) ^ p) := by
          symm
          exact ofReal_integral_eq_lintegral_ofReal
            (hEw_int.const_mul _)
            (Eventually.of_forall fun w =>
              mul_nonneg (by positivity) (Real.rpow_nonneg (hEw_nn w) p))
      _ = ENNReal.ofReal (C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ep) := by
          rw [integral_const_mul]
  -- Measurability of the three v-integrands and assembly
  let U_V2 : Set (ℝ × (ℝ × ℝ)) := I_V0 ×ˢ Set.univ
  have hU_V2_open : IsOpen U_V2 := isOpen_Ioo.prod isOpen_univ
  have h1_m : Measurable (fun v : ℝ =>
      ENNReal.ofReal ((C_ibp + C_err2) * I_V0.indicator h_env v)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul
        (measurable_indicator_of_continuousOn_open4 isOpen_Ioo
          (hh_cont.mono Set.Ioo_subset_Ico_self)))
  have h2_m : Measurable (fun v : ℝ =>
      ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
        R1a_z (mkNullVec4 x.1 v x.2)) := by
    let U_mk : Set (ℝ × (ℝ × (ℝ × ℝ))) := splitSliceVEquiv4.symm ⁻¹' (Φ '' U_i_conn)
    have hU_mk_open : IsOpen U_mk := hΦUi_open.preimage continuous_splitSliceVEquiv4_symm_local
    have hjoint_m : Measurable (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
        U_mk.indicator (fun r => R1a_z (splitSliceVEquiv4.symm r)) q) :=
      (hR1a_z_meas.comp continuous_splitSliceVEquiv4_symm_local.measurable).indicator
        hU_mk_open.measurableSet
    have heq_fn : (fun v : ℝ =>
        ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
          R1a_z (mkNullVec4 x.1 v x.2)) =
        fun v : ℝ => ∫⁻ x : ℝ × (ℝ × ℝ),
          U_mk.indicator (fun r => R1a_z (splitSliceVEquiv4.symm r)) (v, x) := by
      ext v
      let O_v : Set (ℝ × (ℝ × ℝ)) := {x | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn}
      have hOv_eq : O_v = (fun x => splitSliceVEquiv4.symm (v, x)) ⁻¹' (Φ '' U_i_conn) := by
        ext x
        change mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn ↔ splitSliceVEquiv4.symm (v, x) ∈ Φ '' U_i_conn
        rw [splitSliceVEquiv4_symm_eq_mkNullVec4_local v x]
      have hOv_m : MeasurableSet O_v := by
        rw [hOv_eq]
        exact (hΦUi_open.preimage
          (continuous_splitSliceVEquiv4_symm_local.comp
            ((continuous_const (y := v)).prodMk continuous_id))).measurableSet
      rw [← lintegral_indicator hOv_m]
      refine lintegral_congr fun x => ?_
      have hsp_eq := splitSliceVEquiv4_symm_eq_mkNullVec4_local v x
      by_cases hx : x ∈ O_v
      · have hmk : (v, x) ∈ U_mk := by
          simp only [U_mk, Set.mem_preimage, hsp_eq]; exact hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmk, hsp_eq]
      · have hmk : (v, x) ∉ U_mk := by
          simp only [U_mk, Set.mem_preimage, hsp_eq]; exact hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hmk]
    rw [heq_fn]
    exact hjoint_m.lintegral_prod_right'
  have hGp_V_m : Measurable (fun v : ℝ =>
      ∫⁻ y : ℝ × ℝ,
        ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume) := by
    have hGp_m : Measurable (screenWeightGp p) := (screenWeightGp_properties hp1 hp2).1.measurable
    have hφ_ind_m : Measurable (U_V2.indicator (fun q => φ q.1 q.2)) :=
      measurable_indicator_of_continuousOn_open4 hU_V2_open hφ_joint_cont
    have hind_eq :
        (fun q : ℝ × (ℝ × ℝ) =>
          ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) =
        fun q => ENNReal.ofReal (screenWeightGp p (U_V2.indicator (fun r => φ r.1 r.2) q)) := by
      ext q
      by_cases hq : q ∈ U_V2
      · simp [Set.indicator_of_mem hq]
      · have h0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
        simp [Set.indicator_of_notMem hq, h0]
    have hm_q : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) := by
      rw [hind_eq]; exact ENNReal.measurable_ofReal.comp (hGp_m.comp hφ_ind_m)
    exact hm_q.lintegral_prod_right'
  have hcongr1 : (∫⁻ v in Set.Ioo (-V_late) (-ε),
      ENNReal.ofReal ((C_ibp + C_err2) * I_V0.indicator h_env v)) =
      ∫⁻ v in Set.Ioo (-V_late) (-ε), ENNReal.ofReal ((C_ibp + C_err2) * h_env v) :=
    setLIntegral_congr_fun measurableSet_Ioo fun v hv => by
      rw [Set.indicator_of_mem (hIoo_sub hv)]
  have hcongr_Gp : ∀ v ∈ Set.Ioo (-V_late) (-ε),
      (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) =
      ∫⁻ y : ℝ × ℝ,
        ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume := by
    intro v hv
    refine lintegral_congr fun y => ?_
    have hm : (v, y) ∈ U_V2 := ⟨hIoo_sub hv, trivial⟩
    rw [Set.indicator_of_mem hm]
  calc (∫⁻ v in Set.Ioo (-V_late) (-ε),
          ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
            ENNReal.ofReal (sphCoercZ4 B H i Wb p φ (mkNullVec4 x.1 v x.2)))
      ≤ ∫⁻ v in Set.Ioo (-V_late) (-ε),
          (ENNReal.ofReal ((C_ibp + C_err2) * I_V0.indicator h_env v) +
            (∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
              R1a_z (mkNullVec4 x.1 v x.2)) +
            ENNReal.ofReal (δ_Y * (6 * δ_u)) *
              (∫⁻ y : ℝ × ℝ,
                ENNReal.ofReal
                  (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
        rw [Set.indicator_of_mem (hIoo_sub hv), ← hcongr_Gp v hv]
        exact hslice_all v hv
    _ = (∫⁻ v in Set.Ioo (-V_late) (-ε),
          ENNReal.ofReal ((C_ibp + C_err2) * I_V0.indicator h_env v)) +
        (∫⁻ v in Set.Ioo (-V_late) (-ε),
          ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
            R1a_z (mkNullVec4 x.1 v x.2)) +
        ENNReal.ofReal (δ_Y * (6 * δ_u)) *
          (∫⁻ v in Set.Ioo (-V_late) (-ε),
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
        have h12_v_m : Measurable (fun v =>
            ENNReal.ofReal ((C_ibp + C_err2) * I_V0.indicator h_env v) +
            ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
              R1a_z (mkNullVec4 x.1 v x.2)) := h1_m.add h2_m
        rw [lintegral_add_left h12_v_m, lintegral_add_left h1_m,
          lintegral_const_mul _ hGp_V_m]
        congr 2
        exact setLIntegral_congr_fun measurableSet_Ioo fun v hv => (hcongr_Gp v hv).symm
    _ ≤ ENNReal.ofReal ((C_ibp + C_err2) * I_h1) +
        ENNReal.ofReal (C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ep) +
        ENNReal.ofReal (δ_Y * (6 * δ_u)) *
          (∫⁻ v in Set.Ioo (-V_late) (-ε),
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
        rw [hcongr1]
        exact add_le_add (add_le_add hhenv_int_le hR1a_pull_le) le_rfl
    _ = ENNReal.ofReal ((C_ibp + C_err2) * I_h1 +
          C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ep) +
        ENNReal.ofReal (δ_Y * (6 * δ_u)) *
          (∫⁻ v in Set.Ioo (-V_late) (-ε),
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
        have hnn1 : 0 ≤ (C_ibp + C_err2) * I_h1 :=
          mul_nonneg (by dsimp [C_ibp, C_err2]; positivity)
            (setIntegral_nonneg measurableSet_Ico fun v hv => le_trans zero_le_one (hh_ge1 v hv))
        have hnn2 : 0 ≤ C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ep :=
          mul_nonneg (by positivity)
            (integral_nonneg fun w => Real.rpow_nonneg (hEw_nn w) p)
        rw [ENNReal.ofReal_add hnn1 hnn2]

set_option maxHeartbeats 600000 in
open scoped Classical in
/-- **4D Ray-Tube to Vitali Lower Bound (`1 < p ≤ 2`)**: integrates the Vitali–Li angular cone
transfer inequality along `v ∈ (-V_late, -ε)`, performs the 1D ray change of variables along
`x ∈ E₃`, pushes forward via `graphShearEquiv4 B.f`, and changes variables via `Φ` onto the slice
coercivity integral. -/
lemma sph_ray_tube_vitali_lower_bound4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {U_i_conn : Set Vec4} (hUi_open : IsOpen U_i_conn)
    (hUi_sub : U_i_conn ⊆ collarUnderGraphOpen4 B H i)
    (hΦUi_open : IsOpen (collarTransitionPhi4 B H i '' U_i_conn))
    {u_0 : ℝ} {θ_0 : ℝ × ℝ}
    {δ_u δ_y τ_small K_k c_0 c_γ c_jac C_bdiv K_exp c₀ Λ p δ_2 C_ν d₀ r₀ ε : ℝ}
    {E₃ : Set Vec3} {χ_ug : Vec4 → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_ug)
    {h_env : ℝ → ℝ} {Y_inf : Vec3 → ℝ × ℝ} {J : Set (ℝ × ℝ)}
    {F₀ : ℝ → (ℝ × ℝ) → ℝ}
    (hδ_u : 0 < δ_u) (hδ_y : 0 < δ_y) (hτ : 0 < τ_small) (hKk_ge1 : 1 ≤ K_k)
    (hKτ : K_k * τ_small ≤ 3 * H.δ₀ / 8)
    (hc0_pos : 0 < c_0) (hcγ_pos : 0 < c_γ) (hc_jac_pos : 0 < c_jac)
    (hC_bdiv_pos : 0 < C_bdiv) (hK_exp_pos : 0 < K_exp)
    (hc₀_pos : 0 < c₀) (hΛ_10 : 10 * c₀ ≤ Λ) (hΛ_r0 : 10 * c₀ / r₀ ≤ Λ)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hδ_2_pos : 0 < δ_2)
    (_hC_ν_nn : 0 ≤ C_ν) (hd₀_pos : 0 < d₀) (hr₀_pos : 0 < r₀)
    (hE₃_comp : IsCompact E₃)
    (hY_meas : Measurable Y_inf)
    (hY_drift : ∀ x ∈ E₃, ∀ s_d ∈ Set.Ioc (0 : ℝ) τ_small,
      let z := collarTransitionPhi4 B H i (joinTimeSpatial4 (B.f x - s_d) x)
      dist (z 2, z 3) (Y_inf x) ≤ K_k ^ 2 * (-z 1))
    (hν_fin : ((volume.restrict E₃).map Y_inf) Set.univ < ⊤)
    (hν_dom : (volume.restrict E₃).map Y_inf ≤
      ENNReal.ofReal C_ν • (volume : Measure (ℝ × ℝ)))
    (hJ_comp : IsCompact J) (hJ_ne : J.Nonempty)
    (hdens : ∀ y ∈ J, ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
      ENNReal.ofReal d₀ * volume (Metric.closedBall y r) ≤
        ((volume.restrict E₃).map Y_inf) (Metric.closedBall y r))
    (hh_cont : ContinuousOn h_env (Set.Ico (-(H.δ₀ / 2)) 0))
    (hh_mom : IntegrableOn (fun v => |v| * (h_env v) ^ 2) (Set.Ico (-(H.δ₀ / 2)) 0))
    (hh_ge1 : ∀ v ∈ Set.Ico (-(H.δ₀ / 2)) 0, 1 ≤ h_env v)
    (hF₀_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F₀ q.1 q.2)
      (Set.Ioo (-(H.δ₀ / 2)) 0 ×ˢ Set.univ))
    (hF₀_meas : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, Measurable (F₀ v))
    (hF₀_nn : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y, 0 ≤ F₀ v y)
    (hF₀_bdd : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y, F₀ v y ≤ c₀ * h_env v)
    (hF₀_lip : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0, ∀ y₁ y₂,
      |F₀ v y₁ - F₀ v y₂| ≤ c₀ * h_env v * dist y₁ y₂)
    (hF₀_gron : ∀ v ∈ Set.Ioo (-(H.δ₀ / 2)) 0,
      ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ y ∈ Metric.closedBall θ_0 (2 * δ_y),
        F₀ v y ≤ K_exp * (1 + ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v y) A D|))
    (hray_E₃ : ∀ x ∈ E₃, ∀ s_d ∈ Set.Ioc (0 : ℝ) (3 * τ_small / 8),
      let Φ := collarTransitionPhi4 B H i
      let w := joinTimeSpatial4 (B.f x - s_d) x
      let z := Φ w
      let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y K_k⁻¹ K_k
      w ∈ U_i_conn ∧
      z 0 ∈ Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ∧
      z 1 ∈ Set.Ioo (-(H.δ₀ / 2)) 0 ∧
      (z 2, z 3) ∈ Metric.closedBall θ_0 (δ_y / 2) ∧
      -(K_k * s_d) ≤ z 1 ∧ z 1 ≤ -(K_k⁻¹ * s_d) ∧
      pderiv4 0 (fun r => Φ r 1) w ∈ Set.Icc K_k⁻¹ K_k ∧
      c_jac ≤ |(fderiv ℝ Φ w).det| ∧
      2 * c_0 * c_γ ≤ Wb z ∧
      0 ≤ sphBoostQ4 B H i z ∧
      sphBoostQ4 B H i z ≤ C_bdiv * K_k ∧
      0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) ∧
      1 + (∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|) ≤
        C_bdiv * Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)))
    (hdiv_W_nn : ∀ w ∈ U_i_conn,
      (collarTransitionPhi4 B H i w) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 →
      0 ≤ sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y K_k⁻¹ K_k
        (collarTransitionPhi4 B H i w))
    (hε_pos : 0 < ε) (_hε_lt : ε < K_k⁻¹ * (3 * τ_small / 8)) :
    let Φ := collarTransitionPhi4 B H i
    let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y K_k⁻¹ K_k
    let φ : ℝ → (ℝ × ℝ) → ℝ := fun v y => angularCone2 J (Λ * h_env v) (F₀ v) y
    let V_late : ℝ := K_k⁻¹ * (3 * τ_small / 8)
    let D_Q : ℝ := (1 + C_bdiv * K_k) * Real.sqrt (1 + C_bdiv * K_k)
    let c_coerc : ℝ := (2 * c_0 * c_γ * c_jac) / (K_exp * C_bdiv * D_Q * K_k)
    let C_mom : ℝ := (c₀ ^ 2 + c₀ * Λ + K_exp * C_bdiv * Λ) * K_k ^ 2
    let I_mom : ℝ := ∫ v in Set.Ico (-(H.δ₀ / 2)) 0, |v| * (h_env v) ^ 2
    ENNReal.ofReal (d₀ / 1600) *
      (∫⁻ v in Set.Ioo (-V_late) (-ε),
        ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) ≤
      ENNReal.ofReal c_coerc⁻¹ *
        (∫⁻ v in Set.Ioo (-V_late) (-ε),
          ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
            ENNReal.ofReal (sphCoercZ4 B H i Wb p φ (mkNullVec4 x.1 v x.2))) +
      ENNReal.ofReal ((volume E₃).toReal *
        (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p * V_late)) +
      ENNReal.ofReal (δ_2 * C_ν) *
        (∫⁻ v in Set.Ioo (-V_late) (-ε),
          ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
  intro Φ Wb φ V_late D_Q c_coerc C_mom I_mom
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hKk_pos : 0 < K_k := lt_of_lt_of_le zero_lt_one hKk_ge1
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ_10
  have hc₀_le_Λ : c₀ ≤ Λ := by linarith only [hc₀_pos, hΛ_10]
  let s_top : ℝ := 3 * τ_small / 8
  have hs_top_pos : 0 < s_top := by dsimp [s_top]; positivity
  have hs_top_le : s_top ≤ τ_small := by dsimp [s_top]; linarith only [hτ]
  have hV_late_pos : 0 < V_late := mul_pos (inv_pos.mpr hKk_pos) hs_top_pos
  have hV_late_le38 : V_late ≤ 3 * H.δ₀ / 8 := by
    have hinv_le1 : K_k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hKk_ge1
    calc V_late = K_k⁻¹ * s_top := rfl
      _ ≤ 1 * τ_small := mul_le_mul hinv_le1 hs_top_le hs_top_pos.le zero_le_one
      _ ≤ K_k * τ_small := mul_le_mul_of_nonneg_right hKk_ge1 hτ.le
      _ ≤ 3 * H.δ₀ / 8 := hKτ
  have hDQ_pos : 0 < D_Q := by dsimp [D_Q]; positivity
  have hc_coerc_pos : 0 < c_coerc := by dsimp [c_coerc]; positivity
  have hC_mom_pos : 0 < C_mom := by dsimp [C_mom]; positivity
  have hE₃_meas : MeasurableSet E₃ := hE₃_comp.isClosed.measurableSet
  have hE₃_fin : volume E₃ < ⊤ := hE₃_comp.measure_lt_top
  let ν : Measure (ℝ × ℝ) := (volume.restrict E₃).map Y_inf
  have : IsFiniteMeasure ν := ⟨hν_fin⟩
  obtain ⟨hU_open, _, _, _, hbij, _, _, _, hΦ_smooth, _, _, _⟩ :=
    collarTransitionPhi4_properties hc0 B H i
  have hW_sub_V : Φ '' U_i_conn ⊆ Φ '' collarUnderGraphOpen4 B H i := Set.image_mono hUi_sub
  let I_V0 : Set ℝ := Set.Ioo (-(H.δ₀ / 2)) 0
  have hIoo_sub : Set.Ioo (-V_late) (-ε) ⊆ I_V0 := fun v hv =>
    ⟨lt_of_lt_of_le (by linarith [H.hδ₀_pos])
      ((neg_le_neg hV_late_le38).trans hv.1.le),
      lt_trans hv.2 (neg_lt_zero.mpr hε_pos)⟩
  have hIoo_ico : Set.Ioo (-V_late) (-ε) ⊆ Set.Ico (-(H.δ₀ / 2)) 0 :=
    fun v hv => ⟨(hIoo_sub hv).1.le, (hIoo_sub hv).2⟩
  let U_V2 : Set (ℝ × (ℝ × ℝ)) := I_V0 ×ˢ Set.univ
  have hU_V2_open : IsOpen U_V2 := isOpen_Ioo.prod isOpen_univ
  have hφ_joint_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => φ q.1 q.2) U_V2 :=
    continuousOn_angularCone2_joint hJ_comp hJ_ne hΛ_pos
      (hh_cont.mono Set.Ioo_subset_Ico_self)
      (fun v hv => lt_of_lt_of_le zero_lt_one (hh_ge1 v ⟨hv.1.le, hv.2⟩))
      (hF₀_cont.mono (Set.prod_mono_right (Set.subset_univ J)))
  obtain ⟨_, hAp_lip⟩ := screenWeightAp_mono_and_lipschitz hp1 hp2
  -- Joint measurable integrands on (v, y)
  let lhs_joint : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (U_V2.indicator (fun r => F₀ r.1 r.2 * screenWeightAp p (φ r.1 r.2)) q)
  have hlhs_joint_m : Measurable lhs_joint :=
    ENNReal.measurable_ofReal.comp
      (measurable_indicator_of_continuousOn_open4 hU_V2_open
        (hF₀_cont.mul (hAp_lip.continuous.comp_continuousOn hφ_joint_cont)))
  let err_joint : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (U_V2.indicator (fun r =>
      C_mom * ((-r.1) * (h_env r.1) ^ 2) +
      δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p +
      δ_2 * (screenWeightAp p (φ r.1 r.2)) ^ (p / (p - 1))) q)
  have herr_joint_m : Measurable err_joint := by
    have h1 : ContinuousOn (fun r : ℝ × (ℝ × ℝ) =>
        C_mom * ((-r.1) * (h_env r.1) ^ 2) + δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p) U_V2 :=
      (continuousOn_const.mul (continuousOn_fst.neg.mul
        (((hh_cont.mono Set.Ioo_subset_Ico_self).comp continuousOn_fst fun q hq => hq.1).pow 2))).add
        continuousOn_const
    have h2 : ContinuousOn (fun r : ℝ × (ℝ × ℝ) =>
        δ_2 * (screenWeightAp p (φ r.1 r.2)) ^ (p / (p - 1))) U_V2 :=
      continuousOn_const.mul
        ((hAp_lip.continuous.comp_continuousOn hφ_joint_cont).rpow_const fun _ _ =>
          Or.inr (div_pos hp_pos hpm1_pos).le)
    exact ENNReal.measurable_ofReal.comp
      (measurable_indicator_of_continuousOn_open4 hU_V2_open (h1.add h2))
  -- 1. Slice Vitali lower bound integrated over v ∈ Set.Ioo (-V_late) (-ε)
  have hvit_slab :
      ENNReal.ofReal (d₀ / 1600) *
        (∫⁻ v in Set.Ioo (-V_late) (-ε),
          ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) ≤
      ∫⁻ v in Set.Ioo (-V_late) (-ε), ∫⁻ x in E₃, lhs_joint (v, Y_inf x) := by
    have hpt_v : ∀ v ∈ Set.Ioo (-V_late) (-ε),
        ENNReal.ofReal (d₀ / 1600) *
          (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) ≤
        ∫⁻ x in E₃, lhs_joint (v, Y_inf x) := by
      intro v hv_sl
      have hv : v ∈ I_V0 := hIoo_sub hv_sl
      have hv_ico : v ∈ Set.Ico (-(H.δ₀ / 2)) 0 := hIoo_ico hv_sl
      obtain ⟨_, _, hGp_int, hFA_int_ν, _, hvit_le⟩ :=
        angularCone2_vitali_transfer_le hp1 hp2 ν hJ_comp hJ_ne
          hd₀_pos hr₀_pos hc₀_pos (hh_ge1 v hv_ico) hΛ_10 hΛ_r0 hdens
          (hF₀_meas v hv) (hF₀_nn v hv) (hF₀_bdd v hv)
          (fun x _ y _ => (le_abs_self _).trans (hF₀_lip v hv x y))
      have hGp_lint : (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y))) =
          ENNReal.ofReal (∫ y : ℝ × ℝ, screenWeightGp p (φ v y)) :=
        (ofReal_integral_eq_lintegral_ofReal hGp_int
          (Eventually.of_forall fun y => screenWeightGp_nonneg p (φ v y))).symm
      have hFA_lint : ENNReal.ofReal (∫ y : ℝ × ℝ, F₀ v y * screenWeightAp p (φ v y) ∂ν) =
          ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (F₀ v y * screenWeightAp p (φ v y)) ∂ν :=
        ofReal_integral_eq_lintegral_ofReal hFA_int_ν
          (Eventually.of_forall fun y =>
            mul_nonneg (hF₀_nn v hv y) (screenWeightAp_nonneg _ _))
      have hmap_ν :
          (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (F₀ v y * screenWeightAp p (φ v y)) ∂ν) =
          ∫⁻ x in E₃, lhs_joint (v, Y_inf x) := by
        obtain ⟨_, _, _, _, _, hφv_lip⟩ :=
          angularCone2_properties hJ_comp hJ_ne
            (mul_pos hΛ_pos (lt_of_lt_of_le zero_lt_one (hh_ge1 v hv_ico)))
            (hF₀_nn v hv) (fun y _ => hF₀_bdd v hv y)
        have hgm : Measurable (fun y : ℝ × ℝ =>
            ENNReal.ofReal (F₀ v y * screenWeightAp p (φ v y))) :=
          ENNReal.measurable_ofReal.comp
            ((hF₀_meas v hv).mul (hAp_lip.continuous.measurable.comp hφv_lip.continuous.measurable))
        rw [lintegral_map hgm hY_meas]
        refine setLIntegral_congr_fun hE₃_meas fun x _ => ?_
        dsimp [lhs_joint]
        have hm : (v, Y_inf x) ∈ U_V2 := ⟨hv, trivial⟩
        rw [Set.indicator_of_mem hm]
      have hreal : (d₀ / 1600) * (∫ y : ℝ × ℝ, screenWeightGp p (φ v y)) ≤
          ∫ y : ℝ × ℝ, F₀ v y * screenWeightAp p (φ v y) ∂ν := by
        have hm := mul_le_mul_of_nonneg_left hvit_le (by positivity : 0 ≤ d₀ / 1600)
        have hc : (d₀ / 1600) * ((1600 / d₀) * ∫ y : ℝ × ℝ, F₀ v y * screenWeightAp p (φ v y) ∂ν) =
            ∫ y : ℝ × ℝ, F₀ v y * screenWeightAp p (φ v y) ∂ν := by
          field_simp [hd₀_pos.ne']
        rwa [hc] at hm
      rw [hGp_lint, ← ENNReal.ofReal_mul (by positivity : 0 ≤ d₀ / 1600), ← hmap_ν, ← hFA_lint]
      exact ENNReal.ofReal_le_ofReal hreal
    have hGp_V_m : Measurable (fun v : ℝ =>
        ∫⁻ y : ℝ × ℝ,
          ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume) := by
      have hGp_m : Measurable (screenWeightGp p) := (screenWeightGp_properties hp1 hp2).1.measurable
      have hφ_ind_m : Measurable (U_V2.indicator (fun q => φ q.1 q.2)) :=
        measurable_indicator_of_continuousOn_open4 hU_V2_open hφ_joint_cont
      have hind_eq :
          (fun q : ℝ × (ℝ × ℝ) =>
            ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) =
          fun q => ENNReal.ofReal (screenWeightGp p (U_V2.indicator (fun r => φ r.1 r.2) q)) := by
        ext q
        by_cases hq : q ∈ U_V2
        · simp [Set.indicator_of_mem hq]
        · have h0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
          simp [Set.indicator_of_notMem hq, h0]
      have hm_q : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) := by
        rw [hind_eq]; exact ENNReal.measurable_ofReal.comp (hGp_m.comp hφ_ind_m)
      exact hm_q.lintegral_prod_right'
    have hcongr_Gp : ∀ v ∈ Set.Ioo (-V_late) (-ε),
        (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) =
        ∫⁻ y : ℝ × ℝ,
          ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume := by
      intro v hv
      refine lintegral_congr fun y => ?_
      have hm : (v, y) ∈ U_V2 := ⟨hIoo_sub hv, trivial⟩
      rw [Set.indicator_of_mem hm]
    calc ENNReal.ofReal (d₀ / 1600) *
          (∫⁻ v in Set.Ioo (-V_late) (-ε),
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume)
        = ENNReal.ofReal (d₀ / 1600) *
            (∫⁻ v in Set.Ioo (-V_late) (-ε),
              ∫⁻ y : ℝ × ℝ,
                ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume) := by
          congr 1
          exact setLIntegral_congr_fun measurableSet_Ioo hcongr_Gp
      _ = ∫⁻ v in Set.Ioo (-V_late) (-ε),
            ENNReal.ofReal (d₀ / 1600) *
              (∫⁻ y : ℝ × ℝ,
                ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume) :=
          (lintegral_const_mul _ hGp_V_m).symm
      _ = ∫⁻ v in Set.Ioo (-V_late) (-ε),
            ENNReal.ofReal (d₀ / 1600) *
              (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) :=
          setLIntegral_congr_fun measurableSet_Ioo fun v hv => by rw [← hcongr_Gp v hv]
      _ ≤ ∫⁻ v in Set.Ioo (-V_late) (-ε), ∫⁻ x in E₃, lhs_joint (v, Y_inf x) :=
          setLIntegral_mono' measurableSet_Ioo hpt_v
  -- 2. Pointwise ray inequality along x ∈ E₃, s ∈ Set.Ioo 0 s_top
  let coerc_w : Vec4 → ℝ := fun w => |(fderiv ℝ Φ w).det| * sphCoercZ4 B H i Wb p φ (Φ w)
  let U_slab : Set Vec4 := U_i_conn ∩ (fun w : Vec4 => (Φ w) 1) ⁻¹' Set.Ioo (-V_late) (-ε)
  have hU_slab_sub : U_slab ⊆ U_i_conn := fun _ hw => hw.1
  have hΦ1_cont : ContinuousOn (fun w : Vec4 => (Φ w) 1) U_i_conn :=
    (EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn
      (hΦ_smooth.continuousOn.mono hUi_sub)
  have hU_slab_open : IsOpen U_slab :=
    hΦ1_cont.isOpen_inter_preimage hUi_open isOpen_Ioo
  have hcoerc_w_nn : ∀ w ∈ U_slab, 0 ≤ coerc_w w := fun w ⟨hwU, hwV⟩ =>
    mul_nonneg (abs_nonneg _)
      (sphCoercZ4_nonneg B H i p φ (hdiv_W_nn w hwU (hIoo_ico hwV)))
  have hcoerc_w_cont : ContinuousOn coerc_w U_slab := by
    have hdet_c : ContinuousOn (fun w => |(fderiv ℝ Φ w).det|) U_slab :=
      ((ContinuousLinearMap.continuous_det.comp_continuousOn
        (hΦ_smooth.continuousOn_fderiv_of_isOpen hU_open hle1)).abs).mono
        (hU_slab_sub.trans hUi_sub)
    have hcz_c : ContinuousOn (fun w => sphCoercZ4 B H i Wb p φ (Φ w)) U_slab :=
      (continuousOn_sphCoercZ4 hc0 B H i hχ_cd hδ_u hδ_y hp1 hp2 hφ_joint_cont hW_sub_V).comp
        (hΦ_smooth.continuousOn.mono (hU_slab_sub.trans hUi_sub))
        fun w ⟨hwU, hwV⟩ => ⟨⟨w, hwU, rfl⟩, hIoo_sub hwV⟩
    exact hdet_c.mul hcz_c
  have hpt_ray : ∀ x ∈ E₃, ∀ s ∈ Set.Ioo (0 : ℝ) s_top,
      let w := joinTimeSpatial4 (B.f x - s) x
      let v := (Φ w) 1
      F₀ v (Y_inf x) * screenWeightAp p (φ v (Y_inf x)) * pderiv4 0 (fun r => Φ r 1) w ≤
        c_coerc⁻¹ * coerc_w w +
        (C_mom * ((-v) * (h_env v) ^ 2) +
          δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p +
          δ_2 * (screenWeightAp p (φ v (Y_inf x))) ^ (p / (p - 1))) *
          pderiv4 0 (fun r => Φ r 1) w := by
    intro x hx s hs w v
    have hs_ioc : s ∈ Set.Ioc (0 : ℝ) s_top := ⟨hs.1, hs.2.le⟩
    have hs_τ : s ∈ Set.Ioc (0 : ℝ) τ_small := ⟨hs.1, hs.2.le.trans hs_top_le⟩
    obtain ⟨hwU, hz0, hv_ioo, hz23, _, _, hv1_icc, hdet_lo, hW_lo, hq_nn, hq_hi, hN_nn, hsh_b⟩ :=
      hray_E₃ x hx s hs_ioc
    let z := Φ w
    have hv_ico : v ∈ Set.Ico (-(H.δ₀ / 2)) 0 := ⟨hv_ioo.1.le, hv_ioo.2⟩
    have hv_neg_pos : 0 < -v := neg_pos.mpr hv_ioo.2
    have hhv_ge1 : 1 ≤ h_env v := hh_ge1 v hv_ico
    have hhv_pos : 0 < h_env v := lt_of_lt_of_le zero_lt_one hhv_ge1
    have hv1_pos : 0 < pderiv4 0 (fun r => Φ r 1) w :=
      lt_of_lt_of_le (inv_pos.mpr hKk_pos) hv1_icc.1
    let y_z : ℝ × ℝ := (z 2, z 3)
    let y_inf : ℝ × ℝ := Y_inf x
    let a_y : ℝ := screenWeightAp p (φ v y_z)
    let a_inf : ℝ := screenWeightAp p (φ v y_inf)
    have ha_y_nn : 0 ≤ a_y := screenWeightAp_nonneg _ _
    have ha_inf_nn : 0 ≤ a_inf := screenWeightAp_nonneg _ _
    obtain ⟨hφv_nn, _, _, _, _, hφv_lip⟩ :=
      angularCone2_properties hJ_comp hJ_ne (mul_pos hΛ_pos hhv_pos)
        (hF₀_nn v hv_ioo) (fun y _ => hF₀_bdd v hv_ioo y)
    have hdr : dist y_z y_inf ≤ K_k ^ 2 * (-v) := hY_drift x hx s hs_τ
    have hdr_symm : dist y_inf y_z ≤ K_k ^ 2 * (-v) := by rwa [dist_comm]
    have ha_diff : |a_inf - a_y| ≤ (Λ * K_k ^ 2) * ((-v) * h_env v) := by
      have h1 := (hAp_lip.comp hφv_lip).dist_le_mul y_inf y_z
      have h1' : |a_inf - a_y| ≤ (1 * max (Λ * h_env v) 0) * dist y_inf y_z := by
        simpa [Real.dist_eq, a_inf, a_y] using h1
      rw [max_eq_left (by positivity), one_mul] at h1'
      exact h1'.trans ((mul_le_mul_of_nonneg_left hdr_symm (by positivity)).trans_eq (by ring))
    have hF0_diff : |F₀ v y_inf - F₀ v y_z| ≤ (c₀ * K_k ^ 2) * ((-v) * h_env v) :=
      (hF₀_lip v hv_ioo y_inf y_z).trans
        ((mul_le_mul_of_nonneg_left hdr_symm (by positivity)).trans_eq (by ring))
    have ha_inf_bdd : a_inf ≤ c₀ * h_env v :=
      (screenWeightAp_le_self hp2 (hφv_nn y_inf)).trans
        ((angularCone2_le_self_of_global_lip4 hJ_ne hc₀_le_Λ hhv_pos.le
          (hF₀_nn v hv_ioo) (hF₀_lip v hv_ioo) y_inf).trans (hF₀_bdd v hv_ioo y_inf))
    have hmom_mono : (-v) * h_env v ≤ (-v) * (h_env v) ^ 2 := by
      have hsq : h_env v ≤ (h_env v) ^ 2 := by nlinarith only [hhv_ge1]
      exact mul_le_mul_of_nonneg_left hsq hv_neg_pos.le
    have hd1 : (F₀ v y_inf - F₀ v y_z) * a_inf ≤ (c₀ ^ 2 * K_k ^ 2) * ((-v) * (h_env v) ^ 2) := by
      calc (F₀ v y_inf - F₀ v y_z) * a_inf
          ≤ |F₀ v y_inf - F₀ v y_z| * a_inf := mul_le_mul_of_nonneg_right (le_abs_self _) ha_inf_nn
        _ ≤ ((c₀ * K_k ^ 2) * ((-v) * h_env v)) * (c₀ * h_env v) :=
            mul_le_mul hF0_diff ha_inf_bdd ha_inf_nn (by positivity)
        _ = (c₀ ^ 2 * K_k ^ 2) * ((-v) * (h_env v) ^ 2) := by ring
    have hd2 : F₀ v y_z * (a_inf - a_y) ≤ (c₀ * Λ * K_k ^ 2) * ((-v) * (h_env v) ^ 2) := by
      calc F₀ v y_z * (a_inf - a_y)
          ≤ F₀ v y_z * |a_inf - a_y| := mul_le_mul_of_nonneg_left (le_abs_self _) (hF₀_nn v hv_ioo y_z)
        _ ≤ (c₀ * h_env v) * ((Λ * K_k ^ 2) * ((-v) * h_env v)) :=
            mul_le_mul (hF₀_bdd v hv_ioo y_z) ha_diff (abs_nonneg _) (by positivity)
        _ = (c₀ * Λ * K_k ^ 2) * ((-v) * (h_env v) ^ 2) := by ring
    have hF0_yz_le : F₀ v y_z ≤
        (K_exp * C_bdiv) * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) +
        K_exp * C_bdiv := by
      have hz0_3 : z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) :=
        ⟨by linarith only [hz0.1, hδ_u], by linarith only [hz0.2, hδ_u]⟩
      have hz23_2 : y_z ∈ Metric.closedBall θ_0 (2 * δ_y) :=
        Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hz23
      have hg := hF₀_gron v hv_ioo (z 0) hz0_3 y_z hz23_2
      rw [mkNullVec4_eq_self z] at hg
      have hm := hg.trans (mul_le_mul_of_nonneg_left hsh_b hK_exp_pos.le)
      linarith only [hm]
    have hcoerc_pt :
        (K_exp * C_bdiv) *
          (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) * a_y *
          pderiv4 0 (fun r => Φ r 1) w ≤
        c_coerc⁻¹ * coerc_w w := by
      have hsq1 : 0 ≤ Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1 :=
        sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith only [hN_nn]))
      have h1q_pos : 0 < 1 + sphBoostQ4 B H i z := by linarith only [hq_nn]
      have hden_pos : 0 < (1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z) :=
        mul_pos h1q_pos (Real.sqrt_pos.mpr h1q_pos)
      have hden_le : (1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z) ≤ D_Q := by
        dsimp [D_Q]
        exact mul_le_mul (by linarith only [hq_hi])
          (Real.sqrt_le_sqrt (by linarith only [hq_hi])) (Real.sqrt_nonneg _) (by positivity)
      have hcz_eq : sphCoercZ4 B H i Wb p φ z =
          (Wb z * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
            ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z))) * a_y :=
        sphCoercZ4_eq_raw B H i Wb p φ (Or.inr ⟨hq_nn, hN_nn⟩)
      have hfrac_lo :
          (2 * c_0 * c_γ) * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) / D_Q ≤
          Wb z * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
            ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) := by
        calc (2 * c_0 * c_γ) * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) / D_Q
            ≤ Wb z * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) / D_Q :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW_lo hsq1) hDQ_pos.le
          _ ≤ Wb z * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
                ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (by linarith only [hc0_pos, hcγ_pos, mul_pos hc0_pos hcγ_pos, hW_lo]) hsq1)
                hden_pos hden_le
      have hcw_lo :
          (2 * c_0 * c_γ * c_jac / D_Q) *
            ((Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) * a_y) ≤
          coerc_w w := by
        have hm := mul_le_mul hdet_lo (mul_le_mul_of_nonneg_right hfrac_lo ha_y_nn)
          (by positivity) (abs_nonneg _)
        calc (2 * c_0 * c_γ * c_jac / D_Q) *
              ((Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) * a_y)
            = c_jac * (((2 * c_0 * c_γ) *
                (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) / D_Q) * a_y) := by ring
          _ ≤ coerc_w w := by
              dsimp only [coerc_w]
              change _ ≤ |(fderiv ℝ Φ w).det| * sphCoercZ4 B H i Wb p φ z
              rw [hcz_eq]; exact hm
      have hcinv_eq : c_coerc⁻¹ = (K_exp * C_bdiv * D_Q * K_k) / (2 * c_0 * c_γ * c_jac) := by
        dsimp [c_coerc]; rw [inv_div]
      calc (K_exp * C_bdiv) *
            (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) * a_y *
            pderiv4 0 (fun r => Φ r 1) w
          ≤ (K_exp * C_bdiv) *
            (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) * a_y * K_k :=
            mul_le_mul_of_nonneg_left hv1_icc.2
              (mul_nonneg (mul_nonneg (mul_pos hK_exp_pos hC_bdiv_pos).le hsq1) ha_y_nn)
        _ = c_coerc⁻¹ * ((2 * c_0 * c_γ * c_jac / D_Q) *
              ((Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) * a_y)) := by
            rw [hcinv_eq]
            field_simp [hc0_pos.ne', hcγ_pos.ne', hc_jac_pos.ne', hDQ_pos.ne']
        _ ≤ c_coerc⁻¹ * coerc_w w :=
            mul_le_mul_of_nonneg_left hcw_lo (inv_nonneg.mpr hc_coerc_pos.le)
    have hconst_ay : (K_exp * C_bdiv) * a_y ≤
        (K_exp * C_bdiv * Λ * K_k ^ 2) * ((-v) * (h_env v) ^ 2) +
        δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p +
        δ_2 * a_inf ^ (p / (p - 1)) := by
      have hay_le : a_y ≤ a_inf + (Λ * K_k ^ 2) * ((-v) * (h_env v) ^ 2) := by
        have h1 : a_y - a_inf ≤ |a_inf - a_y| := by rw [abs_sub_comm]; exact le_abs_self _
        have h2 := h1.trans (ha_diff.trans (mul_le_mul_of_nonneg_left hmom_mono (by positivity)))
        linarith only [h2]
      have hyoung := young_ineq_conjugate_p hp1 hδ_2_pos (mul_pos hK_exp_pos hC_bdiv_pos).le ha_inf_nn
      have hm := mul_le_mul_of_nonneg_left hay_le (mul_pos hK_exp_pos hC_bdiv_pos).le
      linarith only [hm, hyoung]
    have hprod_id : F₀ v y_inf * a_inf =
        (F₀ v y_inf - F₀ v y_z) * a_inf + F₀ v y_z * (a_inf - a_y) + F₀ v y_z * a_y := by ring
    have hF0_ay : F₀ v y_z * a_y ≤
        (K_exp * C_bdiv) * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) * a_y +
        (K_exp * C_bdiv) * a_y := by
      have hm := mul_le_mul_of_nonneg_right hF0_yz_le ha_y_nn
      linarith only [hm]
    have hsum_pre : F₀ v y_inf * a_inf ≤
        (K_exp * C_bdiv) * (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) * a_y +
        (C_mom * ((-v) * (h_env v) ^ 2) +
          δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p +
          δ_2 * a_inf ^ (p / (p - 1))) := by
      dsimp [C_mom]
      linarith only [hprod_id, hd1, hd2, hF0_ay, hconst_ay]
    have hmul_v1 := mul_le_mul_of_nonneg_right hsum_pre hv1_pos.le
    linarith only [hmul_v1, hcoerc_pt]
  -- 3. 1D ray change of variables along s ∈ (0, s_top) and graphShearEquiv4 pushforward
  have hf_meas : Measurable B.f := B.hf_lip.continuous.measurable
  let e_sh := graphShearEquiv4 B.f hf_meas
  have hmp_sh := measurePreserving_graphShearEquiv4 B.f hf_meas
  let S_ray_prod : Set (ℝ × Vec3) :=
    (Set.Ioo (0 : ℝ) s_top ×ˢ E₃) ∩ e_sh ⁻¹' U_slab
  have hS_ray_meas : MeasurableSet S_ray_prod :=
    (measurableSet_Ioo.prod hE₃_meas).inter (e_sh.measurable hU_slab_open.measurableSet)
  have h1d_ray : ∀ x ∈ E₃,
      (∫⁻ v in Set.Ioo (-V_late) (-ε), lhs_joint (v, Y_inf x)) ≤
        ENNReal.ofReal c_coerc⁻¹ *
          (∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) +
        (∫⁻ v in Set.Ioo (-V_late) (-ε), err_joint (v, Y_inf x)) := by
    intro x hx
    let ψ : ℝ → ℝ := fun s => (Φ (joinTimeSpatial4 (B.f x - s) x)) 1
    have hψ_deriv : ∀ s ∈ Set.Ioc (0 : ℝ) s_top,
        HasDerivAt ψ (-pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x)) s := by
      intro s hs
      have hw_U : joinTimeSpatial4 (B.f x - s) x ∈ collarUnderGraphOpen4 B H i :=
        hUi_sub (hray_E₃ x hx s hs).1
      have hd : DifferentiableAt ℝ (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt).comp _
          (((hΦ_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero)
      have hγ_eq : (fun t : ℝ => joinTimeSpatial4 (B.f x - t) x) =
          fun t : ℝ => joinTimeSpatial4 0 x + (B.f x - t) • basisVec4 0 := by
        ext t μ; fin_cases μ <;> simp [joinTimeSpatial4, basisVec4_apply] <;> rfl
      have hγ_hd : HasDerivAt (fun t : ℝ => joinTimeSpatial4 (B.f x - t) x) (-basisVec4 0) s := by
        rw [hγ_eq]
        simpa using (((hasDerivAt_id s).const_sub (B.f x)).smul_const (basisVec4 0)).const_add
          (joinTimeSpatial4 0 x)
      have hcomp := hd.hasFDerivAt.comp_hasDerivAt s hγ_hd
      rw [map_neg] at hcomp
      exact hcomp
    have hψ_cont_ioc : ContinuousOn ψ (Set.Ioc (0 : ℝ) s_top) :=
      fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
    have hψ_cont_ioo : ContinuousOn ψ (Set.Ioo (0 : ℝ) s_top) :=
      hψ_cont_ioc.mono Set.Ioo_subset_Ioc_self
    have hψ_anti : StrictAntiOn ψ (Set.Ioo (0 : ℝ) s_top) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 s_top) hψ_cont_ioo ?_
      intro s hs
      rw [interior_Ioo] at hs
      rw [(hψ_deriv s ⟨hs.1, hs.2.le⟩).deriv]
      have hv1_pos : 0 < pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x) :=
        lt_of_lt_of_le (inv_pos.mpr hKk_pos) (hray_E₃ x hx s ⟨hs.1, hs.2.le⟩).2.2.2.2.2.2.1.1
      linarith only [hv1_pos]
    have hψ_bot : ψ s_top ≤ -V_late :=
      (hray_E₃ x hx s_top ⟨hs_top_pos, le_rfl⟩).2.2.2.2.2.1
    have hψ_lim0 : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun s : ℝ => -(K_k * s)) (h := fun _ : ℝ => (0 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · have hc : Continuous (fun s : ℝ => -(K_k * s)) :=
          (continuous_const.mul continuous_id).neg
        simpa using hc.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hs_top_pos)] with s hs1 hs2
        exact (hray_E₃ x hx s ⟨hs1, le_of_lt hs2⟩).2.2.2.2.1
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hs_top_pos)] with s hs1 hs2
        exact le_of_lt (hray_E₃ x hx s ⟨hs1, le_of_lt hs2⟩).2.2.1.2
    have hivt : Set.Ioo (-V_late) (-ε) ⊆ ψ '' Set.Ioo (0 : ℝ) s_top :=
      ray_ivt_slab_subset_image4 hs_top_pos hε_pos hψ_cont_ioc hψ_bot hψ_lim0
    let J_s : Set ℝ := Set.Ioo (0 : ℝ) s_top ∩ ψ ⁻¹' Set.Ioo (-V_late) (-ε)
    have hJs_open : IsOpen J_s := hψ_cont_ioo.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
    have hψ_img_Js : ψ '' J_s = Set.Ioo (-V_late) (-ε) := by
      ext v; constructor
      · rintro ⟨s, ⟨_, hsv⟩, rfl⟩; exact hsv
      · intro hv; obtain ⟨s, hs, rfl⟩ := hivt hv; exact ⟨s, ⟨hs, hv⟩, rfl⟩
    have hcov_1d : ∀ g_v : ℝ → ℝ≥0∞,
        (∫⁻ v in Set.Ioo (-V_late) (-ε), g_v v) =
        ∫⁻ s in J_s,
          ENNReal.ofReal |-pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x)| *
            g_v (ψ s) := by
      intro g_v
      rw [← hψ_img_Js]
      exact lintegral_image_eq_lintegral_abs_deriv_mul hJs_open.measurableSet
        (fun s hs => (hψ_deriv s ⟨hs.1.1, hs.1.2.le⟩).hasDerivWithinAt)
        (hψ_anti.injOn.mono fun _ hs => hs.1) g_v
    rw [hcov_1d (fun v => lhs_joint (v, Y_inf x)),
      hcov_1d (fun v => err_joint (v, Y_inf x))]
    have hpt_Js : ∀ s ∈ J_s,
        ENNReal.ofReal |-pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x)| *
          lhs_joint (ψ s, Y_inf x) ≤
        ENNReal.ofReal c_coerc⁻¹ *
          S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x) +
        ENNReal.ofReal |-pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x)| *
          err_joint (ψ s, Y_inf x) := by
      intro s ⟨hs, hsv⟩
      let w := joinTimeSpatial4 (B.f x - s) x
      have hwU : w ∈ U_i_conn := (hray_E₃ x hx s ⟨hs.1, hs.2.le⟩).1
      have hpd_pos : 0 < pderiv4 0 (fun r => Φ r 1) w :=
        lt_of_lt_of_le (inv_pos.mpr hKk_pos) (hray_E₃ x hx s ⟨hs.1, hs.2.le⟩).2.2.2.2.2.2.1.1
      have habs_eq : |-pderiv4 0 (fun r => Φ r 1) w| = pderiv4 0 (fun r => Φ r 1) w := by
        rw [abs_neg, abs_of_pos hpd_pos]
      have hv_col : ψ s ∈ I_V0 := hIoo_sub hsv
      have hmem_UV2 : (ψ s, Y_inf x) ∈ U_V2 := ⟨hv_col, trivial⟩
      have he_eq : e_sh (s, x) = w := by
        rw [graphShearEquiv4_apply, scc_joinTimeSpatial4_eq]
      have hmem_Sray : (s, x) ∈ S_ray_prod := by
        refine ⟨⟨hs, hx⟩, ?_⟩
        simp only [Set.mem_preimage, he_eq]
        exact ⟨hwU, hsv⟩
      dsimp only [lhs_joint, err_joint]
      rw [habs_eq, Set.indicator_of_mem hmem_UV2, Set.indicator_of_mem hmem_UV2,
        Set.indicator_of_mem hmem_Sray, he_eq,
        ← ENNReal.ofReal_mul hpd_pos.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_coerc_pos.le),
        ← ENNReal.ofReal_mul hpd_pos.le,
        ← ENNReal.ofReal_add
          (mul_nonneg (inv_nonneg.mpr hc_coerc_pos.le) (hcoerc_w_nn w ⟨hwU, hsv⟩))
          (mul_nonneg hpd_pos.le
            (add_nonneg
              (add_nonneg
                (mul_nonneg hC_mom_pos.le (mul_nonneg (by linarith [hv_col.2]) (sq_nonneg _)))
                (mul_nonneg (Real.rpow_nonneg hδ_2_pos.le _) (by positivity)))
              (mul_nonneg hδ_2_pos.le (Real.rpow_nonneg (screenWeightAp_nonneg _ _) _))))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hray := hpt_ray x hx s hs
      dsimp only [ψ, w] at *
      linarith only [hray]
    have hF_coerc_s_m : Measurable (fun s : ℝ =>
        S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) := by
      have h1 : Measurable (fun q : ℝ × Vec3 =>
          S_ray_prod.indicator (fun r => ENNReal.ofReal (U_slab.indicator coerc_w (e_sh r))) q) :=
        ((ENNReal.measurable_ofReal.comp
          (measurable_indicator_of_continuousOn_open4 hU_slab_open hcoerc_w_cont)).comp
          e_sh.measurable).indicator hS_ray_meas
      have heq_s : (fun s : ℝ =>
          S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) =
          fun s : ℝ => S_ray_prod.indicator
            (fun r => ENNReal.ofReal (U_slab.indicator coerc_w (e_sh r))) (s, x) := by
        ext s
        by_cases hq : (s, x) ∈ S_ray_prod
        · have hq2 : e_sh (s, x) ∈ U_slab := hq.2
          rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Set.indicator_of_mem hq2]
        · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
      rw [heq_s]
      exact h1.comp (measurable_id.prodMk (measurable_const (a := x)))
    calc (∫⁻ s in J_s,
            ENNReal.ofReal |-pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x)| *
              lhs_joint (ψ s, Y_inf x))
        ≤ ∫⁻ s in J_s,
            (ENNReal.ofReal c_coerc⁻¹ *
              S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x) +
            ENNReal.ofReal |-pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x)| *
              err_joint (ψ s, Y_inf x)) :=
          setLIntegral_mono' hJs_open.measurableSet hpt_Js
      _ = (∫⁻ s in J_s,
            ENNReal.ofReal c_coerc⁻¹ *
              S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) +
          (∫⁻ s in J_s,
            ENNReal.ofReal |-pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x)| *
              err_joint (ψ s, Y_inf x)) :=
          lintegral_add_left (measurable_const.mul hF_coerc_s_m) _
      _ ≤ ENNReal.ofReal c_coerc⁻¹ *
            (∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) +
          (∫⁻ s in J_s,
            ENNReal.ofReal |-pderiv4 0 (fun r => Φ r 1) (joinTimeSpatial4 (B.f x - s) x)| *
              err_joint (ψ s, Y_inf x)) := by
          refine add_le_add ?_ le_rfl
          calc (∫⁻ s in J_s,
                  ENNReal.ofReal c_coerc⁻¹ *
                    S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x))
              ≤ ∫⁻ s : ℝ,
                  ENNReal.ofReal c_coerc⁻¹ *
                    S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x) :=
                setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal c_coerc⁻¹ *
                  (∫⁻ s : ℝ,
                    S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) :=
                lintegral_const_mul _ hF_coerc_s_m
  -- 4. Integrate over x ∈ E₃, push e_sh to U_slab, and push Φ to slice coercivity integral
  have hF_coerc_q_m : Measurable (fun q : ℝ × Vec3 =>
      S_ray_prod.indicator (fun r => ENNReal.ofReal (coerc_w (e_sh r))) q) := by
    have h1 : Measurable (fun q : ℝ × Vec3 =>
        S_ray_prod.indicator (fun r => ENNReal.ofReal (U_slab.indicator coerc_w (e_sh r))) q) :=
      ((ENNReal.measurable_ofReal.comp
        (measurable_indicator_of_continuousOn_open4 hU_slab_open hcoerc_w_cont)).comp
        e_sh.measurable).indicator hS_ray_meas
    have heq_q : (fun q : ℝ × Vec3 =>
        S_ray_prod.indicator (fun r => ENNReal.ofReal (coerc_w (e_sh r))) q) =
        fun q : ℝ × Vec3 =>
          S_ray_prod.indicator (fun r => ENNReal.ofReal (U_slab.indicator coerc_w (e_sh r))) q := by
      ext q
      by_cases hq : q ∈ S_ray_prod
      · have hq2 : e_sh q ∈ U_slab := hq.2
        rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Set.indicator_of_mem hq2]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
    rw [heq_q]; exact h1
  have hcoerc_to_slice :
      (∫⁻ x in E₃,
        ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) ≤
      ∫⁻ v in Set.Ioo (-V_late) (-ε),
        ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
          ENNReal.ofReal (sphCoercZ4 B H i Wb p φ (mkNullVec4 x.1 v x.2)) := by
    have himg_sub : e_sh '' S_ray_prod ⊆ U_slab := by
      rintro _ ⟨q, hq, rfl⟩; exact hq.2
    have hpull_Uslab :
        (∫⁻ x in E₃,
          ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) ≤
        ∫⁻ w in U_slab, ENNReal.ofReal (coerc_w w) := by
      calc (∫⁻ x in E₃,
              ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x))
          ≤ ∫⁻ x : Vec3,
              ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x) :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ q : ℝ × Vec3,
              S_ray_prod.indicator (fun r => ENNReal.ofReal (coerc_w (e_sh r))) q := by
            symm
            change (∫⁻ q, _ ∂((volume : Measure ℝ).prod (volume : Measure Vec3))) = _
            exact lintegral_prod_symm _ hF_coerc_q_m.aemeasurable
        _ = ∫⁻ q in S_ray_prod, ENNReal.ofReal (coerc_w (e_sh q)) :=
            lintegral_indicator hS_ray_meas _
        _ = ∫⁻ w in e_sh '' S_ray_prod, ENNReal.ofReal (coerc_w w) :=
            hmp_sh.setLIntegral_comp_emb e_sh.measurableEmbedding
              (fun w => ENNReal.ofReal (coerc_w w)) S_ray_prod
        _ ≤ ∫⁻ w in U_slab, ENNReal.ofReal (coerc_w w) :=
            lintegral_mono_set himg_sub
    let S_open : Set Vec4 := {z ∈ Φ '' U_i_conn | z 1 ∈ I_V0}
    have hS_open_isOpen : IsOpen S_open :=
      hΦUi_open.inter (isOpen_Ioo.preimage
        (EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous)
    let F_cz : Vec4 → ℝ≥0∞ := fun z =>
      ENNReal.ofReal (S_open.indicator (sphCoercZ4 B H i Wb p φ) z)
    have hF_cz_m : Measurable F_cz :=
      ENNReal.measurable_ofReal.comp
        (measurable_indicator_of_continuousOn_open4 hS_open_isOpen
          (continuousOn_sphCoercZ4 hc0 B H i hχ_cd hδ_u hδ_y hp1 hp2 hφ_joint_cont hW_sub_V))
    have hΦ_img_slab : Φ '' U_slab = {z ∈ Φ '' U_i_conn | z 1 ∈ Set.Ioo (-V_late) (-ε)} := by
      ext z; constructor
      · rintro ⟨w, ⟨hwU, hwV⟩, rfl⟩; exact ⟨⟨w, hwU, rfl⟩, hwV⟩
      · rintro ⟨⟨w, hwU, rfl⟩, hwV⟩; exact ⟨w, ⟨hwU, hwV⟩, rfl⟩
    have hΦ_fd_slab : ∀ w ∈ U_slab, HasFDerivWithinAt Φ (fderiv ℝ Φ w) U_slab w := fun w hw =>
      (((hΦ_smooth.of_le hle1).contDiffAt
        (hU_open.mem_nhds (hUi_sub hw.1))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    have hcov_Φ :
        (∫⁻ w in U_slab, ENNReal.ofReal (coerc_w w)) =
        ∫⁻ z in {z ∈ Φ '' U_i_conn | z 1 ∈ Set.Ioo (-V_late) (-ε)}, F_cz z := by
      rw [← hΦ_img_slab,
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_slab_open.measurableSet
          hΦ_fd_slab (hbij.mono (hU_slab_sub.trans hUi_sub)) F_cz]
      refine setLIntegral_congr_fun hU_slab_open.measurableSet fun w ⟨hwU, hwV⟩ => ?_
      have hmem_S : Φ w ∈ S_open := ⟨⟨w, hwU, rfl⟩, hIoo_sub hwV⟩
      dsimp only [coerc_w, F_cz]
      rw [Set.indicator_of_mem hmem_S, ENNReal.ofReal_mul (abs_nonneg _)]
    refine hpull_Uslab.trans (le_of_eq ?_)
    rw [hcov_Φ, slab_tonelli_splitSliceVEquiv4_local hΦUi_open (-V_late) ε hF_cz_m]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    let O_v : Set (ℝ × (ℝ × ℝ)) := {x | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn}
    have hOv_open : IsOpen O_v :=
      hΦUi_open.preimage (by
        have heq : (fun x : ℝ × (ℝ × ℝ) => mkNullVec4 x.1 v x.2) =
            fun x => splitSliceVEquiv4.symm (v, x) := by
          ext x μ; rw [splitSliceVEquiv4_symm_eq_mkNullVec4_local v x]
        rw [heq]
        exact continuous_splitSliceVEquiv4_symm_local.comp
          ((continuous_const (y := v)).prodMk continuous_id))
    refine setLIntegral_congr_fun hOv_open.measurableSet fun x hxO => ?_
    have hmem_S : mkNullVec4 x.1 v x.2 ∈ S_open := by
      refine ⟨hxO, ?_⟩
      rw [(mkNullVec4_apply x.1 v x.2).2.1]; exact hIoo_sub hv
    dsimp only [F_cz]
    rw [Set.indicator_of_mem hmem_S]
  -- 5. Bound the error integral ∫⁻_{x ∈ E₃} ∫⁻_{v ∈ (-V_late, -ε)} err_joint (v, Y_inf x)
  have hlhs_swap :
      (∫⁻ v in Set.Ioo (-V_late) (-ε), ∫⁻ x in E₃, lhs_joint (v, Y_inf x)) =
      ∫⁻ x in E₃, ∫⁻ v in Set.Ioo (-V_late) (-ε), lhs_joint (v, Y_inf x) :=
    lintegral_lintegral_swap
      (hlhs_joint_m.comp (measurable_fst.prodMk (hY_meas.comp measurable_snd))).aemeasurable
  have herr_swap :
      (∫⁻ x in E₃, ∫⁻ v in Set.Ioo (-V_late) (-ε), err_joint (v, Y_inf x)) =
      ∫⁻ v in Set.Ioo (-V_late) (-ε), ∫⁻ x in E₃, err_joint (v, Y_inf x) :=
    lintegral_lintegral_swap
      ((herr_joint_m.comp (measurable_fst.prodMk (hY_meas.comp measurable_snd))).comp
        MeasurableEquiv.prodComm.measurable).aemeasurable
  have herr_bound :
      (∫⁻ v in Set.Ioo (-V_late) (-ε), ∫⁻ x in E₃, err_joint (v, Y_inf x)) ≤
      ENNReal.ofReal ((volume E₃).toReal *
        (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p * V_late)) +
      ENNReal.ofReal (δ_2 * C_ν) *
        (∫⁻ v in Set.Ioo (-V_late) (-ε),
          ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
    have hpt_err_v : ∀ v ∈ Set.Ioo (-V_late) (-ε),
        (∫⁻ x in E₃, err_joint (v, Y_inf x)) ≤
        ENNReal.ofReal ((volume E₃).toReal *
          (C_mom * (I_V0.indicator (fun r => (-r) * (h_env r) ^ 2) v) +
            δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p)) +
        ENNReal.ofReal (δ_2 * C_ν) *
          (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
      intro v hv_sl
      have hv : v ∈ I_V0 := hIoo_sub hv_sl
      have hv_ico : v ∈ Set.Ico (-(H.δ₀ / 2)) 0 := hIoo_ico hv_sl
      let c_v : ℝ := C_mom * ((-v) * (h_env v) ^ 2) + δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p
      have hc_v_nn : 0 ≤ c_v := by
        dsimp [c_v]
        exact add_nonneg
          (mul_nonneg hC_mom_pos.le (mul_nonneg (by linarith [hv.2]) (sq_nonneg _)))
          (by positivity)
      obtain ⟨hφv_nn, _, _, _, _, hφv_lip⟩ :=
        angularCone2_properties hJ_comp hJ_ne
          (mul_pos hΛ_pos (lt_of_lt_of_le zero_lt_one (hh_ge1 v hv_ico)))
          (hF₀_nn v hv) (fun y _ => hF₀_bdd v hv y)
      let g_ap : (ℝ × ℝ) → ℝ≥0∞ := fun y =>
        ENNReal.ofReal ((screenWeightAp p (φ v y)) ^ (p / (p - 1)))
      have hg_ap_m : Measurable g_ap :=
        ENNReal.measurable_ofReal.comp
          ((hAp_lip.continuous.measurable.comp hφv_lip.continuous.measurable).pow_const _)
      have hsplit : ∀ x ∈ E₃,
          err_joint (v, Y_inf x) = ENNReal.ofReal c_v + ENNReal.ofReal δ_2 * g_ap (Y_inf x) := by
        intro x _
        have hm : (v, Y_inf x) ∈ U_V2 := ⟨hv, trivial⟩
        dsimp only [err_joint, c_v, g_ap]
        rw [Set.indicator_of_mem hm,
          ENNReal.ofReal_add hc_v_nn
            (mul_nonneg hδ_2_pos.le (Real.rpow_nonneg (screenWeightAp_nonneg _ _) _)),
          ENNReal.ofReal_mul hδ_2_pos.le]
      have h2_le :
          (∫⁻ x in E₃, ENNReal.ofReal δ_2 * g_ap (Y_inf x)) ≤
          ENNReal.ofReal (δ_2 * C_ν) *
            (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
        calc (∫⁻ x in E₃, ENNReal.ofReal δ_2 * g_ap (Y_inf x))
            = ENNReal.ofReal δ_2 * ∫⁻ x in E₃, g_ap (Y_inf x) :=
              lintegral_const_mul _ (hg_ap_m.comp hY_meas)
          _ = ENNReal.ofReal δ_2 * ∫⁻ y : ℝ × ℝ, g_ap y ∂ν := by
              rw [lintegral_map hg_ap_m hY_meas]
          _ ≤ ENNReal.ofReal δ_2 *
                ∫⁻ y : ℝ × ℝ, g_ap y ∂(ENNReal.ofReal C_ν • (volume : Measure (ℝ × ℝ))) :=
              mul_le_mul_right (lintegral_mono' hν_dom le_rfl) _
          _ = ENNReal.ofReal (δ_2 * C_ν) * ∫⁻ y : ℝ × ℝ, g_ap y ∂volume := by
              rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
                ← ENNReal.ofReal_mul hδ_2_pos.le]
          _ ≤ ENNReal.ofReal (δ_2 * C_ν) *
                (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) :=
              mul_le_mul_right
                (lintegral_mono fun y =>
                  ENNReal.ofReal_le_ofReal (screenWeightAp_rpow_conj_le_Gp hp1 hp2 (hφv_nn y)))
                _
      calc (∫⁻ x in E₃, err_joint (v, Y_inf x))
          = ∫⁻ x in E₃, (ENNReal.ofReal c_v + ENNReal.ofReal δ_2 * g_ap (Y_inf x)) :=
            setLIntegral_congr_fun hE₃_meas hsplit
        _ = (∫⁻ _ in E₃, ENNReal.ofReal c_v) +
              (∫⁻ x in E₃, ENNReal.ofReal δ_2 * g_ap (Y_inf x)) :=
            lintegral_add_left measurable_const _
        _ ≤ ENNReal.ofReal ((volume E₃).toReal * c_v) +
              ENNReal.ofReal (δ_2 * C_ν) *
                (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
            refine add_le_add (le_of_eq ?_) h2_le
            rw [setLIntegral_const, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hE₃_fin.ne, mul_comm]
        _ = ENNReal.ofReal ((volume E₃).toReal *
              (C_mom * (I_V0.indicator (fun r => (-r) * (h_env r) ^ 2) v) +
                δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p)) +
              ENNReal.ofReal (δ_2 * C_ν) *
                (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
            rw [Set.indicator_of_mem hv]
    let e1_v : ℝ → ℝ≥0∞ := fun v =>
      ENNReal.ofReal ((volume E₃).toReal *
        (C_mom * (I_V0.indicator (fun r => (-r) * (h_env r) ^ 2) v) +
          δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p))
    have hind_mom_m : Measurable (I_V0.indicator (fun r => (-r) * (h_env r) ^ 2)) :=
      measurable_indicator_of_continuousOn_open4 isOpen_Ioo
        (continuousOn_id.neg.mul ((hh_cont.mono Set.Ioo_subset_Ico_self).pow 2))
    have he1_m : Measurable e1_v :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_const.mul hind_mom_m).add measurable_const))
    have he1_int :
        (∫⁻ v in Set.Ioo (-V_late) (-ε), e1_v v) ≤
        ENNReal.ofReal ((volume E₃).toReal *
          (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p * V_late)) := by
      let m_part : ℝ → ℝ≥0∞ := fun v =>
        ENNReal.ofReal ((volume E₃).toReal * C_mom *
          (I_V0.indicator (fun r => (-r) * (h_env r) ^ 2) v))
      let c_part : ℝ → ℝ≥0∞ := fun _ =>
        ENNReal.ofReal ((volume E₃).toReal * (δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p))
      have hm_part_m : Measurable m_part :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul hind_mom_m)
      have he1_split : ∀ v ∈ Set.Ioo (-V_late) (-ε), e1_v v = m_part v + c_part v := by
        intro v hv_sl
        have hv : v ∈ I_V0 := hIoo_sub hv_sl
        dsimp only [e1_v, m_part, c_part]
        rw [Set.indicator_of_mem hv]
        have h1 : 0 ≤ (volume E₃).toReal * C_mom * ((-v) * (h_env v) ^ 2) :=
          mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hC_mom_pos.le)
            (mul_nonneg (by linarith [hv.2]) (sq_nonneg _))
        have h2 : 0 ≤ (volume E₃).toReal * (δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p) := by positivity
        rw [← ENNReal.ofReal_add h1 h2]
        congr 1; ring
      have hm_le : (∫⁻ v in Set.Ioo (-V_late) (-ε), m_part v) ≤
          ENNReal.ofReal ((volume E₃).toReal * C_mom * I_mom) := by
        have hcongr_m :
            (∫⁻ v in Set.Ioo (-V_late) (-ε), m_part v) =
            ∫⁻ v in Set.Ioo (-V_late) (-ε),
              ENNReal.ofReal (((volume E₃).toReal * C_mom) * (|v| * (h_env v) ^ 2)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun v hv_sl => ?_
          have hv : v ∈ I_V0 := hIoo_sub hv_sl
          dsimp only [m_part]
          rw [Set.indicator_of_mem hv, abs_of_neg hv.2]
        calc (∫⁻ v in Set.Ioo (-V_late) (-ε), m_part v)
            = ∫⁻ v in Set.Ioo (-V_late) (-ε),
                ENNReal.ofReal (((volume E₃).toReal * C_mom) * (|v| * (h_env v) ^ 2)) := hcongr_m
          _ ≤ ∫⁻ v in Set.Ico (-(H.δ₀ / 2)) 0,
                ENNReal.ofReal (((volume E₃).toReal * C_mom) * (|v| * (h_env v) ^ 2)) :=
              lintegral_mono_set hIoo_ico
          _ = ENNReal.ofReal
                (∫ v in Set.Ico (-(H.δ₀ / 2)) 0,
                  ((volume E₃).toReal * C_mom) * (|v| * (h_env v) ^ 2)) := by
              symm
              exact ofReal_integral_eq_lintegral_ofReal
                (hh_mom.const_mul _)
                ((ae_restrict_iff' measurableSet_Ico).mpr
                  (Eventually.of_forall fun v _ =>
                    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hC_mom_pos.le)
                      (mul_nonneg (abs_nonneg v) (sq_nonneg _))))
          _ = ENNReal.ofReal ((volume E₃).toReal * C_mom * I_mom) := by rw [integral_const_mul]
      have hc_le : (∫⁻ v in Set.Ioo (-V_late) (-ε), c_part v) ≤
          ENNReal.ofReal ((volume E₃).toReal *
            (δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p) * V_late) := by
        dsimp only [c_part]
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (by linarith only [hε_pos]) (by positivity))
      calc (∫⁻ v in Set.Ioo (-V_late) (-ε), e1_v v)
          = ∫⁻ v in Set.Ioo (-V_late) (-ε), (m_part v + c_part v) :=
            setLIntegral_congr_fun measurableSet_Ioo he1_split
        _ = (∫⁻ v in Set.Ioo (-V_late) (-ε), m_part v) +
              (∫⁻ v in Set.Ioo (-V_late) (-ε), c_part v) :=
            lintegral_add_left hm_part_m _
        _ ≤ ENNReal.ofReal ((volume E₃).toReal * C_mom * I_mom) +
              ENNReal.ofReal ((volume E₃).toReal *
                (δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p) * V_late) :=
            add_le_add hm_le hc_le
        _ = ENNReal.ofReal ((volume E₃).toReal *
              (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p * V_late)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hGp_V_m : Measurable (fun v : ℝ =>
        ∫⁻ y : ℝ × ℝ,
          ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume) := by
      have hGp_m : Measurable (screenWeightGp p) := (screenWeightGp_properties hp1 hp2).1.measurable
      have hφ_ind_m : Measurable (U_V2.indicator (fun q => φ q.1 q.2)) :=
        measurable_indicator_of_continuousOn_open4 hU_V2_open hφ_joint_cont
      have hind_eq :
          (fun q : ℝ × (ℝ × ℝ) =>
            ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) =
          fun q => ENNReal.ofReal (screenWeightGp p (U_V2.indicator (fun r => φ r.1 r.2) q)) := by
        ext q
        by_cases hq : q ∈ U_V2
        · simp [Set.indicator_of_mem hq]
        · have h0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
          simp [Set.indicator_of_notMem hq, h0]
      have hm_q : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) := by
        rw [hind_eq]; exact ENNReal.measurable_ofReal.comp (hGp_m.comp hφ_ind_m)
      exact hm_q.lintegral_prod_right'
    have hcongr_Gp : ∀ v ∈ Set.Ioo (-V_late) (-ε),
        (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) =
        ∫⁻ y : ℝ × ℝ,
          ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume := by
      intro v hv
      refine lintegral_congr fun y => ?_
      have hm : (v, y) ∈ U_V2 := ⟨hIoo_sub hv, trivial⟩
      rw [Set.indicator_of_mem hm]
    calc (∫⁻ v in Set.Ioo (-V_late) (-ε), ∫⁻ x in E₃, err_joint (v, Y_inf x))
        ≤ ∫⁻ v in Set.Ioo (-V_late) (-ε),
            (e1_v v + ENNReal.ofReal (δ_2 * C_ν) *
              (∫⁻ y : ℝ × ℝ,
                ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
          rw [← hcongr_Gp v hv]; exact hpt_err_v v hv
      _ = (∫⁻ v in Set.Ioo (-V_late) (-ε), e1_v v) +
          ENNReal.ofReal (δ_2 * C_ν) *
            (∫⁻ v in Set.Ioo (-V_late) (-ε),
              ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) := by
          rw [lintegral_add_left he1_m, lintegral_const_mul _ hGp_V_m]
          congr 2
          exact setLIntegral_congr_fun measurableSet_Ioo fun v hv => (hcongr_Gp v hv).symm
      _ ≤ ENNReal.ofReal ((volume E₃).toReal *
            (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p * V_late)) +
          ENNReal.ofReal (δ_2 * C_ν) *
            (∫⁻ v in Set.Ioo (-V_late) (-ε),
              ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) :=
          add_le_add he1_int le_rfl
  -- 6. Combine hvit_slab, h1d_ray, hcoerc_to_slice, and herr_bound
  have hcs_x_m : Measurable (fun x : Vec3 =>
      ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) :=
    (hF_coerc_q_m.comp MeasurableEquiv.prodComm.measurable).lintegral_prod_right'
  have hcoerc_x_m : Measurable (fun x : Vec3 =>
      ENNReal.ofReal c_coerc⁻¹ *
        (∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x))) :=
    measurable_const.mul hcs_x_m
  have hint_E3 :
      (∫⁻ x in E₃, ∫⁻ v in Set.Ioo (-V_late) (-ε), lhs_joint (v, Y_inf x)) ≤
      ENNReal.ofReal c_coerc⁻¹ *
        (∫⁻ x in E₃,
          ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) +
      (∫⁻ x in E₃, ∫⁻ v in Set.Ioo (-V_late) (-ε), err_joint (v, Y_inf x)) := by
    calc (∫⁻ x in E₃, ∫⁻ v in Set.Ioo (-V_late) (-ε), lhs_joint (v, Y_inf x))
        ≤ ∫⁻ x in E₃,
            (ENNReal.ofReal c_coerc⁻¹ *
              (∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) +
            (∫⁻ v in Set.Ioo (-V_late) (-ε), err_joint (v, Y_inf x))) :=
          setLIntegral_mono' hE₃_meas h1d_ray
      _ = ENNReal.ofReal c_coerc⁻¹ *
            (∫⁻ x in E₃,
              ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) +
          (∫⁻ x in E₃, ∫⁻ v in Set.Ioo (-V_late) (-ε), err_joint (v, Y_inf x)) := by
          rw [lintegral_add_left hcoerc_x_m, lintegral_const_mul _ hcs_x_m]
  calc ENNReal.ofReal (d₀ / 1600) *
        (∫⁻ v in Set.Ioo (-V_late) (-ε),
          ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume)
      ≤ ∫⁻ v in Set.Ioo (-V_late) (-ε), ∫⁻ x in E₃, lhs_joint (v, Y_inf x) := hvit_slab
    _ = ∫⁻ x in E₃, ∫⁻ v in Set.Ioo (-V_late) (-ε), lhs_joint (v, Y_inf x) := hlhs_swap
    _ ≤ ENNReal.ofReal c_coerc⁻¹ *
          (∫⁻ x in E₃,
            ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_w (e_sh q))) (s, x)) +
        (∫⁻ x in E₃, ∫⁻ v in Set.Ioo (-V_late) (-ε), err_joint (v, Y_inf x)) := hint_E3
    _ ≤ ENNReal.ofReal c_coerc⁻¹ *
          (∫⁻ v in Set.Ioo (-V_late) (-ε),
            ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 v x.2 ∈ Φ '' U_i_conn},
              ENNReal.ofReal (sphCoercZ4 B H i Wb p φ (mkNullVec4 x.1 v x.2))) +
        (ENNReal.ofReal ((volume E₃).toReal *
          (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p * V_late)) +
        ENNReal.ofReal (δ_2 * C_ν) *
          (∫⁻ v in Set.Ioo (-V_late) (-ε),
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume)) := by
        rw [herr_swap]
        exact add_le_add (mul_le_mul_right hcoerc_to_slice _) herr_bound
    _ = _ := by ac_rfl

set_option maxHeartbeats 800000 in
open scoped Classical in
/-- Optical transfer for the exponent tested by the extension. -/
public theorem volume_opticalHorizonExitSet4_eq_zero_of_divergence
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalOpticalCollar4 g T h_S2)
    (hdiv : ∀ i : Fin H.k_charts, ∀ u ∈ Set.Ioo H.u_min H.u_f,
      ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), prodToVec2 y ∈ (H.e_chart i).target →
        ∀ a ∈ Set.Ioo (-H.δ₀) 0,
          ∫⁻ v in Set.Ico a 0, ENNReal.ofReal
            ((∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v y) A D|) ^
              (min s 2).toReal) = ⊤) :
    volume (opticalHorizonExitSet4 B H) = 0 := by
  by_contra hpos_exit
  have hc0 : IsProperC0Extension4 g g_ext ι := h_ext.toProperC0
  let p : ℝ := (min s 2).toReal
  obtain ⟨hp1, hp2, _, _⟩ := integrableOn_extMetricDerivSum_rpow hs h_ext B
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  -- 1. Unpack localized exit tube E₃ and connected collar subdomain U_i_conn
  obtain ⟨i, u_0, δ_u, θ_0, δ_y, τ_small, k_bound, x_c, r_sub, C_χy, E₃, χ_ug, U_i_conn,
      hδ_u, hδ_y, hτ, hKτ, _, hC_χy_nn, hu_box, hθ_box, hE₃_comp, hE₃_pos, _, _,
      hUi_open, hUi_sub, hΦUi_open, hχ_cd, hχ_01, hχ_deriv, hray_raw, hint_pd0, hK_supp_all⟩ :=
    exists_compact_localized_tube_and_conn_domain4 hs h_ext B H hpos_exit
  let K_k : ℝ := (k_bound : ℝ) + 1
  let c_k : ℝ := K_k⁻¹
  let Φ := collarTransitionPhi4 B H i
  have hKk_ge1 : 1 ≤ K_k := by dsimp [K_k]; linarith [Nat.cast_nonneg (α := ℝ) k_bound]
  have hKk_pos : 0 < K_k := lt_of_lt_of_le zero_lt_one hKk_ge1
  have hck_pos : 0 < c_k := inv_pos.mpr hKk_pos
  have hck_le : c_k ≤ K_k := (inv_le_one_of_one_le₀ hKk_ge1).trans hKk_ge1
  -- 2. Strip regularity, observer Jacobian bounds, endo/div bounds
  let K_ang : Set Vec2 := Metric.closedBall (prodToVec2 θ_0) (8 * δ_y)
  have hK_ang_comp : IsCompact K_ang := isCompact_closedBall (prodToVec2 θ_0) (8 * δ_y)
  have hK_ang_ne : K_ang.Nonempty :=
    ⟨prodToVec2 θ_0, Metric.mem_closedBall_self (by positivity)⟩
  have hu0_mem : u_0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
    ⟨by linarith only [hδ_u], by linarith only [hδ_u]⟩
  have hu0_ioo : u_0 ∈ Set.Ioo H.u_min H.u_f := hu_box hu0_mem
  have hu_lo : H.u_min < u_0 - 4 * δ_u :=
    (hu_box ⟨le_rfl, by linarith only [hδ_u]⟩).1
  have hu_hi : u_0 + 4 * δ_u < H.u_f :=
    (hu_box ⟨by linarith only [hδ_u], le_rfl⟩).2
  have hv1_lo : -H.δ₀ < -(H.δ₀ / 2) := by linarith [H.hδ₀_pos]
  have hv1_hi : -(H.δ₀ / 2) < (0 : ℝ) := by linarith [H.hδ₀_pos]
  obtain ⟨c_0, c_γ, C_H, h_env, hc0_pos, hc0_le, hcγ_pos, hcγ_le,
      hh_cont, hh_l1, hh_mom, hh_ge1, hstrip_ang⟩ :=
    collar_strip_pderiv_bounds4 H i hv1_lo hv1_hi hu_lo (by linarith only [hδ_u]) hu_hi
      hK_ang_comp hK_ang_ne hθ_box
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hc0_pos hc0_le
  have hang_in_K : ∀ z : Vec4, (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_y) →
      angProj4 z ∈ K_ang := by
    intro z hz23
    have hz_eq := mkNullVec4_eq_self z
    have ha : angProj4 z = prodToVec2 (z 2, z 3) := by
      conv_lhs => rw [← hz_eq]
      exact angProj4_mkNullVec4 (z 0) (z 1) (z 2, z 3)
    rw [ha, Metric.mem_closedBall, dist_eq_norm]
    calc ‖prodToVec2 (z 2, z 3) - prodToVec2 θ_0‖
        ≤ 2 * dist (z 2, z 3) θ_0 := norm_prodToVec2_sub_le (z 2, z 3) θ_0
      _ ≤ 2 * (4 * δ_y) := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz23) zero_le_two
      _ = 8 * δ_y := by ring
  obtain ⟨_, _, c_jac, C_jac, _, _, _, hc_jac_pos, hcC_jac, _, hobs_all⟩ :=
    sph_observer_and_jacobian_bounds4 hc0 B H i hc0_pos hc0_le hcγ_pos hcγ_le
  have hC_jac_pos : 0 < C_jac := lt_of_lt_of_le hc_jac_pos hcC_jac
  obtain ⟨C_Q0, hCQ0_pos, hQ0_all⟩ :=
    sphEndoQ04_bounds_and_pderiv4 H i hc0_pos hc0_le hcγ_pos hcγ_le
  obtain ⟨C_bdiv, hC_bdiv_pos, hdiv_all⟩ :=
    sphCurrentU4_boxed_div_lower_bound4 hc0 B H i (v₁ := -(H.δ₀ / 2))
      (u_0 := u_0) (θ_0 := θ_0) (bT_lo := c_k) (bT_hi := K_k)
      hδ_u hδ_y hc0_pos hc0_le hcγ_pos hcγ_le hck_pos hck_le hh_ge1
      (fun z hz0 hz1 hz23 => by
        have hs := hstrip_ang z hz0 hz1 (hang_in_K z hz23)
        exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
          ⟨hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩,
          hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩)
  -- 3. Terminal measure ν, density spot J, clamped base shear F₀, and L^p collar error E_w
  obtain ⟨Y_inf, C_ν, J, d₀, r₀, hY_meas, hC_ν_nn, _, hY_drift,
      hν_fin, hν_dom, hJ_comp, hJ_sub, hJ_pos, hd₀_pos, hr₀_pos, hdens⟩ :=
    exists_limiting_ang_measure_and_density_spot4 hc0 B H i hδ_u hδ_y hτ hKk_ge1 hc_jac_pos
      hE₃_comp hE₃_pos (fun x hx s hs => by
        have hr := hray_raw x hx s hs
        let w := joinTimeSpatial4 (B.f x - s) x
        let z := Φ w
        have hz0_4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
          ⟨by linarith only [hr.2.2.1.1, hδ_u], by linarith only [hr.2.2.1.2, hδ_u]⟩
        have hz1_ico : z 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 :=
          ⟨by linarith [hr.2.2.2.1.1, H.hδ₀_pos], hr.2.2.2.1.2⟩
        have hz23_4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_y) :=
          Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hr.2.2.2.2.1
        have hs_ang := hstrip_ang z hz0_4 hz1_ico (hang_in_K z hz23_4)
        have hd_lo := (hobs_all w hr.1 hs_ang.2.1 hs_ang.2.2.1 hs_ang.2.2.2.1).2.2.2.2.2.2.1
        exact ⟨hr.1, hd_lo, hr.2.2.1, hr.2.2.2.2.1,
          hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2⟩)
  have hJ_ne : J.Nonempty := nonempty_of_measure_ne_zero hJ_pos.ne'
  let c₀ : ℝ := 8
  let K_exp : ℝ := 3 * Real.exp (15 * C_H * δ_u)
  obtain ⟨F₀, hc₀_pos, hK_exp_pos, hF₀_cont, hF₀_meas, hF₀_nn, hF₀_bdd, hF₀_lip, hF₀_eq, hF₀_gron⟩ :=
    clampedBaseShearF0_and_u_gronwall4 H i hδ_u hδ_y hCH_pos hu_box hθ_box hh_ge1
      (fun z hz0 hz1 hz23 => (hstrip_ang z hz0 hz1 (hang_in_K z hz23)).2.2.2.2.2.2.2.2)
  have hE_pack := integrable_sph_collar_error_Lp4 hs h_ext B H i hUi_open hUi_sub hint_pd0
    (u_0 := u_0) (θ_0 := θ_0) (δ_u := δ_u) (δ_y := δ_y) (bT_lo := c_k) (bT_hi := K_k)
    hC_bdiv_pos hC_χy_nn (fun w hw hz1 hz0 hz23 hbT => by
      have hd := (hdiv_all χ_ug w hχ_cd (hUi_sub hw) hz1 (hχ_01 w).1 (hχ_01 w).2).2.2.2.1
        ⟨hz0, hz23, hbT⟩
      exact ⟨hd.2.1, hd.2.2⟩)
  let E_w : Vec4 → ℝ := fun w =>
    if w ∈ U_i_conn ∧
        (Φ w) 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 ∧
        (Φ w) 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
        ((Φ w) 2, (Φ w) 3) ∈ Metric.closedBall θ_0 (2 * δ_y) ∧
        sphLapseBT4 B H i (Φ w) ∈ Set.Icc (c_k / 2) (2 * K_k) then
      (1 + C_χy) * (1 + Real.sqrt (sphBoostQ4 B H i (Φ w)) + extMetricDerivSum4 g_ext B.c w)
    else 0
  have hEw_meas : Measurable E_w := hE_pack.1
  have hEw_nn : ∀ w, 0 ≤ E_w w := hE_pack.2.1
  have hEw_int : Integrable (fun w => (E_w w) ^ p) (volume.restrict U_i_conn) := hE_pack.2.2
  -- 4. Parameters Λ, δ_2, δ_Y and uniform bound on I_Gp_ε for all 0 < ε < V_late
  let Λ : ℝ := max (10 * c₀) (10 * c₀ / r₀)
  have hΛ_10 : 10 * c₀ ≤ Λ := le_max_left _ _
  have hΛ_r0 : 10 * c₀ / r₀ ≤ Λ := le_max_right _ _
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ_10
  have hc₀_le_Λ : c₀ ≤ Λ := by linarith only [hc₀_pos, hΛ_10]
  let φ : ℝ → (ℝ × ℝ) → ℝ := fun v y => angularCone2 J (Λ * h_env v) (F₀ v) y
  let Wb := sphBoxedWeightW4 B H i χ_ug u_0 θ_0 δ_u δ_y c_k K_k
  let V_late : ℝ := K_k⁻¹ * (3 * τ_small / 8)
  have hV_late_pos : 0 < V_late := by dsimp [V_late]; positivity
  have hV_late_le38 : V_late ≤ 3 * H.δ₀ / 8 := by
    have hinv_le1 : K_k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hKk_ge1
    have hs_le : 3 * τ_small / 8 ≤ τ_small := by linarith only [hτ]
    calc V_late ≤ 1 * τ_small := mul_le_mul hinv_le1 hs_le (by positivity) zero_le_one
      _ ≤ K_k * τ_small := mul_le_mul_of_nonneg_right hKk_ge1 hτ.le
      _ ≤ 3 * H.δ₀ / 8 := hKτ
  let D_Q : ℝ := (1 + C_bdiv * K_k) * Real.sqrt (1 + C_bdiv * K_k)
  let c_coerc : ℝ := (2 * c_0 * c_γ * c_jac) / (K_exp * C_bdiv * D_Q * K_k)
  have hDQ_pos : 0 < D_Q := by dsimp [D_Q]; positivity
  have hc_coerc_pos : 0 < c_coerc := by dsimp [c_coerc]; positivity
  let c_vit : ℝ := d₀ / 1600
  have hc_vit_pos : 0 < c_vit := by dsimp [c_vit]; positivity
  let δ_2 : ℝ := c_vit / (4 * (C_ν + 1))
  have hδ_2_pos : 0 < δ_2 := by dsimp [δ_2]; positivity
  let δ_Y : ℝ := (c_vit * c_coerc) / (4 * (6 * δ_u))
  have hδ_Y_pos : 0 < δ_Y := by dsimp [δ_Y]; positivity
  have hQ0_win : ∀ w ∈ U_i_conn,
      let z := Φ w
      z 1 ∈ Set.Ioo (-(H.δ₀ / 2)) 0 →
      z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_y) →
      0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) ∧
      1 + (∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|) ≤
        C_Q0 * Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) ∧
      |(fderiv ℝ Φ w).det| ≤ C_jac := by
    intro w hw z hz1 hz0 hz23
    have hz0_4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
      ⟨by linarith only [hz0.1, hδ_u], by linarith only [hz0.2, hδ_u]⟩
    have hz1_ico : z 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 := ⟨hz1.1.le, hz1.2⟩
    have hz23_4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_y) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hz23
    have hs_ang := hstrip_ang z hz0_4 hz1_ico (hang_in_K z hz23_4)
    have hq0 := hQ0_all z hs_ang.1 (hh_ge1 (z 1) hz1_ico) hs_ang.2.1 hs_ang.2.2.1
      hs_ang.2.2.2.1 ⟨hs_ang.2.2.2.2.2.1, hs_ang.2.2.2.2.2.2.1⟩
      hs_ang.2.2.2.2.2.2.2.1 hs_ang.2.2.2.2.2.2.2.2
    have hdet_hi :=
      (hobs_all w (hUi_sub hw) hs_ang.2.1 hs_ang.2.2.1 hs_ang.2.2.2.1).2.2.2.2.2.2.2.1
    exact ⟨hq0.2.1, hq0.2.2.1, hdet_hi⟩
  have hdiv_U : ∀ w ∈ U_i_conn,
      let z := Φ w
      let inWin : Prop :=
        z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_y) ∧
        sphLapseBT4 B H i z ∈ Set.Icc (c_k / 2) (2 * K_k)
      z 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 →
      0 ≤ Wb z ∧
      (Wb z ≠ 0 →
        Wb z ≤ 4 * C_H ^ 2 ∧
        z 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_y) ∧
        0 ≤ sphBoostQ4 B H i z ∧
        0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) ∧
        (∀ A : Fin 2, |sphCoeffXi4 B H i z A| ≤ C_bdiv)) ∧
      (Wb z *
          (Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) - 1) /
          ((1 + sphBoostQ4 B H i z) * Real.sqrt (1 + sphBoostQ4 B H i z)) -
        C_bdiv *
          (if inWin then
            (1 + ∑ ν : Fin 4, |pderiv4 ν χ_ug w|) *
              (1 + Real.sqrt (sphBoostQ4 B H i z) + extMetricDerivSum4 g_ext B.c w) +
            h_env (z 1) / Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z))
          else 0) ≤
        pderiv4 0 (fun r => Wb r * sphCurrentU4 B H i r 0) z +
          pderiv4 2 (fun r => Wb r * sphCurrentU4 B H i r 2) z +
          pderiv4 3 (fun r => Wb r * sphCurrentU4 B H i r 3) z) := by
    intro w hw z inWin hz1
    have hd := hdiv_all χ_ug w hχ_cd (hUi_sub hw) hz1 (hχ_01 w).1 (hχ_01 w).2
    refine ⟨hd.1, fun hne => ?_, hd.2.2.2.2⟩
    have h1 := hd.2.1 hne
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2⟩
  obtain ⟨_, _, _, _, _, hleft, _, _, _, _, _, _⟩ := collarTransitionPhi4_properties hc0 B H i
  have hray_E₃ : ∀ x ∈ E₃, ∀ s_d ∈ Set.Ioc (0 : ℝ) (3 * τ_small / 8),
      let w := joinTimeSpatial4 (B.f x - s_d) x
      let z := Φ w
      w ∈ U_i_conn ∧
      z 0 ∈ Set.Icc (u_0 - δ_u / 2) (u_0 + δ_u / 2) ∧
      z 1 ∈ Set.Ioo (-(H.δ₀ / 2)) 0 ∧
      (z 2, z 3) ∈ Metric.closedBall θ_0 (δ_y / 2) ∧
      -(K_k * s_d) ≤ z 1 ∧ z 1 ≤ -(K_k⁻¹ * s_d) ∧
      pderiv4 0 (fun r => Φ r 1) w ∈ Set.Icc K_k⁻¹ K_k ∧
      c_jac ≤ |(fderiv ℝ Φ w).det| ∧
      2 * c_0 * c_γ ≤ Wb z ∧
      0 ≤ sphBoostQ4 B H i z ∧
      sphBoostQ4 B H i z ≤ C_bdiv * K_k ∧
      0 ≤ mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z) ∧
      1 + (∑ E : Fin 2, ∑ F : Fin 2, |χ_chart H i z E F|) ≤
        C_bdiv * Real.sqrt (1 + mat2NormSq (γ_mat2 H i z) (sphShearC4 H i z)) := by
    intro x hx s_d hs_d w z
    have hs_τ : s_d ∈ Set.Ioc (0 : ℝ) τ_small :=
      ⟨hs_d.1, hs_d.2.trans (by linarith only [hτ])⟩
    have hr := hray_raw x hx s_d hs_τ
    obtain ⟨hwU, hχ1⟩ := hr.2.1 hs_d.2
    have hz1_neg : z 1 < 0 :=
      lt_of_le_of_lt hr.2.2.2.2.2.2.2.2.2.2.2
        (neg_lt_zero.mpr (mul_pos hck_pos hs_d.1))
    have hz1_ioo : z 1 ∈ Set.Ioo (-(H.δ₀ / 2)) 0 :=
      ⟨by linarith [hr.2.2.2.1.1, H.hδ₀_pos], hz1_neg⟩
    have hz1_ico : z 1 ∈ Set.Ico (-(H.δ₀ / 2)) 0 := ⟨hz1_ioo.1.le, hz1_ioo.2⟩
    have hz0_4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
      ⟨by linarith only [hr.2.2.1.1, hδ_u], by linarith only [hr.2.2.1.2, hδ_u]⟩
    have hz23_4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_y) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hr.2.2.2.2.1
    have hs_ang := hstrip_ang z hz0_4 hz1_ico (hang_in_K z hz23_4)
    have hdet_lo := (hobs_all w hr.1 hs_ang.2.1 hs_ang.2.2.1 hs_ang.2.2.2.1).2.2.2.2.2.2.1
    have hd := hdiv_all χ_ug w hχ_cd hr.1 hz1_ico (hχ_01 w).1 (hχ_01 w).2
    have hz0_1 : z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) :=
      ⟨by linarith only [hr.2.2.1.1, hδ_u], by linarith only [hr.2.2.1.2, hδ_u]⟩
    have hz23_1 : (z 2, z 3) ∈ Metric.closedBall θ_0 δ_y :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hr.2.2.2.2.1
    have hW_lo : 2 * c_0 * c_γ ≤ Wb z := hd.2.2.1 hχ1 hz0_1 hz23_1 hr.2.2.2.2.2.1
    have hW_ne : Wb z ≠ 0 := (lt_of_lt_of_le (by positivity) hW_lo).ne'
    have hsh := hd.2.1 hW_ne
    have hwin : z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_y) ∧
        sphLapseBT4 B H i z ∈ Set.Icc (c_k / 2) (2 * K_k) :=
      ⟨⟨by linarith only [hr.2.2.1.1, hδ_u], by linarith only [hr.2.2.1.2, hδ_u]⟩,
       Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) hr.2.2.2.2.1,
       ⟨by linarith only [hr.2.2.2.2.2.1.1, hck_pos],
        by linarith only [hr.2.2.2.2.2.1.2, hKk_pos]⟩⟩
    have hv0_eq : pderiv4 0 (fun r => Φ r 0) w = sphVel4 B H i z 0 := by
      dsimp [sphVel4, z, Φ]; rw [hleft w hr.1]
    have hv1_eq : pderiv4 0 (fun r => Φ r 1) w = sphVel4 B H i z 1 := by
      dsimp [sphVel4, z, Φ]; rw [hleft w hr.1]
    have hq_hi : sphBoostQ4 B H i z ≤ C_bdiv * K_k := by
      have hq1 := (hd.2.2.2.1 hwin).2.2
      rw [hv0_eq] at hq1
      exact hq1.trans (mul_le_mul_of_nonneg_left hr.2.2.2.2.2.2.1 hC_bdiv_pos.le)
    refine ⟨hwU, hr.2.2.1, hz1_ioo, hr.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2,
      by rw [hv1_eq]; exact hr.2.2.2.2.2.2.2.1,
      hdet_lo, hW_lo, hsh.2.2.2.1, hq_hi, hsh.2.2.2.2.1, hsh.2.2.2.2.2.1⟩
  let I_h1 : ℝ := ∫ v in Set.Ico (-(H.δ₀ / 2)) 0, h_env v
  let I_Ep : ℝ := ∫ w in U_i_conn, (E_w w) ^ p
  let C_ibp : ℝ := Λ * (8 * C_H ^ 2 * C_bdiv) * (96 * δ_u * δ_y ^ 2)
  let C_err2 : ℝ := (C_bdiv * K_exp * C_Q0) * (96 * δ_u * δ_y ^ 2)
  let C_mom : ℝ := (c₀ ^ 2 + c₀ * Λ + K_exp * C_bdiv * Λ) * K_k ^ 2
  let I_mom : ℝ := ∫ v in Set.Ico (-(H.δ₀ / 2)) 0, |v| * (h_env v) ^ 2
  let B_upper : ℝ := (C_ibp + C_err2) * I_h1 + C_jac * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ep
  let B_lower : ℝ := (volume E₃).toReal *
    (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (K_exp * C_bdiv) ^ p * V_late)
  let B_tot : ℝ := c_coerc⁻¹ * B_upper + B_lower
  have hB_upper_nn : 0 ≤ B_upper :=
    add_nonneg
      (mul_nonneg (by dsimp [C_ibp, C_err2]; positivity)
        (setIntegral_nonneg measurableSet_Ico fun v hv => le_trans zero_le_one (hh_ge1 v hv)))
      (mul_nonneg (by positivity) (integral_nonneg fun w => Real.rpow_nonneg (hEw_nn w) p))
  have hB_lower_nn : 0 ≤ B_lower :=
    mul_nonneg ENNReal.toReal_nonneg
      (add_nonneg
        (mul_nonneg (by dsimp [C_mom]; positivity)
          (setIntegral_nonneg measurableSet_Ico fun v _ =>
            mul_nonneg (abs_nonneg v) (sq_nonneg _)))
        (by positivity))
  have hB_tot_nn : 0 ≤ B_tot :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hc_coerc_pos.le) hB_upper_nn) hB_lower_nn
  -- 5. Show I_Gp_ε < ⊤ and I_Gp_ε ≤ ENNReal.ofReal (2 * B_tot / c_vit) for every 0 < ε < V_late
  have hIGp_unif : ∀ {ε : ℝ}, 0 < ε → ε < V_late →
      (∫⁻ v in Set.Ioo (-V_late) (-ε),
        ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) ≤
      ENNReal.ofReal (2 * B_tot / c_vit) := by
    intro ε hε_pos hε_lt
    -- Finiteness of I_Gp_ε on (-V_late, -ε) via uniform compact ball B_φ and compact [-V_late, -ε]
    let I_Gp_ε : ℝ≥0∞ :=
      ∫⁻ v in Set.Ioo (-V_late) (-ε),
        ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume
    have hIGp_fin : I_Gp_ε < ⊤ := by
      let K_v : Set ℝ := Set.Icc (-V_late) (-ε)
      have hKv_sub : K_v ⊆ Set.Ico (-(H.δ₀ / 2)) 0 := fun v hv =>
        ⟨le_trans (by linarith [H.hδ₀_pos] : -(H.δ₀ / 2) ≤ -(3 * H.δ₀ / 8))
          ((neg_le_neg hV_late_le38).trans hv.1),
         lt_of_le_of_lt hv.2 (neg_lt_zero.mpr hε_pos)⟩
      obtain ⟨M_ε, hM_ε⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh_cont.mono hKv_sub)
      let M_top : ℝ := max M_ε 1
      have hM_top_ge : ∀ v ∈ K_v, h_env v ≤ M_top := fun v hv =>
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_ε v hv)).trans (le_max_left _ _)
      let B_φ : Set (ℝ × ℝ) := Metric.closedBall θ_0 (δ_y / 2 + r₀)
      have hBφ_vol : volume B_φ < ⊤ := (isCompact_closedBall _ _).measure_lt_top
      obtain ⟨hGp_mono, _, _, _⟩ := screenWeightGp_properties hp1 hp2
      have hslice_fin : ∀ v ∈ Set.Ioo (-V_late) (-ε),
          (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) ≤
          ENNReal.ofReal (screenWeightGp p (c₀ * M_top)) * volume B_φ := by
        intro v hv
        have hv_ioo : v ∈ Set.Ioo (-(H.δ₀ / 2)) 0 :=
          ⟨lt_of_lt_of_le (by linarith [H.hδ₀_pos]) ((neg_le_neg hV_late_le38).trans hv.1.le),
           lt_trans hv.2 (neg_lt_zero.mpr hε_pos)⟩
        have hv_Kv : v ∈ K_v := ⟨hv.1.le, hv.2.le⟩
        have hv_pos : 0 < h_env v := lt_of_lt_of_le zero_lt_one (hh_ge1 v (hKv_sub hv_Kv))
        have hdom_y : ∀ y : ℝ × ℝ,
            ENNReal.ofReal (screenWeightGp p (φ v y)) ≤
            B_φ.indicator (fun _ => ENNReal.ofReal (screenWeightGp p (c₀ * M_top))) y := by
          intro y
          by_cases hy : y ∈ B_φ
          · rw [Set.indicator_of_mem hy]
            have hφ_le : φ v y ≤ c₀ * M_top := by
              have h1 := (angularCone2_le_self_of_global_lip4 hJ_ne hc₀_le_Λ hv_pos.le
                (hF₀_nn v hv_ioo) (hF₀_lip v hv_ioo) y).trans (hF₀_bdd v hv_ioo y)
              exact h1.trans (mul_le_mul_of_nonneg_left (hM_top_ge v hv_Kv) hc₀_pos.le)
            exact ENNReal.ofReal_le_ofReal (hGp_mono hφ_le)
          · rw [Set.indicator_of_notMem hy]
            have hφ0 : φ v y = 0 := by
              have _ : Nonempty ↥J := hJ_ne.to_subtype
              have hφv_nn : 0 ≤ φ v y :=
                (angularCone2_properties hJ_comp hJ_ne (mul_pos hΛ_pos hv_pos)
                  (hF₀_nn v hv_ioo) (fun x _ => hF₀_bdd v hv_ioo x)).1 y
              refine le_antisymm ?_ hφv_nn
              dsimp [φ, angularCone2]
              refine ciSup_le fun a => max_le ?_ le_rfl
              have hdist_gt : r₀ < dist (a : ℝ × ℝ) y := by
                have hnot := Metric.mem_closedBall.not.mp hy
                push Not at hnot
                have ha_b := Metric.mem_closedBall.mp (hJ_sub a.2)
                have htri := dist_triangle y (a : ℝ × ℝ) θ_0
                rw [dist_comm y (a : ℝ × ℝ)] at htri
                linarith only [hnot, ha_b, htri]
              have h1 : F₀ v (a : ℝ × ℝ) ≤ c₀ * h_env v := hF₀_bdd v hv_ioo a.1
              have h2 : c₀ * h_env v ≤ (Λ * h_env v) * r₀ := by
                have hΛr : 10 * c₀ ≤ Λ * r₀ := (div_le_iff₀ hr₀_pos).mp hΛ_r0
                nlinarith only [hΛr, hc₀_pos, hv_pos]
              have h3 : (Λ * h_env v) * r₀ ≤ (Λ * h_env v) * dist (a : ℝ × ℝ) y :=
                mul_le_mul_of_nonneg_left hdist_gt.le (mul_pos hΛ_pos hv_pos).le
              linarith only [h1, h2, h3]
            have hGp0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
            rw [hφ0, hGp0, ENNReal.ofReal_zero]
        calc (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume)
            ≤ ∫⁻ y : ℝ × ℝ,
                B_φ.indicator (fun _ => ENNReal.ofReal (screenWeightGp p (c₀ * M_top))) y :=
              lintegral_mono hdom_y
          _ = ENNReal.ofReal (screenWeightGp p (c₀ * M_top)) * volume B_φ := by
              rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const]
      calc I_Gp_ε
          ≤ ∫⁻ _ in Set.Ioo (-V_late) (-ε),
              (ENNReal.ofReal (screenWeightGp p (c₀ * M_top)) * volume B_φ) :=
            setLIntegral_mono' measurableSet_Ioo hslice_fin
        _ = (ENNReal.ofReal (screenWeightGp p (c₀ * M_top)) * volume B_φ) *
              volume (Set.Ioo (-V_late) (-ε)) := setLIntegral_const _ _
        _ < ⊤ := by
            rw [Real.volume_Ioo]
            exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBφ_vol)
              ENNReal.ofReal_lt_top
    -- Combine upper and lower slab inequalities
    have hup := sph_slab_ibp_young_upper_bound4 hc0 B H i hUi_open hUi_sub hΦUi_open
      hχ_cd hχ_01 hχ_deriv hδ_u hδ_y hCH_pos hC_jac_pos hCQ0_pos hC_bdiv_pos hK_exp_pos
      hc₀_le_Λ hΛ_pos hp1 hp2 hδ_Y_pos hV_late_pos hV_late_le38 hε_pos hε_lt
      hJ_comp hJ_ne hh_cont hh_l1 hh_ge1 hF₀_cont hF₀_nn hF₀_bdd hF₀_lip hF₀_gron
      hQ0_win hdiv_U (hK_supp_all c_k K_k) hEw_meas hEw_nn hEw_int (fun _ => rfl)
    have hlo := sph_ray_tube_vitali_lower_bound4 hc0 B H i hUi_open hUi_sub hΦUi_open
      hχ_cd hδ_u hδ_y hτ hKk_ge1 hKτ hc0_pos hcγ_pos hc_jac_pos hC_bdiv_pos hK_exp_pos
      hc₀_pos hΛ_10 hΛ_r0 hp1 hp2 hδ_2_pos hC_ν_nn hd₀_pos hr₀_pos hE₃_comp
      hY_meas hY_drift hν_fin hν_dom hJ_comp hJ_ne hdens hh_cont hh_mom hh_ge1
      hF₀_cont hF₀_meas hF₀_nn hF₀_bdd hF₀_lip hF₀_gron hray_E₃
      (fun w hw hz1 => (hdiv_U w hw hz1).1) hε_pos hε_lt
    have hc1_eq : c_coerc⁻¹ * (δ_Y * (6 * δ_u)) = c_vit / 4 := by
      dsimp [δ_Y]; field_simp [hc_coerc_pos.ne', hδ_u.ne']
    have hc2_le : δ_2 * C_ν ≤ c_vit / 4 := by
      dsimp [δ_2]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hc_vit_pos, hC_ν_nn]
    have hcomb : ENNReal.ofReal c_vit * I_Gp_ε ≤
        ENNReal.ofReal B_tot + ENNReal.ofReal (c_vit / 2) * I_Gp_ε := by
      calc ENNReal.ofReal c_vit * I_Gp_ε
          ≤ ENNReal.ofReal c_coerc⁻¹ *
              (ENNReal.ofReal B_upper + ENNReal.ofReal (δ_Y * (6 * δ_u)) * I_Gp_ε) +
            ENNReal.ofReal B_lower +
            ENNReal.ofReal (δ_2 * C_ν) * I_Gp_ε :=
            hlo.trans (add_le_add (add_le_add (mul_le_mul_right hup _) le_rfl) le_rfl)
        _ ≤ ENNReal.ofReal c_coerc⁻¹ *
              (ENNReal.ofReal B_upper + ENNReal.ofReal (δ_Y * (6 * δ_u)) * I_Gp_ε) +
            ENNReal.ofReal B_lower +
            ENNReal.ofReal (c_vit / 4) * I_Gp_ε :=
            add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc2_le) _)
        _ = ENNReal.ofReal B_tot + ENNReal.ofReal (c_vit / 2) * I_Gp_ε := by
            rw [mul_add, ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_coerc_pos.le),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_coerc_pos.le),
              hc1_eq]
            have hadd_B : ENNReal.ofReal (c_coerc⁻¹ * B_upper) + ENNReal.ofReal B_lower =
                ENNReal.ofReal B_tot :=
              (ENNReal.ofReal_add
                (mul_nonneg (inv_nonneg.mpr hc_coerc_pos.le) hB_upper_nn) hB_lower_nn).symm
            have hadd_c : ENNReal.ofReal (c_vit / 4) * I_Gp_ε + ENNReal.ofReal (c_vit / 4) * I_Gp_ε =
                ENNReal.ofReal (c_vit / 2) * I_Gp_ε := by
              rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              ring_nf
            calc (ENNReal.ofReal (c_coerc⁻¹ * B_upper) + ENNReal.ofReal (c_vit / 4) * I_Gp_ε) +
                  ENNReal.ofReal B_lower + ENNReal.ofReal (c_vit / 4) * I_Gp_ε
                = (ENNReal.ofReal (c_coerc⁻¹ * B_upper) + ENNReal.ofReal B_lower) +
                  (ENNReal.ofReal (c_vit / 4) * I_Gp_ε + ENNReal.ofReal (c_vit / 4) * I_Gp_ε) := by
                  ac_rfl
              _ = ENNReal.ofReal B_tot + ENNReal.ofReal (c_vit / 2) * I_Gp_ε := by
                  rw [hadd_B, hadd_c]
    -- Cancel (c_vit / 2) * I_Gp_ε using I_Gp_ε < ⊤
    have hsplit_lhs : ENNReal.ofReal c_vit * I_Gp_ε =
        ENNReal.ofReal (c_vit / 2) * I_Gp_ε + ENNReal.ofReal (c_vit / 2) * I_Gp_ε := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    rw [hsplit_lhs, add_comm (ENNReal.ofReal B_tot)] at hcomb
    have hhalf_fin : ENNReal.ofReal (c_vit / 2) * I_Gp_ε ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIGp_fin).ne
    have hhalf_le : ENNReal.ofReal (c_vit / 2) * I_Gp_ε ≤ ENNReal.ofReal B_tot :=
      (ENNReal.add_le_add_iff_left hhalf_fin).mp hcomb
    have hmul_2 : ENNReal.ofReal (2 / c_vit) * (ENNReal.ofReal (c_vit / 2) * I_Gp_ε) ≤
        ENNReal.ofReal (2 / c_vit) * ENNReal.ofReal B_tot :=
      mul_le_mul_right hhalf_le _
    have h1_cancel : ENNReal.ofReal (2 / c_vit) * ENNReal.ofReal (c_vit / 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity),
        show (2 / c_vit) * (c_vit / 2) = (1 : ℝ) by field_simp [hc_vit_pos.ne'],
        ENNReal.ofReal_one]
    rw [← mul_assoc, h1_cancel, one_mul,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / c_vit)] at hmul_2
    have hrw_rhs : (2 / c_vit) * B_tot = 2 * B_tot / c_vit := by ring
    rwa [hrw_rhs] at hmul_2
  -- 6. Send ε_seq n = V_late / (n + 2) → 0 via monotone convergence and contradict L^p blow-up on J
  let I_V0 : Set ℝ := Set.Ioo (-(H.δ₀ / 2)) 0
  let U_V2 : Set (ℝ × (ℝ × ℝ)) := I_V0 ×ˢ Set.univ
  have hU_V2_open : IsOpen U_V2 := isOpen_Ioo.prod isOpen_univ
  have hφ_joint_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => φ q.1 q.2) U_V2 :=
    continuousOn_angularCone2_joint hJ_comp hJ_ne hΛ_pos
      (hh_cont.mono Set.Ioo_subset_Ico_self)
      (fun v hv => lt_of_lt_of_le zero_lt_one (hh_ge1 v ⟨hv.1.le, hv.2⟩))
      (hF₀_cont.mono (Set.prod_mono_right (Set.subset_univ J)))
  let g_Gp : ℝ → ℝ≥0∞ := fun v =>
    ∫⁻ y : ℝ × ℝ,
      ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) ∂volume
  have hGp_V_m : Measurable g_Gp := by
    have hGp_m : Measurable (screenWeightGp p) := (screenWeightGp_properties hp1 hp2).1.measurable
    have hφ_ind_m : Measurable (U_V2.indicator (fun q => φ q.1 q.2)) :=
      measurable_indicator_of_continuousOn_open4 hU_V2_open hφ_joint_cont
    have hind_eq :
        (fun q : ℝ × (ℝ × ℝ) =>
          ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) =
        fun q => ENNReal.ofReal (screenWeightGp p (U_V2.indicator (fun r => φ r.1 r.2) q)) := by
      ext q
      by_cases hq : q ∈ U_V2
      · simp [Set.indicator_of_mem hq]
      · have h0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
        simp [Set.indicator_of_notMem hq, h0]
    have hm_q : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) := by
      rw [hind_eq]; exact ENNReal.measurable_ofReal.comp (hGp_m.comp hφ_ind_m)
    exact hm_q.lintegral_prod_right'
  let ε_seq : ℕ → ℝ := fun n => V_late / ((n : ℝ) + 2)
  have hε_pos_seq : ∀ n : ℕ, 0 < ε_seq n := fun n => by dsimp [ε_seq]; positivity
  have hε_lt_seq : ∀ n : ℕ, ε_seq n < V_late := fun n => by
    dsimp [ε_seq]
    rw [div_lt_iff₀ (by positivity)]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hV_late_pos, hn0]
  let f_seq : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Ioo (-V_late) (-ε_seq n)).indicator g_Gp
  have hseq_mono : Monotone f_seq := by
    intro m n hmn v
    dsimp only [f_seq]
    have hsub_mn : Set.Ioo (-V_late) (-ε_seq m) ⊆ Set.Ioo (-V_late) (-ε_seq n) := by
      intro w hw
      refine ⟨hw.1, lt_of_lt_of_le hw.2 (neg_le_neg ?_)⟩
      dsimp [ε_seq]
      exact div_le_div_of_nonneg_left hV_late_pos.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 2)
    by_cases hvm : v ∈ Set.Ioo (-V_late) (-ε_seq m)
    · rw [Set.indicator_of_mem hvm, Set.indicator_of_mem (hsub_mn hvm)]
    · rw [Set.indicator_of_notMem hvm]; exact zero_le
  have hseq_iSup_pt : ∀ v : ℝ, (⨆ n : ℕ, f_seq n v) = (Set.Ioo (-V_late) 0).indicator g_Gp v := by
    intro v
    dsimp only [f_seq]
    by_cases hv0 : v ∈ Set.Ioo (-V_late) 0
    · rw [Set.indicator_of_mem hv0]
      refine le_antisymm (iSup_le fun n => ?_) ?_
      · by_cases hn : v ∈ Set.Ioo (-V_late) (-ε_seq n)
        · rw [Set.indicator_of_mem hn]
        · rw [Set.indicator_of_notMem hn]; exact zero_le
      · obtain ⟨N, hN⟩ := exists_nat_gt (V_late / (-v))
        have hv_neg_pos : 0 < -v := neg_pos.mpr hv0.2
        have hvN : v < -ε_seq N := by
          have h1 : V_late / ((N : ℝ) + 2) < -v := by
            rw [div_lt_iff₀ (by positivity)]
            have h' := (div_lt_iff₀ hv_neg_pos).mp hN
            linarith only [h', hv_neg_pos]
          dsimp [ε_seq]; linarith only [h1]
        have hmemN : v ∈ Set.Ioo (-V_late) (-ε_seq N) := ⟨hv0.1, hvN⟩
        calc g_Gp v
            = (Set.Ioo (-V_late) (-ε_seq N)).indicator g_Gp v := by rw [Set.indicator_of_mem hmemN]
          _ ≤ ⨆ n : ℕ, (Set.Ioo (-V_late) (-ε_seq n)).indicator g_Gp v :=
              le_iSup (fun n : ℕ => (Set.Ioo (-V_late) (-ε_seq n)).indicator g_Gp v) N
    · rw [Set.indicator_of_notMem hv0]
      refine le_antisymm (iSup_le fun n => ?_) zero_le
      have hnot : v ∉ Set.Ioo (-V_late) (-ε_seq n) := fun h =>
        hv0 ⟨h.1, lt_trans h.2 (neg_lt_zero.mpr (hε_pos_seq n))⟩
      rw [Set.indicator_of_notMem hnot]
  have hIoo_full_sub : Set.Ioo (-V_late) 0 ⊆ I_V0 := fun v hv =>
    ⟨lt_of_lt_of_le (by linarith [H.hδ₀_pos]) ((neg_le_neg hV_late_le38).trans hv.1.le), hv.2⟩
  have hIGp_full :
      (∫⁻ v in Set.Ioo (-V_late) 0,
        ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume) ≤
      ENNReal.ofReal (2 * B_tot / c_vit) := by
    have h1 : (∫⁻ v in Set.Ioo (-V_late) 0, g_Gp v) ≤ ENNReal.ofReal (2 * B_tot / c_vit) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      have heq_sup : (∫⁻ v : ℝ, (Set.Ioo (-V_late) 0).indicator g_Gp v) =
          ∫⁻ v : ℝ, ⨆ n : ℕ, f_seq n v :=
        lintegral_congr fun v => (hseq_iSup_pt v).symm
      rw [heq_sup, lintegral_iSup (fun _ => hGp_V_m.indicator measurableSet_Ioo) hseq_mono]
      refine iSup_le fun n => ?_
      rw [lintegral_indicator measurableSet_Ioo]
      have hcongr_n : (∫⁻ v in Set.Ioo (-V_late) (-ε_seq n), g_Gp v) =
          ∫⁻ v in Set.Ioo (-V_late) (-ε_seq n),
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
        dsimp only [g_Gp]
        refine lintegral_congr fun y => ?_
        have hm : (v, y) ∈ U_V2 :=
          ⟨hIoo_full_sub ⟨hv.1, lt_trans hv.2 (neg_lt_zero.mpr (hε_pos_seq n))⟩, trivial⟩
        rw [Set.indicator_of_mem hm]
      rw [hcongr_n]
      exact hIGp_unif (hε_pos_seq n) (hε_lt_seq n)
    refine le_trans ?_ h1
    refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
    calc (∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume)
        ≤ ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ v y)) ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = g_Gp v := by
          dsimp only [g_Gp]
          refine lintegral_congr fun y => ?_
          have hm : (v, y) ∈ U_V2 := ⟨hIoo_full_sub hv, trivial⟩
          rw [Set.indicator_of_mem hm]
  have hF0_J_fin :
      (∫⁻ y in J, ∫⁻ v in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ v y) ^ p)) < ⊤ := by
    have hF0_m : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) q) ^ p)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_indicator_of_continuousOn_open4 hU_V2_open hF₀_cont).pow_const p)
    have hswap :
        (∫⁻ y in J, ∫⁻ v in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ v y) ^ p)) =
        ∫⁻ v in Set.Ioo (-V_late) 0, ∫⁻ y in J, ENNReal.ofReal ((F₀ v y) ^ p) := by
      have h1 : (∫⁻ y in J, ∫⁻ v in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ v y) ^ p)) =
          ∫⁻ y in J, ∫⁻ v in Set.Ioo (-V_late) 0,
            ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) (v, y)) ^ p) :=
        setLIntegral_congr_fun hJ_comp.isClosed.measurableSet fun y _ =>
          setLIntegral_congr_fun measurableSet_Ioo fun v hv => by
            have hm : (v, y) ∈ U_V2 := ⟨hIoo_full_sub hv, trivial⟩
            rw [Set.indicator_of_mem hm]
      have h2 : (∫⁻ v in Set.Ioo (-V_late) 0, ∫⁻ y in J, ENNReal.ofReal ((F₀ v y) ^ p)) =
          ∫⁻ v in Set.Ioo (-V_late) 0, ∫⁻ y in J,
            ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) (v, y)) ^ p) :=
        setLIntegral_congr_fun measurableSet_Ioo fun v hv =>
          setLIntegral_congr_fun hJ_comp.isClosed.measurableSet fun y _ => by
            have hm : (v, y) ∈ U_V2 := ⟨hIoo_full_sub hv, trivial⟩
            rw [Set.indicator_of_mem hm]
      rw [h1, h2]
      exact lintegral_lintegral_swap (hF0_m.comp MeasurableEquiv.prodComm.measurable).aemeasurable
    rw [hswap]
    have hpt_J : ∀ v ∈ Set.Ioo (-V_late) 0, ∀ y ∈ J,
        ENNReal.ofReal ((F₀ v y) ^ p) ≤
        ENNReal.ofReal 2 + ENNReal.ofReal 2 * ENNReal.ofReal (screenWeightGp p (φ v y)) := by
      intro v hv y hyJ
      have hv_col : v ∈ I_V0 := hIoo_full_sub hv
      obtain ⟨hφv_nn, _, hφv_ge_J, _, _, _⟩ :=
        angularCone2_properties hJ_comp hJ_ne
          (mul_pos hΛ_pos (lt_of_lt_of_le zero_lt_one (hh_ge1 v ⟨hv_col.1.le, hv_col.2⟩)))
          (hF₀_nn v hv_col) (fun w _ => hF₀_bdd v hv_col w)
      have hrp : (F₀ v y) ^ p ≤ 2 * (1 + screenWeightGp p (φ v y)) :=
        (Real.rpow_le_rpow (hF₀_nn v hv_col y) (hφv_ge_J y hyJ) hp_pos.le).trans
          (rpow_le_two_mul_one_add_screenWeightGp hp1 hp2 (hφv_nn y))
      have hGp_nn := screenWeightGp_nonneg p (φ v y)
      calc ENNReal.ofReal ((F₀ v y) ^ p)
          ≤ ENNReal.ofReal (2 + 2 * screenWeightGp p (φ v y)) :=
            ENNReal.ofReal_le_ofReal (by linarith only [hrp])
        _ = ENNReal.ofReal 2 + ENNReal.ofReal 2 * ENNReal.ofReal (screenWeightGp p (φ v y)) := by
            rw [ENNReal.ofReal_add zero_le_two (mul_nonneg zero_le_two hGp_nn),
              ENNReal.ofReal_mul zero_le_two]
    have hGp_J_V_m : Measurable (fun v : ℝ =>
        ∫⁻ y in J,
          ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y))) := by
      have hGp_m : Measurable (screenWeightGp p) := (screenWeightGp_properties hp1 hp2).1.measurable
      have hφ_ind_m : Measurable (U_V2.indicator (fun q => φ q.1 q.2)) :=
        measurable_indicator_of_continuousOn_open4 hU_V2_open hφ_joint_cont
      have hind_eq :
          (fun q : ℝ × (ℝ × ℝ) =>
            ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) =
          fun q => ENNReal.ofReal (screenWeightGp p (U_V2.indicator (fun r => φ r.1 r.2) q)) := by
        ext q
        by_cases hq : q ∈ U_V2
        · simp [Set.indicator_of_mem hq]
        · have h0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
          simp [Set.indicator_of_notMem hq, h0]
      have hm_q : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) := by
        rw [hind_eq]; exact ENNReal.measurable_ofReal.comp (hGp_m.comp hφ_ind_m)
      exact hm_q.lintegral_prod_right'
    calc (∫⁻ v in Set.Ioo (-V_late) 0, ∫⁻ y in J, ENNReal.ofReal ((F₀ v y) ^ p))
        ≤ ∫⁻ v in Set.Ioo (-V_late) 0,
            (ENNReal.ofReal 2 * volume J +
              ENNReal.ofReal 2 * ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ v y))) := by
          refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
          have hv_col : v ∈ I_V0 := hIoo_full_sub hv
          obtain ⟨_, _, _, _, _, hφv_lip⟩ :=
            angularCone2_properties hJ_comp hJ_ne
              (mul_pos hΛ_pos (lt_of_lt_of_le zero_lt_one (hh_ge1 v ⟨hv_col.1.le, hv_col.2⟩)))
              (hF₀_nn v hv_col) (fun w _ => hF₀_bdd v hv_col w)
          have hGp_y_m : Measurable (fun y : ℝ × ℝ => ENNReal.ofReal (screenWeightGp p (φ v y))) :=
            ENNReal.measurable_ofReal.comp
              ((screenWeightGp_properties hp1 hp2).1.measurable.comp hφv_lip.continuous.measurable)
          calc (∫⁻ y in J, ENNReal.ofReal ((F₀ v y) ^ p))
              ≤ ∫⁻ y in J,
                  (ENNReal.ofReal 2 + ENNReal.ofReal 2 * ENNReal.ofReal (screenWeightGp p (φ v y))) :=
                setLIntegral_mono' hJ_comp.isClosed.measurableSet (hpt_J v hv)
            _ = ENNReal.ofReal 2 * volume J +
                  ENNReal.ofReal 2 * ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ v y)) := by
                rw [lintegral_add_left measurable_const, setLIntegral_const,
                  lintegral_const_mul _ hGp_y_m]
      _ = (ENNReal.ofReal 2 * volume J) * volume (Set.Ioo (-V_late) 0) +
            ENNReal.ofReal 2 *
              (∫⁻ v in Set.Ioo (-V_late) 0,
                ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ v y))) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
          congr 1
          have hcongr_J : ∀ v ∈ Set.Ioo (-V_late) 0,
              (∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ v y))) =
              ∫⁻ y in J,
                ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) :=
            fun v hv => setLIntegral_congr_fun hJ_comp.isClosed.measurableSet fun y _ => by
              have hm : (v, y) ∈ U_V2 := ⟨hIoo_full_sub hv, trivial⟩
              rw [Set.indicator_of_mem hm]
          calc (∫⁻ v in Set.Ioo (-V_late) 0,
                  ENNReal.ofReal 2 * ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ v y)))
              = ∫⁻ v in Set.Ioo (-V_late) 0,
                  ENNReal.ofReal 2 *
                    ∫⁻ y in J,
                      ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) :=
                setLIntegral_congr_fun measurableSet_Ioo fun v hv => by rw [hcongr_J v hv]
            _ = ENNReal.ofReal 2 *
                  ∫⁻ v in Set.Ioo (-V_late) 0,
                    ∫⁻ y in J,
                      ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (v, y)) :=
                lintegral_const_mul _ hGp_J_V_m
            _ = ENNReal.ofReal 2 *
                  ∫⁻ v in Set.Ioo (-V_late) 0,
                    ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ v y)) := by
                congr 1
                exact setLIntegral_congr_fun measurableSet_Ioo fun v hv => (hcongr_J v hv).symm
      _ < ⊤ := by
          rw [Real.volume_Ioo]
          exact ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ_comp.measure_lt_top)
              ENNReal.ofReal_lt_top,
             ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (lt_of_le_of_lt hIGp_full ENNReal.ofReal_lt_top)⟩
  -- Contradict ae_plane_chi_chart_Lp_blowup on J (0 < volume J)
  have hF0_y_m : Measurable (fun y : ℝ × ℝ =>
      ∫⁻ v in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ v y) ^ p)) := by
    have hF0_m : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) q) ^ p)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_indicator_of_continuousOn_open4 hU_V2_open hF₀_cont).pow_const p)
    have heq_y : (fun y : ℝ × ℝ =>
        ∫⁻ v in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ v y) ^ p)) =
        fun y : ℝ × ℝ =>
          ∫⁻ v in Set.Ioo (-V_late) 0,
            ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) (v, y)) ^ p) := by
      ext y
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hm : (v, y) ∈ U_V2 := ⟨hIoo_full_sub hv, trivial⟩
      rw [Set.indicator_of_mem hm]
    rw [heq_y]
    exact (hF0_m.comp MeasurableEquiv.prodComm.measurable).lintegral_prod_right'
  have hae_fin : ∀ᵐ y ∂(volume.restrict J),
      (∫⁻ v in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ v y) ^ p)) < ⊤ :=
    ae_lt_top hF0_y_m hF0_J_fin.ne
  have hae_blow_vol := hdiv i u_0 hu0_ioo
  have hae_blow_J : ∀ᵐ y ∂(volume.restrict J),
      prodToVec2 y ∈ (H.e_chart i).target →
        ∀ v_late ∈ Set.Ioo (-H.δ₀) 0,
          ∫⁻ v in Set.Ico v_late 0,
            ENNReal.ofReal
              ((∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u_0 v y) A D|) ^ p) = ⊤ :=
    ae_restrict_of_ae hae_blow_vol
  have hae_J_mem : ∀ᵐ y ∂(volume.restrict J), y ∈ J :=
    ae_restrict_mem hJ_comp.isClosed.measurableSet
  have hne_bot : (ae (volume.restrict J)).NeBot :=
    ae_neBot.mpr (fun h => hJ_pos.ne'
      (by simpa [Measure.restrict_apply_univ] using
        congrArg (fun μ : Measure (ℝ × ℝ) => μ Set.univ) h))
  obtain ⟨y_g, ⟨⟨hy_fin, hy_blow⟩, hy_J⟩⟩ := (hae_fin.and hae_blow_J |>.and hae_J_mem).exists
  have hy_tgt : prodToVec2 y_g ∈ (H.e_chart i).target := by
    refine hθ_box ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖prodToVec2 y_g - prodToVec2 θ_0‖ ≤ 2 * dist y_g θ_0 := norm_prodToVec2_sub_le y_g θ_0
      _ ≤ 2 * (δ_y / 2) :=
          mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hJ_sub hy_J)) zero_le_two
      _ ≤ 8 * δ_y := by linarith only [hδ_y]
  have hy_3 : y_g ∈ Metric.closedBall θ_0 (3 * δ_y) :=
    Metric.closedBall_subset_closedBall (by linarith only [hδ_y]) (hJ_sub hy_J)
  have hV_in_δ : -V_late ∈ Set.Ioo (-H.δ₀) 0 :=
    ⟨by linarith [hV_late_le38, H.hδ₀_pos], neg_lt_zero.mpr hV_late_pos⟩
  have htop_eq :
      (∫⁻ v in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ v y_g) ^ p)) = ⊤ := by
    have hcongr_F :
        (∫⁻ v in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ v y_g) ^ p)) =
        ∫⁻ v in Set.Ioo (-V_late) 0,
          ENNReal.ofReal
            ((∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u_0 v y_g) A D|) ^ p) :=
      setLIntegral_congr_fun measurableSet_Ioo fun v hv => by
        rw [hF₀_eq v (hIoo_full_sub hv) y_g hy_3]
    rw [hcongr_F, Measure.restrict_congr_set Ioo_ae_eq_Ico]
    exact hy_blow hy_tgt (-V_late) hV_in_δ
  exact hy_fin.ne htop_eq

/-- **Part 2A — Null Horizon Exit Set for All `1 < s ≤ ∞`**:
For every `s : ℝ≥0∞` with `1 < s`, every proper `C⁰ ∩ W^{1,s}_loc` Lorentzian extension
`(M_ext, g_ext, ι)` of `(M, g)`, every adapted Lipschitz under-graph future boundary chart
`B : UnderGraphBoundaryChart4 g T g_ext ι`, and every spherical spin-`2` Cauchy-horizon collar
`H : SphericalSpin2CauchyHorizon4 g T h_S2`, `volume (sphericalHorizonExitSet4 B H) = 0`. -/
public theorem volume_sphericalHorizonExitSet4_eq_zero
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) :
    volume (sphericalHorizonExitSet4 B H) = 0 := by
  apply volume_opticalHorizonExitSet4_eq_zero_of_divergence hs h_ext B H.toSphericalOpticalCollar4
  obtain ⟨_, _, hae⟩ := ae_pointwise_weyl_and_chi_Lp_blowup H
  obtain ⟨hp, _, _, _⟩ := integrableOn_extMetricDerivSum_rpow hs h_ext B
  intro i u hu
  apply ae_plane_chi_chart_Lp_blowup H.toSphericalOpticalCollar4 i hu hp
  filter_upwards [hae u hu] with ϑ hϑ
  exact hϑ.2 _ hp

/-- **Part 2B — Component-Confined Spherical Cauchy-Horizon Future Boundary Emptiness (`1 < s ≤ ∞`)**:
When `(M, g, T)` is globally hyperbolic, every proper `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`) Lorentzian
extension `(M_ext, g_ext, ι)` has `sphericalComponentFutureBoundary4 g T H g_ext ι = ∅`. -/
public theorem sphericalComponentFutureBoundary4_eq_empty
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) < s)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι) :
    sphericalComponentFutureBoundary4 g T H g_ext ι = ∅ :=
  opticalComponentFutureBoundary4_eq_empty_of_exitSet_zero h_gh H.toSphericalOpticalCollar4 h_ext.toProperC0
    fun B => volume_sphericalHorizonExitSet4_eq_zero hs h_ext B H

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
