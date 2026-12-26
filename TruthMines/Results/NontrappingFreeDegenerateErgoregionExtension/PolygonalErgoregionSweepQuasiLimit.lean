module

public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.PolygonalErgoregionSweepDeep

/-!
# Free-Orbit Propagation, Flowbox Push Bridges, and Deep-Sweep Domain Restriction

Provides fast incremental building blocks on top of `PolygonalErgoregionSweepDeep.lean`:
* **`restrict_periodic_extension_to_superlevel_pes`**: Any open `(Z_final, Φ_final)`-invariant
  domain `W_final ⊆ S.Q` containing `W_big ∪ {q ∈ S.Q | δ_gram / 2 < X₃ q}` restricts directly
  to `W_big ∪ {q ∈ S.Q | δ_gram / 2 < X₃ q}` and discharges
  `threshold_sweeps_of_single_deep_sweep_pes`.
* **`exists_transverse_basis_of_nonzero_vec3_pes`**: Constructs a positively oriented/invertible
  transverse `ℝ³` basis `(z₀, v₁, v₂)` around any nonzero spatial Killing generator `z₀ ≠ 0`.
* **`free_orbits_on_tubular_flowbox_pes` & `free_orbits_on_gnc_subshell_and_ernst_band_pes`**:
  Propagates free `S¹`-orbits across every tubular orbit flowbox, the boosted GNC exterior
  subshell `W_big ∩ {0 < X₃}`, and the Ernst convex band `(W \ W2_s1) ∩ {0 < X₃ ≤ δ_gram}`.
* **`continuousOn_optGraphGeodRHS_pes`, `optical_flowbox_smooth_arc_bump_pes`, &
  `optical_flowbox_union_corner_bridge_pes`**: Establishes continuity of `optGraphGeodRHS` on any
  `2D` optical metric ball and constructs strict `q_opt`-convex outward bumps on smooth convex
  arcs and tilted parabolic bridges across arbitrary `union` (`max`) corners (`deriv w₁ 0 < deriv w₂ 0`),
  even across `k ≤ 0` photon-neck regions.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

/-- **Restriction of Any Enclosing Periodic Extension to `W_big ∪ {δ_gram / 2 < X₃}`**:
any open domain `W_final ⊆ S.Q` containing `U_half := W_big ∪ {q ∈ S.Q | δ_gram / 2 < X₃ q}` and
carrying an effective `2π`-periodic stationary Killing flow `(Z_final, Φ_final)` agreeing with
`C.Z_col` on `W2_s1 ∩ W_final` and satisfying `0 < W[T, Z_final]` on `W_final ∩ {0 ≤ X₃}` restricts
directly to `U_half` and yields `Nonempty (NontrappingFreeErgoregionKillingExtension4 S)`. -/
theorem restrict_periodic_extension_to_superlevel_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4)
    (G : SynchronizedConvexGncCollar4 S C)
    {Y₃ : Vec3 → ℝ} (hY₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃)
    {r_top : ℝ} (hr_top : r_top ∈ Ioo (0 : ℝ) G.r_shell)
    {δ_gram : ℝ} (hδ_pos : 0 < δ_gram)
    (hband : ∀ q ∈ S.Q \
        {q' ∈ G.W_shell | |G.ρ_ext (spacetimePoint4 0 q')| < r_top / 8},
      |killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)| ≤ δ_gram →
      IsStrictlyTNullConvexAt4 S.g stationaryVec4
        (fun z => -killingNorm4 stationaryVec4 S.g z) (spacetimePoint4 0 q) ∧
      (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
        ∃ i : Fin 3,
          a * pderiv4 i.succ (killingNorm4 stationaryVec4 S.g) (spacetimePoint4 0 q) +
            b * pderiv4 i.succ (fun z => Y₃ (spatialProj4 z)) (spacetimePoint4 0 q) ≠ 0))
    {W_final : Set Vec3} {Z_final : VecField4} {Φ_final : ℝ → Vec4 → Vec4}
    (hWf_open : IsOpen W_final) (hWf_sub_Q : W_final ⊆ S.Q)
    (hU_sub_Wf :
      ({q ∈ G.W_shell |
          0 < G.ρ_ext (spacetimePoint4 0 q) ∧ G.ρ_ext (spacetimePoint4 0 q) < r_top / 2} ∪
        {q ∈ S.Q | δ_gram / 2 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}) ⊆
      W_final)
    (hFlow_f : IsStationaryEffectivePeriodicFlow4 Z_final Φ_final S.g
      (stationaryCylinder4 W_final))
    (hag_f : ∀ x ∈ stationaryCylinder4
        ({q ∈ G.W_shell | |G.ρ_ext (spacetimePoint4 0 q)| < r_top / 8} ∩ W_final),
      Z_final x = C.Z_col x)
    (hOrb_f : ∀ q ∈ W_final,
      0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) →
      0 < orbitAreaInvariant4 stationaryVec4 Z_final S.g (spacetimePoint4 0 q)) :
    Nonempty (NontrappingFreeErgoregionKillingExtension4 S) := by
  let r_s1 : ℝ := r_top / 8
  let r_big : ℝ := r_top / 2
  have hr_s1 : r_s1 ∈ Ioo (0 : ℝ) G.r_shell :=
    ⟨by dsimp only [r_s1]; linarith [hr_top.1], by dsimp only [r_s1]; linarith [hr_top.1, hr_top.2]⟩
  have hr_big : r_big ∈ Ioo (0 : ℝ) G.r_shell :=
    ⟨by dsimp only [r_big]; linarith [hr_top.1], by dsimp only [r_big]; linarith [hr_top.1, hr_top.2]⟩
  let W2_s1 : Set Vec3 := {q ∈ G.W_shell | |G.ρ_ext (spacetimePoint4 0 q)| < r_s1}
  let W_s1 : Set Vec3 :=
    {q ∈ G.W_shell | 0 < G.ρ_ext (spacetimePoint4 0 q) ∧ G.ρ_ext (spacetimePoint4 0 q) < r_s1}
  let W_big : Set Vec3 :=
    {q ∈ G.W_shell | 0 < G.ρ_ext (spacetimePoint4 0 q) ∧ G.ρ_ext (spacetimePoint4 0 q) < r_big}
  let U_half : Set Vec3 :=
    W_big ∪ {q ∈ S.Q | δ_gram / 2 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}
  obtain ⟨hW_s1_open, _, _, hW_s1_conn, _, _, _⟩ :=
    synchronized_subshell_exterior_props_pes S C G hr_s1
  obtain ⟨hW_big_open, hW_big_Q, hW_big_sh, hW_big_conn, _, hW_big_inv, _⟩ :=
    synchronized_subshell_exterior_props_pes S C G hr_big
  have hW_s1_sub_big : W_s1 ⊆ W_big := fun q hq =>
    ⟨hq.1, hq.2.1, lt_trans hq.2.2 (by dsimp only [r_s1, r_big]; linarith [hr_top.1])⟩
  have hW_big_sub_Wf : W_big ⊆ W_final := Set.Subset.trans Set.subset_union_left hU_sub_Wf
  -- `Z_final = C.Z_col` and `Φ_final = C.ΦZ_col` on `stationaryCylinder4 W_big`
  obtain ⟨q₀_s1, hq₀_s1⟩ := hW_s1_conn.nonempty
  let x₀_s1 : Vec4 := spacetimePoint4 0 q₀_s1
  have hx₀_s1 : x₀_s1 ∈ stationaryCylinder4 W_s1 := hq₀_s1
  have hev_Z : Z_final =ᶠ[𝓝 x₀_s1] C.Z_col := by
    filter_upwards [(isOpen_stationaryCylinder4_e4 hW_s1_open).mem_nhds hx₀_s1] with z hz
    have hz2 : z ∈ stationaryCylinder4 W2_s1 :=
      ⟨hz.1, by rw [abs_of_pos hz.2.1]; exact hz.2.2⟩
    exact hag_f z ⟨hz2, hW_big_sub_Wf (hW_s1_sub_big hz)⟩
  have hcov_Z : ∀ a b : Fin 4,
      covDerivCovec4 S.g Z_final x₀_s1 a b = covDerivCovec4 S.g C.Z_col x₀_s1 a b := by
    intro a b
    have hlow : (fun z => covectorLower4 S.g Z_final z b) =ᶠ[𝓝 x₀_s1]
        (fun z => covectorLower4 S.g C.Z_col z b) := by
      filter_upwards [hev_Z] with z hz; unfold covectorLower4; rw [hz]
    unfold covDerivCovec4
    change fderiv ℝ (fun z => covectorLower4 S.g Z_final z b) x₀_s1 (basisVec4 a) - _ =
      fderiv ℝ (fun z => covectorLower4 S.g C.Z_col z b) x₀_s1 (basisVec4 a) - _
    rw [hlow.fderiv_eq]; congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    unfold covectorLower4; rw [hev_Z.self_of_nhds]
  have hZ_eq_big : ∀ x ∈ stationaryCylinder4 W_big, Z_final x = C.Z_col x :=
    killing_eq_on_connected_of_jet_eq_e4
      (isOpen_stationaryCylinder4_e4 hW_big_open)
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => S.Q_sub_Ω₃ (hW_big_Q hz))
      (fun z hz => S.horizon_data.vacuum.lorentzian z (S.Q_sub_Ω₃ (hW_big_Q hz)))
      (isConnected_stationaryCylinder4_e4 hW_big_conn).isPreconnected
      (hFlow_f.smooth_Z.mono fun _ hz => hW_big_sub_Wf hz)
      (fun z hz => hFlow_f.killing_Z z (hW_big_sub_Wf hz))
      (C.stationary_periodic_flow.smooth_Z.mono fun _ hz => G.W_shell_sub (hW_big_sh hz))
      (fun z hz => C.stationary_periodic_flow.killing_Z z (G.W_shell_sub (hW_big_sh hz)))
      (hW_s1_sub_big hx₀_s1) hev_Z.self_of_nhds hcov_Z
  have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΦ_eq_big : ∀ x ∈ stationaryCylinder4 W_big, ∀ θ : ℝ, Φ_final θ x = C.ΦZ_col θ x := by
    intro x hx θ
    let a : ℝ := min 0 θ
    let b : ℝ := max 0 θ
    have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left 0 θ, le_max_left 0 θ⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right 0 θ, le_max_right 0 θ⟩
    exact ode_unique_on_Icc_normed
      (isOpen_stationaryCylinder4_e4 hWf_open)
      (hFlow_f.smooth_Z.of_le h1_le_top)
      h0_ab
      (fun u _ => hFlow_f.flow_maps u (hW_big_sub_Wf hx))
      (fun u _ => hW_big_sub_Wf (hW_big_inv u hx))
      (fun u _ => hasDerivAt_statPeriodicFlow4 hFlow_f (hW_big_sub_Wf hx) u)
      (fun u _ => by
        have hu_big : C.ΦZ_col u x ∈ stationaryCylinder4 W_big := hW_big_inv u hx
        rw [hZ_eq_big _ hu_big]
        exact hasDerivAt_statPeriodicFlow4 C.stationary_periodic_flow
          (G.W_shell_sub (hW_big_sh hx)) u)
      (by rw [hFlow_f.flow_zero x (hW_big_sub_Wf hx),
              C.stationary_periodic_flow.flow_zero x (G.W_shell_sub (hW_big_sh hx))])
      θ hθ_ab
  have hU_inv : ∀ θ : ℝ, MapsTo (Φ_final θ)
      (stationaryCylinder4 U_half) (stationaryCylinder4 U_half) := by
    intro θ x hx
    rcases hx with hx_big | hx_gt
    · rw [hΦ_eq_big x hx_big θ]
      exact Or.inl (hW_big_inv θ hx_big)
    · right
      have hx_Wf : x ∈ stationaryCylinder4 W_final := hU_sub_Wf (Or.inr hx_gt)
      have hx0_Wf : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 W_final := by
        change spatialProj4 (spacetimePoint4 0 (spatialProj4 x)) ∈ W_final
        rw [spatialProj4_spacetimePoint4_e4]; exact hx_Wf
      obtain ⟨hq'_Wf, _, hX_eq, _⟩ :=
        S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow
          hWf_open hWf_sub_Q hFlow_f hx0_Wf θ
      have hΦ_st : Φ_final θ x =
          stationaryFlow4 (x 0) (Φ_final θ (spacetimePoint4 0 (spatialProj4 x))) := by
        have hx_st : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
          conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x]
          rw [stationaryFlow4_spacetimePoint4_e4, zero_add]
        conv_lhs => rw [hx_st]
        exact hFlow_f.flow_stationary θ (x 0) _ hx0_Wf
      have hsp_eq : spatialProj4 (Φ_final θ x) =
          spatialProj4 (Φ_final θ (spacetimePoint4 0 (spatialProj4 x))) := by
        rw [hΦ_st]
        conv_lhs =>
          rw [← spacetimePoint4_spatialProj4_e4 (Φ_final θ (spacetimePoint4 0 (spatialProj4 x))),
            stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4]
      change spatialProj4 (Φ_final θ x) ∈ S.Q ∧
        δ_gram / 2 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (spatialProj4 (Φ_final θ x)))
      rw [hsp_eq]
      exact ⟨hWf_sub_Q hq'_Wf, by rw [hX_eq]; exact hx_gt.2⟩
  have hFlow_big : IsStationaryEffectivePeriodicFlow4 C.Z_col C.ΦZ_col S.g
      (stationaryCylinder4 W_big) :=
    stationaryPeriodicFlow_restrict (fun _ hx => G.W_shell_sub (hW_big_sh hx))
      C.stationary_periodic_flow hW_big_inv
      (fun θ hθ => effective_on_nonempty_open_subset_of_connected
        C.W_col_open C.W_col_connected hW_big_open hW_big_conn.nonempty
        (hW_big_sh.trans G.W_shell_sub)
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => C.W_col_sub hz)
        (fun z hz => S.horizon_data.vacuum.lorentzian z (C.W_col_sub hz))
        C.stationary_periodic_flow hθ)
  have heff_U : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ∃ x ∈ stationaryCylinder4 U_half, Φ_final θ x ≠ x := by
    intro θ hθ
    obtain ⟨x_b, hx_b, hne⟩ := hFlow_big.effective_period θ hθ
    refine ⟨x_b, Or.inl hx_b, ?_⟩
    rw [hΦ_eq_big x_b hx_b θ]; exact hne
  have hFlow_U : IsStationaryEffectivePeriodicFlow4 Z_final Φ_final S.g
      (stationaryCylinder4 U_half) :=
    stationaryPeriodicFlow_restrict hU_sub_Wf hFlow_f hU_inv heff_U
  exact threshold_sweeps_of_single_deep_sweep_pes S C G hY₃_cd hr_top hδ_pos hband hFlow_U
    (fun x hx => hag_f x ⟨hx.1, hU_sub_Wf hx.2⟩)
    (fun q hq hXnn => hOrb_f q (hU_sub_Wf hq) hXnn)


/-- **Papapetrou–Carter Circularity & Twist Orthogonality on Any Connected Exterior Domain
Overlapping an Invariant Connected Horizon Collar `W_s ⊆ C.W_col`**:
gluing `(W, Z, Φ)` with `(W_s, C.Z_col, C.ΦZ_col)` along `(W_s ∩ W).Nonempty` transports the
horizon axis zero `C.Z_col x_ax = 0` (`x_ax ∈ S.horizonCylinder`) to `W`, yielding both
`SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W)` and
`∑_σ Z^σ ω^T_σ = 0` across `stationaryCylinder4 W`. -/
lemma circularity_and_twist_orth_of_agree_on_collar_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4)
    (h_axis_H : ∃ x_ax ∈ S.horizonCylinder, C.Z_col x_ax = 0)
    {W_s W : Set Vec3}
    (hWs_open : IsOpen W_s) (hWs_conn : IsConnected W_s)
    (hWs_sub : W_s ⊆ C.W_col) (hH_Ws : S.horizonSection3 ⊆ W_s)
    (hWs_inv : ∀ θ : ℝ, MapsTo (C.ΦZ_col θ) (stationaryCylinder4 W_s) (stationaryCylinder4 W_s))
    (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_sub_Ω : W ⊆ S.Ω₃)
    (h_overlap : (W_s ∩ W).Nonempty)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
    (hag : ∀ x ∈ stationaryCylinder4 (W_s ∩ W), Z x = C.Z_col x) :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W) ∧
    (∀ x ∈ stationaryCylinder4 W,
      ∑ σ : Fin 4, Z x σ * twistOneForm4 S.g stationaryVec4 x σ = 0) := by
  obtain ⟨x_ax, hx_ax_H, hZ_ax_col⟩ := h_axis_H
  have hFlow_Ws : IsStationaryEffectivePeriodicFlow4 C.Z_col C.ΦZ_col S.g
      (stationaryCylinder4 W_s) :=
    stationaryPeriodicFlow_restrict hWs_sub C.stationary_periodic_flow hWs_inv
      (fun θ hθ => effective_on_nonempty_open_subset_of_connected
        C.W_col_open C.W_col_connected hWs_open hWs_conn.nonempty hWs_sub
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => C.W_col_sub hz)
        (fun z hz => S.horizon_data.vacuum.lorentzian z (C.W_col_sub hz))
        C.stationary_periodic_flow hθ)
  have hag_symm : ∀ x ∈ stationaryCylinder4 (W_s ∩ W), C.Z_col x = Z x :=
    fun x hx => (hag x hx).symm
  obtain ⟨Z_u, _, hFlow_u, hag_Ws, hag_W⟩ :=
    periodic_killing_flow_union_e4 hWs_open hW_open hFlow_Ws hFlow hag_symm
  let W_u : Set Vec3 := W_s ∪ W
  have hWu_open : IsOpen W_u := hWs_open.union hW_open
  have hWu_conn : IsConnected W_u := by
    obtain ⟨q_b, hqb_s, hqb_w⟩ := h_overlap
    exact ⟨⟨q_b, Or.inl hqb_s⟩,
      hWs_conn.isPreconnected.union' ⟨q_b, hqb_s, hqb_w⟩ hW_conn.isPreconnected⟩
  have hWu_sub_Ω : W_u ⊆ S.Ω₃ := Set.union_subset (hWs_sub.trans C.W_col_sub) hW_sub_Ω
  have hCirc_u := S.circularity_of_connected_axis_zero hWu_open hWu_conn hWu_sub_Ω
    hFlow_u.smooth_Z hFlow_u.killing_Z hFlow_u.commutes_stationary
    (Or.inl (hH_Ws hx_ax_H)) ((hag_Ws x_ax (hH_Ws hx_ax_H)).1.trans hZ_ax_col)
  refine ⟨?_, fun x hx => by
    have htw := hCirc_u.2 x (Or.inr hx)
    have hZx : Z_u x = Z x := (hag_W x hx).1
    simpa only [hZx] using htw⟩
  intro x hx
  have h1 := hCirc_u.1 x (Or.inr hx)
  have hev : Z_u =ᶠ[𝓝 x] Z :=
    Filter.eventually_of_mem ((isOpen_stationaryCylinder4_e4 hW_open).mem_nhds hx)
      fun y hy => (hag_W y hy).1
  have hlow_ev : ∀ α : Fin 4,
      (fun y => covectorLower4 S.g Z_u y α) =ᶠ[𝓝 x] (fun y => covectorLower4 S.g Z y α) := by
    intro α; filter_upwards [hev] with y hy; unfold covectorLower4; rw [hy]
  have hlow_x : ∀ α : Fin 4, covectorLower4 S.g Z_u x α = covectorLower4 S.g Z x α :=
    fun α => (hlow_ev α).self_of_nhds
  have hcov_x : ∀ γ δ : Fin 4, covDerivCovec4 S.g Z_u x γ δ = covDerivCovec4 S.g Z x γ δ := by
    intro γ δ
    unfold covDerivCovec4 pderiv4
    rw [(hlow_ev δ).fderiv_eq]
    congr 1; refine Finset.sum_congr rfl fun σ _ => by rw [hlow_x σ]
  have hp1 : papapetrouFourForm4 stationaryVec4 Z_u stationaryVec4 S.g x =
      papapetrouFourForm4 stationaryVec4 Z stationaryVec4 S.g x := by
    unfold papapetrouFourForm4
    refine Finset.sum_congr rfl fun σ _ => by rw [hlow_x (σ 1)]
  have hp2 : papapetrouFourForm4 stationaryVec4 Z_u Z_u S.g x =
      papapetrouFourForm4 stationaryVec4 Z Z S.g x := by
    unfold papapetrouFourForm4
    refine Finset.sum_congr rfl fun σ _ => by rw [hlow_x (σ 1), hcov_x (σ 2) (σ 3)]
  rw [← hp1, ← hp2]
  exact h1


/-- For any nonzero spatial vector `z₀ : Vec3` (`z₀ ≠ 0`), there exist unit coordinate basis
vectors `v₁, v₂ : Vec3` such that `(z₀, v₁, v₂)` has invertible `3 × 3` determinant. -/
lemma exists_transverse_basis_of_nonzero_vec3_pes {z₀ : Vec3} (hz₀ : z₀ ≠ 0) :
    ∃ v₁ v₂ : Vec3,
      IsUnit (Matrix.of fun i j : Fin 3 =>
        (![toLeg3 z₀, toLeg3 v₁, toLeg3 v₂] j) i).det := by
  have he : ∀ a b : Fin 3,
      toLeg3 (EuclideanSpace.single a (1 : ℝ)) b = if b = a then 1 else 0 := by
    intro a b
    change (Pi.single a (1 : ℝ) : Fin 3 → ℝ) b = if b = a then 1 else 0
    simp only [Pi.single_apply]
  have hz_leg : ∀ b : Fin 3, toLeg3 z₀ b = z₀ b := fun _ => rfl
  have hex : ∃ k : Fin 3, z₀ k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hz₀; ext k; exact hall k
  obtain ⟨k, hk⟩ := hex
  fin_cases k
  · refine ⟨EuclideanSpace.single 1 1, EuclideanSpace.single 2 1, ?_⟩
    have hdet :
        (Matrix.of fun i j : Fin 3 =>
          (![toLeg3 z₀, toLeg3 (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
             toLeg3 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))] j) i).det = z₀ 0 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, he, hz_leg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr hk
  · refine ⟨EuclideanSpace.single 2 1, EuclideanSpace.single 0 1, ?_⟩
    have hdet :
        (Matrix.of fun i j : Fin 3 =>
          (![toLeg3 z₀, toLeg3 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)),
             toLeg3 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))] j) i).det = z₀ 1 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, he, hz_leg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr hk
  · refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ?_⟩
    have hdet :
        (Matrix.of fun i j : Fin 3 =>
          (![toLeg3 z₀, toLeg3 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)),
             toLeg3 (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))] j) i).det = z₀ 2 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, he, hz_leg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr hk


/-- **Every Orbit Inside a Tubular Orbit Flowbox Is Free**:
if `(r_box, V_orb, π_orb)` is a tubular orbit chart inside `W` where `0 < X₃ q` and
`0 < W[T, Z](0, q)` hold on `V_orb`, then every `q ∈ V_orb` has trivial `S¹`-isotropy in
`(0, 2π)`. -/
lemma free_orbits_on_tubular_flowbox_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4)
    (h_axis_H : ∃ x_ax ∈ S.horizonCylinder, C.Z_col x_ax = 0)
    {W_inv_col W : Set Vec3}
    (hWinv_open : IsOpen W_inv_col) (hWinv_ne : W_inv_col.Nonempty)
    (hWinv_col : W_inv_col ⊆ C.W_col) (hWinv_W : W_inv_col ⊆ W)
    (hWinv_maps : ∀ θ : ℝ,
      MapsTo (C.ΦZ_col θ) (stationaryCylinder4 W_inv_col) (stationaryCylinder4 W_inv_col))
    (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_sub_Q : W ⊆ S.Q)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
    (hag_inv : ∀ x ∈ stationaryCylinder4 W_inv_col, Z x = C.Z_col x)
    {q₀ : Vec3} (v₁ v₂ : Vec3) {r_box : ℝ} {V_orb : Set Vec3}
    {π_orb : Vec3 → TruthMines.DegenerateErgoregionKillingExtension.Vec2}
    (hV_open : IsOpen V_orb) (hV_sub_W : V_orb ⊆ W)
    (hσ_in_W : ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      q₀ + p 0 • v₁ + p 1 • v₂ ∈ W)
    (hX_pos_V : ∀ q ∈ V_orb, 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q))
    (hOrb_pos_V : ∀ q ∈ V_orb,
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
    (_hJ_unit : ∀ z : LegVec3,
      ![z 1, z 2] ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box →
      IsUnit (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3
        (fun w => toLeg3 (spatialFlowS1_pes Φ (w 0) (q₀ + w 1 • v₁ + w 2 • v₂))) z).det)
    (hπ_cd : ∀ A : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => π_orb q A) V_orb)
    (hπ_eval : ∀ θ : ℝ,
      ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
        spatialFlowS1_pes Φ θ (q₀ + p 0 • v₁ + p 1 • v₂) ∈ V_orb ∧
        π_orb (spatialFlowS1_pes Φ θ (q₀ + p 0 • v₁ + p 1 • v₂)) = p)
    (hπ_inv : ∀ q ∈ V_orb, ∀ θ : ℝ,
      spatialFlowS1_pes Φ θ q ∈ V_orb ∧ π_orb (spatialFlowS1_pes Φ θ q) = π_orb q)
    (hπ_decomp : ∀ q ∈ V_orb, ∃ θ : ℝ,
      π_orb q ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box ∧
      q = spatialFlowS1_pes Φ θ (q₀ + (π_orb q) 0 • v₁ + (π_orb q) 1 • v₂))
    {q_star : Vec3} (hq_star : q_star ∈ V_orb) :
    ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      spatialProj4 (Φ θ (spacetimePoint4 0 q_star)) ≠ q_star := by
  have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hW_sub_Ω : W ⊆ S.Ω₃ := hW_sub_Q.trans S.Q_sub_Ω₃
  -- Circularity is not needed for the derivative & invariance components if we pass a dummy or
  -- restrict directly; build `F(y) = (π_orb (spatialProj4 y)) 1` via `w = 0`!
  let F : Vec4 → ℝ := fun y => (π_orb (spatialProj4 y)) 1
  have hV_cyl_open : IsOpen (stationaryCylinder4 V_orb) := isOpen_stationaryCylinder4_e4 hV_open
  have hx_star_V : spacetimePoint4 0 q_star ∈ stationaryCylinder4 V_orb := by
    change spatialProj4 (spacetimePoint4 0 q_star) ∈ V_orb
    rw [spatialProj4_spacetimePoint4_e4]; exact hq_star
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (stationaryCylinder4 V_orb) :=
    (hπ_cd 1).comp contDiff_spatialProj4_e4.contDiffOn fun _ hx => hx
  have hF_diff : DifferentiableAt ℝ F (spacetimePoint4 0 q_star) :=
    ((hF_cd.contDiffAt (hV_cyl_open.mem_nhds hx_star_V)).of_le h1_le_top).differentiableAt
      one_ne_zero
  have hF_inv_all : ∀ θ t : ℝ, ∀ x ∈ stationaryCylinder4 V_orb,
      F (stationaryFlow4 t (Φ θ x)) = F x := by
    intro θ t x hx
    have hq_V : spatialProj4 x ∈ V_orb := hx
    have hx0_W : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 W := by
      change spatialProj4 (spacetimePoint4 0 (spatialProj4 x)) ∈ W
      rw [spatialProj4_spacetimePoint4_e4]; exact hV_sub_W hq_V
    have hx_st : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x]
      rw [stationaryFlow4_spacetimePoint4_e4, zero_add]
    have hΦ_st : Φ θ x = stationaryFlow4 (x 0) (Φ θ (spacetimePoint4 0 (spatialProj4 x))) := by
      conv_lhs => rw [hx_st]; exact hFlow.flow_stationary θ (x 0) _ hx0_W
    have hsp : spatialProj4 (stationaryFlow4 t (Φ θ x)) = spatialFlowS1_pes Φ θ (spatialProj4 x) := by
      rw [hΦ_st]
      conv_lhs =>
        rw [← spacetimePoint4_spatialProj4_e4 (Φ θ (spacetimePoint4 0 (spatialProj4 x))),
          stationaryFlow4_spacetimePoint4_e4, stationaryFlow4_spacetimePoint4_e4,
          spatialProj4_spacetimePoint4_e4]
      rfl
    dsimp only [F]
    rw [hsp, (hπ_inv (spatialProj4 x) hq_V θ).2]
  have hF_T : pderiv4 0 F (spacetimePoint4 0 q_star) = 0 := by
    have hcurve : HasDerivAt (fun t : ℝ => stationaryFlow4 t (spacetimePoint4 0 q_star))
        (basisVec4 0) 0 := by
      rw [vec4_hasDerivAt_iff_coords]
      exact S.horizon_data.flow_generator _ (hW_sub_Ω (hV_sub_W hx_star_V))
    have hx0 : stationaryFlow4 0 (spacetimePoint4 0 q_star) = spacetimePoint4 0 q_star :=
      S.horizon_data.flow_zero _ (hW_sub_Ω (hV_sub_W hx_star_V))
    have hat : HasFDerivAt F (fderiv ℝ F (spacetimePoint4 0 q_star))
        (stationaryFlow4 0 (spacetimePoint4 0 q_star)) := by
      rw [hx0]; exact hF_diff.hasFDerivAt
    have hc := hat.comp_hasDerivAt 0 hcurve
    have hconst : (F ∘ fun t : ℝ => stationaryFlow4 t (spacetimePoint4 0 q_star)) =
        fun _ => F (spacetimePoint4 0 q_star) := by
      funext t; dsimp only [Function.comp]
      have h := hF_inv_all 0 t (spacetimePoint4 0 q_star) hx_star_V
      rwa [hFlow.flow_zero _ (hV_sub_W hx_star_V)] at h
    rw [hconst] at hc
    exact hc.unique (hasDerivAt_const 0 _)
  have hF_Z : dirDeriv4 F (spacetimePoint4 0 q_star) (Z (spacetimePoint4 0 q_star)) = 0 := by
    have hcurve := hasDerivAt_statPeriodicFlow4 hFlow (hV_sub_W hx_star_V) 0
    have hx0 : Φ 0 (spacetimePoint4 0 q_star) = spacetimePoint4 0 q_star :=
      hFlow.flow_zero _ (hV_sub_W hx_star_V)
    have hat : HasFDerivAt F (fderiv ℝ F (spacetimePoint4 0 q_star))
        (Φ 0 (spacetimePoint4 0 q_star)) := by
      rw [hx0]; exact hF_diff.hasFDerivAt
    have hc := hat.comp_hasDerivAt 0 hcurve
    rw [hx0, ← dirDeriv4_eq_fderiv_apply (Z (spacetimePoint4 0 q_star))] at hc
    have hconst : (F ∘ fun θ : ℝ => Φ θ (spacetimePoint4 0 q_star)) =
        fun _ => F (spacetimePoint4 0 q_star) := by
      funext θ; dsimp only [Function.comp]
      have h := hF_inv_all θ 0 (spacetimePoint4 0 q_star) hx_star_V
      rwa [S.horizon_data.flow_zero _ (hW_sub_Ω (hFlow.flow_maps θ (hV_sub_W hx_star_V)))] at h
    rw [hconst] at hc
    exact hc.unique (hasDerivAt_const 0 _)
  have hF_grad : ∃ i : Fin 3, pderiv4 i.succ F (spacetimePoint4 0 q_star) ≠ 0 := by
    obtain ⟨θ₀, hp_ball, hq_eq⟩ := hπ_decomp q_star hq_star
    let y₀ : ℝ := (π_orb q_star) 0
    let s₀ : ℝ := (π_orb q_star) 1
    have hp₀_mem : (![y₀, s₀] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈
        Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box := by
      have hp_eta : (![y₀, s₀] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) =
          π_orb q_star := by ext A; fin_cases A <;> rfl
      rwa [hp_eta]
    obtain ⟨hφ_cd, _, _, _, _, _, _, _⟩ := periodic_spatial_flow_action_pes hW_open hFlow
    let c_p : ℝ → TruthMines.DegenerateErgoregionKillingExtension.Vec2 := fun τ => ![y₀, s₀ - τ]
    have hcp_cont : Continuous c_p :=
      continuous_pi fun A => by
        fin_cases A
        · exact continuous_const
        · exact continuous_const.sub continuous_id
    have hcp_0 : c_p 0 = ![y₀, s₀] := by
      ext A; fin_cases A
      · rfl
      · dsimp only [c_p]; simp only [sub_zero]
    have hev_B₂ : ∀ᶠ τ : ℝ in 𝓝 0, c_p τ ∈
        Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box :=
      hcp_cont.continuousAt.preimage_mem_nhds
        (by rw [hcp_0]; exact Metric.isOpen_ball.mem_nhds hp₀_mem)
    let σ_τ : ℝ → Vec3 := fun τ => q₀ + y₀ • v₁ + (s₀ - τ) • v₂
    have hσ_cd_τ : ContDiff ℝ (⊤ : ℕ∞) σ_τ :=
      contDiff_const.add ((contDiff_const.sub contDiff_id).smul contDiff_const)
    have hσ_0_W : σ_τ 0 ∈ W := by
      have : σ_τ 0 = q₀ + (![y₀, s₀] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 0 • v₁ +
          (![y₀, s₀] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 1 • v₂ := by
        dsimp only [σ_τ]; simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [this]; exact hσ_in_W _ hp₀_mem
    let γ₃ : ℝ → Vec3 := fun τ => spatialFlowS1_pes Φ θ₀ (σ_τ τ)
    have hγ₃_d : DifferentiableAt ℝ γ₃ 0 := by
      have hφ_θ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (spatialFlowS1_pes Φ θ₀) W :=
        hφ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun q hq => ⟨Set.mem_univ θ₀, hq⟩
      exact (((hφ_θ_cd.contDiffAt (hW_open.mem_nhds hσ_0_W)).of_le h1_le_top).differentiableAt
        one_ne_zero).comp 0 ((hσ_cd_τ.of_le h1_le_top).differentiable one_ne_zero 0)
    let v_neg := flowboxNegSVec_pes Φ q₀ v₁ v₂ θ₀ y₀ s₀
    have hγ₃_hd : HasDerivAt γ₃ v_neg 0 := hγ₃_d.hasDerivAt
    let emb0 : Vec3 →L[ℝ] Vec4 :=
      toLeg4.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          (Fin.cases (0 : Vec3 →L[ℝ] ℝ) fun i : Fin 3 =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
              toLeg3.toContinuousLinearMap))
    have hemb0_apply : ∀ q : Vec3, emb0 q = spacetimePoint4 0 q := by
      intro q; ext μ; cases μ using Fin.cases <;> rfl
    have hγ₄_hd : HasDerivAt (fun τ => spacetimePoint4 0 (γ₃ τ)) (spacetimePoint4 0 v_neg) 0 := by
      have hc := emb0.hasFDerivAt.comp_hasDerivAt 0 hγ₃_hd
      have hfn : emb0 ∘ γ₃ = fun τ => spacetimePoint4 0 (γ₃ τ) :=
        funext fun τ => hemb0_apply (γ₃ τ)
      rwa [hfn, hemb0_apply] at hc
    have hγ₃_0 : γ₃ 0 = q_star := by
      dsimp only [γ₃, σ_τ, y₀, s₀]; rw [sub_zero]; exact hq_eq.symm
    have hat : HasFDerivAt F (fderiv ℝ F (spacetimePoint4 0 q_star))
        (spacetimePoint4 0 (γ₃ 0)) := by
      rw [hγ₃_0]; exact hF_diff.hasFDerivAt
    have hcomp := hat.comp_hasDerivAt 0 hγ₄_hd
    rw [← dirDeriv4_eq_fderiv_apply (spacetimePoint4 0 v_neg)] at hcomp
    have hev_val : ((F ∘ fun τ => spacetimePoint4 0 (γ₃ τ)) : ℝ → ℝ) =ᶠ[𝓝 0]
        fun τ => s₀ - τ := by
      filter_upwards [hev_B₂] with τ hτ
      dsimp only [Function.comp, F]
      rw [spatialProj4_spacetimePoint4_e4]
      have hγ_eq : γ₃ τ = spatialFlowS1_pes Φ θ₀ (q₀ + (c_p τ) 0 • v₁ + (c_p τ) 1 • v₂) := rfl
      rw [hγ_eq, (hπ_eval θ₀ (c_p τ) hτ).2]
      rfl
    have hlin_hd : HasDerivAt (fun τ : ℝ => s₀ - τ) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) s₀).fun_sub (hasDerivAt_id' (0 : ℝ))).congr_deriv (by ring)
    have hdir_neg1 : dirDeriv4 F (spacetimePoint4 0 q_star) (spacetimePoint4 0 v_neg) = -1 :=
      hcomp.unique (hlin_hd.congr_of_eventuallyEq hev_val)
    by_contra hall; push Not at hall
    unfold dirDeriv4 at hdir_neg1
    rw [Fin.sum_univ_succ, spacetimePoint4_zero_coord_e4, zero_mul, zero_add] at hdir_neg1
    simp only [hall, mul_zero, Finset.sum_const_zero] at hdir_neg1
    linarith
  exact periodic_flow_free_of_invariant_grad_pes S C h_axis_H
    hWinv_open hWinv_ne hWinv_col hWinv_W hWinv_maps
    hW_open hW_conn hW_sub_Q hFlow hag_inv (hV_sub_W hq_star)
    (hX_pos_V q_star hq_star) (hOrb_pos_V q_star hq_star) hF_diff hF_T hF_Z
    (fun θ t => Filter.eventually_of_mem (hV_cyl_open.mem_nhds hx_star_V) (hF_inv_all θ t))
    hF_grad


/-- **Free `S¹`-Orbits Across the Boosted GNC Subshell `W_big` and the Ernst Convex Band**:
on any connected open `(Z, Φ)`-invariant exterior domain `W ⊆ S.Q` containing `W_big` and agreeing
with `C.Z_col` on `W2_s1 ∩ W` (`0 < W[T, Z]` on `W ∩ {0 ≤ X₃}`), every ergoregion point
`q₀ ∈ W ∩ {0 < X₃}` lying either in `W_big` or in `(W \ W2_s1) ∩ {X₃ ≤ δ_gram}` has a free
`S¹`-orbit. -/
lemma free_orbits_on_gnc_subshell_and_ernst_band_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4)
    (G : SynchronizedConvexGncCollar4 S C)
    {Y₃ : Vec3 → ℝ}
    {r_top : ℝ} (hr_top : r_top ∈ Ioo (0 : ℝ) G.r_shell)
    {δ_gram : ℝ}
    (hband_grad : ∀ q ∈ S.Q \
        {q' ∈ G.W_shell | |G.ρ_ext (spacetimePoint4 0 q')| < r_top / 8},
      |killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)| ≤ δ_gram →
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
        ∃ i : Fin 3,
          a * pderiv4 i.succ (killingNorm4 stationaryVec4 S.g) (spacetimePoint4 0 q) +
            b * pderiv4 i.succ (fun z => Y₃ (spatialProj4 z)) (spacetimePoint4 0 q) ≠ 0)
    {W : Set Vec3} (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_sub_Q : W ⊆ S.Q)
    (hW_big_sub :
      {q ∈ G.W_shell |
        0 < G.ρ_ext (spacetimePoint4 0 q) ∧ G.ρ_ext (spacetimePoint4 0 q) < r_top / 2} ⊆ W)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
    (hag : ∀ x ∈ stationaryCylinder4
        ({q ∈ G.W_shell | |G.ρ_ext (spacetimePoint4 0 q)| < r_top / 8} ∩ W),
      Z x = C.Z_col x)
    (hOrb : ∀ q ∈ W,
      0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) →
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
    {q₀ : Vec3} (hq₀_W : q₀ ∈ W)
    (hX_pos : 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀))
    (h_loc :
      q₀ ∈ {q ∈ G.W_shell |
        0 < G.ρ_ext (spacetimePoint4 0 q) ∧ G.ρ_ext (spacetimePoint4 0 q) < r_top / 2} ∨
      (q₀ ∉ {q' ∈ G.W_shell | |G.ρ_ext (spacetimePoint4 0 q')| < r_top / 8} ∧
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) ≤ δ_gram)) :
    ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      spatialProj4 (Φ θ (spacetimePoint4 0 q₀)) ≠ q₀ := by
  have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let r_s1 : ℝ := r_top / 8
  let r_big : ℝ := r_top / 2
  have hr_s1 : r_s1 ∈ Ioo (0 : ℝ) G.r_shell :=
    ⟨by dsimp only [r_s1]; linarith [hr_top.1], by dsimp only [r_s1]; linarith [hr_top.1, hr_top.2]⟩
  have hr_big : r_big ∈ Ioo (0 : ℝ) G.r_shell :=
    ⟨by dsimp only [r_big]; linarith [hr_top.1], by dsimp only [r_big]; linarith [hr_top.1, hr_top.2]⟩
  let W2_s1 : Set Vec3 := {q ∈ G.W_shell | |G.ρ_ext (spacetimePoint4 0 q)| < r_s1}
  let W_s1 : Set Vec3 :=
    {q ∈ G.W_shell | 0 < G.ρ_ext (spacetimePoint4 0 q) ∧ G.ρ_ext (spacetimePoint4 0 q) < r_s1}
  let W_big : Set Vec3 :=
    {q ∈ G.W_shell | 0 < G.ρ_ext (spacetimePoint4 0 q) ∧ G.ρ_ext (spacetimePoint4 0 q) < r_big}
  obtain ⟨hW_s1_open, _, hW_s1_sh, hW_s1_conn, _, hW_s1_inv, _⟩ :=
    synchronized_subshell_exterior_props_pes S C G hr_s1
  obtain ⟨hW_big_open, hW_big_Q, hW_big_sh, hW_big_conn, _, hW_big_inv, _⟩ :=
    synchronized_subshell_exterior_props_pes S C G hr_big
  have hW_s1_sub_big : W_s1 ⊆ W_big := fun q hq =>
    ⟨hq.1, hq.2.1, lt_trans hq.2.2 (by dsimp only [r_s1, r_big]; linarith [hr_top.1])⟩
  have hW_s1_sub_W : W_s1 ⊆ W := hW_s1_sub_big.trans hW_big_sub
  have hag_s1 : ∀ x ∈ stationaryCylinder4 W_s1, Z x = C.Z_col x := fun x hx =>
    hag x ⟨⟨hx.1, by rw [abs_of_pos hx.2.1]; exact hx.2.2⟩, hW_s1_sub_W hx⟩
  rcases h_loc with hq_big | ⟨hq_not_s1, hX_le⟩
  · -- Case 1: `q₀ ∈ W_big`, use `F := G.ρ_ext`
    obtain ⟨q₀_s1, hq₀_s1⟩ := hW_s1_conn.nonempty
    let x₀_s1 : Vec4 := spacetimePoint4 0 q₀_s1
    have hx₀_s1 : x₀_s1 ∈ stationaryCylinder4 W_s1 := hq₀_s1
    have hev_Z : Z =ᶠ[𝓝 x₀_s1] C.Z_col :=
      Filter.eventually_of_mem ((isOpen_stationaryCylinder4_e4 hW_s1_open).mem_nhds hx₀_s1) hag_s1
    have hcov_Z : ∀ a b : Fin 4,
        covDerivCovec4 S.g Z x₀_s1 a b = covDerivCovec4 S.g C.Z_col x₀_s1 a b := by
      intro a b
      have hlow : (fun z => covectorLower4 S.g Z z b) =ᶠ[𝓝 x₀_s1]
          (fun z => covectorLower4 S.g C.Z_col z b) := by
        filter_upwards [hev_Z] with z hz; unfold covectorLower4; rw [hz]
      unfold covDerivCovec4
      change fderiv ℝ (fun z => covectorLower4 S.g Z z b) x₀_s1 (basisVec4 a) - _ =
        fderiv ℝ (fun z => covectorLower4 S.g C.Z_col z b) x₀_s1 (basisVec4 a) - _
      rw [hlow.fderiv_eq]; congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      unfold covectorLower4; rw [hev_Z.self_of_nhds]
    have hZ_eq_big : ∀ x ∈ stationaryCylinder4 W_big, Z x = C.Z_col x :=
      killing_eq_on_connected_of_jet_eq_e4
        (isOpen_stationaryCylinder4_e4 hW_big_open)
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => S.Q_sub_Ω₃ (hW_big_Q hz))
        (fun z hz => S.horizon_data.vacuum.lorentzian z (S.Q_sub_Ω₃ (hW_big_Q hz)))
        (isConnected_stationaryCylinder4_e4 hW_big_conn).isPreconnected
        (hFlow.smooth_Z.mono fun _ hz => hW_big_sub hz)
        (fun z hz => hFlow.killing_Z z (hW_big_sub hz))
        (C.stationary_periodic_flow.smooth_Z.mono fun _ hz => G.W_shell_sub (hW_big_sh hz))
        (fun z hz => C.stationary_periodic_flow.killing_Z z (G.W_shell_sub (hW_big_sh hz)))
        (hW_s1_sub_big hx₀_s1) hev_Z.self_of_nhds hcov_Z
    have hΦ_eq_big : ∀ x ∈ stationaryCylinder4 W_big, ∀ θ : ℝ, Φ θ x = C.ΦZ_col θ x := by
      intro x hx θ
      let a : ℝ := min 0 θ
      let b : ℝ := max 0 θ
      exact ode_unique_on_Icc_normed
        (isOpen_stationaryCylinder4_e4 hW_open)
        (hFlow.smooth_Z.of_le h1_le_top)
        ⟨min_le_left 0 θ, le_max_left 0 θ⟩
        (fun u _ => hFlow.flow_maps u (hW_big_sub hx))
        (fun u _ => hW_big_sub (hW_big_inv u hx))
        (fun u _ => hasDerivAt_statPeriodicFlow4 hFlow (hW_big_sub hx) u)
        (fun u _ => by
          rw [hZ_eq_big _ (hW_big_inv u hx)]
          exact hasDerivAt_statPeriodicFlow4 C.stationary_periodic_flow
            (G.W_shell_sub (hW_big_sh hx)) u)
        (by rw [hFlow.flow_zero x (hW_big_sub hx),
                C.stationary_periodic_flow.flow_zero x (G.W_shell_sub (hW_big_sh hx))])
        θ ⟨min_le_right 0 θ, le_max_right 0 θ⟩
    have hx₀_big : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 W_big := by
      change spatialProj4 (spacetimePoint4 0 q₀) ∈ W_big
      rw [spatialProj4_spacetimePoint4_e4]; exact hq_big
    have hx₀_sh : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 G.W_shell := hW_big_sh hx₀_big
    have hρ_diff : DifferentiableAt ℝ G.ρ_ext (spacetimePoint4 0 q₀) :=
      ((G.ρ_ext_smooth.contDiffAt
        ((isOpen_stationaryCylinder4_e4 G.W_shell_open).mem_nhds hx₀_sh)).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hρ_inv : ∀ θ t : ℝ, ∀ x ∈ stationaryCylinder4 W_big,
        G.ρ_ext (stationaryFlow4 t (Φ θ x)) = G.ρ_ext x := by
      intro θ t x hx
      rw [hΦ_eq_big x hx θ,
        G.ρ_stationary t _ (hW_big_sh (hW_big_inv θ hx)),
        G.ρ_rot_invariant θ x (hW_big_sh hx)]
    have hρ_T : pderiv4 0 G.ρ_ext (spacetimePoint4 0 q₀) = 0 := by
      have hcurve : HasDerivAt (fun t : ℝ => stationaryFlow4 t (spacetimePoint4 0 q₀))
          (basisVec4 0) 0 := by
        rw [vec4_hasDerivAt_iff_coords]
        exact S.horizon_data.flow_generator _ (C.W_col_sub (G.W_shell_sub hx₀_sh))
      have hx0 := S.horizon_data.flow_zero (spacetimePoint4 0 q₀)
        (C.W_col_sub (G.W_shell_sub hx₀_sh))
      have hat : HasFDerivAt G.ρ_ext (fderiv ℝ G.ρ_ext (spacetimePoint4 0 q₀))
          (stationaryFlow4 0 (spacetimePoint4 0 q₀)) := by
        rw [hx0]; exact hρ_diff.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hcurve
      have hconst : (G.ρ_ext ∘ fun t : ℝ => stationaryFlow4 t (spacetimePoint4 0 q₀)) =
          fun _ => G.ρ_ext (spacetimePoint4 0 q₀) :=
        funext fun t => G.ρ_stationary t _ hx₀_sh
      rw [hconst] at hc
      exact hc.unique (hasDerivAt_const 0 _)
    have hρ_Z : dirDeriv4 G.ρ_ext (spacetimePoint4 0 q₀) (Z (spacetimePoint4 0 q₀)) = 0 := by
      have hcurve := hasDerivAt_statPeriodicFlow4 hFlow (hW_big_sub hx₀_big) 0
      have hx0 := hFlow.flow_zero _ (hW_big_sub hx₀_big)
      have hat : HasFDerivAt G.ρ_ext (fderiv ℝ G.ρ_ext (spacetimePoint4 0 q₀))
          (Φ 0 (spacetimePoint4 0 q₀)) := by
        rw [hx0]; exact hρ_diff.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hcurve
      rw [hx0, ← dirDeriv4_eq_fderiv_apply (Z (spacetimePoint4 0 q₀))] at hc
      have hconst : (G.ρ_ext ∘ fun θ : ℝ => Φ θ (spacetimePoint4 0 q₀)) =
          fun _ => G.ρ_ext (spacetimePoint4 0 q₀) := funext fun θ => by
        dsimp only [Function.comp]
        rw [hΦ_eq_big _ hx₀_big θ, G.ρ_rot_invariant θ _ hx₀_sh]
      rw [hconst] at hc
      exact hc.unique (hasDerivAt_const 0 _)
    exact periodic_flow_free_of_invariant_grad_pes S C G.axis_horizon_point
      hW_s1_open hW_s1_conn.nonempty (hW_s1_sh.trans G.W_shell_sub) hW_s1_sub_W hW_s1_inv
      hW_open hW_conn hW_sub_Q hFlow hag_s1 hq₀_W hX_pos (hOrb q₀ hq₀_W hX_pos.le)
      hρ_diff hρ_T hρ_Z
      (fun θ t => Filter.eventually_of_mem
        ((isOpen_stationaryCylinder4_e4 hW_big_open).mem_nhds hx₀_big) (hρ_inv θ t))
      (G.grad_ρ_spatial_ne_zero q₀ hq_big.1 hq_big.2.1)
  · -- Case 2: `q₀ ∈ (W \ W2_s1) ∩ {0 < X₃ ≤ δ_gram}`, use `F := killingNorm4 stationaryVec4 S.g`
    let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
    have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
      have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
      rw [hfn]; exact S.horizon_data.vacuum.smooth 0 0
    have hx₀_W : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 W := by
      change spatialProj4 (spacetimePoint4 0 q₀) ∈ W
      rw [spatialProj4_spacetimePoint4_e4]; exact hq₀_W
    have hx₀_Ω : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 S.Ω₃ :=
      S.Q_sub_Ω₃ (hW_sub_Q hx₀_W)
    have hX_diff : DifferentiableAt ℝ X (spacetimePoint4 0 q₀) :=
      ((hX_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx₀_Ω)).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hX_inv : ∀ θ t : ℝ, ∀ x ∈ stationaryCylinder4 W,
        X (stationaryFlow4 t (Φ θ x)) = X x := by
      intro θ t x hx
      have hx0_W : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 W := by
        change spatialProj4 (spacetimePoint4 0 (spatialProj4 x)) ∈ W
        rw [spatialProj4_spacetimePoint4_e4]; exact hx
      have hx_st : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x]
        rw [stationaryFlow4_spacetimePoint4_e4, zero_add]
      have hΦ_st : Φ θ x = stationaryFlow4 (x 0) (Φ θ (spacetimePoint4 0 (spatialProj4 x))) := by
        conv_lhs => rw [hx_st]; exact hFlow.flow_stationary θ (x 0) _ hx0_W
      obtain ⟨hq'_W, _, hX_orb_eq, _⟩ :=
        S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow hW_open hW_sub_Q hFlow hx0_W θ
      have hsp_lhs : spatialProj4 (stationaryFlow4 t (Φ θ x)) =
          spatialProj4 (Φ θ (spacetimePoint4 0 (spatialProj4 x))) := by
        rw [hΦ_st]
        conv_lhs =>
          rw [← spacetimePoint4_spatialProj4_e4 (Φ θ (spacetimePoint4 0 (spatialProj4 x))),
            stationaryFlow4_spacetimePoint4_e4, stationaryFlow4_spacetimePoint4_e4,
            spatialProj4_spacetimePoint4_e4]
      have hlhs : X (stationaryFlow4 t (Φ θ x)) =
          X (spacetimePoint4 0 (spatialProj4 (stationaryFlow4 t (Φ θ x)))) := by
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (stationaryFlow4 t (Φ θ x))]
        rw [hsp_lhs]
        exact S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ (hW_sub_Q hq'_W)) _
      have hrhs : X x = X (spacetimePoint4 0 (spatialProj4 x)) := by
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x]
        exact S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ (hW_sub_Q hx)) _
      rw [hlhs, hsp_lhs]
      exact hX_orb_eq.trans hrhs.symm
    have hX_T : pderiv4 0 X (spacetimePoint4 0 q₀) = 0 :=
      S.pderiv4_zero_killingNorm_stationary hx₀_Ω
    have hX_Z : dirDeriv4 X (spacetimePoint4 0 q₀) (Z (spacetimePoint4 0 q₀)) = 0 := by
      have hcurve := hasDerivAt_statPeriodicFlow4 hFlow hx₀_W 0
      have hx0 := hFlow.flow_zero _ hx₀_W
      have hat : HasFDerivAt X (fderiv ℝ X (spacetimePoint4 0 q₀))
          (Φ 0 (spacetimePoint4 0 q₀)) := by
        rw [hx0]; exact hX_diff.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hcurve
      rw [hx0, ← dirDeriv4_eq_fderiv_apply (Z (spacetimePoint4 0 q₀))] at hc
      have hconst : (X ∘ fun θ : ℝ => Φ θ (spacetimePoint4 0 q₀)) =
          fun _ => X (spacetimePoint4 0 q₀) := funext fun θ => by
        dsimp only [Function.comp]
        have h := hX_inv θ 0 (spacetimePoint4 0 q₀) hx₀_W
        rwa [S.horizon_data.flow_zero _ (S.Q_sub_Ω₃ (hW_sub_Q (hFlow.flow_maps θ hx₀_W)))] at h
      rw [hconst] at hc
      exact hc.unique (hasDerivAt_const 0 _)
    have hX_grad : ∃ i : Fin 3, pderiv4 i.succ X (spacetimePoint4 0 q₀) ≠ 0 := by
      obtain ⟨i, hi⟩ := hband_grad q₀ ⟨hW_sub_Q hq₀_W, hq_not_s1⟩
        (by rw [abs_of_pos hX_pos]; exact hX_le) 1 0 (Or.inl one_ne_zero)
      rw [one_mul, zero_mul, add_zero] at hi
      exact ⟨i, hi⟩
    exact periodic_flow_free_of_invariant_grad_pes S C G.axis_horizon_point
      hW_s1_open hW_s1_conn.nonempty (hW_s1_sh.trans G.W_shell_sub) hW_s1_sub_W hW_s1_inv
      hW_open hW_conn hW_sub_Q hFlow hag_s1 hq₀_W hX_pos (hOrb q₀ hq₀_W hX_pos.le)
      hX_diff hX_T hX_Z
      (fun θ t => Filter.eventually_of_mem
        ((isOpen_stationaryCylinder4_e4 hW_open).mem_nhds hx₀_W) (hX_inv θ t))
      hX_grad


/-- Joint continuity of `(p, m) ↦ optGraphGeodRHS q (p 0) (p 1) m` across `U₂ ×ˢ Set.univ` for any
smooth pointwise-invertible `2D` Riemannian optical metric `q` on an open set `U₂ ⊆ ℝ²`. -/
lemma continuousOn_optGraphGeodRHS_pes
    {q : TruthMines.DegenerateErgoregionKillingExtension.Sym2Field2}
    {U₂ : Set TruthMines.DegenerateErgoregionKillingExtension.Vec2}
    (hU₂_open : IsOpen U₂)
    (hq_cd : ∀ A B : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q p A B) U₂)
    (hq_det : ∀ p ∈ U₂, IsUnit (q p).det) :
    ContinuousOn
      (fun pm : TruthMines.DegenerateErgoregionKillingExtension.Vec2 × ℝ =>
        TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS q (pm.1 0) (pm.1 1) pm.2)
      (U₂ ×ˢ Set.univ) := by
  have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hdet_cont : ContinuousOn (fun p => (q p).det) U₂ := by
    have hfn : (fun p => (q p).det) = fun p => q p 0 0 * q p 1 1 - q p 0 1 * q p 1 0 :=
      funext fun p => Matrix.det_fin_two (q p)
    rw [hfn]
    exact (((hq_cd 0 0).continuousOn).mul ((hq_cd 1 1).continuousOn)).sub
      (((hq_cd 0 1).continuousOn).mul ((hq_cd 1 0).continuousOn))
  have hinv_cont : ∀ c d : Fin 2, ContinuousOn (fun p => (q p)⁻¹ c d) U₂ := by
    intro c d
    have hadj_cont : ContinuousOn (fun p => (q p).adjugate c d) U₂ := by
      have hfn : (fun p => (q p).adjugate c d) = fun p =>
          (!![q p 1 1, -(q p 0 1); -(q p 1 0), q p 0 0] : Matrix (Fin 2) (Fin 2) ℝ) c d :=
        funext fun p => by rw [Matrix.adjugate_fin_two]
      rw [hfn]
      fin_cases c <;> fin_cases d
      · exact (hq_cd 1 1).continuousOn
      · exact (hq_cd 0 1).continuousOn.neg
      · exact (hq_cd 1 0).continuousOn.neg
      · exact (hq_cd 0 0).continuousOn
    refine ((hdet_cont.inv₀ fun p hp => isUnit_iff_ne_zero.mp (hq_det p hp)).mul
      hadj_cont).congr fun p _ => ?_
    rw [Matrix.inv_def]
    change (Ring.inverse (q p).det • (q p).adjugate) c d = ((q p).det)⁻¹ * (q p).adjugate c d
    rw [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hpd_cont : ∀ a b d : Fin 2,
      ContinuousOn
        (fun p => TruthMines.DegenerateErgoregionKillingExtension.pderiv2 a (fun w => q w b d) p)
        U₂ := by
    intro a b d
    have hpd_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => TruthMines.DegenerateErgoregionKillingExtension.pderiv2 a (fun w => q w b d) p)
        U₂ := by
      intro p hp
      have hca := (hq_cd b d).contDiffAt (hU₂_open.mem_nhds hp)
      let ev : (TruthMines.DegenerateErgoregionKillingExtension.Vec2 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (TruthMines.DegenerateErgoregionKillingExtension.basisVec2 a)
      exact (ev.contDiff.contDiffAt.comp p
        (hca.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).contDiffWithinAt
    exact hpd_cd.continuousOn
  have hchr_cont : ∀ c a b : Fin 2,
      ContinuousOn
        (fun p => TruthMines.DegenerateErgoregionKillingExtension.christoffel2 q p c a b) U₂ := by
    intro c a b
    unfold TruthMines.DegenerateErgoregionKillingExtension.christoffel2
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun d _ =>
      (hinv_cont c d).mul (((hpd_cont a b d).add (hpd_cont b a d)).sub (hpd_cont d a b)))
  have hchr_fst : ∀ c a b : Fin 2,
      ContinuousOn
        (fun pm : TruthMines.DegenerateErgoregionKillingExtension.Vec2 × ℝ =>
          TruthMines.DegenerateErgoregionKillingExtension.christoffel2 q pm.1 c a b)
        (U₂ ×ˢ Set.univ) :=
    fun c a b => (hchr_cont c a b).comp continuous_fst.continuousOn fun _ hpm => hpm.1
  have hm_cont : ContinuousOn
      (fun pm : TruthMines.DegenerateErgoregionKillingExtension.Vec2 × ℝ => pm.2)
      (U₂ ×ˢ Set.univ) := continuous_snd.continuousOn
  have hfn_rhs :
      (fun pm : TruthMines.DegenerateErgoregionKillingExtension.Vec2 × ℝ =>
        TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS q (pm.1 0) (pm.1 1) pm.2) =
      fun pm =>
        (-TruthMines.DegenerateErgoregionKillingExtension.christoffel2 q pm.1 1 0 0) +
        (TruthMines.DegenerateErgoregionKillingExtension.christoffel2 q pm.1 0 0 0 -
          2 * TruthMines.DegenerateErgoregionKillingExtension.christoffel2 q pm.1 1 0 1) * pm.2 +
        (2 * TruthMines.DegenerateErgoregionKillingExtension.christoffel2 q pm.1 0 0 1 -
          TruthMines.DegenerateErgoregionKillingExtension.christoffel2 q pm.1 1 1 1) * pm.2 ^ 2 +
        TruthMines.DegenerateErgoregionKillingExtension.christoffel2 q pm.1 0 1 1 * pm.2 ^ 3 := by
    funext pm
    unfold TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS
    have hp_eta : (![pm.1 0, pm.1 1] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) =
        pm.1 := by ext A; fin_cases A <;> rfl
    simp only [hp_eta]
  rw [hfn_rhs]
  exact ((((hchr_fst 1 0 0).neg).add
      (((hchr_fst 0 0 0).sub (continuousOn_const.mul (hchr_fst 1 0 1))).mul hm_cont)).add
    (((continuousOn_const.mul (hchr_fst 0 0 1)).sub (hchr_fst 1 1 1)).mul (hm_cont.pow 2))).add
    ((hchr_fst 0 1 1).mul (hm_cont.pow 3))

private lemma deriv_and_deriv2_quadratic_pes (c₀ m₀ A : ℝ) :
    let w : ℝ → ℝ := fun y => c₀ + m₀ * y + A * y ^ 2
    ContDiff ℝ (⊤ : ℕ∞) w ∧
    (∀ y : ℝ, HasDerivAt w (m₀ + 2 * A * y) y) ∧
    deriv w = (fun y => m₀ + 2 * A * y) ∧
    (∀ y : ℝ, deriv (deriv w) y = 2 * A) := by
  intro w
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_id.pow 2))
  have hw_hd : ∀ y : ℝ, HasDerivAt w (m₀ + 2 * A * y) y := fun y =>
    (((hasDerivAt_const y c₀).fun_add ((hasDerivAt_id' y).const_mul m₀)).fun_add
      (((hasDerivAt_id' y).pow 2).const_mul A)).congr_deriv (by ring)
  have hdw : deriv w = fun y => m₀ + 2 * A * y := funext fun y => (hw_hd y).deriv
  have hddw : ∀ y : ℝ, deriv (deriv w) y = 2 * A := fun y => by
    rw [hdw]
    exact (((hasDerivAt_const y m₀).fun_add
      ((hasDerivAt_id' y).const_mul (2 * A))).congr_deriv (by ring)).deriv
  exact ⟨hw_cd, hw_hd, hdw, hddw⟩

/-- **Smooth Strictly `q_opt`-Convex Arc Outward Bump (`optical_flowbox_smooth_arc_bump_pes`)**:
given a smooth graph `w_old : ℝ → ℝ` with `w_old 0 = 0`, `deriv w_old 0 = 0`, and
`optGraphGeodRHS q 0 0 0 < deriv (deriv w_old) 0` (regardless of the sign of
`optGraphGeodRHS q 0 0 0`!), there exist `r₁ ∈ (0, r_box)` and a smooth quadratic bump
`w_bump : ℝ → ℝ` pushing `(0, 0)` strictly outward (`0 < w_bump 0`), tucking strictly inside
`{s < w_old y}` at `y = ±r₁` (`w_bump (±r₁) < w_old (±r₁)`), remaining inside `Metric.ball 0 r_box`
on `[-r₁, r₁]`, and satisfying strict `q`-geodesic convexity
`optGraphGeodRHS q y (w_bump y) (deriv w_bump y) < deriv (deriv w_bump) y` across `[-r₁, r₁]`. -/
lemma optical_flowbox_smooth_arc_bump_pes
    {q : TruthMines.DegenerateErgoregionKillingExtension.Sym2Field2}
    {r_box : ℝ} (hr_box : 0 < r_box)
    (hq_cd : ∀ A B : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q p A B)
      (Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box))
    (hq_det : ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      IsUnit (q p).det)
    {w_old : ℝ → ℝ} (hw_old_cd : ContDiff ℝ (⊤ : ℕ∞) w_old)
    (hw_old_0 : w_old 0 = 0) (hdw_old_0 : deriv w_old 0 = 0)
    (hconv_0 : TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS q 0 0 0 <
      deriv (deriv w_old) 0) :
    ∃ (r₁ : ℝ) (w_bump : ℝ → ℝ),
      0 < r₁ ∧ r₁ < r_box ∧
      ContDiff ℝ (⊤ : ℕ∞) w_bump ∧
      0 < w_bump 0 ∧
      w_bump r₁ < w_old r₁ ∧
      w_bump (-r₁) < w_old (-r₁) ∧
      (∀ y ∈ Icc (-r₁) r₁,
        (![y, w_bump y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈
          Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box ∧
        TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS
            q y (w_bump y) (deriv w_bump y) <
          deriv (deriv w_bump) y) := by
  have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let B₂ := Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box
  let R₀ : ℝ := TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS q 0 0 0
  let A_mid : ℝ := (R₀ + deriv (deriv w_old) 0) / 4
  have h2A_gt : R₀ < 2 * A_mid := by dsimp only [A_mid]; linarith
  have h2A_lt : 2 * A_mid < deriv (deriv w_old) 0 := by dsimp only [A_mid]; linarith
  -- Neighborhood of `((0, 0), 0)` in `B₂ × ℝ` where `optGraphGeodRHS < 2 * A_mid`
  have hcont_rhs := continuousOn_optGraphGeodRHS_pes Metric.isOpen_ball hq_cd hq_det
  have h0_B₂ : (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ :=
    Metric.mem_ball_self hr_box
  have hca_rhs : ContinuousAt
      (fun pm : TruthMines.DegenerateErgoregionKillingExtension.Vec2 × ℝ =>
        TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS q (pm.1 0) (pm.1 1) pm.2)
      (0, 0) :=
    hcont_rhs.continuousAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨h0_B₂, trivial⟩)
  have hlt_at_0 :
      TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS q
        ((0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 0)
        ((0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 1) 0 < 2 * A_mid := h2A_gt
  obtain ⟨δ_rhs, hδ_rhs_pos, hball_rhs⟩ :=
    Metric.eventually_nhds_iff.mp (hca_rhs.eventually (gt_mem_nhds hlt_at_0))
  -- Second-derivative positivity of `w_old y - A_mid * y^2` near `0` on both `y > 0` and `y < 0`
  have hw_d : Differentiable ℝ w_old := (hw_old_cd.of_le h1_le_top).differentiable one_ne_zero
  have hdw_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv w_old) := by
    have hfn : deriv w_old = fun y => fderiv ℝ w_old y 1 := rfl
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (hw_old_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hdw_d : Differentiable ℝ (deriv w_old) :=
    (hdw_cd.of_le h1_le_top).differentiable one_ne_zero
  obtain ⟨_, hq0_hd, _, _⟩ := deriv_and_deriv2_quadratic_pes 0 0 A_mid
  have hAt2_hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => A_mid * s ^ 2) (2 * A_mid * t) t := by
    intro t
    have h := (hq0_hd t).congr_deriv (zero_add _)
    simpa only [zero_mul, zero_add] using h
  let g_pos : ℝ → ℝ := fun t => A_mid * t ^ 2 - w_old t
  let g'_pos : ℝ → ℝ := fun t => 2 * A_mid * t - deriv w_old t
  have hgp_ev := neg_near_zero_of_hasDerivAt_zero_and_neg_second_pes zero_lt_one
    (show g_pos 0 = 0 by change A_mid * 0 ^ 2 - w_old 0 = 0; rw [hw_old_0]; ring)
    (show g'_pos 0 = 0 by change 2 * A_mid * 0 - deriv w_old 0 = 0; rw [hdw_old_0]; ring)
    (show 2 * A_mid - deriv (deriv w_old) 0 < 0 by linarith)
    (fun t _ => (hAt2_hd t).fun_sub (hw_d t).hasDerivAt)
    ((((hasDerivAt_id' (0 : ℝ)).const_mul (2 * A_mid)).fun_sub
      (hdw_d 0).hasDerivAt).congr_deriv (by ring))
  let g_neg : ℝ → ℝ := fun t => A_mid * t ^ 2 - w_old (-t)
  let g'_neg : ℝ → ℝ := fun t => 2 * A_mid * t + deriv w_old (-t)
  have hgn_ev := neg_near_zero_of_hasDerivAt_zero_and_neg_second_pes zero_lt_one
    (show g_neg 0 = 0 by change A_mid * 0 ^ 2 - w_old (-0) = 0; rw [neg_zero, hw_old_0]; ring)
    (show g'_neg 0 = 0 by change 2 * A_mid * 0 + deriv w_old (-0) = 0; rw [neg_zero, hdw_old_0]; ring)
    (show 2 * A_mid - deriv (deriv w_old) 0 < 0 by linarith)
    (fun t _ => by
      have hw_neg : HasDerivAt (fun s : ℝ => w_old (-s)) (-deriv w_old (-t)) t :=
        (HasDerivAt.comp t (hw_d (-t)).hasDerivAt (hasDerivAt_neg' t)).congr_deriv (by ring)
      exact ((hAt2_hd t).fun_sub hw_neg).congr_deriv (by ring))
    (by
      have hdw_neg : HasDerivAt (fun s : ℝ => deriv w_old (-s)) (-deriv (deriv w_old) 0) 0 := by
        have hc := HasDerivAt.comp (0 : ℝ) (hdw_d (-0)).hasDerivAt (hasDerivAt_neg' (0 : ℝ))
        rw [neg_zero] at hc
        exact hc.congr_deriv (by ring)
      exact (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * A_mid)).fun_add hdw_neg).congr_deriv (by ring))
  obtain ⟨δ_p, hδ_p_pos, hball_p⟩ := Metric.mem_nhdsWithin_iff.mp (hgp_ev.and hgn_ev)
  let δ_safe : ℝ := min (r_box / 2) (δ_rhs / 2)
  have hδ_safe_pos : 0 < δ_safe := lt_min (half_pos hr_box) (half_pos hδ_rhs_pos)
  let r₁ : ℝ :=
    min (δ_p / 2)
      (min (δ_safe / (2 * (|A_mid| + 1)))
           (Real.sqrt (δ_safe / (4 * (|A_mid| + 1)))))
  have hA1_pos : 0 < |A_mid| + 1 := by linarith [abs_nonneg A_mid]
  have hr₁_pos : 0 < r₁ :=
    lt_min (half_pos hδ_p_pos)
      (lt_min (div_pos hδ_safe_pos (by linarith))
              (Real.sqrt_pos.mpr (div_pos hδ_safe_pos (by linarith))))
  have hr₁_le_safe1 : r₁ ≤ δ_safe / (2 * (|A_mid| + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr₁_lt_safe : r₁ < δ_safe := by
    have h1 : 1 ≤ 2 * (|A_mid| + 1) := by linarith [abs_nonneg A_mid]
    calc r₁ ≤ δ_safe / (2 * (|A_mid| + 1)) := hr₁_le_safe1
      _ < δ_safe / 1 := div_lt_div_of_pos_left hδ_safe_pos zero_lt_one (by linarith [abs_nonneg A_mid])
      _ = δ_safe := div_one _
  have hr₁_lt_rbox : r₁ < r_box :=
    lt_of_lt_of_le hr₁_lt_safe ((min_le_left _ _).trans (half_lt_self hr_box).le)
  have hr₁_mem_p : r₁ ∈ Metric.ball (0 : ℝ) δ_p ∩ Ioi 0 := by
    refine ⟨?_, hr₁_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_p_pos)
  obtain ⟨hgp_lt, hgn_lt⟩ := hball_p hr₁_mem_p
  have hdiff_pos1 : 0 < w_old r₁ - A_mid * r₁ ^ 2 := by
    change A_mid * r₁ ^ 2 - w_old r₁ < 0 at hgp_lt; linarith
  have hdiff_pos2 : 0 < w_old (-r₁) - A_mid * (-r₁) ^ 2 := by
    change A_mid * r₁ ^ 2 - w_old (-r₁) < 0 at hgn_lt; nlinarith
  let ε : ℝ :=
    min (δ_safe / 4)
      ((1 / 2) * min (w_old r₁ - A_mid * r₁ ^ 2) (w_old (-r₁) - A_mid * (-r₁) ^ 2))
  have hε_pos : 0 < ε :=
    lt_min (div_pos hδ_safe_pos (by norm_num))
      (mul_pos (by norm_num) (lt_min hdiff_pos1 hdiff_pos2))
  let w_bump : ℝ → ℝ := fun y => ε + 0 * y + A_mid * y ^ 2
  obtain ⟨hwb_cd, _, hwb_d, hwb_dd⟩ := deriv_and_deriv2_quadratic_pes ε 0 A_mid
  refine ⟨r₁, w_bump, hr₁_pos, hr₁_lt_rbox, hwb_cd, ?_, ?_, ?_, ?_⟩
  · dsimp only [w_bump]; nlinarith [hε_pos]
  · have hε_le : ε ≤ (1 / 2) * (w_old r₁ - A_mid * r₁ ^ 2) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    dsimp only [w_bump]; linarith
  · have hε_le : ε ≤ (1 / 2) * (w_old (-r₁) - A_mid * (-r₁) ^ 2) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    dsimp only [w_bump]; linarith
  · intro y hy
    have hy_abs : |y| ≤ r₁ := abs_le.mpr hy
    have hy2_le : y ^ 2 ≤ r₁ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr₁_pos])
    have hr₁_sq_le : r₁ ^ 2 ≤ δ_safe / (4 * (|A_mid| + 1)) := by
      have hle_sqrt : r₁ ≤ Real.sqrt (δ_safe / (4 * (|A_mid| + 1))) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hsq := mul_self_le_mul_self hr₁_pos.le hle_sqrt
      rw [Real.mul_self_sqrt (div_nonneg hδ_safe_pos.le (by linarith))] at hsq
      nlinarith
    have hAy2_le : |A_mid * y ^ 2| ≤ δ_safe / 4 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
      have h1 : |A_mid| * y ^ 2 ≤ (|A_mid| + 1) * (δ_safe / (4 * (|A_mid| + 1))) := by
        calc |A_mid| * y ^ 2 ≤ (|A_mid| + 1) * r₁ ^ 2 :=
              mul_le_mul (by linarith) hy2_le (sq_nonneg y) (by linarith)
          _ ≤ (|A_mid| + 1) * (δ_safe / (4 * (|A_mid| + 1))) :=
              mul_le_mul_of_nonneg_left hr₁_sq_le (by linarith)
      have h2 : (|A_mid| + 1) * (δ_safe / (4 * (|A_mid| + 1))) = δ_safe / 4 := by
        field_simp [hA1_pos.ne']
      linarith
    have hwb_abs : |w_bump y| ≤ δ_safe / 2 := by
      have hε_le : ε ≤ δ_safe / 4 := min_le_left _ _
      have hwb_eq : w_bump y = ε + A_mid * y ^ 2 := by dsimp only [w_bump]; ring
      rw [hwb_eq]
      calc |ε + A_mid * y ^ 2| ≤ |ε| + |A_mid * y ^ 2| := abs_add_le _ _
        _ = ε + |A_mid * y ^ 2| := by rw [abs_of_pos hε_pos]
        _ ≤ δ_safe / 4 + δ_safe / 4 := add_le_add hε_le hAy2_le
        _ = δ_safe / 2 := by ring
    have hdwb_abs : |deriv w_bump y| ≤ δ_safe := by
      have hd_y : deriv w_bump y = 2 * A_mid * y := by
        have h := congr_fun hwb_d y
        change deriv w_bump y = 0 + 2 * A_mid * y at h
        linarith
      rw [hd_y, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : 2 * |A_mid| * |y| ≤ 2 * (|A_mid| + 1) * (δ_safe / (2 * (|A_mid| + 1))) := by
        calc 2 * |A_mid| * |y| ≤ 2 * (|A_mid| + 1) * r₁ :=
              mul_le_mul (by linarith) hy_abs (abs_nonneg y) (by linarith)
          _ ≤ 2 * (|A_mid| + 1) * (δ_safe / (2 * (|A_mid| + 1))) :=
              mul_le_mul_of_nonneg_left hr₁_le_safe1 (by linarith)
      have h2 : 2 * (|A_mid| + 1) * (δ_safe / (2 * (|A_mid| + 1))) = δ_safe := by
        field_simp [hA1_pos.ne']
      linarith
    have hp_dist : dist (![y, w_bump y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 0 <
        δ_safe := by
      rw [dist_zero_right, pi_norm_lt_iff hδ_safe_pos]
      intro A; fin_cases A
      · change |y| < δ_safe
        exact lt_of_le_of_lt hy_abs hr₁_lt_safe
      · change |w_bump y| < δ_safe
        exact lt_of_le_of_lt hwb_abs (half_lt_self hδ_safe_pos)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_lt_of_le hp_dist ((min_le_left _ _).trans (half_lt_self hr_box).le)
    · rw [hwb_dd y]
      have hpm_dist :
          dist ((![y, w_bump y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2),
                deriv w_bump y) (0, 0) < δ_rhs := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · exact lt_of_lt_of_le hp_dist ((min_le_right _ _).trans (half_lt_self hδ_rhs_pos).le)
        · rw [Real.dist_eq, sub_zero]
          exact lt_of_le_of_lt hdwb_abs
            (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_rhs_pos))
      have h := hball_rhs hpm_dist
      dsimp only at h
      have hc0 : (![y, w_bump y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 0 = y := rfl
      have hc1 : (![y, w_bump y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 1 =
          w_bump y := rfl
      rw [hc0, hc1] at h
      exact h


/-- **`Union`-Corner Tilted Parabolic Bridge (`optical_flowbox_union_corner_bridge_pes`)**:
at ANY two-face `union` (`max`) corner where `w₁ 0 = w₂ 0 = 0` and `deriv w₁ 0 < deriv w₂ 0`
(even inside a `k ≤ 0` photon-neck region where `optGraphGeodRHS ≥ 0`!), there exist
`r₁ ∈ (0, r_box)` and a smooth quadratic bridge `w_bridge : ℝ → ℝ` pushing the corner apex `(0, 0)`
strictly outward (`0 < w_bridge 0`), tucking strictly inside `{s < w₁ y}` at `y = -r₁` and strictly
inside `{s < w₂ y}` at `y = +r₁`, remaining inside `Metric.ball 0 r_box` on `[-r₁, r₁]`, and
satisfying `optGraphGeodRHS q y (w_bridge y) (deriv w_bridge y) < deriv (deriv w_bridge) y` across
`[-r₁, r₁]`. -/
lemma optical_flowbox_union_corner_bridge_pes
    {q : TruthMines.DegenerateErgoregionKillingExtension.Sym2Field2}
    {r_box : ℝ} (hr_box : 0 < r_box)
    (hq_cd : ∀ A B : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q p A B)
      (Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box))
    (hq_det : ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      IsUnit (q p).det)
    {w₁ w₂ : ℝ → ℝ} (hw₁_cd : ContDiff ℝ (⊤ : ℕ∞) w₁) (hw₂_cd : ContDiff ℝ (⊤ : ℕ∞) w₂)
    (hw₁_0 : w₁ 0 = 0) (hw₂_0 : w₂ 0 = 0)
    (hcorner : deriv w₁ 0 < deriv w₂ 0) :
    ∃ (r₁ : ℝ) (w_bridge : ℝ → ℝ),
      0 < r₁ ∧ r₁ < r_box ∧
      ContDiff ℝ (⊤ : ℕ∞) w_bridge ∧
      0 < w_bridge 0 ∧
      w_bridge (-r₁) < w₁ (-r₁) ∧
      w_bridge r₁ < w₂ r₁ ∧
      (∀ y ∈ Icc (-r₁) r₁,
        (![y, w_bridge y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈
          Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box ∧
        TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS
            q y (w_bridge y) (deriv w_bridge y) <
          deriv (deriv w_bridge) y) := by
  have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let B₂ := Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box
  let m_mid : ℝ := (deriv w₁ 0 + deriv w₂ 0) / 2
  let M : ℝ := (deriv w₂ 0 - deriv w₁ 0) / 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  let R₀ : ℝ := TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS q 0 0 m_mid
  let A : ℝ := max 1 ((R₀ + 2) / 2)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2A_gt : R₀ < 2 * A := by
    have hle : (R₀ + 2) / 2 ≤ A := le_max_right _ _
    linarith
  have hcont_rhs := continuousOn_optGraphGeodRHS_pes Metric.isOpen_ball hq_cd hq_det
  have h0_B₂ : (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ :=
    Metric.mem_ball_self hr_box
  have hca_rhs : ContinuousAt
      (fun pm : TruthMines.DegenerateErgoregionKillingExtension.Vec2 × ℝ =>
        TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS q (pm.1 0) (pm.1 1) pm.2)
      (0, m_mid) :=
    hcont_rhs.continuousAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨h0_B₂, trivial⟩)
  obtain ⟨δ_rhs, hδ_rhs_pos, hball_rhs⟩ :=
    Metric.eventually_nhds_iff.mp (hca_rhs.eventually (gt_mem_nhds h2A_gt))
  -- First-order slope bounds for `w₁` at `-r₁` and `w₂` at `+r₁`
  have hw₁_hd0 : HasDerivAt w₁ (deriv w₁ 0) 0 :=
    (((hw₁_cd.of_le h1_le_top).differentiable one_ne_zero) 0).hasDerivAt
  have hw₂_hd0 : HasDerivAt w₂ (deriv w₂ 0) 0 :=
    (((hw₂_cd.of_le h1_le_top).differentiable one_ne_zero) 0).hasDerivAt
  have hslope₁ : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ * (w₁ t - w₁ 0) < m_mid - 3 * M / 4 := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hw₁_hd0
    have hlt : deriv w₁ 0 < m_mid - 3 * M / 4 := by dsimp only [m_mid, M]; linarith
    filter_upwards [ht.eventually (gt_mem_nhds hlt)] with t ht'
    simpa only [slope_def_field, sub_zero, inv_mul_eq_div] using ht'
  have hslope₂ : ∀ᶠ t : ℝ in 𝓝[≠] 0, m_mid + 3 * M / 4 < t⁻¹ * (w₂ t - w₂ 0) := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hw₂_hd0
    have hgt : m_mid + 3 * M / 4 < deriv w₂ 0 := by dsimp only [m_mid, M]; linarith
    filter_upwards [ht.eventually (lt_mem_nhds hgt)] with t ht'
    simpa only [slope_def_field, sub_zero, inv_mul_eq_div] using ht'
  obtain ⟨δ_s, hδ_s_pos, hball_s⟩ := Metric.mem_nhdsWithin_iff.mp (hslope₁.and hslope₂)
  let δ_safe : ℝ := min (r_box / 2) (δ_rhs / 2)
  have hδ_safe_pos : 0 < δ_safe := lt_min (half_pos hr_box) (half_pos hδ_rhs_pos)
  let C_lin : ℝ := M + |m_mid| + 2 * A + 1
  have hClin_pos : 0 < C_lin := by
    dsimp only [C_lin]; linarith [hM_pos, abs_nonneg m_mid, hA_pos]
  let r₁ : ℝ := min 1 (min (δ_s / 2) (min (M / (4 * A)) (δ_safe / (2 * C_lin))))
  have hr₁_pos : 0 < r₁ :=
    lt_min zero_lt_one
      (lt_min (half_pos hδ_s_pos)
        (lt_min (div_pos hM_pos (by linarith))
                (div_pos hδ_safe_pos (by linarith))))
  have hr₁_le1 : r₁ ≤ 1 := min_le_left _ _
  have hr₁_le_MA : r₁ ≤ M / (4 * A) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁_le_safe : r₁ ≤ δ_safe / (2 * C_lin) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr₁_lt_safe : r₁ < δ_safe := by
    have h1 : 1 < 2 * C_lin := by dsimp only [C_lin]; linarith [hM_pos, abs_nonneg m_mid, hA_pos]
    calc r₁ ≤ δ_safe / (2 * C_lin) := hr₁_le_safe
      _ < δ_safe / 1 := div_lt_div_of_pos_left hδ_safe_pos zero_lt_one h1
      _ = δ_safe := div_one _
  have hr₁_lt_rbox : r₁ < r_box :=
    lt_of_lt_of_le hr₁_lt_safe ((min_le_left _ _).trans (half_lt_self hr_box).le)
  let c₀ : ℝ := (1 / 2) * M * r₁ - (1 / 4) * A * r₁ ^ 2
  let w_bridge : ℝ → ℝ := fun y => c₀ + m_mid * y + A * y ^ 2
  obtain ⟨hwb_cd, _, hwb_d, hwb_dd⟩ := deriv_and_deriv2_quadratic_pes c₀ m_mid A
  have hAr₁_le : A * r₁ ≤ M / 4 := by
    have h := mul_le_mul_of_nonneg_left hr₁_le_MA hA_pos.le
    have hsimp : A * (M / (4 * A)) = M / 4 := by field_simp [hA_pos.ne']
    linarith
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    nlinarith [hM_pos, hr₁_pos, hAr₁_le]
  refine ⟨r₁, w_bridge, hr₁_pos, hr₁_lt_rbox, hwb_cd, ?_, ?_, ?_, ?_⟩
  · dsimp only [w_bridge]; linarith [hc₀_pos]
  · -- `-r₁`: `w_bridge (-r₁) < w₁ (-r₁)`
    have hmem_neg : -r₁ ∈ Metric.ball (0 : ℝ) δ_s ∩ ({0} : Set ℝ)ᶜ := by
      refine ⟨?_, Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr hr₁_pos.ne')⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr₁_pos]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ_s_pos)
    have hsl₁ := (hball_s hmem_neg).1
    rw [hw₁_0, sub_zero] at hsl₁
    have hw₁_gt : (-m_mid + 3 * M / 4) * r₁ < w₁ (-r₁) := by
      have hmul := mul_lt_mul_of_neg_left hsl₁ (neg_lt_zero.mpr hr₁_pos)
      have hcancel : (-r₁) * ((-r₁)⁻¹ * w₁ (-r₁)) = w₁ (-r₁) := by
        rw [← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hr₁_pos.ne'), one_mul]
      rw [hcancel] at hmul
      linarith
    have hwb_neg_eq : w_bridge (-r₁) = (-m_mid + M / 2) * r₁ + (3 / 4) * (A * r₁) * r₁ := by
      dsimp only [w_bridge, c₀]; ring
    rw [hwb_neg_eq]
    nlinarith [hM_pos, hr₁_pos, hAr₁_le, hw₁_gt]
  · -- `+r₁`: `w_bridge r₁ < w₂ r₁`
    have hmem_pos : r₁ ∈ Metric.ball (0 : ℝ) δ_s ∩ ({0} : Set ℝ)ᶜ := by
      refine ⟨?_, Set.mem_compl_singleton_iff.mpr hr₁_pos.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ_s_pos)
    have hsl₂ := (hball_s hmem_pos).2
    rw [hw₂_0, sub_zero] at hsl₂
    have hw₂_gt : (m_mid + 3 * M / 4) * r₁ < w₂ r₁ := by
      have hmul := mul_lt_mul_of_pos_left hsl₂ hr₁_pos
      have hcancel : r₁ * (r₁⁻¹ * w₂ r₁) = w₂ r₁ := by
        rw [← mul_assoc, mul_inv_cancel₀ hr₁_pos.ne', one_mul]
      rw [hcancel] at hmul
      linarith
    have hwb_pos_eq : w_bridge r₁ = (m_mid + M / 2) * r₁ + (3 / 4) * (A * r₁) * r₁ := by
      dsimp only [w_bridge, c₀]; ring
    rw [hwb_pos_eq]
    nlinarith [hM_pos, hr₁_pos, hAr₁_le, hw₂_gt]
  · intro y hy
    have hy_abs : |y| ≤ r₁ := abs_le.mpr hy
    have hy2_le : y ^ 2 ≤ r₁ := by
      calc y ^ 2 ≤ r₁ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr₁_pos])
        _ = r₁ * r₁ := sq r₁
        _ ≤ r₁ * 1 := mul_le_mul_of_nonneg_left hr₁_le1 hr₁_pos.le
        _ = r₁ := mul_one r₁
    have hc₀_le : |c₀| ≤ (1 / 2) * M * r₁ := by
      rw [abs_of_pos hc₀_pos]; dsimp only [c₀]; nlinarith [hA_pos, sq_nonneg r₁]
    have hwb_abs : |w_bridge y| < δ_safe := by
      dsimp only [w_bridge]
      have h1 : |c₀ + m_mid * y + A * y ^ 2| ≤ |c₀| + |m_mid| * |y| + A * y ^ 2 := by
        calc |c₀ + m_mid * y + A * y ^ 2| ≤ |c₀ + m_mid * y| + |A * y ^ 2| := abs_add_le _ _
          _ ≤ |c₀| + |m_mid * y| + |A * y ^ 2| := by linarith [abs_add_le c₀ (m_mid * y)]
          _ = |c₀| + |m_mid| * |y| + A * y ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos hA_pos, abs_of_nonneg (sq_nonneg y)]
      have h2 : |c₀| + |m_mid| * |y| + A * y ^ 2 ≤ C_lin * r₁ := by
        dsimp only [C_lin]
        nlinarith [hc₀_le, hy_abs, hy2_le, abs_nonneg m_mid, hA_pos, hM_pos, hr₁_pos]
      have h3 : C_lin * r₁ ≤ δ_safe / 2 := by
        have hm := mul_le_mul_of_nonneg_left hr₁_le_safe hClin_pos.le
        have hs : C_lin * (δ_safe / (2 * C_lin)) = δ_safe / 2 := by
          field_simp [hClin_pos.ne']
        linarith
      exact lt_of_le_of_lt (h1.trans (h2.trans h3)) (half_lt_self hδ_safe_pos)
    have hdwb_sub : |deriv w_bridge y - m_mid| < δ_safe := by
      rw [hwb_d]
      have hsub : m_mid + 2 * A * y - m_mid = 2 * A * y := by ring
      rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hA_pos]
      have h2 : 2 * A * |y| ≤ C_lin * r₁ := by
        dsimp only [C_lin]
        nlinarith [hy_abs, abs_nonneg m_mid, hA_pos, hM_pos, hr₁_pos]
      have h3 : C_lin * r₁ ≤ δ_safe / 2 := by
        have hm := mul_le_mul_of_nonneg_left hr₁_le_safe hClin_pos.le
        have hs : C_lin * (δ_safe / (2 * C_lin)) = δ_safe / 2 := by
          field_simp [hClin_pos.ne']
        linarith
      exact lt_of_le_of_lt (h2.trans h3) (half_lt_self hδ_safe_pos)
    have hp_dist :
        dist (![y, w_bridge y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 0 <
          δ_safe := by
      rw [dist_zero_right, pi_norm_lt_iff hδ_safe_pos]
      intro B; fin_cases B
      · change |y| < δ_safe
        exact lt_of_le_of_lt hy_abs hr₁_lt_safe
      · change |w_bridge y| < δ_safe
        exact hwb_abs
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_lt_of_le hp_dist ((min_le_left _ _).trans (half_lt_self hr_box).le)
    · rw [hwb_dd y]
      have hpm_dist :
          dist ((![y, w_bridge y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2),
                deriv w_bridge y) (0, m_mid) < δ_rhs := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · exact lt_of_lt_of_le hp_dist ((min_le_right _ _).trans (half_lt_self hδ_rhs_pos).le)
        · rw [Real.dist_eq]
          exact lt_trans hdwb_sub
            (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_rhs_pos))
      have h := hball_rhs hpm_dist
      dsimp only at h
      have hc0 : (![y, w_bridge y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 0 = y :=
        rfl
      have hc1 : (![y, w_bridge y] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 1 =
          w_bridge y := rfl
      rw [hc0, hc1] at h
      exact h

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
