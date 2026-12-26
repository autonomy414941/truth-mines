module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.TimeSeparation
public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.QuasiHorizonExclusion

/-!
# Invariant Quasi-Horizon Exclusion and Periodic Ergoregion Orbit-Exit Bounds Without `NT`

Formalizes:
1. **Chruściel–Galloway Invariant Quasi-Horizon Exclusion** (`no_compact_invariant_quasi_horizon`,
   cf. `arXiv:1004.0513v1`, Theorem 2.5):
   rules out nonempty compact `T`-invariant null quasi-horizons `K₀ ⊆ S.Q` (`IsCompactInvariantQuasiHorizon3`)
   in the globally hyperbolic `O₂(r⁻¹)` asymptotically flat domain of outer communications
   `(E = ℝ × S.Q, S.g)` by compact flight-time minimization across `S²_R × S²_R × K₀`, local
   transverse null-geodesic junction contradiction across `ℝ × {ψ = 0}`, and contradiction with
   `no_sphere_flight_time_minimizing_null_geodesic`.
2. **Periodic Ergoregion Orbit-Exit & Spatial-Velocity Supremum Lower Bound**
   (`periodic_ergoregion_orbit_exit_and_sup_lower_bound`):
   proves that around every open-ergoregion point `p ∈ S.Q` (`0 < X(0, p)`), there exists a
   `(W, Z, Φ)`-independent radius `r_p > 0` such that every `2π`-periodic stationary Killing orbit
   with `W[T, Z] > 0` exits `ball p (2 r_p)` and—when starting in `ball p r_p`—attains spatial
   speed `‖spatialProj4 (Z(0, q))‖ > r_p / (2π)` along `[0, 2π]`, together with invariance of
   `X` and `W[T, Z]` along `Φ` (`orbitArea_and_killingNorm_along_stationaryPeriodicFlow`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter Finset Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

/-! ### 1. Coordinate-to-Core Geodesic Converse, Null-Cone Collinearity, and Chain Sign-Splitting -/

lemma quadForm4_lorentzGrad4_self {g : Sym2Field4} {ϑ : Vec4 → ℝ} {x : Vec4}
    (hlor : IsLorentzianMatrix4 (g x)) :
    quadForm4 (g x) (lorentzGrad4 g ϑ x) = gradNormSq4 g ϑ x := by
  rw [← bilinForm4_neg_lorentzGrad4_self hlor]
  unfold quadForm4 bilinForm4
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  change g x μ ν * lorentzGrad4 g ϑ x μ * lorentzGrad4 g ϑ x ν =
    g x μ ν * -(lorentzGrad4 g ϑ x μ) * -(lorentzGrad4 g ϑ x ν)
  ring

/-- Converse of `coreGeodesicOn_christoffel_ode4`: a smooth coordinate curve `β : J → E` solving
the `christoffel4` geodesic ODE lifts to an `IsGeodesicOn D βU J` on `OpenSpacetime4 E hE`. -/
lemma christoffel_ode_to_coreGeodesicOn4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : OpenSpacetime4 E hE → Type _)}
    (hmet : (coreLorentzianMetric4 hE hg_sm hg_lor).toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    {J : Set ℝ} (hJ : IsOpen J)
    {β : ℝ → Vec4} (hβ_sm : ContDiffOn ℝ (⊤ : ℕ∞) β J)
    {βU : ℝ → OpenSpacetime4 E hE} (hβU_val : ∀ s ∈ J, (βU s).1 = β s)
    (hβ_ode : ∀ s ∈ J, ∀ σ : Fin 4,
      HasDerivAt (fun u => deriv β u σ)
        (-∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (β s) σ α ν * deriv β s α * deriv β s ν) s) :
    IsGeodesicOn D βU J := by
  let U := OpenSpacetime4 E hE
  have hβU_at : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ βU t := by
    intro t ht
    have hev_val : (fun s => (βU s).1) =ᶠ[𝓝 t] β :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨J, hJ.mem_nhds ht, fun s hs => hβU_val s hs⟩
    have hcd_val : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (βU s).1) t :=
      (hβ_sm.contDiffAt (hJ.mem_nhds ht)).congr_of_eventuallyEq hev_val
    exact openSpacetime4_lift_smooth U hcd_val
  refine ⟨fun t ht => (hβU_at t ht).contMDiffWithinAt, ?_⟩
  intro d hd t ht hqd
  let c := chartAt Vec4 (βU t)
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U := IsManifold.chart_mem_maximalAtlas (βU t)
  have hpc : βU t ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
  have hev_val : (fun s => (βU s).1) =ᶠ[𝓝 t] β :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨J, hJ.mem_nhds ht, fun s hs => hβU_val s hs⟩
  have hvel_eq : chartVelocity c βU =ᶠ[𝓝 t] deriv β := by
    filter_upwards [hJ.mem_nhds ht, hev_val.deriv] with u hu hdu
    unfold chartVelocity
    rw [openSpacetime4_mvfderiv_chartAt_eq hE (βU t) (βU u)]
    exact (openSpacetime4_curveVelocity_eq_deriv U (hβU_at u hu)).trans hdu
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hsym_coord : ∀ σ : Fin 4,
      (-AtlasChart.connectionSymbol b c D (βU t) (deriv β t) (deriv β t)) σ =
        -∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (β t) σ α ν * deriv β t α * deriv β t ν := by
    intro σ
    change -(AtlasChart.connectionSymbol b c D (βU t) (deriv β t) (deriv β t) σ) = _
    rw [openSpacetime4_connectionSymbol_eq_christoffel4 hE hg_sm hg_lor hmet htor b (βU t)
      (deriv β t) (deriv β t) σ, hβU_val t ht]
  have hhd_raw : HasDerivAt (deriv β)
      (-AtlasChart.connectionSymbol b c D (βU t) (deriv β t) (deriv β t)) t := by
    rw [vec4_hasDerivAt_iff_coords]
    intro σ
    rw [hsym_coord σ]
    exact hβ_ode t ht σ
  have hhd_c : HasDerivAt (chartVelocity c βU)
      (-AtlasChart.connectionSymbol b c D (βU t)
        (chartVelocity c βU t) (chartVelocity c βU t)) t := by
    have hvt : chartVelocity c βU t = deriv β t := hvel_eq.self_of_nhds
    rw [hvt]
    exact hhd_raw.congr_of_eventuallyEq hvel_eq
  have hhd_d := chart_rate_transfer (b := b) c d hc hd D βU t (hβU_at t ht) hpc hqd hhd_c
  rwa [AtlasChart.connectionSymbol_apply b d hd D hqd] at hhd_d

/-- In a 4D Lorentzian inner product, any nonzero null vector orthogonal to a nonzero null vector
is a nonzero scalar multiple of it. -/
lemma null_collinear_of_orth_null4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    {N v : Vec4} (hN_ne : N ≠ 0) (hN_null : quadForm4 M N = 0)
    (hv_ne : v ≠ 0) (hv_null : quadForm4 M v = 0)
    (horth : bilinForm4 M N v = 0) :
    ∃ α : ℝ, α ≠ 0 ∧ v = α • N := by
  have hM_leg : TruthMines.DegenerateErgoregionKillingExtension.IsLorentzianMatrix4 M :=
    toLeg_isLorentzianMatrix4 hM
  have hN_leg_ne : toLeg4 N ≠ 0 := fun h0 => hN_ne (toLeg4.injective (h0.trans (map_zero toLeg4).symm))
  have hN_leg_null : TruthMines.DegenerateErgoregionKillingExtension.quadForm4 M (toLeg4 N) = 0 := by
    rwa [leg_quadForm4_eq]
  have horth_leg : TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 M (toLeg4 N) (toLeg4 v) = 0 := by
    rwa [leg_bilinForm4_eq]
  have hiff := TruthMines.DegenerateErgoregionKillingExtension.lorentzian_null_orth_nonneg_iff_collinear
    hM_leg hN_leg_ne hN_leg_null horth_leg
  obtain ⟨_, hzero_iff⟩ := hiff
  rw [leg_quadForm4_eq] at hzero_iff
  obtain ⟨α, hα_eq⟩ := hzero_iff.mp hv_null
  have hv_eq : v = α • N := by
    apply toLeg4.injective
    rw [map_smul]
    exact hα_eq
  refine ⟨α, ?_, hv_eq⟩
  intro hα0
  apply hv_ne
  rw [hv_eq, hα0, zero_smul]

/-- Split any `T.CausalChainWithin W_set a b` at a zero of a scalar `Φ : M → ℝ` continuous on
`W_set` and changing sign between `a` and `b` (`Φ a * Φ b ≤ 0`), preserving exact proper-time sum. -/
lemma causalChainWithin_split_at_sign_change
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation G}
    {W_set : Set M} {a b : M} (Q : T.CausalChainWithin W_set a b)
    {Φ : M → ℝ} (hΦ_cont : ContinuousOn Φ W_set) (hsign : Φ a * Φ b ≤ 0) :
    ∃ (w : M) (Q₁ : T.CausalChainWithin univ a w) (Q₂ : T.CausalChainWithin univ w b),
      w ∈ W_set ∧ Φ w = 0 ∧ Q₁.length + Q₂.length = Q.length := by
  induction Q with
  | nil ha =>
    have h0 : Φ a = 0 := by nlinarith [sq_nonneg (Φ a), hsign]
    exact ⟨a, .nil a (mem_univ a), .nil a (mem_univ a), ha, h0, by
      simp [TimeOrientation.CausalChainWithin.length]⟩
  | @snoc r q prev piece hpiece hmaps ih =>
    by_cases hsign_prev : Φ a * Φ r ≤ 0
    · obtain ⟨w, Q₁, Q₂', hw_W, hΦw, hlen⟩ := ih hsign_prev
      let Q₂ : T.CausalChainWithin univ w q :=
        .snoc Q₂' piece hpiece (fun _ _ => mem_univ _)
      refine ⟨w, Q₁, Q₂, hw_W, hΦw, ?_⟩
      simp only [Q₂, TimeOrientation.CausalChainWithin.length]
      linarith
    · push Not at hsign_prev
      have hr_ne : Φ r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsign_prev; exact lt_irrefl 0 hsign_prev
      have hzero_mem : (0 : ℝ) ∈ Set.uIcc (Φ r) (Φ q) := by
        rw [Set.uIcc]
        refine ⟨?_, ?_⟩
        · by_contra hgt; push Not at hgt
          have h1 : 0 < Φ r := lt_of_lt_of_le hgt (min_le_left _ _)
          have h2 : 0 < Φ q := lt_of_lt_of_le hgt (min_le_right _ _)
          rcases lt_or_gt_of_ne hr_ne with hr_lt | _
          · linarith
          · have ha_gt : 0 < Φ a := by nlinarith
            nlinarith
        · by_contra hlt; push Not at hlt
          have h1 : Φ r < 0 := lt_of_le_of_lt (le_max_left _ _) hlt
          have h2 : Φ q < 0 := lt_of_le_of_lt (le_max_right _ _) hlt
          rcases lt_or_gt_of_ne hr_ne with _ | hr_gt
          · have ha_lt : Φ a < 0 := by nlinarith
            nlinarith
          · linarith
      have hf_cont : ContinuousOn (fun s => Φ (piece.curve s)) (Set.uIcc piece.start piece.finish) := by
        rw [Set.uIcc_of_le piece.ordered.le]
        exact hΦ_cont.comp (fun s hs =>
          (piece.smooth s hs).continuousAt.continuousWithinAt) hmaps
      have hf_start : Φ (piece.curve piece.start) = Φ r := congrArg Φ piece.start_eq
      have hf_finish : Φ (piece.curve piece.finish) = Φ q := congrArg Φ piece.finish_eq
      have hmed := intermediate_value_uIcc hf_cont
      rw [hf_start, hf_finish, Set.uIcc_of_le piece.ordered.le] at hmed
      obtain ⟨s_hit, hs_hit, hΦ_hit⟩ := hmed hzero_mem
      dsimp only at hΦ_hit
      have hs_gt : piece.start < s_hit :=
        lt_of_le_of_ne hs_hit.1 fun heq => hr_ne (by rw [← hf_start, heq, hΦ_hit])
      rcases eq_or_lt_of_le hs_hit.2 with rfl | hs_lt
      · let Q₁ : T.CausalChainWithin univ a q :=
          .snoc (prev.confine (subset_univ _)) piece hpiece (fun _ _ => mem_univ _)
        refine ⟨q, Q₁, .nil q (mem_univ q),
          piece.finish_eq ▸ hmaps ⟨piece.ordered.le, le_rfl⟩,
          by rwa [← hf_finish], ?_⟩
        simp [Q₁, TimeOrientation.CausalChainWithin.length,
          TimeOrientation.CausalChainWithin.length_confine]
      · have hs_ioo : s_hit ∈ Ioo piece.start piece.finish := ⟨hs_gt, hs_lt⟩
        let w : M := piece.curve s_hit
        let Q₁ : T.CausalChainWithin univ a w :=
          .snoc (prev.confine (subset_univ _)) (piece.initialPart hs_ioo)
            (piece.causal_prefix hpiece hs_ioo) (fun _ _ => mem_univ _)
        let Q₂ : T.CausalChainWithin univ w q :=
          (piece.terminalPart hs_ioo).asChain (piece.causal_suffix hpiece hs_ioo)
        refine ⟨w, Q₁, Q₂, hmaps hs_hit, hΦ_hit, ?_⟩
        have hsp := piece.length_split (G := G) hs_ioo
        simp only [Q₁, Q₂, SmoothCurvePiece.length_asChain,
          TimeOrientation.CausalChainWithin.length,
          TimeOrientation.CausalChainWithin.length_confine]
        linarith

namespace NontrappingFreeRotatingDegenerateVacuumExterior4

variable (S : NontrappingFreeRotatingDegenerateVacuumExterior4)

/-- At `x ∈ S.exteriorDomain`, any two future-directed null vectors not orthogonal to a fixed
nonzero null vector `N` pair with `N` with the exact same strict sign. -/
lemma future_null_pair_null_same_sign4
    {x : Vec4} (hx : x ∈ S.exteriorDomain)
    {N v₁ v₂ : Vec4} (hN_ne : N ≠ 0) (hN_null : quadForm4 (S.g x) N = 0)
    (hv₁_null : quadForm4 (S.g x) v₁ = 0) (hv₁_fut : 0 < dirDeriv4 S.ϑ x v₁)
    (hv₂_null : quadForm4 (S.g x) v₂ = 0) (hv₂_fut : 0 < dirDeriv4 S.ϑ x v₂)
    (hp₁ : bilinForm4 (S.g x) N v₁ ≠ 0) (hp₂ : bilinForm4 (S.g x) N v₂ ≠ 0) :
    0 < bilinForm4 (S.g x) N v₁ * bilinForm4 (S.g x) N v₂ := by
  have hE := S.isOpen_exteriorDomain
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.g y μ ν) S.exteriorDomain :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient
  have hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy)
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let T_or := coreTimeOrientation4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
  let xU : OpenSpacetime4 S.exteriorDomain hE := ⟨x, hx⟩
  have hN_fut_ne : dirDeriv4 S.ϑ x N ≠ 0 := by
    intro h0
    let gradϑ := lorentzGrad4 S.g S.ϑ x
    have hlor_x := hg_lor x hx
    have hgrad_neg : quadForm4 (S.g x) gradϑ < 0 := by
      dsimp [gradϑ]
      rw [quadForm4_lorentzGrad4_self hlor_x]
      exact S.ϑ_timelike_gradient x hx
    have horth_grad : bilinForm4 (S.g x) gradϑ N = 0 := by
      dsimp [gradϑ]
      rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_x N]; exact h0
    have hpos := spacelike_of_lorentzian_orth_timelike_ci hlor_x hgrad_neg horth_grad hN_ne
    linarith
  obtain ⟨hv₁_fc, _⟩ :=
    (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth
      S.ϑ_timelike_gradient xU v₁).mpr ⟨hv₁_null.le, hv₁_fut⟩
  obtain ⟨hv₂_fc, _⟩ :=
    (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth
      S.ϑ_timelike_gradient xU v₂).mpr ⟨hv₂_null.le, hv₂_fut⟩
  rcases lt_or_gt_of_ne hN_fut_ne with hN_lt | hN_gt
  · have hnegN_null : quadForm4 (S.g x) (-N) = 0 := by
      have heq : quadForm4 (S.g x) (-N) = quadForm4 (S.g x) N := by
        unfold quadForm4 bilinForm4
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        change S.g x μ ν * -(N μ) * -(N ν) = S.g x μ ν * N μ * N ν; ring
      rw [heq, hN_null]
    have hnegN_fut : 0 < dirDeriv4 S.ϑ x (-N) := by
      have heq : dirDeriv4 S.ϑ x (-N) = -dirDeriv4 S.ϑ x N := by
        unfold dirDeriv4; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun μ _ => by change -(N μ) * _ = -(N μ * _); ring
      rw [heq]; linarith
    obtain ⟨hnN_fc, _⟩ :=
      (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth
        S.ϑ_timelike_gradient xU (-N)).mpr ⟨hnegN_null.le, hnegN_fut⟩
    have hle₁ := G.future_pair_nonpos (T_or.timelike xU) hnN_fc hv₁_fc
    have hle₂ := G.future_pair_nonpos (T_or.timelike xU) hnN_fc hv₂_fc
    change matrixBilinCLM4 (S.g x) (-N) v₁ ≤ 0 at hle₁
    change matrixBilinCLM4 (S.g x) (-N) v₂ ≤ 0 at hle₂
    rw [matrixBilinCLM4_apply, bilinForm4_neg_left] at hle₁ hle₂
    have hgt₁ : 0 < bilinForm4 (S.g x) N v₁ := lt_of_le_of_ne (by linarith) hp₁.symm
    have hgt₂ : 0 < bilinForm4 (S.g x) N v₂ := lt_of_le_of_ne (by linarith) hp₂.symm
    exact mul_pos hgt₁ hgt₂
  · obtain ⟨hN_fc, _⟩ :=
      (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth
        S.ϑ_timelike_gradient xU N).mpr ⟨hN_null.le, hN_gt⟩
    have hle₁ := G.future_pair_nonpos (T_or.timelike xU) hN_fc hv₁_fc
    have hle₂ := G.future_pair_nonpos (T_or.timelike xU) hN_fc hv₂_fc
    change matrixBilinCLM4 (S.g x) N v₁ ≤ 0 at hle₁
    change matrixBilinCLM4 (S.g x) N v₂ ≤ 0 at hle₂
    rw [matrixBilinCLM4_apply] at hle₁ hle₂
    have hlt₁ : bilinForm4 (S.g x) N v₁ < 0 := lt_of_le_of_ne hle₁ hp₁
    have hlt₂ : bilinForm4 (S.g x) N v₂ < 0 := lt_of_le_of_ne hle₂ hp₂
    exact mul_pos_of_neg_of_neg hlt₁ hlt₂

/-- Every spatial point `q_star ∈ K₀` of a compact `T`-invariant null quasi-horizon lies in the
spatial projection of `S.closedErgoregion` (`0 ≤ g_{(0, q_star)}(T, T)`). -/
lemma quasi_horizon_subset_closedErgoregion
    {K₀ : Set Vec3} (hQH : IsCompactInvariantQuasiHorizon3 S K₀)
    {q_star : Vec3} (hq : q_star ∈ K₀) :
    0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_star) := by
  by_contra hnot
  have hT_neg : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_star) < 0 := not_le.mp hnot
  obtain ⟨V_q, ψ, _, _, hVq_open, hq_Vq, _, hψ_cd, _, ⟨i₀, hi₀_ne⟩, _, hgn0, _, _, _, _⟩ :=
    hQH.local_leaf_and_generator q_star hq
  let x_star : Vec4 := spacetimePoint4 0 q_star
  have hx_Ω : x_star ∈ stationaryCylinder4 S.Ω₃ :=
    S.Q_sub_Ω₃ (hQH.K₀_sub_Q hq)
  have hlor := S.horizon_data.vacuum.lorentzian x_star hx_Ω
  let Ψ : Vec4 → ℝ := fun x => ψ (spatialProj4 x)
  let N : Vec4 := lorentzGrad4 S.g Ψ x_star
  have hp0 : pderiv4 0 Ψ x_star = 0 := by
    have hev : (fun t : ℝ => Ψ (x_star + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => ψ q_star := by
      filter_upwards with t
      dsimp [Ψ, x_star]
      have hsp : spatialProj4 (spacetimePoint4 0 q_star + t • basisVec4 0) = q_star := by
        ext j; change q_star j + t * (basisVec4 0 : Vec4) j.succ = q_star j
        rw [basisVec4_coord_ite 0 j.succ]; simp
      rw [hsp]
    have hd := (hasDerivAt_const (0 : ℝ) (ψ q_star)).congr_of_eventuallyEq hev
    have hΨ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Ψ x_star :=
      (hψ_cd.contDiffAt (hVq_open.mem_nhds (by simpa [x_star, spatialProj4_spacetimePoint4_e4] using hq_Vq))).comp
        x_star contDiff_spatialProj4_e4.contDiffAt
    have hΨ_d : DifferentiableAt ℝ Ψ x_star := contDiffAt_differentiableAt_qh hΨ_cd
    have hline : HasDerivAt (fun t : ℝ => x_star + t • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x_star
    have hc := (show HasFDerivAt Ψ (fderiv ℝ Ψ x_star) (x_star + (0 : ℝ) • basisVec4 0) by
      simpa using hΨ_d.hasFDerivAt).comp_hasDerivAt 0 hline
    exact hc.unique hd
  have hTN : bilinForm4 (S.g x_star) (stationaryVec4 x_star) N = 0 := by
    rw [bilinForm4_symm_of_isSymm hlor.isSymm,
      bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor (stationaryVec4 x_star)]
    unfold dirDeriv4 stationaryVec4
    simp [basisVec4_coord_ite, hp0]
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hψ_d : DifferentiableAt ℝ ψ q_star :=
      contDiffOn_differentiableAt_qh hVq_open hψ_cd hq_Vq
    have hpi_i0 : pderiv4 i₀.succ Ψ x_star = fderiv ℝ ψ q_star (EuclideanSpace.single i₀ (1 : ℝ)) := by
      have h1 : HasDerivAt (fun t : ℝ => q_star + t • (EuclideanSpace.single i₀ (1 : ℝ) : Vec3))
          (EuclideanSpace.single i₀ (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i₀ (1 : ℝ) : Vec3)).const_add q_star
      have hc1 := (show HasFDerivAt ψ (fderiv ℝ ψ q_star)
          (q_star + (0 : ℝ) • (EuclideanSpace.single i₀ (1 : ℝ) : Vec3)) by
        simpa using hψ_d.hasFDerivAt).comp_hasDerivAt 0 h1
      have hΨ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Ψ x_star :=
        (hψ_cd.contDiffAt (hVq_open.mem_nhds
          (by simpa [x_star, spatialProj4_spacetimePoint4_e4] using hq_Vq))).comp
          x_star contDiff_spatialProj4_e4.contDiffAt
      have hΨ_d : DifferentiableAt ℝ Ψ x_star := contDiffAt_differentiableAt_qh hΨ_cd
      have h2 : HasDerivAt (fun t : ℝ => x_star + t • basisVec4 i₀.succ) (basisVec4 i₀.succ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i₀.succ)).const_add x_star
      have hc2 := (show HasFDerivAt Ψ (fderiv ℝ Ψ x_star)
          (x_star + (0 : ℝ) • basisVec4 i₀.succ) by
        simpa using hΨ_d.hasFDerivAt).comp_hasDerivAt 0 h2
      have hfn_eq : (Ψ ∘ fun t : ℝ => x_star + t • basisVec4 i₀.succ) =
          (ψ ∘ fun t : ℝ => q_star + t • (EuclideanSpace.single i₀ (1 : ℝ) : Vec3)) := by
        funext t; dsimp [Function.comp, Ψ, x_star]; congr 1; ext j
        change q_star j + t * (basisVec4 i₀.succ : Vec4) j.succ =
          q_star j + t * (EuclideanSpace.single i₀ (1 : ℝ) : Vec3) j
        rw [basisVec4_coord_ite i₀.succ j.succ]
        have hs3 : (EuclideanSpace.single i₀ (1 : ℝ) : Vec3) j = if j = i₀ then 1 else 0 := by
          change (Pi.single i₀ (1 : ℝ) : Fin 3 → ℝ) j = _; simp [Pi.single_apply]
        rw [hs3]
        simp [Fin.succ_inj]
      rw [hfn_eq] at hc2
      exact hc2.unique hc1
    have hpd0 : pderiv4 i₀.succ Ψ x_star = 0 := by
      have h0 := bilinForm4_lorentzGrad4_eq_dirDeriv4 (ϑ := Ψ) hlor (basisVec4 i₀.succ)
      change bilinForm4 (S.g x_star) N (basisVec4 i₀.succ) = dirDeriv4 Ψ x_star (basisVec4 i₀.succ) at h0
      rw [hN0] at h0
      have hb0 : bilinForm4 (S.g x_star) 0 (basisVec4 i₀.succ) = 0 := by unfold bilinForm4; simp
      rw [hb0] at h0
      unfold dirDeriv4 at h0
      simpa [basisVec4_coord_ite] using h0.symm
    exact hi₀_ne (hpi_i0 ▸ hpd0)
  have hN_pos := spacelike_of_lorentzian_orth_timelike_ci hlor hT_neg hTN hN_ne
  dsimp [N] at hN_pos
  rw [quadForm4_lorentzGrad4_self hlor] at hN_pos
  linarith

/-- On `S.endMap4 ({t} × S²_R)` (`R ≥ S.asympRadius`), `S.endMap4 (t, y) ∈ S.exteriorDomain`
and `g(T, T) < 0` strictly. -/
lemma killingNorm_stationary_endMap4_neg
    {R : ℝ} (hR : S.asympRadius ≤ R) (t : ℝ) {y : Vec3} (hy : ‖y‖ = R) :
    S.endMap4 (spacetimePoint4 t y) ∈ S.exteriorDomain ∧
    killingNorm4 stationaryVec4 S.g (S.endMap4 (spacetimePoint4 t y)) < 0 := by
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  let z : Vec4 := spacetimePoint4 t y
  have hz_half : R / 2 < ‖spatialProj4 z‖ := by
    dsimp [z]; rw [spatialProj4_spacetimePoint4_e4, hy]; linarith
  obtain ⟨hz_end, hclose, _, _⟩ := S.g_end_far_bounds hR hz_half
  refine ⟨S.endMap4_maps_exterior hz_end, ?_⟩
  have hU_end_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hEnd_d : DifferentiableAt ℝ S.endMap4 z :=
    contDiffOn_differentiableAt_qh hU_end_open S.contDiffOn_endMap4 hz_end
  have hfv0 : fderiv ℝ S.endMap4 z (basisVec4 0) = basisVec4 0 := by
    have hline : HasDerivAt (fun s : ℝ => z + s • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add z
    have hc := (show HasFDerivAt S.endMap4 (fderiv ℝ S.endMap4 z)
        (z + (0 : ℝ) • basisVec4 0) by
      simpa using hEnd_d.hasFDerivAt).comp_hasDerivAt 0 hline
    have hfl_eq : (fun s : ℝ => S.endMap4 (z + s • basisVec4 0)) =
        fun s : ℝ => S.endMap4 z + s • basisVec4 0 := by
      funext s
      have h1 : z + s • basisVec4 0 = stationaryFlow4 s z := by
        ext μ; simp [stationaryFlow4]
      have h2 : S.endMap4 z + s • basisVec4 0 = stationaryFlow4 s (S.endMap4 z) := by
        ext μ; simp [stationaryFlow4]
      rw [h1, h2, S.endMap4_stationaryFlow]
    have hd2 : HasDerivAt (fun s : ℝ => S.endMap4 z + s • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add (S.endMap4 z)
    rw [← hfl_eq] at hd2
    exact hc.unique hd2
  have hpb := pullbackSym2_4_bilinForm4_eq (g := S.g) hEnd_d (basisVec4 0) (basisVec4 0)
  change bilinForm4 (S.g_end z) (basisVec4 0) (basisVec4 0) = _ at hpb
  rw [hfv0] at hpb
  have hb_end : bilinForm4 (S.g_end z) (basisVec4 0) (basisVec4 0) = S.g_end z 0 0 := by
    unfold bilinForm4
    simp [basisVec4_coord_ite]
  have hb_kn : bilinForm4 (S.g (S.endMap4 z)) (basisVec4 0) (basisVec4 0) =
      killingNorm4 stationaryVec4 S.g (S.endMap4 z) := rfl
  rw [hb_end, hb_kn] at hpb
  have hbd := (abs_le.mp (hclose 0 0)).2
  have hm00 : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
  linarith

/-- Translates a future-causal zero-proper-time affine geodesic piece on
`OpenSpacetime4 S.exteriorDomain` into smooth coordinate null-geodesic data. -/
lemma affine_zero_properTime_null_and_future4
    {D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4
      (TangentSpace 𝓘(ℝ, Vec4) : OpenSpacetime4 S.exteriorDomain S.isOpen_exteriorDomain → Type _)}
    (hmet : (coreLorentzianMetric4 S.isOpen_exteriorDomain
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient)
      (fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy))).toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    {pU qU : OpenSpacetime4 S.exteriorDomain S.isOpen_exteriorDomain}
    (c : SmoothCurvePiece 𝓘(ℝ, Vec4) pU qU)
    (hc_caus : c.IsFutureCausal (coreTimeOrientation4 S.isOpen_exteriorDomain
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient)
      (fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy))
      S.ϑ_smooth S.ϑ_timelike_gradient))
    (hc_geod : c.IsAffineGeodesic D)
    (hc_zero : c.properTime (coreLorentzianMetric4 S.isOpen_exteriorDomain
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient)
      (fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy))) = 0) :
    ∃ a b : ℝ,
      a < c.start ∧ c.finish < b ∧
      IsGeodesicOn D c.curve (Ioo a b) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (c.curve s).1) (Ioo a b) ∧
      (∀ s ∈ Ioo a b,
        covAccelVec4 S.g (c.curve s).1
          (deriv (fun u => (c.curve u).1) s)
          (deriv (deriv (fun u => (c.curve u).1)) s) = 0) ∧
      (∀ s ∈ Ioo a b,
        quadForm4 (S.g (c.curve s).1) (deriv (fun u => (c.curve u).1) s) = 0) ∧
      (∀ s ∈ Icc c.start c.finish,
        0 < dirDeriv4 S.ϑ (c.curve s).1 (deriv (fun u => (c.curve u).1) s) ∧
        deriv (fun u => (c.curve u).1) s ≠ 0) := by
  have hE := S.isOpen_exteriorDomain
  let hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.g y μ ν) S.exteriorDomain :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient
  let hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy)
  let U := OpenSpacetime4 S.exteriorDomain hE
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  obtain ⟨a, b, ha, hb, hgeo⟩ := hc_geod
  obtain ⟨hsm, hode⟩ := coreGeodesicOn_christoffel_ode4 hE hg_sm hg_lor hmet htor isOpen_Ioo hgeo
  let c_raw : ℝ → Vec4 := fun u => (c.curve u).1
  have hc'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv c_raw) (Ioo a b) :=
    contDiffOn_deriv_vec4_qh isOpen_Ioo hsm
  have hvel_eq : ∀ s ∈ Ioo a b, (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve s : Vec4) = deriv c_raw s :=
    fun s hs => openSpacetime4_curveVelocity_eq_deriv U (hgeo.1.contMDiffAt (isOpen_Ioo.mem_nhds hs))
  have hacc : ∀ s ∈ Ioo a b,
      covAccelVec4 S.g (c.curve s).1 (deriv c_raw s) (deriv (deriv c_raw) s) = 0 := by
    intro s hs
    have hd_c' : DifferentiableAt ℝ (deriv c_raw) s :=
      contDiffAt_differentiableAt_qh (hc'_sm.contDiffAt (isOpen_Ioo.mem_nhds hs))
    ext σ
    change deriv (deriv c_raw) s σ +
      ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 S.g (c_raw s) σ α ν * deriv c_raw s α * deriv c_raw s ν = 0
    rw [deriv_vec4_coord_eq hd_c' σ, (hode s hs σ).deriv]
    ring
  have hlen := c.affine_length (G := G) hmet ⟨a, b, ha, hb, hgeo⟩
  rw [hc_zero] at hlen
  have hsub_pos : 0 < c.finish - c.start := sub_pos.mpr c.ordered
  have hspeed0 : c.properTimeSpeed G c.start = 0 := by
    rcases mul_eq_zero.mp hlen.symm with h0 | h0
    · linarith
    · exact h0
  have hstart_in : c.start ∈ Ioo a b := ⟨ha, c.ordered.trans hb⟩
  have hstart_icc : c.start ∈ Icc c.start c.finish := ⟨le_rfl, c.ordered.le⟩
  have hform_start : G.form (c.curve c.start)
      (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start)
      (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start) = 0 := by
    have hnonpos : G.form (c.curve c.start)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start) ≤ 0 :=
      (hc_caus c.start hstart_icc).1.1
    change Real.sqrt (-G.form (c.curve c.start)
      (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start)
      (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start)) = 0 at hspeed0
    rw [Real.sqrt_eq_zero (by linarith)] at hspeed0
    linarith
  have hnull : ∀ s ∈ Ioo a b, quadForm4 (S.g (c.curve s).1) (deriv c_raw s) = 0 := by
    intro s hs
    have hrate := fun u hu => hgeo.energy_deriv_zero (G := G) hmet isOpen_Ioo (t := u) hu
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hrate u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hrate u hu).deriv) hs hstart_in
    rw [hform_start] at hconst
    change matrixBilinCLM4 (S.g (c.curve s).1)
      (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve s)
      (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve s) = 0 at hconst
    rw [matrixBilinCLM4_apply, hvel_eq s hs] at hconst
    exact hconst
  refine ⟨a, b, ha, hb, hgeo, hsm, hacc, hnull, ?_⟩
  intro s hs
  have hs_ioo : s ∈ Ioo a b := ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hfc := hc_caus s hs
  change G.FutureCausalAt _ _ ∧ _ at hfc
  rw [hvel_eq s hs_ioo] at hfc
  obtain ⟨_, hfut⟩ :=
    (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
      (c.curve s) (deriv c_raw s)).mp hfc
  exact ⟨hfut, hfc.2⟩

/-- No null geodesic on `OpenSpacetime4 S.exteriorDomain` reaching a point `(0, q_star) ∈ ℝ × K₀`
tangentially to a local null quasi-horizon leaf `ℝ × {ψ = 0}` can have another point outside
`stationaryCylinder4 K₀`. -/
lemma no_tangent_geodesic_to_quasi_horizon_leaf
    {D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4
      (TangentSpace 𝓘(ℝ, Vec4) : OpenSpacetime4 S.exteriorDomain S.isOpen_exteriorDomain → Type _)}
    (hreg : ∀ W : Set (OpenSpacetime4 S.exteriorDomain S.isOpen_exteriorDomain),
      IsOpen W → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun W)
    (hmet : (coreLorentzianMetric4 S.isOpen_exteriorDomain
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient)
      (fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy))).toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    {K₀ V_q : Set Vec3} {ψ : Vec3 → ℝ} {I_β : Set ℝ} {β : ℝ → Vec4} {q_star : Vec3}
    (hq_K₀ : q_star ∈ K₀) (hK₀_sub_Q : K₀ ⊆ S.Q)
    (hVq_open : IsOpen V_q) (hq_Vq : q_star ∈ V_q)
    (hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ V_q)
    (hi₀ : ∃ i : Fin 3, fderiv ℝ ψ q_star (EuclideanSpace.single i (1 : ℝ)) ≠ 0)
    (hgn0 : gradNormSq4 S.g (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star) = 0)
    (hβ_gen : IsMaximalNullGeneratorIn4 S.g S.exteriorDomain I_β β)
    (hβ0 : β 0 = spacetimePoint4 0 q_star)
    (hβ_tan : dirDeriv4 (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star) (deriv β 0) = 0)
    (hβ_in_K₀ : ∀ s ∈ I_β, spatialProj4 (β s) ∈ K₀)
    {a_g b_g s_join s_end : ℝ}
    {g_curve : ℝ → OpenSpacetime4 S.exteriorDomain S.isOpen_exteriorDomain}
    (hgeo_g : IsGeodesicOn D g_curve (Ioo a_g b_g))
    (hs_join : s_join ∈ Ioo a_g b_g) (hs_end : s_end ∈ Ioo a_g b_g)
    (hjoin_eq : (g_curve s_join).1 = spacetimePoint4 0 q_star)
    (hvel_ne : deriv (fun u => (g_curve u).1) s_join ≠ 0)
    (hvel_null : quadForm4 (S.g (spacetimePoint4 0 q_star))
      (deriv (fun u => (g_curve u).1) s_join) = 0)
    (hend_out : (g_curve s_end).1 ∉ stationaryCylinder4 K₀)
    (htan : dirDeriv4 (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star)
      (deriv (fun u => (g_curve u).1) s_join) = 0) :
    False := by
  classical
  have hE := S.isOpen_exteriorDomain
  let hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.g y μ ν) S.exteriorDomain :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient
  let hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy)
  let U := OpenSpacetime4 S.exteriorDomain hE
  let r : Vec4 := spacetimePoint4 0 q_star
  have hr_E : r ∈ S.exteriorDomain := by
    change spatialProj4 r ∈ S.Q
    rw [spatialProj4_spacetimePoint4_e4]; exact hK₀_sub_Q hq_K₀
  let rU : U := ⟨r, hr_E⟩
  have hlor_r : IsLorentzianMatrix4 (S.g r) := hg_lor r hr_E
  let Ψ : Vec4 → ℝ := fun x => ψ (spatialProj4 x)
  let N : Vec4 := lorentzGrad4 S.g Ψ r
  obtain ⟨i₀, hi₀_ne⟩ := hi₀
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hψ_d : DifferentiableAt ℝ ψ q_star :=
      contDiffOn_differentiableAt_qh hVq_open hψ_cd hq_Vq
    have hΨ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Ψ r :=
      (hψ_cd.contDiffAt (hVq_open.mem_nhds
        (by simpa [r, spatialProj4_spacetimePoint4_e4] using hq_Vq))).comp
        r contDiff_spatialProj4_e4.contDiffAt
    have hΨ_d : DifferentiableAt ℝ Ψ r := contDiffAt_differentiableAt_qh hΨ_cd
    have h1 : HasDerivAt (fun t : ℝ => q_star + t • (EuclideanSpace.single i₀ (1 : ℝ) : Vec3))
        (EuclideanSpace.single i₀ (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i₀ (1 : ℝ) : Vec3)).const_add q_star
    have hc1 := (show HasFDerivAt ψ (fderiv ℝ ψ q_star)
        (q_star + (0 : ℝ) • (EuclideanSpace.single i₀ (1 : ℝ) : Vec3)) by
      simpa using hψ_d.hasFDerivAt).comp_hasDerivAt 0 h1
    have h2 : HasDerivAt (fun t : ℝ => r + t • basisVec4 i₀.succ) (basisVec4 i₀.succ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i₀.succ)).const_add r
    have hc2 := (show HasFDerivAt Ψ (fderiv ℝ Ψ r) (r + (0 : ℝ) • basisVec4 i₀.succ) by
      simpa using hΨ_d.hasFDerivAt).comp_hasDerivAt 0 h2
    have hfn_eq : (Ψ ∘ fun t : ℝ => r + t • basisVec4 i₀.succ) =
        (ψ ∘ fun t : ℝ => q_star + t • (EuclideanSpace.single i₀ (1 : ℝ) : Vec3)) := by
      funext t; dsimp [Function.comp, Ψ, r]; congr 1; ext j
      change q_star j + t * (basisVec4 i₀.succ : Vec4) j.succ =
        q_star j + t * (EuclideanSpace.single i₀ (1 : ℝ) : Vec3) j
      rw [basisVec4_coord_ite i₀.succ j.succ]
      have hs3 : (EuclideanSpace.single i₀ (1 : ℝ) : Vec3) j = if j = i₀ then 1 else 0 := by
        change (Pi.single i₀ (1 : ℝ) : Fin 3 → ℝ) j = _; simp [Pi.single_apply]
      rw [hs3]; simp [Fin.succ_inj]
    rw [hfn_eq] at hc2
    have hpi_i0 : pderiv4 i₀.succ Ψ r = fderiv ℝ ψ q_star (EuclideanSpace.single i₀ (1 : ℝ)) :=
      hc2.unique hc1
    have h0 := bilinForm4_lorentzGrad4_eq_dirDeriv4 (ϑ := Ψ) hlor_r (basisVec4 i₀.succ)
    change bilinForm4 (S.g r) N (basisVec4 i₀.succ) = dirDeriv4 Ψ r (basisVec4 i₀.succ) at h0
    rw [hN0] at h0
    have hb0 : bilinForm4 (S.g r) 0 (basisVec4 i₀.succ) = 0 := by unfold bilinForm4; simp
    rw [hb0] at h0; unfold dirDeriv4 at h0
    have hpd0 : pderiv4 i₀.succ Ψ r = 0 := by simpa [basisVec4_coord_ite] using h0.symm
    exact hi₀_ne (hpi_i0 ▸ hpd0)
  have hN_null : quadForm4 (S.g r) N = 0 := by
    dsimp [N]; rw [quadForm4_lorentzGrad4_self hlor_r]; exact hgn0
  have hβ'_null : quadForm4 (S.g r) (deriv β 0) = 0 := by
    have h := hβ_gen.null_tangent 0 hβ_gen.zero_mem_I
    rwa [hβ0] at h
  have hβ_orth : bilinForm4 (S.g r) N (deriv β 0) = 0 := by
    dsimp [N]; rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_r]; exact hβ_tan
  have hg_orth : bilinForm4 (S.g r) N (deriv (fun u => (g_curve u).1) s_join) = 0 := by
    dsimp [N]; rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_r]; exact htan
  obtain ⟨α_β, hα_β_ne, hβ'_eq⟩ :=
    null_collinear_of_orth_null4 hlor_r hN_ne hN_null hβ_gen.deriv_zero_ne hβ'_null hβ_orth
  obtain ⟨α_g, hα_g_ne, hg'_eq⟩ :=
    null_collinear_of_orth_null4 hlor_r hN_ne hN_null hvel_ne hvel_null hg_orth
  let α : ℝ := α_g / α_β
  have hα_ne : α ≠ 0 := div_ne_zero hα_g_ne hα_β_ne
  have hg'_β : deriv (fun u => (g_curve u).1) s_join = α • deriv β 0 := by
    rw [hg'_eq, hβ'_eq, smul_smul]; dsimp [α]; rw [div_mul_cancel₀ _ hα_β_ne]
  -- Reparameterize g_curve by τ ↦ g_curve (s_join + τ / α) so τ = 0 sits at s_join and τ_end sits at s_end
  let τ_end : ℝ := α * (s_end - s_join)
  let J_g : Set ℝ := {τ : ℝ | s_join + τ / α ∈ Ioo a_g b_g}
  have hJ_g_open : IsOpen J_g :=
    isOpen_Ioo.preimage (continuous_const.add (continuous_id.div_const α))
  have h0_Jg : (0 : ℝ) ∈ J_g := by simpa [J_g] using hs_join
  have hτ_end_Jg : τ_end ∈ J_g := by
    change s_join + (α * (s_end - s_join)) / α ∈ Ioo a_g b_g
    rw [mul_div_cancel_left₀ _ hα_ne]; simpa using hs_end
  let η : ℝ → U := g_curve ∘ fun τ : ℝ => α⁻¹ * τ + s_join
  have hη_maps : MapsTo (fun τ : ℝ => α⁻¹ * τ + s_join) J_g (Ioo a_g b_g) := by
    intro τ hτ
    change α⁻¹ * τ + s_join ∈ Ioo a_g b_g
    have heq : α⁻¹ * τ + s_join = s_join + τ / α := by ring
    rw [heq]; exact hτ
  have hη_geo : IsGeodesicOn D η J_g :=
    hgeo_g.affine_comp isOpen_Ioo hJ_g_open α⁻¹ s_join hη_maps
  -- Lift β to βU : ℝ → U on I_β
  let βU : ℝ → U := fun τ =>
    if hτ : τ ∈ I_β then ⟨β τ, hβ_gen.maps_E hτ⟩ else rU
  have hβU_val : ∀ τ ∈ I_β, (βU τ).1 = β τ := by
    intro τ hτ
    dsimp only [βU]
    split_ifs
    rfl
  have hβU_geo : IsGeodesicOn D βU I_β :=
    christoffel_ode_to_coreGeodesicOn4 hE hg_sm hg_lor hmet htor hβ_gen.isOpen_I
      hβ_gen.smooth_β hβU_val hβ_gen.geodesic_ode
  -- Note η 0 = βU 0 = rU and their velocities at 0 agree!
  have hη0 : η 0 = rU := by
    apply Subtype.ext
    change (g_curve (α⁻¹ * 0 + s_join)).1 = r
    simpa using hjoin_eq
  have hβU0 : βU 0 = rU := by
    apply Subtype.ext
    rw [hβU_val 0 hβ_gen.zero_mem_I, hβ0]
  have hη_vel0 : (curveVelocity (I := 𝓘(ℝ, Vec4)) η 0 : Vec4) = deriv β 0 := by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) g_curve (α⁻¹ * 0 + s_join) :=
      (hgeo_g.1.contMDiffAt (isOpen_Ioo.mem_nhds (by simpa using hs_join))).mdifferentiableAt
        (by simp)
    have h1 := curveVelocity_affine_comp (a := α⁻¹) (b := s_join) (t := 0) hmd
    change (curveVelocity (I := 𝓘(ℝ, Vec4)) η 0 : Vec4) = _ at h1
    rw [h1]
    have h2 : (curveVelocity (I := 𝓘(ℝ, Vec4)) g_curve (α⁻¹ * 0 + s_join) : Vec4) =
        deriv (fun u => (g_curve u).1) s_join := by
      rw [mul_zero, zero_add]
      exact openSpacetime4_curveVelocity_eq_deriv U
        (hgeo_g.1.contMDiffAt (isOpen_Ioo.mem_nhds hs_join))
    rw [h2, hg'_β, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
  have hβU_vel0 : (curveVelocity (I := 𝓘(ℝ, Vec4)) βU 0 : Vec4) = deriv β 0 := by
    have hev : (fun τ => (βU τ).1) =ᶠ[𝓝 (0 : ℝ)] β :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨I_β, hβ_gen.isOpen_I.mem_nhds hβ_gen.zero_mem_I, hβU_val⟩
    exact (openSpacetime4_curveVelocity_eq_deriv U
      (hβU_geo.1.contMDiffAt (hβ_gen.isOpen_I.mem_nhds hβ_gen.zero_mem_I))).trans
      hev.deriv.self_of_nhds
  -- Show η and βU agree up to τ_end (whether τ_end > 0 or τ_end < 0) via closed-open / sSup-sInf
  have hτ_end_ne : τ_end ≠ 0 := by
    dsimp [τ_end]
    refine mul_ne_zero hα_ne (sub_ne_zero.mpr fun heq => ?_)
    apply hend_out
    rw [heq, hjoin_eq]
    change spatialProj4 r ∈ K₀
    dsimp [r]; rwa [spatialProj4_spacetimePoint4_e4]
  -- Local agreement lemma at any τ₀ ∈ J_g ∩ I_β where η τ₀ = βU τ₀ and curveVelocity η τ₀ = curveVelocity βU τ₀
  have hlocal_eq : ∀ τ₀ ∈ J_g ∩ I_β,
      η τ₀ = βU τ₀ →
      (curveVelocity (I := 𝓘(ℝ, Vec4)) η τ₀ : Vec4) =
        curveVelocity (I := 𝓘(ℝ, Vec4)) βU τ₀ →
      ∃ δ > 0, Ioo (τ₀ - δ) (τ₀ + δ) ⊆ J_g ∩ I_β ∧
        EqOn η βU (Ioo (τ₀ - δ) (τ₀ + δ)) := by
    intro τ₀ hτ₀ hpt hvel
    let ch := chartAt Vec4 (η τ₀)
    have hch : ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U :=
      IsManifold.chart_mem_maximalAtlas (η τ₀)
    have hmem_nhds : (J_g ∩ I_β) ∈ 𝓝 τ₀ :=
      (hJ_g_open.inter hβ_gen.isOpen_I).mem_nhds hτ₀
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    let J₀ := Ioo (τ₀ - δ) (τ₀ + δ)
    have hJ₀_sub : J₀ ⊆ J_g ∩ I_β := by
      intro τ hτ
      apply hball_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hτ₀_J₀ : τ₀ ∈ J₀ := ⟨by linarith, by linarith⟩
    have hη_J₀ : IsGeodesicOn D η J₀ :=
      ⟨hη_geo.1.mono fun _ h => (hJ₀_sub h).1,
       fun d hd t ht hc => hη_geo.2 d hd t (hJ₀_sub ht).1 hc⟩
    have hβ_J₀ : IsGeodesicOn D βU J₀ :=
      ⟨hβU_geo.1.mono fun _ h => (hJ₀_sub h).2,
       fun d hd t ht hc => hβU_geo.2 d hd t (hJ₀_sub ht).2 hc⟩
    have hch_src : ∀ t ∈ J₀, η t ∈ ch.source := by
      intro t _; simp [ch, TopologicalSpace.Opens.chartAt_eq]
    have hch_src2 : ∀ t ∈ J₀, βU t ∈ ch.source := by
      intro t _; simp [ch, TopologicalSpace.Opens.chartAt_eq]
    have hch_vel : chartVelocity ch η τ₀ = chartVelocity ch βU τ₀ := by
      unfold chartVelocity; rw [hpt, hvel]
    exact ⟨δ, hδ_pos, hJ₀_sub,
      chart_geodesic_eqOn D hreg ch hch hτ₀_J₀ hη_J₀ hβ_J₀ hch_src hch_src2 hpt hch_vel⟩
  -- Unified directional sign σ_dir ∈ {1, -1} so τ_end = σ_dir * L_end with L_end = |τ_end| > 0
  let σ_dir : ℝ := if 0 < τ_end then 1 else -1
  have hσ_sq : σ_dir * σ_dir = 1 := by
    dsimp [σ_dir]; split_ifs <;> norm_num
  have hσ_ne : σ_dir ≠ 0 := fun h0 => by rw [h0, mul_zero] at hσ_sq; norm_num at hσ_sq
  let L_end : ℝ := |τ_end|
  have hL_pos : 0 < L_end := abs_pos.mpr hτ_end_ne
  have hτ_end_eq : σ_dir * L_end = τ_end := by
    dsimp [σ_dir, L_end]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · have hneg : τ_end < 0 := lt_of_le_of_ne (not_lt.mp hpos) hτ_end_ne
      rw [neg_one_mul, abs_of_neg hneg, neg_neg]
  have hseg_Jg : ∀ u ∈ Icc (0 : ℝ) L_end, σ_dir * u ∈ J_g := by
    intro u hu
    change s_join + (σ_dir * u) / α ∈ Ioo a_g b_g
    have h0_in : s_join ∈ Ioo a_g b_g := hs_join
    have h1_in : s_join + τ_end / α ∈ Ioo a_g b_g := hτ_end_Jg
    have hconv : Convex ℝ (Ioo a_g b_g) := convex_Ioo a_g b_g
    have hw : (1 - u / L_end) • s_join + (u / L_end) • (s_join + τ_end / α) ∈ Ioo a_g b_g :=
      hconv h0_in h1_in (by have := div_le_one_of_le₀ hu.2 hL_pos.le; linarith)
        (div_nonneg hu.1 hL_pos.le) (by ring)
    have hlin : (1 - u / L_end) • s_join + (u / L_end) • (s_join + τ_end / α) =
        s_join + (σ_dir * u) / α := by
      rw [← hτ_end_eq]
      simp only [smul_eq_mul]
      field_simp [hL_pos.ne']
      ring
    rwa [← hlin]
  let S_good : Set ℝ :=
    {u ∈ Icc (0 : ℝ) L_end | ∀ v ∈ Icc (0 : ℝ) u, σ_dir * v ∈ I_β ∧ η (σ_dir * v) = βU (σ_dir * v)}
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub, hδ₀_eq⟩ :=
    hlocal_eq 0 ⟨h0_Jg, hβ_gen.zero_mem_I⟩ (hη0.trans hβU0.symm) (hη_vel0.trans hβU_vel0.symm)
  let u₀ : ℝ := min L_end (δ₀ / 2)
  have hu₀_pos : 0 < u₀ := lt_min hL_pos (by linarith)
  have hu₀_good : u₀ ∈ S_good := by
    refine ⟨⟨hu₀_pos.le, min_le_left _ _⟩, ?_⟩
    intro v hv
    have hv_lt : |σ_dir * v| < δ₀ := by
      rw [abs_mul, show |σ_dir| = 1 by dsimp [σ_dir]; split_ifs <;> norm_num, one_mul,
          abs_of_nonneg hv.1]
      have : u₀ ≤ δ₀ / 2 := min_le_right _ _
      linarith [hv.2]
    have hmem : σ_dir * v ∈ Ioo (0 - δ₀) (0 + δ₀) := by
      rw [abs_lt] at hv_lt
      exact ⟨by linarith [hv_lt.1], by linarith [hv_lt.2]⟩
    exact ⟨(hδ₀_sub hmem).2, hδ₀_eq hmem⟩
  have hS_bdd : BddAbove S_good := ⟨L_end, fun _ hu => hu.1.2⟩
  let u_sup : ℝ := sSup S_good
  have hu_sup_ge : u₀ ≤ u_sup := le_csSup hS_bdd hu₀_good
  have hu_sup_pos : 0 < u_sup := lt_of_lt_of_le hu₀_pos hu_sup_ge
  have hu_sup_le : u_sup ≤ L_end := csSup_le ⟨u₀, hu₀_good⟩ fun _ hu => hu.1.2
  have hlt_sup_good : ∀ v ∈ Ico (0 : ℝ) u_sup,
      σ_dir * v ∈ I_β ∧ η (σ_dir * v) = βU (σ_dir * v) := by
    intro v hv
    obtain ⟨w, hw_S, hvw⟩ := exists_lt_of_lt_csSup ⟨u₀, hu₀_good⟩ hv.2
    exact hw_S.2 v ⟨hv.1, hvw.le⟩
  -- Show σ_dir * u_sup ∈ I_β (cannot lie in frontier I_β because η has a limit in E!)
  have hu_sup_Iβ : σ_dir * u_sup ∈ I_β := by
    by_contra hnot_in
    have hcl : σ_dir * u_sup ∈ closure I_β := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let v : ℝ := max 0 (u_sup - ε / 2)
      have hv_ico : v ∈ Ico (0 : ℝ) u_sup := ⟨le_max_left _ _, max_lt hu_sup_pos (by linarith)⟩
      refine ⟨σ_dir * v, (hlt_sup_good v hv_ico).1, ?_⟩
      rw [Real.dist_eq, ← mul_sub, abs_mul,
          show |σ_dir| = 1 by dsimp [σ_dir]; split_ifs <;> norm_num, one_mul]
      have hv_ge : u_sup - ε / 2 ≤ v := le_max_right _ _
      rw [abs_of_nonneg (by linarith [hv_ico.2])]
      linarith
    have hfr : σ_dir * u_sup ∈ frontier I_β := by
      rw [frontier, hβ_gen.isOpen_I.interior_eq]
      exact ⟨hcl, hnot_in⟩
    -- Every τ ∈ I_β within distance u_sup of σ_dir * u_sup has τ = σ_dir * v with v ∈ Ioo 0 u_sup
    have hη_cont : ContinuousAt (fun τ => (η τ).1) (σ_dir * u_sup) :=
      ((openSpacetime4_sub_val_smooth U (η (σ_dir * u_sup))).continuousAt.comp
        (hη_geo.1.contMDiffAt (hJ_g_open.mem_nhds
          (hseg_Jg u_sup ⟨hu_sup_pos.le, hu_sup_le⟩))).continuousAt)
    have hev_nhdsWithin :
        β =ᶠ[nhdsWithin (σ_dir * u_sup) I_β] fun τ => (η τ).1 := by
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (σ_dir * u_sup) hu_sup_pos] with τ hτ_ball hτ_Iβ
      rw [Metric.mem_ball, Real.dist_eq] at hτ_ball
      let v : ℝ := σ_dir * τ
      have hτ_eq : τ = σ_dir * v := by
        dsimp [v]; rw [← mul_assoc, hσ_sq, one_mul]
      have hv_dist : |v - u_sup| < u_sup := by
        have : v - u_sup = σ_dir * (τ - σ_dir * u_sup) := by
          dsimp [v]; ring_nf; rw [show σ_dir ^ 2 = 1 by rw [sq, hσ_sq]]; ring
        rw [this, abs_mul, show |σ_dir| = 1 by dsimp [σ_dir]; split_ifs <;> norm_num, one_mul]
        exact hτ_ball
      have hv_pos : 0 < v := by rw [abs_lt] at hv_dist; linarith
      have hv_lt : v < u_sup := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq_uv | hgt
        · rw [← heq_uv] at hτ_eq
          exact hnot_in (hτ_eq ▸ hτ_Iβ)
        · -- Convexity of I_β with 0 ∈ I_β and τ = σ_dir * v ∈ I_β (0 < u_sup < v) forces σ_dir * u_sup ∈ I_β!
          have hconv_mem :
              (1 - u_sup / v) • (0 : ℝ) + (u_sup / v) • τ ∈ I_β :=
            hβ_gen.convex_I hβ_gen.zero_mem_I hτ_Iβ
              (by have := (div_le_one hv_pos).mpr hgt.le; linarith)
              (div_nonneg hu_sup_pos.le hv_pos.le) (by ring)
          have hlin : (1 - u_sup / v) • (0 : ℝ) + (u_sup / v) • τ = σ_dir * u_sup := by
            rw [hτ_eq]; simp only [smul_eq_mul, mul_zero, zero_add]
            field_simp [hv_pos.ne']
          rw [hlin] at hconv_mem
          exact hnot_in hconv_mem
      have hgood := hlt_sup_good v ⟨hv_pos.le, hv_lt⟩
      rw [hτ_eq, ← hβU_val (σ_dir * v) hgood.1, hgood.2]
    have htend : Tendsto β (nhdsWithin (σ_dir * u_sup) I_β) (nhds (η (σ_dir * u_sup)).1) :=
      (hη_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_nhdsWithin.symm
    exact hβ_gen.no_frontier_limit_in_E (σ_dir * u_sup) hfr
      ⟨(η (σ_dir * u_sup)).1, (η (σ_dir * u_sup)).2, htend⟩
  -- Since σ_dir * u_sup ∈ J_g ∩ I_β, continuity gives η = βU and curveVelocity η = curveVelocity βU at σ_dir * u_sup
  have hu_sup_Jg : σ_dir * u_sup ∈ J_g := hseg_Jg u_sup ⟨hu_sup_pos.le, hu_sup_le⟩
  have hpt_sup : η (σ_dir * u_sup) = βU (σ_dir * u_sup) := by
    have hc1 : ContinuousAt (fun v : ℝ => η (σ_dir * v)) u_sup :=
      (hη_geo.1.contMDiffAt (hJ_g_open.mem_nhds hu_sup_Jg)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
    have hc2 : ContinuousAt (fun v : ℝ => βU (σ_dir * v)) u_sup :=
      (hβU_geo.1.contMDiffAt (hβ_gen.isOpen_I.mem_nhds hu_sup_Iβ)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
    have hcl_ico : u_sup ∈ closure (Ico (0 : ℝ) u_sup) := by
      rw [closure_Ico hu_sup_pos.ne]; exact ⟨hu_sup_pos.le, le_rfl⟩
    have _hne_ico : Filter.NeBot (nhdsWithin u_sup (Ico (0 : ℝ) u_sup)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl_ico
    exact tendsto_nhds_unique
      (hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ico 0 u_sup)))
      ((hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ico 0 u_sup))).congr'
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall
          fun v hv => (hlt_sup_good v hv).2.symm)))
  have hvel_sup : (curveVelocity (I := 𝓘(ℝ, Vec4)) η (σ_dir * u_sup) : Vec4) =
      curveVelocity (I := 𝓘(ℝ, Vec4)) βU (σ_dir * u_sup) := by
    have hsm1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => (η τ).1) J_g :=
      (coreGeodesicOn_christoffel_ode4 hE hg_sm hg_lor hmet htor hJ_g_open hη_geo).1
    have hsm2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => (βU τ).1) I_β :=
      (coreGeodesicOn_christoffel_ode4 hE hg_sm hg_lor hmet htor hβ_gen.isOpen_I hβU_geo).1
    have hd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv fun τ => (η τ).1) J_g :=
      contDiffOn_deriv_vec4_qh hJ_g_open hsm1
    have hd2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv fun τ => (βU τ).1) I_β :=
      contDiffOn_deriv_vec4_qh hβ_gen.isOpen_I hsm2
    rw [openSpacetime4_curveVelocity_eq_deriv U
          (hη_geo.1.contMDiffAt (hJ_g_open.mem_nhds hu_sup_Jg)),
        openSpacetime4_curveVelocity_eq_deriv U
          (hβU_geo.1.contMDiffAt (hβ_gen.isOpen_I.mem_nhds hu_sup_Iβ))]
    -- On Ioo 0 u_sup (mapped by σ_dir * ·, an open interval!), (η τ).1 = (βU τ).1, so their derivatives agree!
    let I_open : Set ℝ := (fun v : ℝ => σ_dir * v) '' Ioo (0 : ℝ) u_sup
    have hI_open : IsOpen I_open := by
      have : I_open = (fun τ : ℝ => σ_dir * τ) ⁻¹' Ioo (0 : ℝ) u_sup := by
        ext τ; constructor
        · rintro ⟨v, hv, rfl⟩; simpa [← mul_assoc, hσ_sq] using hv
        · intro hτ; exact ⟨σ_dir * τ, hτ, by dsimp; rw [← mul_assoc, hσ_sq, one_mul]⟩
      rw [this]; exact isOpen_Ioo.preimage (continuous_const.mul continuous_id)
    have hderiv_eq : ∀ v ∈ Ioo (0 : ℝ) u_sup,
        deriv (fun τ => (η τ).1) (σ_dir * v) = deriv (fun τ => (βU τ).1) (σ_dir * v) := by
      intro v hv
      have hmem_I : σ_dir * v ∈ I_open := ⟨v, hv, rfl⟩
      have hev : (fun τ => (η τ).1) =ᶠ[𝓝 (σ_dir * v)] fun τ => (βU τ).1 := by
        filter_upwards [hI_open.mem_nhds hmem_I] with τ hτ_mem
        rcases hτ_mem with ⟨w, hw, hw_eq⟩
        rw [← hw_eq]
        exact congrArg Subtype.val (hlt_sup_good w ⟨hw.1.le, hw.2⟩).2
      exact hev.deriv.self_of_nhds
    have hc1 : ContinuousAt (fun v : ℝ => deriv (fun τ => (η τ).1) (σ_dir * v)) u_sup :=
      (hd1.contDiffAt (hJ_g_open.mem_nhds hu_sup_Jg)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
    have hc2 : ContinuousAt (fun v : ℝ => deriv (fun τ => (βU τ).1) (σ_dir * v)) u_sup :=
      (hd2.contDiffAt (hβ_gen.isOpen_I.mem_nhds hu_sup_Iβ)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
    have hcl_ioo : u_sup ∈ closure (Ioo (0 : ℝ) u_sup) := by
      rw [closure_Ioo hu_sup_pos.ne]; exact ⟨hu_sup_pos.le, le_rfl⟩
    have _hne_ioo : Filter.NeBot (nhdsWithin u_sup (Ioo (0 : ℝ) u_sup)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl_ioo
    exact tendsto_nhds_unique
      (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall
          fun v hv => (hderiv_eq v hv).symm)))
  -- If u_sup < L_end, local_eq extends S_good past u_sup, contradicting u_sup = sSup S_good!
  have hu_sup_eq : u_sup = L_end := by
    by_contra hne
    have hlt : u_sup < L_end := lt_of_le_of_ne hu_sup_le hne
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub, hδ₁_eq⟩ :=
      hlocal_eq (σ_dir * u_sup) ⟨hu_sup_Jg, hu_sup_Iβ⟩ hpt_sup hvel_sup
    let u₁ : ℝ := min L_end (u_sup + δ₁ / 2)
    have hu₁_gt : u_sup < u₁ := lt_min hlt (by linarith)
    have hu₁_good : u₁ ∈ S_good := by
      refine ⟨⟨(hu_sup_pos.trans hu₁_gt).le, min_le_left _ _⟩, ?_⟩
      intro v hv
      by_cases hvs : v < u_sup
      · exact hlt_sup_good v ⟨hv.1, hvs⟩
      · push Not at hvs
        have hv_lt : |σ_dir * v - σ_dir * u_sup| < δ₁ := by
          rw [← mul_sub, abs_mul,
              show |σ_dir| = 1 by dsimp [σ_dir]; split_ifs <;> norm_num, one_mul,
              abs_of_nonneg (by linarith)]
          have : u₁ ≤ u_sup + δ₁ / 2 := min_le_right _ _
          linarith [hv.2]
        have hmem : σ_dir * v ∈ Ioo (σ_dir * u_sup - δ₁) (σ_dir * u_sup + δ₁) := by
          rw [abs_lt] at hv_lt
          exact ⟨by linarith [hv_lt.1], by linarith [hv_lt.2]⟩
        exact ⟨(hδ₁_sub hmem).2, hδ₁_eq hmem⟩
    exact not_lt_of_ge (le_csSup hS_bdd hu₁_good) hu₁_gt
  -- Hence τ_end = σ_dir * L_end ∈ I_β and η τ_end = βU τ_end!
  rw [hu_sup_eq, hτ_end_eq] at hu_sup_Iβ hpt_sup
  have hval_end : (g_curve s_end).1 = β τ_end := by
    have h1 : (η τ_end).1 = (g_curve s_end).1 := by
      dsimp [η, τ_end]
      congr 2
      field_simp [hα_ne]; ring
    rw [← h1, hpt_sup, hβU_val τ_end hu_sup_Iβ]
  apply hend_out
  rw [hval_end]
  exact hβ_in_K₀ τ_end hu_sup_Iβ

/-! ### 2. Chruściel–Galloway Invariant Quasi-Horizon Exclusion (`arXiv:1004.0513v1`, Thm 2.5) -/

/-- Gluing two collinear zero-proper-time future-null geodesic pieces `c` (from `p₁U` to `rU`) and
`e` (from `rU` to `p₂U`) that cross a local leaf `ℝ × {ψ = 0} ⊆ ℝ × K₀` transversely at `rU`
contradicts `no_sphere_flight_time_minimizing_null_geodesic`. -/
lemma glue_transverse_null_geodesics_sphere_contradiction
    {D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4
      (TangentSpace 𝓘(ℝ, Vec4) : OpenSpacetime4 S.exteriorDomain S.isOpen_exteriorDomain → Type _)}
    (hreg : ∀ W : Set (OpenSpacetime4 S.exteriorDomain S.isOpen_exteriorDomain),
      IsOpen W → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun W)
    (hmet : (coreLorentzianMetric4 S.isOpen_exteriorDomain
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient)
      (fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy))).toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    {R t₁ t₂ : ℝ} (hR : S.asympRadius ≤ R)
    {y₁ y₂ q_star : Vec3} (hy₁ : ‖y₁‖ = R) (hy₂ : ‖y₂‖ = R)
    {K₀ V_q : Set Vec3} {ψ : Vec3 → ℝ}
    (hVq_open : IsOpen V_q) (hq_Vq : q_star ∈ V_q)
    (hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ V_q) (hψ_q : ψ q_star = 0)
    (hψ_zero_in_K₀ : ∀ q ∈ V_q, ψ q = 0 → q ∈ K₀)
    (hmin_flight : ∀ (t₁' t₂' : ℝ) (y₁' y₂' q' : Vec3),
      ‖y₁'‖ = R → ‖y₂'‖ = R → q' ∈ K₀ →
      CausalIn4 S.g S.ϑ S.exteriorDomain
        (S.endMap4 (spacetimePoint4 t₁' y₁')) (spacetimePoint4 0 q') →
      CausalIn4 S.g S.ϑ S.exteriorDomain
        (spacetimePoint4 0 q') (S.endMap4 (spacetimePoint4 t₂' y₂')) →
      t₂ - t₁ ≤ t₂' - t₁')
    {p₁U rU p₂U : OpenSpacetime4 S.exteriorDomain S.isOpen_exteriorDomain}
    (hp₁_val : p₁U.1 = S.endMap4 (spacetimePoint4 t₁ y₁))
    (hr_val : rU.1 = spacetimePoint4 0 q_star)
    (hp₂_val : p₂U.1 = S.endMap4 (spacetimePoint4 t₂ y₂))
    (c : SmoothCurvePiece 𝓘(ℝ, Vec4) p₁U rU)
    (e : SmoothCurvePiece 𝓘(ℝ, Vec4) rU p₂U)
    (hc_caus : c.IsFutureCausal (coreTimeOrientation4 S.isOpen_exteriorDomain
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient)
      (fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy))
      S.ϑ_smooth S.ϑ_timelike_gradient))
    (he_caus : e.IsFutureCausal (coreTimeOrientation4 S.isOpen_exteriorDomain
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient)
      (fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy))
      S.ϑ_smooth S.ϑ_timelike_gradient))
    (hc_geod : c.IsAffineGeodesic D) (he_geod : e.IsAffineGeodesic D)
    (hc_zero : c.properTime (coreLorentzianMetric4 S.isOpen_exteriorDomain
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient)
      (fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy))) = 0)
    (he_zero : e.properTime (coreLorentzianMetric4 S.isOpen_exteriorDomain
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient)
      (fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy))) = 0)
    (hc_trans : dirDeriv4 (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star)
      (deriv (fun u => (c.curve u).1) c.finish) ≠ 0)
    {s_pos : ℝ} (hs_pos : 0 < s_pos)
    (hvel_prop : (curveVelocity (I := 𝓘(ℝ, Vec4)) e.curve e.start : Vec4) =
      s_pos • (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.finish : Vec4)) :
    False := by
  classical
  have hE := S.isOpen_exteriorDomain
  let hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.g y μ ν) S.exteriorDomain :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient
  let hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy)
  let U := OpenSpacetime4 S.exteriorDomain hE
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let T_or := coreTimeOrientation4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
  let r : Vec4 := spacetimePoint4 0 q_star
  let Ψ : Vec4 → ℝ := fun x => ψ (spatialProj4 x)
  let c_raw : ℝ → Vec4 := fun u => (c.curve u).1
  have hc_fin_eq : c_raw c.finish = r := (congrArg Subtype.val c.finish_eq).trans hr_val
  obtain ⟨a_c, b_c, ha_c, hb_c, hgeo_c, hsm_c, hacc_c, hnull_c, hfut_c⟩ :=
    S.affine_zero_properTime_null_and_future4 hmet htor c hc_caus hc_geod hc_zero
  let a_rep : ℝ := s_pos⁻¹
  let b_rep : ℝ := e.start - a_rep * c.finish
  have ha_rep_pos : 0 < a_rep := inv_pos.mpr hs_pos
  let e' := e.affineReparam a_rep b_rep ha_rep_pos
  have hjoin : c.finish = e'.start := by
    change c.finish = (e.start - b_rep) / a_rep
    dsimp [b_rep]; field_simp [ha_rep_pos.ne']; ring
  have he'v := e.affineReparam_velocity a_rep b_rep ha_rep_pos
    (t := e'.start) ⟨le_rfl, e'.ordered.le⟩
  have hpEq : a_rep * e'.start + b_rep = e.start := by rw [← hjoin]; dsimp [b_rep]; ring
  rw [hpEq, hvel_prop, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul] at he'v
  obtain ⟨l_e', u_e', hl_e', hu_e', hgeo_e'⟩ := e.affineReparam_geodesic he_geod a_rep b_rep ha_rep_pos
  have he'_caus : e'.IsFutureCausal T_or := e.affineReparam_causal he_caus a_rep b_rep ha_rep_pos
  have he'_zero : e'.properTime G = 0 :=
    (e.affineReparam_properTime (G := G) a_rep b_rep ha_rep_pos).trans he_zero
  obtain ⟨a_e2, b_e2, ha_e2, hb_e2, hgeo_e2, hsm_e2, hacc_e2, hnull_e2, hfut_e2⟩ :=
    S.affine_zero_properTime_null_and_future4 hmet htor e' he'_caus
      ⟨l_e', u_e', hl_e', hu_e', hgeo_e'⟩ he'_zero
  let s_mid : ℝ := c.finish
  have hs_mid_c : s_mid ∈ Ioo a_c b_c := ⟨ha_c.trans c.ordered, hb_c⟩
  have hs_mid_e2 : s_mid ∈ Ioo a_e2 b_e2 := by
    change c.finish ∈ Ioo a_e2 b_e2; rw [hjoin]; exact ⟨ha_e2, e'.ordered.trans hb_e2⟩
  have hbase_eq : c.curve s_mid = e'.curve s_mid :=
    c.finish_eq.trans (by simpa only [s_mid, hjoin] using e'.start_eq.symm)
  have hvel_mid : (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve s_mid : Vec4) =
      curveVelocity (I := 𝓘(ℝ, Vec4)) e'.curve s_mid := by
    change (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.finish : Vec4) =
      curveVelocity (I := 𝓘(ℝ, Vec4)) e'.curve c.finish
    rw [hjoin] at he'v ⊢; exact he'v.symm
  let ch_mid := chartAt Vec4 rU
  have hch_mid_atl : ch_mid ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U :=
    IsManifold.chart_mem_maximalAtlas rU
  obtain ⟨δ_m, hδ_m_pos, hsub_m⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_Ioo.mem_nhds hs_mid_c) (isOpen_Ioo.mem_nhds hs_mid_e2))
  let J_mid := Ioo (s_mid - δ_m) (s_mid + δ_m)
  have hJ_mid_sub : J_mid ⊆ Ioo a_c b_c ∩ Ioo a_e2 b_e2 := by
    intro t ht
    dsimp [J_mid] at ht
    apply hsub_m
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs_mid_Jm : s_mid ∈ J_mid := ⟨by linarith, by linarith⟩
  have hcommon : EqOn c.curve e'.curve J_mid :=
    chart_geodesic_eqOn D hreg ch_mid hch_mid_atl hs_mid_Jm
      ⟨hgeo_c.1.mono fun _ h => (hJ_mid_sub h).1,
       fun d hd t ht hc => hgeo_c.2 d hd t (hJ_mid_sub ht).1 hc⟩
      ⟨hgeo_e2.1.mono fun _ h => (hJ_mid_sub h).2,
       fun d hd t ht hc => hgeo_e2.2 d hd t (hJ_mid_sub ht).2 hc⟩
      (fun _ _ => by simp [ch_mid, TopologicalSpace.Opens.chartAt_eq])
      (fun _ _ => by simp [ch_mid, TopologicalSpace.Opens.chartAt_eq])
      hbase_eq (by unfold chartVelocity; rw [hbase_eq, hvel_mid])
  let g_glued : ℝ → U := fun t => if t ≤ s_mid then c.curve t else e'.curve t
  let g_raw : ℝ → Vec4 := fun t => (g_glued t).1
  let e'_raw : ℝ → Vec4 := fun t => (e'.curve t).1
  have hgerm_c : ∀ t ≤ s_mid, g_raw =ᶠ[𝓝 t] c_raw := by
    intro t ht
    rcases ht.eq_or_lt with rfl | hlt
    · filter_upwards [isOpen_Ioo.mem_nhds hs_mid_Jm] with u hu
      dsimp [g_raw, g_glued, c_raw]
      split_ifs
      · rfl
      · exact congrArg Subtype.val (hcommon hu).symm
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with u (hu : u < s_mid)
      dsimp [g_raw, g_glued, c_raw]
      split_ifs with hle
      · rfl
      · exact (hle hu.le).elim
  have hgerm_e' : ∀ t ≥ s_mid, g_raw =ᶠ[𝓝 t] e'_raw := by
    intro t ht
    rcases ht.eq_or_lt with h_eq | hlt
    · rw [← h_eq]
      filter_upwards [isOpen_Ioo.mem_nhds hs_mid_Jm] with u hu
      dsimp [g_raw, g_glued, e'_raw]
      split_ifs
      · exact congrArg Subtype.val (hcommon hu)
      · rfl
    · filter_upwards [isOpen_Ioi.mem_nhds hlt] with u (hu : s_mid < u)
      dsimp [g_raw, g_glued, e'_raw]
      split_ifs with hle
      · exact (not_le.mpr hu hle).elim
      · rfl
  have hg_sm_on : ContDiffOn ℝ (⊤ : ℕ∞) g_raw (Ioo a_c b_e2) := by
    intro t ht
    by_cases hle : t ≤ s_mid
    · exact ((hsm_c.contDiffAt (isOpen_Ioo.mem_nhds ⟨ht.1, hle.trans_lt hb_c⟩)).congr_of_eventuallyEq
        (hgerm_c t hle)).contDiffWithinAt
    · have hge : s_mid ≤ t := le_of_not_ge hle
      exact ((hsm_e2.contDiffAt (isOpen_Ioo.mem_nhds ⟨hs_mid_e2.1.trans_le hge, ht.2⟩)).congr_of_eventuallyEq
        (hgerm_e' t hge)).contDiffWithinAt
  have hg_maps_on : MapsTo g_raw (Ioo a_c b_e2) S.exteriorDomain := fun t _ => (g_glued t).2
  have hg_acc_on : ∀ t ∈ Ioo a_c b_e2,
      covAccelVec4 S.g (g_raw t) (deriv g_raw t) (deriv (deriv g_raw) t) = 0 := by
    intro t ht
    by_cases hle : t ≤ s_mid
    · have hg := hgerm_c t hle
      rw [hg.self_of_nhds, hg.deriv.self_of_nhds, hg.deriv.deriv.self_of_nhds]
      exact hacc_c t ⟨ht.1, hle.trans_lt hb_c⟩
    · have hge : s_mid ≤ t := le_of_not_ge hle
      have hg := hgerm_e' t hge
      rw [hg.self_of_nhds, hg.deriv.self_of_nhds, hg.deriv.deriv.self_of_nhds]
      exact hacc_e2 t ⟨hs_mid_e2.1.trans_le hge, ht.2⟩
  have hg_null_on : ∀ t ∈ Ioo a_c b_e2,
      quadForm4 (S.g (g_raw t)) (deriv g_raw t) = 0 := by
    intro t ht
    by_cases hle : t ≤ s_mid
    · have hg := hgerm_c t hle
      rw [hg.self_of_nhds, hg.deriv.self_of_nhds]
      exact hnull_c t ⟨ht.1, hle.trans_lt hb_c⟩
    · have hge : s_mid ≤ t := le_of_not_ge hle
      have hg := hgerm_e' t hge
      rw [hg.self_of_nhds, hg.deriv.self_of_nhds]
      exact hnull_e2 t ⟨hs_mid_e2.1.trans_le hge, ht.2⟩
  have he'_fin_gt_st : c.start < e'.finish := c.ordered.trans (hjoin.symm ▸ e'.ordered)
  have hg_fut_icc : ∀ t ∈ Icc c.start e'.finish,
      0 < dirDeriv4 S.ϑ (g_raw t) (deriv g_raw t) := by
    intro t ht
    by_cases hle : t ≤ s_mid
    · have hg := hgerm_c t hle
      rw [hg.self_of_nhds, hg.deriv.self_of_nhds]
      exact (hfut_c t ⟨ht.1, hle⟩).1
    · have hge : s_mid ≤ t := le_of_not_ge hle
      have hg := hgerm_e' t hge
      rw [hg.self_of_nhds, hg.deriv.self_of_nhds]
      exact (hfut_e2 t ⟨hjoin ▸ hge, ht.2⟩).1
  let L_tot : ℝ := e'.finish - c.start
  have hL_tot_pos : 0 < L_tot := sub_pos.mpr he'_fin_gt_st
  let γ : ℝ → Vec4 := fun s => g_raw (L_tot * s + c.start)
  let δ_dom : ℝ := min ((c.start - a_c) / (2 * L_tot)) ((b_e2 - e'.finish) / (2 * L_tot))
  have hδ_dom_pos : 0 < δ_dom :=
    lt_min (div_pos (sub_pos.mpr ha_c) (by positivity))
      (div_pos (sub_pos.mpr hb_e2) (by positivity))
  have hlin_maps : MapsTo (fun s : ℝ => L_tot * s + c.start)
      (Ioo (-δ_dom) (1 + δ_dom)) (Ioo a_c b_e2) := by
    intro s hs
    constructor
    · have h1 : δ_dom ≤ (c.start - a_c) / (2 * L_tot) := min_le_left _ _
      have h2 : δ_dom * (2 * L_tot) ≤ c.start - a_c := (le_div_iff₀ (by positivity)).mp h1
      have h3 : L_tot * (-δ_dom) < L_tot * s := mul_lt_mul_of_pos_left hs.1 hL_tot_pos
      linarith
    · have h1 : δ_dom ≤ (b_e2 - e'.finish) / (2 * L_tot) := min_le_right _ _
      have h2 : δ_dom * (2 * L_tot) ≤ b_e2 - e'.finish := (le_div_iff₀ (by positivity)).mp h1
      have h3 : L_tot * 1 + c.start = e'.finish := by dsimp [L_tot]; ring
      have h4 : L_tot * s < L_tot * (1 + δ_dom) := mul_lt_mul_of_pos_left hs.2 hL_tot_pos
      linarith
  have hγ_sm_dom : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ_dom) (1 + δ_dom)) :=
    hg_sm_on.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn hlin_maps
  have hγ'_eq : ∀ s ∈ Ioo (-δ_dom) (1 + δ_dom),
      deriv γ s = L_tot • deriv g_raw (L_tot * s + c.start) := by
    intro s hs
    have hd_g : DifferentiableAt ℝ g_raw (L_tot * s + c.start) :=
      contDiffAt_differentiableAt_qh (hg_sm_on.contDiffAt (isOpen_Ioo.mem_nhds (hlin_maps hs)))
    have hd_lin : HasDerivAt (fun u : ℝ => L_tot * u + c.start) L_tot s := by
      simpa using ((hasDerivAt_id s).const_mul L_tot).add_const c.start
    exact (hd_g.hasDerivAt.scomp s hd_lin).deriv
  have hγ''_eq : ∀ s ∈ Ioo (-δ_dom) (1 + δ_dom),
      deriv (deriv γ) s = (L_tot * L_tot) • deriv (deriv g_raw) (L_tot * s + c.start) := by
    intro s hs
    have hg'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv g_raw) (Ioo a_c b_e2) :=
      contDiffOn_deriv_vec4_qh isOpen_Ioo hg_sm_on
    have hd_g' : DifferentiableAt ℝ (deriv g_raw) (L_tot * s + c.start) :=
      contDiffAt_differentiableAt_qh (hg'_sm.contDiffAt (isOpen_Ioo.mem_nhds (hlin_maps hs)))
    have hd_lin : HasDerivAt (fun u : ℝ => L_tot * u + c.start) L_tot s := by
      simpa using ((hasDerivAt_id s).const_mul L_tot).add_const c.start
    have hev : deriv γ =ᶠ[𝓝 s] fun u => L_tot • deriv g_raw (L_tot * u + c.start) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact hγ'_eq u hu
    have hcomp := ((hd_g'.hasDerivAt.scomp s hd_lin).const_smul L_tot).congr_of_eventuallyEq hev
    rw [smul_smul] at hcomp
    exact hcomp.deriv
  have hfut_γ_icc : ∀ s ∈ Icc (0 : ℝ) 1, 0 < dirDeriv4 S.ϑ (γ s) (deriv γ s) := by
    intro s hs
    have hs_dom : s ∈ Ioo (-δ_dom) (1 + δ_dom) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hγ'_eq s hs_dom]
    have hlin_icc : L_tot * s + c.start ∈ Icc c.start e'.finish := by
      refine ⟨?_, ?_⟩
      · have := mul_nonneg hL_tot_pos.le hs.1; linarith
      · have := mul_le_mul_of_nonneg_left hs.2 hL_tot_pos.le; dsimp [L_tot] at this; linarith
    have hdir_smul : dirDeriv4 S.ϑ (γ s) (L_tot • deriv g_raw (L_tot * s + c.start)) =
        L_tot * dirDeriv4 S.ϑ (g_raw (L_tot * s + c.start)) (deriv g_raw (L_tot * s + c.start)) := by
      unfold dirDeriv4; dsimp [γ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by change (L_tot * _) * _ = L_tot * (_ * _); ring
    rw [hdir_smul]
    exact mul_pos hL_tot_pos (hg_fut_icc _ hlin_icc)
  have hdir_cont : ContinuousOn (fun s => dirDeriv4 S.ϑ (γ s) (deriv γ s))
      (Ioo (-δ_dom) (1 + δ_dom)) := by
    have hγ'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) (Ioo (-δ_dom) (1 + δ_dom)) :=
      contDiffOn_deriv_vec4_qh isOpen_Ioo hγ_sm_dom
    unfold dirDeriv4
    refine continuousOn_finsetSum _ fun μ _ => ?_
    have h1 : ContinuousOn (fun s => deriv γ s μ) (Ioo (-δ_dom) (1 + δ_dom)) :=
      (vec4CoordCLM μ).continuous.comp_continuousOn hγ'_sm.continuousOn
    have hp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ S.ϑ) S.exteriorDomain := by
      have heq : EqOn (fun x => (fderiv ℝ S.ϑ x) (basisVec4 μ)) (pderiv4 μ S.ϑ) S.exteriorDomain := by
        intro x hx
        have hd : DifferentiableAt ℝ S.ϑ x :=
          contDiffAt_differentiableAt_qh (S.ϑ_smooth.contDiffAt (hE.mem_nhds hx))
        dsimp only
        rw [fderiv_apply_eq_sum_pderiv4_qh hd (basisVec4 μ)]
        simp [basisVec4_coord_ite]
      exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.comp_contDiffOn
        (S.ϑ_smooth.fderiv_of_isOpen hE (m := (⊤ : ℕ∞)) (by simp)))).congr heq
    have h2 : ContinuousOn (fun s => pderiv4 μ S.ϑ (γ s)) (Ioo (-δ_dom) (1 + δ_dom)) :=
      hp_sm.continuousOn.comp hγ_sm_dom.continuousOn (fun s hs => hg_maps_on (hlin_maps hs))
    exact h1.mul h2
  have h0_dom : (0 : ℝ) ∈ Ioo (-δ_dom) (1 + δ_dom) := ⟨by linarith, by linarith⟩
  have h1_dom : (1 : ℝ) ∈ Ioo (-δ_dom) (1 + δ_dom) := ⟨by linarith, by linarith⟩
  obtain ⟨δ_f0, hδ_f0_pos, hball_f0⟩ := Metric.eventually_nhds_iff.mp
    ((hdir_cont.continuousAt (isOpen_Ioo.mem_nhds h0_dom)).eventually
      (lt_mem_nhds (hfut_γ_icc 0 ⟨le_rfl, zero_le_one⟩)))
  obtain ⟨δ_f1, hδ_f1_pos, hball_f1⟩ := Metric.eventually_nhds_iff.mp
    ((hdir_cont.continuousAt (isOpen_Ioo.mem_nhds h1_dom)).eventually
      (lt_mem_nhds (hfut_γ_icc 1 ⟨zero_le_one, le_rfl⟩)))
  let δ_γ : ℝ := min δ_dom (min (δ_f0 / 2) (δ_f1 / 2))
  have hδ_γ_pos : 0 < δ_γ := lt_min hδ_dom_pos (lt_min (by linarith) (by linarith))
  have hsub_dom : Ioo (-δ_γ) (1 + δ_γ) ⊆ Ioo (-δ_dom) (1 + δ_dom) := by
    intro s hs
    have hle : δ_γ ≤ δ_dom := min_le_left _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hγ_geod : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ),
      covAccelVec4 S.g (γ s) (deriv γ s) (deriv (deriv γ) s) = 0 := by
    intro s hs
    have hs_d := hsub_dom hs
    rw [hγ'_eq s hs_d, hγ''_eq s hs_d]
    have hzero := hg_acc_on (L_tot * s + c.start) (hlin_maps hs_d)
    ext σ
    change ((L_tot * L_tot) • deriv (deriv g_raw) (L_tot * s + c.start)) σ +
      ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 S.g (g_raw (L_tot * s + c.start)) σ α ν *
        (L_tot • deriv g_raw (L_tot * s + c.start)) α *
        (L_tot • deriv g_raw (L_tot * s + c.start)) ν = 0
    have hzσ : (covAccelVec4 S.g (g_raw (L_tot * s + c.start))
        (deriv g_raw (L_tot * s + c.start))
        (deriv (deriv g_raw) (L_tot * s + c.start))) σ = 0 := by
      rw [hzero]; rfl
    change deriv (deriv g_raw) (L_tot * s + c.start) σ +
      ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 S.g (g_raw (L_tot * s + c.start)) σ α ν *
        deriv g_raw (L_tot * s + c.start) α *
        deriv g_raw (L_tot * s + c.start) ν = 0 at hzσ
    have hfactor :
        ((L_tot * L_tot) • deriv (deriv g_raw) (L_tot * s + c.start)) σ +
          ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 S.g (g_raw (L_tot * s + c.start)) σ α ν *
            (L_tot • deriv g_raw (L_tot * s + c.start)) α *
            (L_tot • deriv g_raw (L_tot * s + c.start)) ν =
        (L_tot * L_tot) *
          (deriv (deriv g_raw) (L_tot * s + c.start) σ +
            ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 S.g (g_raw (L_tot * s + c.start)) σ α ν *
              deriv g_raw (L_tot * s + c.start) α *
              deriv g_raw (L_tot * s + c.start) ν) := by
      simp only [vec4_smul_coord_qh]
      rw [mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hfactor, hzσ, mul_zero]
  have hγ_null : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ), quadForm4 (S.g (γ s)) (deriv γ s) = 0 := by
    intro s hs
    have hs_d := hsub_dom hs
    rw [hγ'_eq s hs_d]
    have h0 := hg_null_on (L_tot * s + c.start) (hlin_maps hs_d)
    unfold quadForm4
    rw [bilinForm4_smul_left_qh, bilinForm4_smul_right_qh]
    change L_tot * (L_tot * quadForm4 (S.g (g_raw (L_tot * s + c.start)))
      (deriv g_raw (L_tot * s + c.start))) = 0
    rw [h0, mul_zero, mul_zero]
  have hγ_fut : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ), 0 < dirDeriv4 S.ϑ (γ s) (deriv γ s) := by
    intro s hs
    by_cases hs0 : s < 0
    · apply hball_f0
      rw [Real.dist_eq, sub_zero, abs_of_neg hs0]
      have : δ_γ ≤ δ_f0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hs.1]
    · by_cases hs1 : 1 < s
      · apply hball_f1
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
        have : δ_γ ≤ δ_f1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith [hs.2]
      · exact hfut_γ_icc s ⟨not_lt.mp hs0, not_lt.mp hs1⟩
  have hγ0 : γ 0 = S.endMap4 (spacetimePoint4 t₁ y₁) := by
    dsimp [γ, g_raw, g_glued]; rw [mul_zero, zero_add]
    have hle : c.start ≤ s_mid := c.ordered.le
    split_ifs
    exact (congrArg Subtype.val c.start_eq).trans hp₁_val
  have hsmid_lt_efin : s_mid < e'.finish := by
    dsimp [s_mid]; rw [hjoin]; exact e'.ordered
  have hγ1 : γ 1 = S.endMap4 (spacetimePoint4 t₂ y₂) := by
    have h1_eq : L_tot * 1 + c.start = e'.finish := by dsimp [L_tot]; ring
    dsimp [γ, g_raw, g_glued]; rw [h1_eq]
    have hnle : ¬ e'.finish ≤ s_mid := not_le.mpr hsmid_lt_efin
    split_ifs
    exact (congrArg Subtype.val e'.finish_eq).trans hp₂_val
  let s_star : ℝ := (s_mid - c.start) / L_tot
  have hs_star_ioo : s_star ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (sub_pos.mpr c.ordered) hL_tot_pos, ?_⟩
    rw [div_lt_one hL_tot_pos]; dsimp [L_tot]
    linarith [hsmid_lt_efin]
  have hlin_star : L_tot * s_star + c.start = s_mid := by
    dsimp [s_star]; field_simp [hL_tot_pos.ne']; ring
  have hγ_star : γ s_star = r := by
    dsimp [γ, g_raw, g_glued]; rw [hlin_star]
    have hle : s_mid ≤ s_mid := le_rfl
    split_ifs
    exact hc_fin_eq
  have hΨ_cd_r : ContDiffAt ℝ (⊤ : ℕ∞) Ψ r :=
    (hψ_cd.contDiffAt (hVq_open.mem_nhds
      (by simpa [r, spatialProj4_spacetimePoint4_e4] using hq_Vq))).comp
      r contDiff_spatialProj4_e4.contDiffAt
  have hΨ_d_r : DifferentiableAt ℝ Ψ r := contDiffAt_differentiableAt_qh hΨ_cd_r
  have hΨr_zero : Ψ r = 0 := by dsimp [Ψ, r]; rw [spatialProj4_spacetimePoint4_e4, hψ_q]
  have hΨγ_hd : HasDerivAt (fun s => Ψ (γ s))
      (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish)) s_star := by
    have hs_dom : s_star ∈ Ioo (-δ_dom) (1 + δ_dom) :=
      ⟨by linarith [hs_star_ioo.1], by linarith [hs_star_ioo.2]⟩
    have hγ_hd : HasDerivAt γ (deriv γ s_star) s_star :=
      (contDiffAt_differentiableAt_qh (hγ_sm_dom.contDiffAt (isOpen_Ioo.mem_nhds hs_dom))).hasDerivAt
    have hcomp := (show HasFDerivAt Ψ (fderiv ℝ Ψ r) (γ s_star) by
      rw [hγ_star]; exact hΨ_d_r.hasFDerivAt).comp_hasDerivAt s_star hγ_hd
    rw [← dirDeriv4_eq_fderiv_apply (deriv γ s_star), hγ'_eq s_star hs_dom, hlin_star,
        (hgerm_c s_mid le_rfl).deriv.self_of_nhds] at hcomp
    have hsmul : dirDeriv4 Ψ r (L_tot • deriv c_raw s_mid) =
        L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish) := by
      unfold dirDeriv4; dsimp [s_mid]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by change (L_tot * _) * _ = L_tot * (_ * _); ring
    rwa [hsmul] at hcomp
  have hdΨ_ne : L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish) ≠ 0 :=
    mul_ne_zero hL_tot_pos.ne' hc_trans
  obtain ⟨r_Vq, hr_Vq_pos, hball_Vq⟩ :=
    Metric.isOpen_iff.mp (isOpen_stationaryCylinder4_e4 hVq_open) r
      (by change spatialProj4 r ∈ V_q; dsimp [r]; rwa [spatialProj4_spacetimePoint4_e4])
  have hγ_cont_star : ContinuousAt γ s_star :=
    (hγ_sm_dom.contDiffAt (isOpen_Ioo.mem_nhds
      ⟨by linarith [hs_star_ioo.1], by linarith [hs_star_ioo.2]⟩)).continuousAt
  obtain ⟨δ_b1, hδ_b1_pos, hball_b1⟩ := Metric.eventually_nhds_iff.mp
    (hγ_cont_star.eventually (Metric.ball_mem_nhds (γ s_star) (half_pos hr_Vq_pos)))
  have hev_left : ∀ᶠ s : ℝ in nhdsWithin s_star (Iio s_star),
      Ψ (γ s) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish)) < 0 := by
    have hlim : Tendsto (fun s => (s - s_star)⁻¹ * (Ψ (γ s) - Ψ (γ s_star)))
        (nhdsWithin s_star (Iio s_star))
        (nhds (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hΨγ_hd
      exact hΨγ_hd.mono_left (nhdsWithin_mono _ fun s (hs : s < s_star) => ne_of_lt hs)
    have hev_mul := (hlim.mul tendsto_const_nhds).eventually
      (lt_mem_nhds (mul_self_pos.mpr hdΨ_ne))
    rw [eventually_nhdsWithin_iff] at hev_mul ⊢
    filter_upwards [hev_mul] with s hmul hs_lt
    have hmul' := hmul hs_lt
    rw [hγ_star, hΨr_zero, sub_zero] at hmul'
    have hinv_neg : (s - s_star)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hs_lt)
    have hrew : (s - s_star)⁻¹ * Ψ (γ s) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish)) =
        (s - s_star)⁻¹ * (Ψ (γ s) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish))) := by ring
    rw [hrew] at hmul'
    by_contra hge; push Not at hge
    have := mul_nonpos_of_nonpos_of_nonneg hinv_neg.le hge
    linarith
  have hev_right : ∀ᶠ s : ℝ in nhdsWithin s_star (Ioi s_star),
      0 < Ψ (γ s) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish)) := by
    have hlim : Tendsto (fun s => (s - s_star)⁻¹ * (Ψ (γ s) - Ψ (γ s_star)))
        (nhdsWithin s_star (Ioi s_star))
        (nhds (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hΨγ_hd
      exact hΨγ_hd.mono_left (nhdsWithin_mono _ fun s (hs : s_star < s) => ne_of_gt hs)
    have hev_mul := (hlim.mul tendsto_const_nhds).eventually
      (lt_mem_nhds (mul_self_pos.mpr hdΨ_ne))
    rw [eventually_nhdsWithin_iff] at hev_mul ⊢
    filter_upwards [hev_mul] with s hmul hs_gt
    have hmul' := hmul hs_gt
    rw [hγ_star, hΨr_zero, sub_zero] at hmul'
    have hinv_pos : 0 < (s - s_star)⁻¹ := inv_pos.mpr (sub_pos.mpr hs_gt)
    have hrew : (s - s_star)⁻¹ * Ψ (γ s) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish)) =
        (s - s_star)⁻¹ * (Ψ (γ s) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish))) := by ring
    rw [hrew] at hmul'
    exact pos_of_mul_pos_right hmul' hinv_pos.le
  rw [eventually_nhdsWithin_iff] at hev_left hev_right
  obtain ⟨δ_l, hδ_l_pos, hball_l⟩ := Metric.eventually_nhds_iff.mp hev_left
  obtain ⟨δ_r, hδ_r_pos, hball_r⟩ := Metric.eventually_nhds_iff.mp hev_right
  let δ_cr : ℝ := min (min (s_star / 2) ((1 - s_star) / 2))
    (min (δ_b1 / 2) (min (δ_l / 2) (δ_r / 2)))
  have hδ_cr_pos : 0 < δ_cr :=
    lt_min (lt_min (half_pos hs_star_ioo.1) (half_pos (sub_pos.mpr hs_star_ioo.2)))
      (lt_min (half_pos hδ_b1_pos) (lt_min (half_pos hδ_l_pos) (half_pos hδ_r_pos)))
  let s_lo : ℝ := s_star - δ_cr
  let s_hi : ℝ := s_star + δ_cr
  have hs_lo_pos : 0 < s_lo := by
    have : δ_cr ≤ s_star / 2 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [s_lo]; linarith
  have hs_hi_lt1 : s_hi < 1 := by
    have : δ_cr ≤ (1 - s_star) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [s_hi]; linarith
  have hs_lo_lt_hi : s_lo < s_hi := by dsimp [s_lo, s_hi]; linarith
  have hγ_in_half : ∀ s ∈ Icc s_lo s_hi, dist (γ s) r < r_Vq / 2 := by
    intro s hs
    have hdist_s : dist s s_star < δ_b1 := by
      rw [Real.dist_eq, abs_lt]
      have : δ_cr ≤ δ_b1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by dsimp [s_lo] at hs; linarith [hs.1], by dsimp [s_hi] at hs; linarith [hs.2]⟩
    have hb := hball_b1 hdist_s
    rw [hγ_star] at hb
    exact hb
  have hΨ_lo_hi_neg : Ψ (γ s_lo) * Ψ (γ s_hi) < 0 := by
    have hl : Ψ (γ s_lo) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish)) < 0 := by
      refine hball_l ?_ (show s_lo < s_star by dsimp [s_lo]; linarith)
      rw [Real.dist_eq]; dsimp [s_lo]
      have : s_star - δ_cr - s_star = -δ_cr := by ring
      rw [this, abs_neg, abs_of_pos hδ_cr_pos]
      have : δ_cr ≤ δ_l / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hr_s : 0 < Ψ (γ s_hi) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish)) := by
      refine hball_r ?_ (show s_star < s_hi by dsimp [s_hi]; linarith)
      rw [Real.dist_eq]; dsimp [s_hi]
      rw [add_sub_cancel_left, abs_of_pos hδ_cr_pos]
      have : δ_cr ≤ δ_r / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have hprod : (Ψ (γ s_lo) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish))) *
        (Ψ (γ s_hi) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish))) < 0 :=
      mul_neg_of_neg_of_pos hl hr_s
    have hrew : (Ψ (γ s_lo) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish))) *
        (Ψ (γ s_hi) * (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish))) =
        (Ψ (γ s_lo) * Ψ (γ s_hi)) * ((L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish)) *
          (L_tot * dirDeriv4 Ψ r (deriv c_raw c.finish))) := by ring
    rw [hrew] at hprod
    by_contra hge; push Not at hge
    have := mul_nonneg hge (mul_self_pos.mpr hdΨ_ne).le
    linarith
  have hΨ_cont_on : ContinuousOn Ψ (stationaryCylinder4 V_q) :=
    hψ_cd.continuousOn.comp continuous_spatialProj4_e4.continuousOn (fun _ hx => hx)
  have hγ_lo_Vq : γ s_lo ∈ stationaryCylinder4 V_q :=
    hball_Vq (lt_trans (hγ_in_half s_lo ⟨le_rfl, hs_lo_lt_hi.le⟩) (by linarith))
  have hγ_hi_Vq : γ s_hi ∈ stationaryCylinder4 V_q :=
    hball_Vq (lt_trans (hγ_in_half s_hi ⟨hs_lo_lt_hi.le, le_rfl⟩) (by linarith))
  have hΨ_prod_cont : ContinuousAt (fun z : Vec4 × Vec4 => Ψ z.1 * Ψ z.2) (γ s_lo, γ s_hi) :=
    ((hΨ_cont_on.continuousAt
      ((isOpen_stationaryCylinder4_e4 hVq_open).mem_nhds hγ_lo_Vq)).comp
      (x := (γ s_lo, γ s_hi)) continuous_fst.continuousAt).mul
    ((hΨ_cont_on.continuousAt
      ((isOpen_stationaryCylinder4_e4 hVq_open).mem_nhds hγ_hi_Vq)).comp
      (x := (γ s_lo, γ s_hi)) continuous_snd.continuousAt)
  obtain ⟨ε_p, hε_p_pos, hball_p⟩ := Metric.eventually_nhds_iff.mp
    (hΨ_prod_cont.eventually (gt_mem_nhds hΨ_lo_hi_neg))
  let ε_adm : ℝ := min (r_Vq / 2) (ε_p / 2)
  have hε_adm_pos : 0 < ε_adm := lt_min (half_pos hr_Vq_pos) (half_pos hε_p_pos)
  refine S.no_sphere_flight_time_minimizing_null_geodesic hR hδ_γ_pos
    (hγ_sm_dom.mono hsub_dom)
    (fun s hs => hg_maps_on (hlin_maps (hsub_dom hs)))
    hγ_geod hγ_null hγ_fut hy₁ hy₂ hγ0 hγ1 hε_adm_pos ?_
  rintro ⟨t₁', t₂', y₁', y₂', c_adm, hy₁', hy₂', hshorter, hpc_adm, hcadm0, hcadm1, htube⟩
  have hcadm_in_Vq : ∀ s ∈ Icc s_lo s_hi, c_adm s ∈ stationaryCylinder4 V_q := by
    intro s hs
    apply hball_Vq
    have hd1 : dist (c_adm s) (γ s) < r_Vq / 2 :=
      lt_of_lt_of_le (htube s ⟨hs_lo_pos.le.trans hs.1, hs.2.trans hs_hi_lt1.le⟩) (min_le_left _ _)
    have hd2 : dist (γ s) r < r_Vq / 2 := hγ_in_half s hs
    exact lt_of_le_of_lt (dist_triangle (c_adm s) (γ s) r) (by linarith)
  have hcadm_sign : Ψ (c_adm s_lo) * Ψ (c_adm s_hi) < 0 := by
    refine @hball_p (c_adm s_lo, c_adm s_hi) ?_
    rw [Prod.dist_eq]
    have hd1 : dist (c_adm s_lo) (γ s_lo) < ε_p / 2 :=
      lt_of_lt_of_le (htube s_lo ⟨hs_lo_pos.le, hs_lo_lt_hi.le.trans hs_hi_lt1.le⟩) (min_le_right _ _)
    have hd2 : dist (c_adm s_hi) (γ s_hi) < ε_p / 2 :=
      lt_of_lt_of_le (htube s_hi ⟨hs_lo_pos.le.trans hs_lo_lt_hi.le, hs_hi_lt1.le⟩) (min_le_right _ _)
    exact max_lt (by linarith) (by linarith)
  have hf_adm_cont : ContinuousOn (fun s => Ψ (c_adm s)) (Set.uIcc s_lo s_hi) := by
    rw [Set.uIcc_of_le hs_lo_lt_hi.le]
    refine hΨ_cont_on.comp (fun s hs =>
      (hpc_adm.2.2.1 s ⟨hs_lo_pos.le.trans hs.1, hs.2.trans hs_hi_lt1.le⟩).continuousAt.continuousWithinAt)
      hcadm_in_Vq
  have h0_uicc : (0 : ℝ) ∈ Set.uIcc (Ψ (c_adm s_lo)) (Ψ (c_adm s_hi)) := by
    rw [Set.uIcc]
    refine ⟨?_, ?_⟩
    · by_contra hgt; push Not at hgt
      have h1 : 0 < Ψ (c_adm s_lo) := lt_of_lt_of_le hgt (min_le_left _ _)
      have h2 : 0 < Ψ (c_adm s_hi) := lt_of_lt_of_le hgt (min_le_right _ _)
      have := mul_pos h1 h2; linarith
    · by_contra hlt; push Not at hlt
      have h1 : Ψ (c_adm s_lo) < 0 := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : Ψ (c_adm s_hi) < 0 := lt_of_le_of_lt (le_max_right _ _) hlt
      have := mul_pos_of_neg_of_neg h1 h2; linarith
  have hmed := intermediate_value_uIcc hf_adm_cont
  rw [Set.uIcc_of_le hs_lo_lt_hi.le] at hmed
  obtain ⟨s_hit, hs_hit, hΨ_adm_hit⟩ := hmed h0_uicc
  dsimp only at hΨ_adm_hit
  have hs_hit_ioo : s_hit ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hs_lo_pos hs_hit.1, lt_of_le_of_lt hs_hit.2 hs_hi_lt1⟩
  have hq_adm_K₀ : spatialProj4 (c_adm s_hit) ∈ K₀ :=
    hψ_zero_in_K₀ _ (hcadm_in_Vq s_hit hs_hit) hΨ_adm_hit
  have hpc_left : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 s_hit c_adm :=
    ⟨hs_hit_ioo.1,
     fun s hs => hpc_adm.2.1 ⟨hs.1, hs.2.trans hs_hit_ioo.2.le⟩,
     fun s hs => hpc_adm.2.2.1 s ⟨hs.1, hs.2.trans hs_hit_ioo.2.le⟩,
     fun s hs => hpc_adm.2.2.2 s ⟨hs.1, hs.2.trans hs_hit_ioo.2.le⟩⟩
  have hpc_right : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain s_hit 1 c_adm :=
    ⟨hs_hit_ioo.2,
     fun s hs => hpc_adm.2.1 ⟨hs_hit_ioo.1.le.trans hs.1, hs.2⟩,
     fun s hs => hpc_adm.2.2.1 s ⟨hs_hit_ioo.1.le.trans hs.1, hs.2⟩,
     fun s hs => hpc_adm.2.2.2 s ⟨hs_hit_ioo.1.le.trans hs.1, hs.2⟩⟩
  have hc_adm_1 : CausalIn4 S.g S.ϑ S.exteriorDomain
      (S.endMap4 (spacetimePoint4 t₁' y₁')) (c_adm s_hit) :=
    ⟨by rw [← hcadm0]; exact hpc_adm.2.1 ⟨le_rfl, zero_le_one⟩,
     hpc_adm.2.1 ⟨hs_hit_ioo.1.le, hs_hit_ioo.2.le⟩,
     Relation.ReflTransGen.single ⟨0, s_hit, c_adm, hpc_left, hcadm0, rfl⟩⟩
  have hc_adm_2 : CausalIn4 S.g S.ϑ S.exteriorDomain
      (c_adm s_hit) (S.endMap4 (spacetimePoint4 t₂' y₂')) :=
    ⟨hpc_adm.2.1 ⟨hs_hit_ioo.1.le, hs_hit_ioo.2.le⟩,
     by rw [← hcadm1]; exact hpc_adm.2.1 ⟨zero_le_one, le_rfl⟩,
     Relation.ReflTransGen.single ⟨s_hit, 1, c_adm, hpc_right, rfl, hcadm1⟩⟩
  let τ_adm : ℝ := (c_adm s_hit) 0
  have hcadm_shift : stationaryFlow4 (-τ_adm) (c_adm s_hit) =
      spacetimePoint4 0 (spatialProj4 (c_adm s_hit)) := by
    have h1 : c_adm s_hit = spacetimePoint4 τ_adm (spatialProj4 (c_adm s_hit)) :=
      (spacetimePoint4_spatialProj4_e4 (c_adm s_hit)).symm
    nth_rw 1 [h1]
    rw [stationaryFlow4_spacetimePoint4_e4, add_neg_cancel]
  have hc_sh1 := S.causalIn4_stationaryFlow (-τ_adm) hc_adm_1
  have hc_sh2 := S.causalIn4_stationaryFlow (-τ_adm) hc_adm_2
  rw [← S.endMap4_stationaryFlow (-τ_adm), stationaryFlow4_spacetimePoint4_e4,
      hcadm_shift] at hc_sh1
  rw [hcadm_shift, ← S.endMap4_stationaryFlow (-τ_adm),
      stationaryFlow4_spacetimePoint4_e4] at hc_sh2
  have hmin := hmin_flight (t₁' + -τ_adm) (t₂' + -τ_adm) y₁' y₂'
    (spatialProj4 (c_adm s_hit)) hy₁' hy₂' hq_adm_K₀ hc_sh1 hc_sh2
  linarith

/-- **Chruściel–Galloway Invariant Quasi-Horizon Exclusion** (`arXiv:1004.0513v1`, Theorem 2.5):
the globally hyperbolic `O₂(r⁻¹)` asymptotically flat domain of outer communications
`(S.exteriorDomain, S.g)` admits no nonempty compact spatially bounded `T`-invariant null
quasi-horizon `K₀ ⊆ S.Q`. -/
theorem no_compact_invariant_quasi_horizon
    {K₀ : Set Vec3} (hQH : IsCompactInvariantQuasiHorizon3 S K₀) :
    False := by
  classical
  have hE := S.isOpen_exteriorDomain
  let hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.g y μ ν) S.exteriorDomain :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient
  let hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy)
  let U := OpenSpacetime4 S.exteriorDomain hE
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let T_or := coreTimeOrientation4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
  have hstrong : T_or.StronglyCausal :=
    coreTimeOrientation4_stronglyCausal hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
  have hcpt_diam : ∀ a b : U, IsCompact (T_or.causalDiamond a b) :=
    coreCausalDiamond_isCompact_of_compact4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
      S.exterior_causal_diamonds_compact
  have hclosed_causal : IsClosed {z : U × U | T_or.Causal z.1 z.2} :=
    globallyHyperbolic_isClosed_causal hstrong hcpt_diam
  obtain ⟨D, hmet, htor⟩ := AtlasConnection.existsCompatibleTorsionFree G.toPseudoRiemannianMetric
  have hreg := G.toPseudoRiemannianMetric.compatible_torsionFree_smooth D hmet htor
  let R : ℝ := S.asympRadius
  have hR : S.asympRadius ≤ R := le_rfl
  have hR_pos : 0 < R := S.asympRadius_pos
  -- Any point on S.endMap4 ({t} × S²_R) lies outside stationaryCylinder4 K₀
  have hEnd_not_K₀ : ∀ (t : ℝ) {y : Vec3}, ‖y‖ = R →
      S.endMap4 (spacetimePoint4 t y) ∉ stationaryCylinder4 K₀ := by
    intro t y hy hmem
    have hneg := (S.killingNorm_stationary_endMap4_neg hR t hy).2
    let x := S.endMap4 (spacetimePoint4 t y)
    have hq_K₀ : spatialProj4 x ∈ K₀ := hmem
    have hnn := S.quasi_horizon_subset_closedErgoregion hQH hq_K₀
    have hx_eq : x = spacetimePoint4 (x 0) (spatialProj4 x) :=
      (spacetimePoint4_spatialProj4_e4 x).symm
    have hkn_eq := S.killingNorm_stationary_spacetimePoint4_eq
      (S.Q_sub_Ω₃ (hQH.K₀_sub_Q hq_K₀)) (x 0)
    change killingNorm4 stationaryVec4 S.g x < 0 at hneg
    rw [hx_eq, hkn_eq] at hneg
    linarith
  -- Step 1: Compact flight-time minimization over A_adm
  let A_adm : Set ((ℝ × ℝ) × (Vec3 × Vec3 × Vec3)) :=
    {w | ‖w.2.1‖ = R ∧ ‖w.2.2.1‖ = R ∧ w.2.2.2 ∈ K₀ ∧
      CausalIn4 S.g S.ϑ S.exteriorDomain
        (S.endMap4 (spacetimePoint4 w.1.1 w.2.1)) (spacetimePoint4 0 w.2.2.2) ∧
      CausalIn4 S.g S.ϑ S.exteriorDomain
        (spacetimePoint4 0 w.2.2.2) (S.endMap4 (spacetimePoint4 w.1.2 w.2.2.1))}
  obtain ⟨q₀, hq₀⟩ := hQH.K₀_nonempty
  obtain ⟨y₁₀, y₂₀, t₁₀, t₂₀, hy₁₀, hy₂₀, hc₁₀, hc₂₀⟩ :=
    S.exists_sphere_causal_flight hR (hQH.K₀_sub_Q hq₀)
  let w₀ : (ℝ × ℝ) × (Vec3 × Vec3 × Vec3) := ((t₁₀, t₂₀), (y₁₀, y₂₀, q₀))
  have hw₀_adm : w₀ ∈ A_adm := ⟨hy₁₀, hy₂₀, hq₀, hc₁₀, hc₂₀⟩
  let T_hi : ℝ := t₂₀ - t₁₀
  -- Bounds on S.ϑ over {0} × K₀ and S.endMap4 ({0} × S²_R)
  have hK_lift_cpt : IsCompact ((fun q : Vec3 => S.ϑ (spacetimePoint4 0 q)) '' K₀) := by
    refine hQH.K₀_compact.image_of_continuousOn ?_
    refine S.ϑ_smooth.continuousOn.comp
      (continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)).continuousOn ?_
    intro q hq
    change spatialProj4 (spacetimePoint4 0 q) ∈ S.Q
    rw [spatialProj4_spacetimePoint4_e4]; exact hQH.K₀_sub_Q hq
  obtain ⟨M_K, hM_K_mem, hM_K_top⟩ :=
    hK_lift_cpt.exists_isGreatest ⟨S.ϑ (spacetimePoint4 0 q₀), ⟨q₀, hq₀, rfl⟩⟩
  obtain ⟨m_K, hm_K_mem, hm_K_bot⟩ :=
    hK_lift_cpt.exists_isLeast ⟨S.ϑ (spacetimePoint4 0 q₀), ⟨q₀, hq₀, rfl⟩⟩
  have hSph_cpt : IsCompact
      ((fun y : Vec3 => S.ϑ (S.endMap4 (spacetimePoint4 0 y))) '' Metric.sphere (0 : Vec3) R) := by
    refine (isCompact_sphere (0 : Vec3) R).image_of_continuousOn ?_
    have hU_end_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    have hEnd_cont : ContinuousOn (fun y : Vec3 => S.endMap4 (spacetimePoint4 0 y))
        (Metric.sphere (0 : Vec3) R) := by
      refine S.contDiffOn_endMap4.continuousOn.comp
        (continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)).continuousOn ?_
      intro y hy
      rw [Metric.mem_sphere, dist_zero_right] at hy
      have hz_half : R / 2 < ‖spatialProj4 (spacetimePoint4 0 y)‖ := by
        rw [spatialProj4_spacetimePoint4_e4, hy]; linarith
      exact (S.g_end_far_bounds hR hz_half).1
    refine S.ϑ_smooth.continuousOn.comp hEnd_cont ?_
    intro y hy
    rw [Metric.mem_sphere, dist_zero_right] at hy
    exact (S.killingNorm_stationary_endMap4_neg hR 0 hy).1
  have hy₁₀_sph : y₁₀ ∈ Metric.sphere (0 : Vec3) R := by
    rw [Metric.mem_sphere, dist_zero_right]; exact hy₁₀
  obtain ⟨M_S, _, hM_S_top⟩ := hSph_cpt.exists_isGreatest
    ⟨S.ϑ (S.endMap4 (spacetimePoint4 0 y₁₀)), ⟨y₁₀, hy₁₀_sph, rfl⟩⟩
  obtain ⟨m_S, _, hm_S_bot⟩ := hSph_cpt.exists_isLeast
    ⟨S.ϑ (S.endMap4 (spacetimePoint4 0 y₁₀)), ⟨y₁₀, hy₁₀_sph, rfl⟩⟩
  let B_box : Set ((ℝ × ℝ) × (Vec3 × Vec3 × Vec3)) :=
    (Icc (m_K - M_S - T_hi) (M_K - m_S) ×ˢ Icc (m_K - M_S) (M_K - m_S + T_hi)) ×ˢ
      (Metric.sphere (0 : Vec3) R ×ˢ (Metric.sphere (0 : Vec3) R ×ˢ K₀))
  have hB_box_cpt : IsCompact B_box :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_sphere (0 : Vec3) R).prod ((isCompact_sphere (0 : Vec3) R).prod hQH.K₀_compact))
  have hA_sub_B : {w ∈ A_adm | w.1.2 - w.1.1 ≤ T_hi} ⊆ B_box := by
    rintro ⟨⟨t₁', t₂'⟩, ⟨y₁', y₂', q'⟩⟩ ⟨⟨hy₁', hy₂', hq', hc₁', hc₂'⟩, hThi⟩
    have hle₁ := temporal_le_of_causalIn4 hE S.ϑ_smooth hc₁'
    have hle₂ := temporal_le_of_causalIn4 hE S.ϑ_smooth hc₂'
    have h0_y₁ : S.endMap4 (spacetimePoint4 0 y₁') ∈ S.exteriorDomain :=
      (S.killingNorm_stationary_endMap4_neg hR 0 hy₁').1
    have h0_y₂ : S.endMap4 (spacetimePoint4 0 y₂') ∈ S.exteriorDomain :=
      (S.killingNorm_stationary_endMap4_neg hR 0 hy₂').1
    rw [S.endMap4_spacetimePoint4_eq_flow t₁' y₁',
        S.temporal_stationaryFlow_eq h0_y₁ t₁'] at hle₁
    rw [S.endMap4_spacetimePoint4_eq_flow t₂' y₂',
        S.temporal_stationaryFlow_eq h0_y₂ t₂'] at hle₂
    have hq_hi : S.ϑ (spacetimePoint4 0 q') ≤ M_K := hM_K_top ⟨q', hq', rfl⟩
    have hq_lo : m_K ≤ S.ϑ (spacetimePoint4 0 q') := hm_K_bot ⟨q', hq', rfl⟩
    have hy₁_lo : m_S ≤ S.ϑ (S.endMap4 (spacetimePoint4 0 y₁')) :=
      hm_S_bot ⟨y₁', by rw [Metric.mem_sphere, dist_zero_right]; exact hy₁', rfl⟩
    have hy₂_hi : S.ϑ (S.endMap4 (spacetimePoint4 0 y₂')) ≤ M_S :=
      hM_S_top ⟨y₂', by rw [Metric.mem_sphere, dist_zero_right]; exact hy₂', rfl⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_, hq'⟩
    · rw [Metric.mem_sphere, dist_zero_right]; exact hy₁'
    · rw [Metric.mem_sphere, dist_zero_right]; exact hy₂'
  -- Continuous maps p₁U_map, rU_map, p₂U_map on B_box into U
  let p₁U_map : B_box → U := fun w =>
    ⟨S.endMap4 (spacetimePoint4 w.1.1.1 w.1.2.1),
      (S.killingNorm_stationary_endMap4_neg hR w.1.1.1
        (by simpa [Metric.mem_sphere, dist_zero_right] using w.2.2.1)).1⟩
  let p₂U_map : B_box → U := fun w =>
    ⟨S.endMap4 (spacetimePoint4 w.1.1.2 w.1.2.2.1),
      (S.killingNorm_stationary_endMap4_neg hR w.1.1.2
        (by simpa [Metric.mem_sphere, dist_zero_right] using w.2.2.2.1)).1⟩
  let rU_map : B_box → U := fun w =>
    ⟨spacetimePoint4 0 w.1.2.2.2, by
      change spatialProj4 (spacetimePoint4 0 w.1.2.2.2) ∈ S.Q
      rw [spatialProj4_spacetimePoint4_e4]; exact hQH.K₀_sub_Q w.2.2.2.2⟩
  have hp₁U_cont : Continuous p₁U_map := by
    refine Continuous.subtype_mk ?_ _
    have hcont_pt : Continuous (fun w : B_box => spacetimePoint4 w.1.1.1 w.1.2.1) :=
      continuous_spacetimePoint4_e4.comp
        ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    refine S.contDiffOn_endMap4.continuousOn.comp_continuous hcont_pt fun w => ?_
    have hy : ‖w.1.2.1‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using w.2.2.1
    have hz_half : R / 2 < ‖spatialProj4 (spacetimePoint4 w.1.1.1 w.1.2.1)‖ := by
      rw [spatialProj4_spacetimePoint4_e4, hy]; linarith
    exact (S.g_end_far_bounds hR hz_half).1
  have hp₂U_cont : Continuous p₂U_map := by
    refine Continuous.subtype_mk ?_ _
    have hcont_pt : Continuous (fun w : B_box => spacetimePoint4 w.1.1.2 w.1.2.2.1) :=
      continuous_spacetimePoint4_e4.comp
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    refine S.contDiffOn_endMap4.continuousOn.comp_continuous hcont_pt fun w => ?_
    have hy : ‖w.1.2.2.1‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using w.2.2.2.1
    have hz_half : R / 2 < ‖spatialProj4 (spacetimePoint4 w.1.1.2 w.1.2.2.1)‖ := by
      rw [spatialProj4_spacetimePoint4_e4, hy]; linarith
    exact (S.g_end_far_bounds hR hz_half).1
  have hrU_cont : Continuous rU_map := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_spacetimePoint4_e4.comp
      (continuous_const.prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  have hcpt_B : CompactSpace B_box := isCompact_iff_compactSpace.mp hB_box_cpt
  let A_box : Set B_box :=
    {w : B_box | w.1.1.2 - w.1.1.1 ≤ T_hi ∧
      T_or.Causal (p₁U_map w) (rU_map w) ∧ T_or.Causal (rU_map w) (p₂U_map w)}
  have hA_box_closed : IsClosed A_box := by
    refine (isClosed_le
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).sub
        (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
      continuous_const).inter ?_
    exact (hclosed_causal.preimage (hp₁U_cont.prodMk hrU_cont)).inter
      (hclosed_causal.preimage (hrU_cont.prodMk hp₂U_cont))
  have hw₀_box_mem : w₀ ∈ B_box := hA_sub_B ⟨hw₀_adm, le_rfl⟩
  let w₀_box : B_box := ⟨w₀, hw₀_box_mem⟩
  have hw₀_A_box : w₀_box ∈ A_box := by
    refine ⟨le_rfl, ?_, ?_⟩
    · exact (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
        (p₁U_map w₀_box) (rU_map w₀_box)).mpr hc₁₀
    · exact (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
        (rU_map w₀_box) (p₂U_map w₀_box)).mpr hc₂₀
  have hA_box_cpt : IsCompact A_box := @IsClosed.isCompact _ _ _ hcpt_B hA_box_closed
  have hflight_cpt : IsCompact ((fun w : B_box => w.1.1.2 - w.1.1.1) '' A_box) :=
    hA_box_cpt.image
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).sub
        (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
  obtain ⟨T_min, ⟨w_star, hw_star_A, hw_star_eq⟩, hT_min_bot⟩ :=
    hflight_cpt.exists_isLeast ⟨T_hi, ⟨w₀_box, hw₀_A_box, rfl⟩⟩
  let t₁ : ℝ := w_star.1.1.1
  let t₂ : ℝ := w_star.1.1.2
  let y₁ : Vec3 := w_star.1.2.1
  let y₂ : Vec3 := w_star.1.2.2.1
  let q_star : Vec3 := w_star.1.2.2.2
  have hy₁ : ‖y₁‖ = R := by simpa [y₁, Metric.mem_sphere, dist_zero_right] using w_star.2.2.1
  have hy₂ : ‖y₂‖ = R := by simpa [y₂, Metric.mem_sphere, dist_zero_right] using w_star.2.2.2.1
  have hq_star : q_star ∈ K₀ := w_star.2.2.2.2
  have hT_min_val : t₂ - t₁ = T_min := hw_star_eq
  have hmin_flight : ∀ w ∈ A_adm, t₂ - t₁ ≤ w.1.2 - w.1.1 := by
    intro w hw
    by_cases hle : w.1.2 - w.1.1 ≤ T_hi
    · have hw_B : w ∈ B_box := hA_sub_B ⟨hw, hle⟩
      let wb : B_box := ⟨w, hw_B⟩
      have hwb_A : wb ∈ A_box := ⟨hle,
        (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
          (p₁U_map wb) (rU_map wb)).mpr hw.2.2.2.1,
        (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
          (rU_map wb) (p₂U_map wb)).mpr hw.2.2.2.2⟩
      rw [hT_min_val]
      exact hT_min_bot ⟨wb, hwb_A, rfl⟩
    · push Not at hle
      have hmin_le_hi : t₂ - t₁ ≤ T_hi := hw_star_A.1
      linarith
  -- Step 2: Both legs (p₁U, rU) and (rU, p₂U) have timeSeparation = 0
  let p₁U : U := p₁U_map w_star
  let p₂U : U := p₂U_map w_star
  let rU : U := rU_map w_star
  have hc₁_U : T_or.Causal p₁U rU := hw_star_A.2.1
  have hc₂_U : T_or.Causal rU p₂U := hw_star_A.2.2
  have hc₂_in4 : CausalIn4 S.g S.ϑ S.exteriorDomain rU.1 p₂U.1 :=
    (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient rU p₂U).mp hc₂_U
  have hc₁_in4 : CausalIn4 S.g S.ϑ S.exteriorDomain p₁U.1 rU.1 :=
    (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient p₁U rU).mp hc₁_U
  -- Helper: s ↦ endMap4(s, y) into U is continuous when ‖y‖ = R
  have hendU_cont : ∀ {y : Vec3} (hy : ‖y‖ = R),
      Continuous (fun s : ℝ =>
        (⟨S.endMap4 (spacetimePoint4 s y),
          (S.killingNorm_stationary_endMap4_neg hR s hy).1⟩ : U)) := by
    intro y hy
    refine Continuous.subtype_mk ?_ _
    refine S.contDiffOn_endMap4.continuousOn.comp_continuous
      (continuous_spacetimePoint4_e4.comp (continuous_id.prodMk continuous_const)) fun s => ?_
    have hz_half : R / 2 < ‖spatialProj4 (spacetimePoint4 s y)‖ := by
      rw [spatialProj4_spacetimePoint4_e4, hy]; linarith
    exact (S.g_end_far_bounds hR hz_half).1
  have hts₁_zero : timeSeparation T_or p₁U rU = 0 := by
    by_contra hne
    have hpos : 0 < timeSeparation T_or p₁U rU := pos_iff_ne_zero.mpr hne
    have hev := globallyHyperbolic_timeSeparation_eventually_gt hstrong hcpt_diam (p₁U, rU) hpos
    have hmap_cont : Continuous (fun s : ℝ =>
        ((⟨S.endMap4 (spacetimePoint4 s y₁),
          (S.killingNorm_stationary_endMap4_neg hR s hy₁).1⟩ : U), rU)) :=
      (hendU_cont hy₁).prodMk continuous_const
    have hev_s : ∀ᶠ s : ℝ in 𝓝 t₁,
        0 < timeSeparation T_or
          ⟨S.endMap4 (spacetimePoint4 s y₁),
            (S.killingNorm_stationary_endMap4_neg hR s hy₁).1⟩ rU :=
      hmap_cont.continuousAt (x := t₁) hev
    obtain ⟨ε_s, hε_s_pos, hball_s⟩ := Metric.eventually_nhds_iff.mp hev_s
    let t₁' : ℝ := t₁ + ε_s / 2
    have hts_pos' : 0 < timeSeparation T_or
        ⟨S.endMap4 (spacetimePoint4 t₁' y₁),
          (S.killingNorm_stationary_endMap4_neg hR t₁' hy₁).1⟩ rU := by
      apply hball_s
      rw [Real.dist_eq]; dsimp [t₁']
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
    have hcaus' : T_or.Causal
        ⟨S.endMap4 (spacetimePoint4 t₁' y₁),
          (S.killingNorm_stationary_endMap4_neg hR t₁' hy₁).1⟩ rU := by
      by_contra hnc
      rw [timeSeparation_of_not_causal hnc] at hts_pos'
      exact lt_irrefl 0 hts_pos'
    have hc₁'_in4 : CausalIn4 S.g S.ϑ S.exteriorDomain
        (S.endMap4 (spacetimePoint4 t₁' y₁)) rU.1 :=
      (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient _ rU).mp hcaus'
    have hmin := hmin_flight ((t₁', t₂), (y₁, y₂, q_star))
      ⟨hy₁, hy₂, hq_star, hc₁'_in4, hc₂_in4⟩
    dsimp [t₁'] at hmin
    linarith
  have hts₂_zero : timeSeparation T_or rU p₂U = 0 := by
    by_contra hne
    have hpos : 0 < timeSeparation T_or rU p₂U := pos_iff_ne_zero.mpr hne
    have hev := globallyHyperbolic_timeSeparation_eventually_gt hstrong hcpt_diam (rU, p₂U) hpos
    have hmap_cont : Continuous (fun s : ℝ =>
        (rU, (⟨S.endMap4 (spacetimePoint4 s y₂),
          (S.killingNorm_stationary_endMap4_neg hR s hy₂).1⟩ : U))) :=
      continuous_const.prodMk (hendU_cont hy₂)
    have hev_s : ∀ᶠ s : ℝ in 𝓝 t₂,
        0 < timeSeparation T_or rU
          ⟨S.endMap4 (spacetimePoint4 s y₂),
            (S.killingNorm_stationary_endMap4_neg hR s hy₂).1⟩ :=
      hmap_cont.continuousAt (x := t₂) hev
    obtain ⟨ε_s, hε_s_pos, hball_s⟩ := Metric.eventually_nhds_iff.mp hev_s
    let t₂' : ℝ := t₂ - ε_s / 2
    have hts_pos' : 0 < timeSeparation T_or rU
        ⟨S.endMap4 (spacetimePoint4 t₂' y₂),
          (S.killingNorm_stationary_endMap4_neg hR t₂' hy₂).1⟩ := by
      apply hball_s
      rw [Real.dist_eq]; dsimp [t₂']
      have : t₂ - ε_s / 2 - t₂ = -(ε_s / 2) := by ring
      rw [this, abs_neg, abs_of_pos (by linarith)]; linarith
    have hcaus' : T_or.Causal rU
        ⟨S.endMap4 (spacetimePoint4 t₂' y₂),
          (S.killingNorm_stationary_endMap4_neg hR t₂' hy₂).1⟩ := by
      by_contra hnc
      rw [timeSeparation_of_not_causal hnc] at hts_pos'
      exact lt_irrefl 0 hts_pos'
    have hc₂'_in4 : CausalIn4 S.g S.ϑ S.exteriorDomain
        rU.1 (S.endMap4 (spacetimePoint4 t₂' y₂)) :=
      (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient rU _).mp hcaus'
    have hmin := hmin_flight ((t₁, t₂'), (y₁, y₂, q_star))
      ⟨hy₁, hy₂, hq_star, hc₁_in4, hc₂'_in4⟩
    dsimp [t₂'] at hmin
    linarith
  -- Step 3: Extract minimizing future-causal zero-proper-time affine null geodesics c and e
  have hp₁_ne_r : p₁U ≠ rU := by
    intro heq
    have hval := congrArg Subtype.val heq
    apply hEnd_not_K₀ t₁ hy₁
    change spatialProj4 p₁U.1 ∈ K₀
    rw [hval]; change spatialProj4 (spacetimePoint4 0 q_star) ∈ K₀
    rw [spatialProj4_spacetimePoint4_e4]; exact hq_star
  have hr_ne_p₂ : rU ≠ p₂U := by
    intro heq
    have hval := congrArg Subtype.val heq
    apply hEnd_not_K₀ t₂ hy₂
    change spatialProj4 p₂U.1 ∈ K₀
    rw [← hval]; change spatialProj4 (spacetimePoint4 0 q_star) ∈ K₀
    rw [spatialProj4_spacetimePoint4_e4]; exact hq_star
  obtain ⟨P_c, hPc_aff, hPc_max⟩ :=
    global_chain_maximum hstrong hreg hmet htor hc₁_U (hcpt_diam p₁U rU)
  obtain ⟨c, hc_caus, hc_geod, hc_len_eq⟩ :
      ∃ c : SmoothCurvePiece 𝓘(ℝ, Vec4) p₁U rU,
        c.IsFutureCausal T_or ∧ c.IsAffineGeodesic D ∧ c.properTime G = P_c.length := by
    rcases maximal_affine_chain_single hreg hmet htor P_c hPc_aff hPc_max with ⟨heq, _⟩ | hsingle
    · exact (hp₁_ne_r heq).elim
    · exact hsingle
  obtain ⟨P_e, hPe_aff, hPe_max⟩ :=
    global_chain_maximum hstrong hreg hmet htor hc₂_U (hcpt_diam rU p₂U)
  obtain ⟨e, he_caus, he_geod, he_len_eq⟩ :
      ∃ e : SmoothCurvePiece 𝓘(ℝ, Vec4) rU p₂U,
        e.IsFutureCausal T_or ∧ e.IsAffineGeodesic D ∧ e.properTime G = P_e.length := by
    rcases maximal_affine_chain_single hreg hmet htor P_e hPe_aff hPe_max with ⟨heq, _⟩ | hsingle
    · exact (hr_ne_p₂ heq).elim
    · exact hsingle
  have hc_zero : c.properTime G = 0 := by
    have h1 := length_le_timeSeparation (T := T_or) (c.asChain hc_caus)
    rw [c.length_asChain hc_caus, hts₁_zero] at h1
    have h2 : (0 : ℝ) ≤ c.properTime G := by
      rw [← c.length_asChain hc_caus]; exact (c.asChain hc_caus).length_nonneg
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp h1)) h2
  have he_zero : e.properTime G = 0 := by
    have h1 := length_le_timeSeparation (T := T_or) (e.asChain he_caus)
    rw [e.length_asChain he_caus, hts₂_zero] at h1
    have h2 : (0 : ℝ) ≤ e.properTime G := by
      rw [← e.length_asChain he_caus]; exact (e.asChain he_caus).length_nonneg
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp h1)) h2
  obtain ⟨a_c, b_c, ha_c, hb_c, hgeo_c, hsm_c, hacc_c, hnull_c, hfut_c⟩ :=
    S.affine_zero_properTime_null_and_future4 hmet htor c hc_caus hc_geod hc_zero
  obtain ⟨a_e, b_e, ha_e, hb_e, hgeo_e, hsm_e, hacc_e, hnull_e, hfut_e⟩ :=
    S.affine_zero_properTime_null_and_future4 hmet htor e he_caus he_geod he_zero
  -- Step 4: Both c (at c.finish) and e (at e.start) cross ℝ × {ψ = 0} transversely
  obtain ⟨V_q, ψ, I_β, β, hVq_open, hq_Vq, _, hψ_cd, hψ_q, hi₀,
      hψ_zero_in_K₀, hgn0, hβ_gen, hβ0, hβ_tan, hβ_in_K₀⟩ :=
    hQH.local_leaf_and_generator q_star hq_star
  let r : Vec4 := spacetimePoint4 0 q_star
  have hr_val : rU.1 = r := rfl
  let Ψ : Vec4 → ℝ := fun x => ψ (spatialProj4 x)
  let N : Vec4 := lorentzGrad4 S.g Ψ r
  let c_raw : ℝ → Vec4 := fun u => (c.curve u).1
  let e_raw : ℝ → Vec4 := fun u => (e.curve u).1
  have hc_fin_eq : c_raw c.finish = r := congrArg Subtype.val c.finish_eq
  have he_st_eq : e_raw e.start = r := congrArg Subtype.val e.start_eq
  have hc_st_out : c_raw c.start ∉ stationaryCylinder4 K₀ := by
    have : c_raw c.start = p₁U.1 := congrArg Subtype.val c.start_eq
    rw [this]; exact hEnd_not_K₀ t₁ hy₁
  have he_fin_out : e_raw e.finish ∉ stationaryCylinder4 K₀ := by
    have : e_raw e.finish = p₂U.1 := congrArg Subtype.val e.finish_eq
    rw [this]; exact hEnd_not_K₀ t₂ hy₂
  have hc_fin_ioo : c.finish ∈ Ioo a_c b_c := ⟨ha_c.trans c.ordered, hb_c⟩
  have hc_st_ioo : c.start ∈ Ioo a_c b_c := ⟨ha_c, c.ordered.trans hb_c⟩
  have he_st_ioo : e.start ∈ Ioo a_e b_e := ⟨ha_e, e.ordered.trans hb_e⟩
  have he_fin_ioo : e.finish ∈ Ioo a_e b_e := ⟨ha_e.trans e.ordered, hb_e⟩
  have hc_fin_curve : (c.curve c.finish).1 = r := congrArg Subtype.val c.finish_eq
  have he_st_curve : (e.curve e.start).1 = r := congrArg Subtype.val e.start_eq
  have hc_trans : dirDeriv4 Ψ r (deriv c_raw c.finish) ≠ 0 := by
    intro htan
    have hnc : quadForm4 (S.g (spacetimePoint4 0 q_star)) (deriv (fun u => (c.curve u).1) c.finish) = 0 := by
      have h0 := hnull_c c.finish hc_fin_ioo
      rwa [hc_fin_curve] at h0
    exact S.no_tangent_geodesic_to_quasi_horizon_leaf hreg hmet htor hq_star hQH.K₀_sub_Q
      hVq_open hq_Vq hψ_cd hi₀ hgn0 hβ_gen hβ0 hβ_tan hβ_in_K₀ hgeo_c hc_fin_ioo hc_st_ioo
      hc_fin_curve (hfut_c c.finish ⟨c.ordered.le, le_rfl⟩).2 hnc hc_st_out htan
  have he_trans : dirDeriv4 Ψ r (deriv e_raw e.start) ≠ 0 := by
    intro htan
    have hne_null : quadForm4 (S.g (spacetimePoint4 0 q_star)) (deriv (fun u => (e.curve u).1) e.start) = 0 := by
      have h0 := hnull_e e.start he_st_ioo
      rwa [he_st_curve] at h0
    exact S.no_tangent_geodesic_to_quasi_horizon_leaf hreg hmet htor hq_star hQH.K₀_sub_Q
      hVq_open hq_Vq hψ_cd hi₀ hgn0 hβ_gen hβ0 hβ_tan hβ_in_K₀ hgeo_e he_st_ioo he_fin_ioo
      he_st_curve (hfut_e e.start ⟨le_rfl, e.ordered.le⟩).2 hne_null he_fin_out htan
  have hlor_r : IsLorentzianMatrix4 (S.g r) := hg_lor r rU.2
  have hN_null : quadForm4 (S.g r) N = 0 := by
    dsimp [N]; rw [quadForm4_lorentzGrad4_self hlor_r]; exact hgn0
  have hp_c_ne : bilinForm4 (S.g r) N (deriv c_raw c.finish) ≠ 0 := by
    dsimp [N]; rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_r]; exact hc_trans
  have hp_e_ne : bilinForm4 (S.g r) N (deriv e_raw e.start) ≠ 0 := by
    dsimp [N]; rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_r]; exact he_trans
  have hN_ne : N ≠ 0 := fun hN0 => hp_c_ne (by rw [hN0]; unfold bilinForm4; simp)
  have hsame_sign_bilin := S.future_null_pair_null_same_sign4 rU.2 hN_ne hN_null
    (by have h0 := hnull_c c.finish hc_fin_ioo; rwa [hc_fin_curve] at h0)
    (by have h0 := (hfut_c c.finish ⟨c.ordered.le, le_rfl⟩).1; rwa [hc_fin_curve] at h0)
    (by have h0 := hnull_e e.start he_st_ioo; rwa [he_st_curve] at h0)
    (by have h0 := (hfut_e e.start ⟨le_rfl, e.ordered.le⟩).1; rwa [he_st_curve] at h0)
    hp_c_ne hp_e_ne
  have hsame_sign : 0 < dirDeriv4 Ψ r (deriv c_raw c.finish) * dirDeriv4 Ψ r (deriv e_raw e.start) := by
    dsimp [N] at hsame_sign_bilin
    rwa [bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_r,
         bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_r] at hsame_sign_bilin
  -- Derivative of Ψ ∘ c_raw at c.finish and Ψ ∘ e_raw at e.start
  have hΨ_cd_r : ContDiffAt ℝ (⊤ : ℕ∞) Ψ r :=
    (hψ_cd.contDiffAt (hVq_open.mem_nhds
      (by simpa [r, spatialProj4_spacetimePoint4_e4] using hq_Vq))).comp
      r contDiff_spatialProj4_e4.contDiffAt
  have hΨ_d_r : DifferentiableAt ℝ Ψ r := contDiffAt_differentiableAt_qh hΨ_cd_r
  have hΨr_zero : Ψ r = 0 := by dsimp [Ψ, r]; rw [spatialProj4_spacetimePoint4_e4, hψ_q]
  have hΨc_hd : HasDerivAt (fun s => Ψ (c_raw s)) (dirDeriv4 Ψ r (deriv c_raw c.finish)) c.finish := by
    have hc_hd : HasDerivAt c_raw (deriv c_raw c.finish) c.finish :=
      (contDiffAt_differentiableAt_qh (hsm_c.contDiffAt (isOpen_Ioo.mem_nhds hc_fin_ioo))).hasDerivAt
    have hcomp := (show HasFDerivAt Ψ (fderiv ℝ Ψ r) (c_raw c.finish) by
      rw [hc_fin_eq]; exact hΨ_d_r.hasFDerivAt).comp_hasDerivAt c.finish hc_hd
    rwa [← dirDeriv4_eq_fderiv_apply (deriv c_raw c.finish)] at hcomp
  have hΨe_hd : HasDerivAt (fun s => Ψ (e_raw s)) (dirDeriv4 Ψ r (deriv e_raw e.start)) e.start := by
    have he_hd : HasDerivAt e_raw (deriv e_raw e.start) e.start :=
      (contDiffAt_differentiableAt_qh (hsm_e.contDiffAt (isOpen_Ioo.mem_nhds he_st_ioo))).hasDerivAt
    have hcomp := (show HasFDerivAt Ψ (fderiv ℝ Ψ r) (e_raw e.start) by
      rw [he_st_eq]; exact hΨ_d_r.hasFDerivAt).comp_hasDerivAt e.start he_hd
    rwa [← dirDeriv4_eq_fderiv_apply (deriv e_raw e.start)] at hcomp
  -- Step 5: Whitehead convex normal neighborhood inside Subtype.val ⁻¹' (stationaryCylinder4 V_q)
  let P_Vq : Set U := Subtype.val ⁻¹' (stationaryCylinder4 V_q)
  have hPVq_open : IsOpen P_Vq :=
    (isOpen_stationaryCylinder4_e4 hVq_open).preimage continuous_subtype_val
  have hrU_PVq : rU ∈ P_Vq := by
    change spatialProj4 r ∈ V_q; dsimp [r]; rwa [spatialProj4_spacetimePoint4_e4]
  obtain ⟨chart_w, δ_w, hatlas_w, _, _, hsub_w, _, hrU_W, hW_sub_PVq, ⟨F_w⟩⟩ :=
    whitehead_convex_normal_neighborhood D hreg rU hPVq_open hrU_PVq
  let R_cn : ConvexNormalRegion D :=
    ⟨chart_w, Metric.ball (chart_w rU) δ_w, hatlas_w, Metric.isOpen_ball, hsub_w, F_w⟩
  obtain ⟨t_cut0, ht_cut0, hct0⟩ := c.exists_terminal_cut R_cn.isOpen_region hrU_W
  obtain ⟨u_cut0, hu_cut0, heu0⟩ := e.exists_initial_cut R_cn.isOpen_region hrU_W
  -- Pick t ∈ Ioo t_cut0 c.finish and u ∈ Ioo e.start u_cut0 with Ψ(c_raw t) * Ψ(e_raw u) < 0
  have hev_c_sign : ∀ᶠ t : ℝ in nhdsWithin c.finish (Iio c.finish),
      Ψ (c_raw t) * dirDeriv4 Ψ r (deriv c_raw c.finish) < 0 := by
    have hlim : Tendsto (fun t => (t - c.finish)⁻¹ * (Ψ (c_raw t) - Ψ (c_raw c.finish)))
        (nhdsWithin c.finish (Iio c.finish))
        (nhds (dirDeriv4 Ψ r (deriv c_raw c.finish))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hΨc_hd
      refine hΨc_hd.mono_left (nhdsWithin_mono _ fun t (ht : t < c.finish) => ne_of_lt ht)
    have hpos_sq : 0 < dirDeriv4 Ψ r (deriv c_raw c.finish) *
        dirDeriv4 Ψ r (deriv c_raw c.finish) := mul_self_pos.mpr hc_trans
    have hev_mul := (hlim.mul tendsto_const_nhds).eventually (lt_mem_nhds hpos_sq)
    rw [eventually_nhdsWithin_iff] at hev_mul ⊢
    filter_upwards [hev_mul] with t hmul ht_lt
    have hmul' := hmul ht_lt
    have hΨ_cfin : Ψ (c_raw c.finish) = 0 := by rw [hc_fin_eq, hΨr_zero]
    rw [hΨ_cfin, sub_zero] at hmul'
    have hinv_neg : (t - c.finish)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr ht_lt)
    have hrew : (t - c.finish)⁻¹ * Ψ (c_raw t) * dirDeriv4 Ψ r (deriv c_raw c.finish) =
        (t - c.finish)⁻¹ * (Ψ (c_raw t) * dirDeriv4 Ψ r (deriv c_raw c.finish)) := by ring
    rw [hrew] at hmul'
    by_contra hge; push Not at hge
    have : (t - c.finish)⁻¹ * (Ψ (c_raw t) * dirDeriv4 Ψ r (deriv c_raw c.finish)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hinv_neg.le hge
    linarith
  have hev_e_sign : ∀ᶠ u : ℝ in nhdsWithin e.start (Ioi e.start),
      0 < Ψ (e_raw u) * dirDeriv4 Ψ r (deriv e_raw e.start) := by
    have hlim : Tendsto (fun u => (u - e.start)⁻¹ * (Ψ (e_raw u) - Ψ (e_raw e.start)))
        (nhdsWithin e.start (Ioi e.start))
        (nhds (dirDeriv4 Ψ r (deriv e_raw e.start))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hΨe_hd
      refine hΨe_hd.mono_left (nhdsWithin_mono _ fun u (hu : e.start < u) => ne_of_gt hu)
    have hpos_sq : 0 < dirDeriv4 Ψ r (deriv e_raw e.start) *
        dirDeriv4 Ψ r (deriv e_raw e.start) := mul_self_pos.mpr he_trans
    have hev_mul := (hlim.mul tendsto_const_nhds).eventually (lt_mem_nhds hpos_sq)
    rw [eventually_nhdsWithin_iff] at hev_mul ⊢
    filter_upwards [hev_mul] with u hmul hu_gt
    have hmul' := hmul hu_gt
    have hΨ_est : Ψ (e_raw e.start) = 0 := by rw [he_st_eq, hΨr_zero]
    rw [hΨ_est, sub_zero] at hmul'
    have hinv_pos : 0 < (u - e.start)⁻¹ := inv_pos.mpr (sub_pos.mpr hu_gt)
    have hrew : (u - e.start)⁻¹ * Ψ (e_raw u) * dirDeriv4 Ψ r (deriv e_raw e.start) =
        (u - e.start)⁻¹ * (Ψ (e_raw u) * dirDeriv4 Ψ r (deriv e_raw e.start)) := by ring
    rw [hrew] at hmul'
    exact pos_of_mul_pos_right hmul' hinv_pos.le
  rw [eventually_nhdsWithin_iff] at hev_c_sign hev_e_sign
  obtain ⟨δ_cs, hδ_cs_pos, hball_cs⟩ := Metric.eventually_nhds_iff.mp hev_c_sign
  obtain ⟨δ_es, hδ_es_pos, hball_es⟩ := Metric.eventually_nhds_iff.mp hev_e_sign
  let t_cut : ℝ := max t_cut0 (c.finish - δ_cs / 2)
  have ht_cut : t_cut ∈ Ioo c.start c.finish :=
    ⟨lt_of_lt_of_le ht_cut0.1 (le_max_left _ _), max_lt ht_cut0.2 (by linarith)⟩
  have hct : MapsTo (c.terminalPart ht_cut).curve (Icc t_cut c.finish) R_cn.region :=
    fun s hs => hct0 ⟨(le_max_left _ _).trans hs.1, hs.2⟩
  let u_cut : ℝ := min u_cut0 (e.start + δ_es / 2)
  have hu_cut : u_cut ∈ Ioo e.start e.finish :=
    ⟨lt_min hu_cut0.1 (by linarith), lt_of_le_of_lt (min_le_left _ _) hu_cut0.2⟩
  have heu : MapsTo (e.initialPart hu_cut).curve (Icc e.start u_cut) R_cn.region :=
    fun s hs => heu0 ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hΨ_tc_sign : Ψ (c_raw t_cut) * dirDeriv4 Ψ r (deriv c_raw c.finish) < 0 := by
    refine hball_cs ?_ ht_cut.2
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_cut.2)]
    have : c.finish - δ_cs / 2 ≤ t_cut := le_max_right _ _
    linarith
  have hΨ_ue_sign : 0 < Ψ (e_raw u_cut) * dirDeriv4 Ψ r (deriv e_raw e.start) := by
    refine hball_es ?_ hu_cut.1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_cut.1)]
    have : u_cut ≤ e.start + δ_es / 2 := min_le_right _ _
    linarith
  have hsign_xz : Ψ (c_raw t_cut) * Ψ (e_raw u_cut) < 0 := by
    have hprod_neg : (Ψ (c_raw t_cut) * dirDeriv4 Ψ r (deriv c_raw c.finish)) *
        (Ψ (e_raw u_cut) * dirDeriv4 Ψ r (deriv e_raw e.start)) < 0 :=
      mul_neg_of_neg_of_pos hΨ_tc_sign hΨ_ue_sign
    have hrew : (Ψ (c_raw t_cut) * dirDeriv4 Ψ r (deriv c_raw c.finish)) *
        (Ψ (e_raw u_cut) * dirDeriv4 Ψ r (deriv e_raw e.start)) =
        (Ψ (c_raw t_cut) * Ψ (e_raw u_cut)) *
          (dirDeriv4 Ψ r (deriv c_raw c.finish) * dirDeriv4 Ψ r (deriv e_raw e.start)) := by ring
    rw [hrew] at hprod_neg
    by_contra hge; push Not at hge
    have : 0 ≤ (Ψ (c_raw t_cut) * Ψ (e_raw u_cut)) *
        (dirDeriv4 Ψ r (deriv c_raw c.finish) * dirDeriv4 Ψ r (deriv e_raw e.start)) :=
      mul_nonneg hge hsame_sign.le
    linarith
  -- Normal chart at x := c.curve t_cut inside R_cn.region
  let x_cn : R_cn.region := ⟨c.curve t_cut, hct ⟨le_rfl, ht_cut.2.le⟩⟩
  let z_cn : R_cn.region := ⟨e.curve u_cut, heu ⟨hu_cut.1.le, le_rfl⟩⟩
  obtain ⟨N_ch, _, hN_ch, _⟩ := R_cn.normalChart_vector hmet htor x_cn
  let tail := c.terminalPart ht_cut
  let head := e.initialPart hu_cut
  have hxt : x_cn.1 ∈ N_ch.exp.target := hN_ch.symm ▸ x_cn.2
  have hzt : z_cn.1 ∈ N_ch.exp.target := hN_ch.symm ▸ z_cn.2
  have htailIn : MapsTo tail.curve (Icc tail.start tail.finish) N_ch.exp.target := hN_ch.symm ▸ hct
  have hheadIn : MapsTo head.curve (Icc head.start head.finish) N_ch.exp.target := hN_ch.symm ▸ heu
  let P₁ : T_or.CausalChainWithin N_ch.exp.target x_cn.1 rU :=
    .snoc (.nil x_cn.1 hxt) tail (c.causal_suffix hc_caus ht_cut) htailIn
  let P_join : T_or.CausalChainWithin N_ch.exp.target x_cn.1 z_cn.1 :=
    .snoc P₁ head (e.causal_prefix he_caus hu_cut) hheadIn
  have hinit : G.FutureCausalAt (T_or.field x_cn.1) (N_ch.exp.symm x_cn.1) := by
    simp [N_ch.symm_base, LorentzianMetric.FutureCausalAt]
  have hendcone := (N_ch.chain_bound_from T_or P_join hinit).1
  let v_rad := N_ch.exp.symm z_cn.1
  have hvs := N_ch.exp.map_target hzt
  have H_rad := N_ch.radial_maximizer T_or hvs hendcone
  change ∃ Q : T_or.CausalChainWithin N_ch.exp.target x_cn.1 (N_ch.exp (N_ch.exp.symm z_cn.1)), _ at H_rad
  rw [N_ch.exp.right_inv hzt] at H_rad
  obtain ⟨Q_rad, hQ_len, _⟩ := H_rad
  -- Split Q_rad at a zero of Ψ_U : U → ℝ
  let Ψ_U : U → ℝ := fun y => Ψ y.1
  have hΨ_U_cont : ContinuousOn Ψ_U N_ch.exp.target := by
    refine hψ_cd.continuousOn.comp
      (continuous_spatialProj4_e4.comp continuous_subtype_val).continuousOn ?_
    intro y hy
    have hy_R : y ∈ R_cn.region := hN_ch ▸ hy
    exact hW_sub_PVq hy_R
  obtain ⟨w_hit, Q₁, Q₂, hw_hit_tgt, hΨ_hit, hQ_split⟩ :=
    causalChainWithin_split_at_sign_change Q_rad hΨ_U_cont hsign_xz.le
  have hq_hit_Vq : spatialProj4 w_hit.1 ∈ V_q := by
    apply hW_sub_PVq
    change w_hit ∈ R_cn.region
    rw [← hN_ch]; exact hw_hit_tgt
  have hq_hit_K₀ : spatialProj4 w_hit.1 ∈ K₀ := hψ_zero_in_K₀ _ hq_hit_Vq hΨ_hit
  -- Prove Q_rad.length = 0 (otherwise timeSeparation > 0 on one half shrinks t₂ - t₁!)
  let Leg₁ : T_or.CausalChainWithin univ p₁U w_hit :=
    ((c.initialPart ht_cut).asChain (c.causal_prefix hc_caus ht_cut)).append Q₁
  let Leg₂ : T_or.CausalChainWithin univ w_hit p₂U :=
    Q₂.append ((e.terminalPart hu_cut).asChain (e.causal_suffix he_caus hu_cut))
  have hLeg₁_caus : T_or.Causal p₁U w_hit :=
    (TimeOrientation.causalWithin_univ_iff T_or).mp
      (TimeOrientation.causalWithin_iff_nonempty_chain.mpr ⟨Leg₁⟩)
  have hLeg₂_caus : T_or.Causal w_hit p₂U :=
    (TimeOrientation.causalWithin_univ_iff T_or).mp
      (TimeOrientation.causalWithin_iff_nonempty_chain.mpr ⟨Leg₂⟩)
  have hLeg₁_in4 : CausalIn4 S.g S.ϑ S.exteriorDomain p₁U.1 w_hit.1 :=
    (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient p₁U w_hit).mp hLeg₁_caus
  have hLeg₂_in4 : CausalIn4 S.g S.ϑ S.exteriorDomain w_hit.1 p₂U.1 :=
    (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient w_hit p₂U).mp hLeg₂_caus
  let τ_hit : ℝ := w_hit.1 0
  have hw_hit_shift : stationaryFlow4 (-τ_hit) w_hit.1 = spacetimePoint4 0 (spatialProj4 w_hit.1) := by
    have h1 : w_hit.1 = spacetimePoint4 τ_hit (spatialProj4 w_hit.1) :=
      (spacetimePoint4_spatialProj4_e4 w_hit.1).symm
    nth_rw 1 [h1]
    rw [stationaryFlow4_spacetimePoint4_e4, add_neg_cancel]
  have hp_shift_eq : ∀ (s : ℝ) (y : Vec3),
      stationaryFlow4 (-τ_hit) (S.endMap4 (spacetimePoint4 s y)) =
        S.endMap4 (spacetimePoint4 (s - τ_hit) y) := by
    intro s y
    rw [← S.endMap4_stationaryFlow (-τ_hit), stationaryFlow4_spacetimePoint4_e4, ← sub_eq_add_neg]
  have hQ₁_zero : Q₁.length = 0 := by
    by_contra hne
    have hQ₁_pos : 0 < Q₁.length := lt_of_le_of_ne Q₁.length_nonneg (Ne.symm hne)
    have hLeg₁_pos : 0 < Leg₁.length := by
      simp only [Leg₁, TimeOrientation.CausalChainWithin.length_append,
        SmoothCurvePiece.length_asChain]
      have hinit_nn : 0 ≤ (c.initialPart ht_cut).properTime G := by
        rw [← (c.initialPart ht_cut).length_asChain (c.causal_prefix hc_caus ht_cut)]
        exact ((c.initialPart ht_cut).asChain (c.causal_prefix hc_caus ht_cut)).length_nonneg
      linarith
    have hts_pos : 0 < timeSeparation T_or p₁U w_hit :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hLeg₁_pos) (length_le_timeSeparation Leg₁)
    have hev := globallyHyperbolic_timeSeparation_eventually_gt hstrong hcpt_diam (p₁U, w_hit) hts_pos
    have hmap_cont : Continuous (fun s : ℝ =>
        ((⟨S.endMap4 (spacetimePoint4 s y₁),
          (S.killingNorm_stationary_endMap4_neg hR s hy₁).1⟩ : U), w_hit)) :=
      (hendU_cont hy₁).prodMk continuous_const
    have hev_s := hmap_cont.continuousAt (x := t₁) hev
    obtain ⟨ε_s, hε_s_pos, hball_s⟩ := Metric.eventually_nhds_iff.mp hev_s
    let t₁' : ℝ := t₁ + ε_s / 2
    have hts_pos' : 0 < timeSeparation T_or
        ⟨S.endMap4 (spacetimePoint4 t₁' y₁),
          (S.killingNorm_stationary_endMap4_neg hR t₁' hy₁).1⟩ w_hit := by
      apply hball_s
      rw [Real.dist_eq]; dsimp [t₁']
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
    have hcaus' : T_or.Causal
        ⟨S.endMap4 (spacetimePoint4 t₁' y₁),
          (S.killingNorm_stationary_endMap4_neg hR t₁' hy₁).1⟩ w_hit := by
      by_contra hnc
      rw [timeSeparation_of_not_causal hnc] at hts_pos'
      exact lt_irrefl 0 hts_pos'
    have hc₁'_in4 : CausalIn4 S.g S.ϑ S.exteriorDomain
        (S.endMap4 (spacetimePoint4 t₁' y₁)) w_hit.1 :=
      (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient _ w_hit).mp hcaus'
    have hc₁_sh := S.causalIn4_stationaryFlow (-τ_hit) hc₁'_in4
    rw [hp_shift_eq t₁' y₁, hw_hit_shift] at hc₁_sh
    have hc₂_sh := S.causalIn4_stationaryFlow (-τ_hit) hLeg₂_in4
    change CausalIn4 S.g S.ϑ S.exteriorDomain (stationaryFlow4 (-τ_hit) w_hit.1)
      (stationaryFlow4 (-τ_hit) (S.endMap4 (spacetimePoint4 t₂ y₂))) at hc₂_sh
    rw [hw_hit_shift, hp_shift_eq t₂ y₂] at hc₂_sh
    have hmin := hmin_flight ((t₁' - τ_hit, t₂ - τ_hit), (y₁, y₂, spatialProj4 w_hit.1))
      ⟨hy₁, hy₂, hq_hit_K₀, hc₁_sh, hc₂_sh⟩
    dsimp [t₁'] at hmin
    linarith
  have hQ₂_zero : Q₂.length = 0 := by
    by_contra hne
    have hQ₂_pos : 0 < Q₂.length := lt_of_le_of_ne Q₂.length_nonneg (Ne.symm hne)
    have hLeg₂_pos : 0 < Leg₂.length := by
      simp only [Leg₂, TimeOrientation.CausalChainWithin.length_append,
        SmoothCurvePiece.length_asChain]
      have hterm_nn : 0 ≤ (e.terminalPart hu_cut).properTime G := by
        rw [← (e.terminalPart hu_cut).length_asChain (e.causal_suffix he_caus hu_cut)]
        exact ((e.terminalPart hu_cut).asChain (e.causal_suffix he_caus hu_cut)).length_nonneg
      linarith
    have hts_pos : 0 < timeSeparation T_or w_hit p₂U :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hLeg₂_pos) (length_le_timeSeparation Leg₂)
    have hev := globallyHyperbolic_timeSeparation_eventually_gt hstrong hcpt_diam (w_hit, p₂U) hts_pos
    have hmap_cont : Continuous (fun s : ℝ =>
        (w_hit, (⟨S.endMap4 (spacetimePoint4 s y₂),
          (S.killingNorm_stationary_endMap4_neg hR s hy₂).1⟩ : U))) :=
      continuous_const.prodMk (hendU_cont hy₂)
    have hev_s := hmap_cont.continuousAt (x := t₂) hev
    obtain ⟨ε_s, hε_s_pos, hball_s⟩ := Metric.eventually_nhds_iff.mp hev_s
    let t₂' : ℝ := t₂ - ε_s / 2
    have hts_pos' : 0 < timeSeparation T_or w_hit
        ⟨S.endMap4 (spacetimePoint4 t₂' y₂),
          (S.killingNorm_stationary_endMap4_neg hR t₂' hy₂).1⟩ := by
      apply hball_s
      rw [Real.dist_eq]; dsimp [t₂']
      have : t₂ - ε_s / 2 - t₂ = -(ε_s / 2) := by ring
      rw [this, abs_neg, abs_of_pos (by linarith)]; linarith
    have hcaus' : T_or.Causal w_hit
        ⟨S.endMap4 (spacetimePoint4 t₂' y₂),
          (S.killingNorm_stationary_endMap4_neg hR t₂' hy₂).1⟩ := by
      by_contra hnc
      rw [timeSeparation_of_not_causal hnc] at hts_pos'
      exact lt_irrefl 0 hts_pos'
    have hc₂'_in4 : CausalIn4 S.g S.ϑ S.exteriorDomain
        w_hit.1 (S.endMap4 (spacetimePoint4 t₂' y₂)) :=
      (coreCausal_iff_causalIn4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient w_hit _).mp hcaus'
    have hc₁_sh := S.causalIn4_stationaryFlow (-τ_hit) hLeg₁_in4
    change CausalIn4 S.g S.ϑ S.exteriorDomain
      (stationaryFlow4 (-τ_hit) (S.endMap4 (spacetimePoint4 t₁ y₁)))
      (stationaryFlow4 (-τ_hit) w_hit.1) at hc₁_sh
    rw [hp_shift_eq t₁ y₁, hw_hit_shift] at hc₁_sh
    have hc₂_sh := S.causalIn4_stationaryFlow (-τ_hit) hc₂'_in4
    rw [hw_hit_shift, hp_shift_eq t₂' y₂] at hc₂_sh
    have hmin := hmin_flight ((t₁ - τ_hit, t₂' - τ_hit), (y₁, y₂, spatialProj4 w_hit.1))
      ⟨hy₁, hy₂, hq_hit_K₀, hc₁_sh, hc₂_sh⟩
    dsimp [t₂'] at hmin
    linarith
  -- Hence N_ch.radialTime z_cn.1 = 0, so P_join.length = N_ch.radialTime z_cn.1 and Junction radiality applies!
  have hQ_len_rad : Q_rad.length = N_ch.radialTime z_cn.1 := hQ_len
  have hrad_zero : N_ch.radialTime z_cn.1 = 0 := by
    rw [← hQ_len_rad, ← hQ_split, hQ₁_zero, hQ₂_zero, add_zero]
  have hP_eq_rad : P_join.length = N_ch.radialTime z_cn.1 := by
    refine le_antisymm (N_ch.chain_bound T_or P_join) ?_
    rw [hrad_zero]; exact P_join.length_nonneg
  have himg := (N_ch.chain_equality_iff_radial_image T_or P_join).mp hP_eq_rad
  have hs₁ : tail.curve '' Icc tail.start tail.finish ⊆ N_ch.radialImage v_rad 0 1 := by
    change _ ⊆ N_ch.radialImage (N_ch.exp.symm z_cn.1) 0 1
    rw [← himg]; intro y hy
    simp only [P_join, P₁, TimeOrientation.CausalChainWithin.image]
    exact Or.inl (Or.inr hy)
  have hs₂ : head.curve '' Icc head.start head.finish ⊆ N_ch.radialImage v_rad 0 1 := by
    change _ ⊆ N_ch.radialImage (N_ch.exp.symm z_cn.1) 0 1
    rw [← himg]; intro y hy
    simp only [P_join, TimeOrientation.CausalChainWithin.image]
    exact Or.inr hy
  let A_rad : NormalCausalPiece N_ch T_or x_cn.1 rU :=
    ⟨tail, c.causal_suffix hc_caus ht_cut, htailIn, hinit⟩
  let B_rad : NormalCausalPiece N_ch T_or rU z_cn.1 :=
    ⟨head, e.causal_prefix he_caus hu_cut, hheadIn, (N_ch.chain_bound_from T_or P₁ hinit).1⟩
  obtain ⟨a_vel, ha_vel_pos, heq_v₁⟩ :=
    A_rad.actual_velocity_radial hvs hendcone hs₁ ⟨A_rad.piece.ordered.le, le_rfl⟩
  obtain ⟨b_vel, hb_vel_pos, heq_v₂⟩ :=
    B_rad.actual_velocity_radial hvs hendcone hs₂ ⟨le_rfl, B_rad.piece.ordered.le⟩
  rw [A_rad.position_finish] at heq_v₁
  rw [B_rad.position_start] at heq_v₂
  let J_rad : Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (N_ch.exp : Vec4 → U) (N_ch.exp.symm rU) v_rad
  change (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.finish : Vec4) = a_vel • J_rad at heq_v₁
  change (curveVelocity (I := 𝓘(ℝ, Vec4)) e.curve e.start : Vec4) = b_vel • J_rad at heq_v₂
  let s_pos : ℝ := b_vel / a_vel
  have hs_pos : 0 < s_pos := div_pos hb_vel_pos ha_vel_pos
  have hvel_prop : (curveVelocity (I := 𝓘(ℝ, Vec4)) e.curve e.start : Vec4) =
      s_pos • (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.finish : Vec4) := by
    dsimp [s_pos]; rw [heq_v₂, heq_v₁, smul_smul, div_mul_cancel₀ _ ha_vel_pos.ne']
  -- Step 6: Glue c and e across rU and contradict no_sphere_flight_time_minimizing_null_geodesic
  exact S.glue_transverse_null_geodesics_sphere_contradiction hreg hmet htor hR hy₁ hy₂
    hVq_open hq_Vq hψ_cd hψ_q hψ_zero_in_K₀
    (fun t₁' t₂' y₁' y₂' q' hy₁' hy₂' hq' hc1 hc2 =>
      hmin_flight ((t₁', t₂'), (y₁', y₂', q')) ⟨hy₁', hy₂', hq', hc1, hc2⟩)
    rfl rfl rfl c e hc_caus he_caus hc_geod he_geod hc_zero he_zero hc_trans hs_pos hvel_prop

/-! ### 3. Orbit Invariance and Periodic Ergoregion Orbit Exit / Supremum Lower Bound -/

/-- Derivative of a `IsStationaryEffectivePeriodicFlow4` orbit `τ ↦ Φ τ x` at any angle `θ : ℝ`. -/
lemma hasDerivAt_stationaryEffectivePeriodicFlow4
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ g U)
    {x : Vec4} (hx : x ∈ U) (θ : ℝ) :
    HasDerivAt (fun τ : ℝ => Φ τ x) (Z (Φ θ x)) θ := by
  rw [vec4_hasDerivAt_iff_coords]
  intro σ
  have hxθ : Φ θ x ∈ U := hFlow.flow_maps θ hx
  have hsub : HasDerivAt (fun τ : ℝ => τ - θ) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const θ
  have hcomp :=
    HasDerivAt.scomp_of_eq θ (hFlow.flow_generator (Φ θ x) hxθ σ) hsub (sub_self θ).symm
  have hfn : ((fun s : ℝ => Φ s (Φ θ x) σ) ∘ fun τ : ℝ => τ - θ) =
      fun τ : ℝ => Φ τ x σ := by
    funext τ
    change Φ (τ - θ) (Φ θ x) σ = Φ τ x σ
    rw [← hFlow.flow_add (τ - θ) θ x hx, sub_add_cancel]
  rw [hfn, one_smul] at hcomp
  exact hcomp

/-- Both `killingNorm4 stationaryVec4 S.g` and `orbitAreaInvariant4 stationaryVec4 Z S.g` are
invariant along the `2π`-periodic flow `Φ θ` and agree with their values at `(0, spatialProj4 (Φ θ x))`. -/
lemma orbitArea_and_killingNorm_along_stationaryPeriodicFlow
    {W : Set Vec3} (hW_open : IsOpen W) (hW_sub_Q : W ⊆ S.Q)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
    {x : Vec4} (hx : x ∈ stationaryCylinder4 W) (θ : ℝ) :
    let q_θ : Vec3 := spatialProj4 (Φ θ x)
    q_θ ∈ W ∧
    Z (spacetimePoint4 0 q_θ) = Z (Φ θ x) ∧
    killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_θ) =
      killingNorm4 stationaryVec4 S.g x ∧
    orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q_θ) =
      orbitAreaInvariant4 stationaryVec4 Z S.g x := by
  have hU_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4_e4 hW_open
  have hU_sub_Ω : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hy => S.Q_sub_Ω₃ (hW_sub_Q hy)
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.g y μ ν) (stationaryCylinder4 W) :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hU_sub_Ω
  have hg_lor : IsLorentzianMetric4 S.g (stationaryCylinder4 W) :=
    fun y hy => S.horizon_data.vacuum.lorentzian y (hU_sub_Ω hy)
  have hpb_eq := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4 hW_open hg_sm hg_lor hFlow θ x hx
  have hxθ_W : Φ θ x ∈ stationaryCylinder4 W := hFlow.flow_maps θ hx
  let q_θ : Vec3 := spatialProj4 (Φ θ x)
  have hq_θ_W : q_θ ∈ W := hxθ_W
  have hZ_time := stationaryEffectivePeriodicFlow4_time_indep hW_open hFlow
  have hZ_eq : Z (spacetimePoint4 0 q_θ) = Z (Φ θ x) := by
    have hpt : spacetimePoint4 (Φ θ x 0) q_θ = Φ θ x :=
      spacetimePoint4_spatialProj4_e4 (Φ θ x)
    exact (hZ_time q_θ hq_θ_W (Φ θ x 0)).symm.trans (congrArg Z hpt)
  -- Differentiability of Φ θ at x
  have hΦθ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Φ θ) (stationaryCylinder4 W) := by
    have hfn : Φ θ = Function.uncurry Φ ∘ fun y : Vec4 => (θ, y) := rfl
    rw [hfn]
    exact hFlow.smooth_flow.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨mem_univ θ, hy⟩)
  have hΦθ_d : DifferentiableAt ℝ (Φ θ) x :=
    contDiffOn_differentiableAt_qh hU_open hΦθ_cd hx
  -- Pushforward of T = basisVec4 0 and Z x under Φ θ
  have hfv_T : fderiv ℝ (Φ θ) x (basisVec4 0) = basisVec4 0 := by
    have hline : HasDerivAt (fun s : ℝ => x + s • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x
    have hc := (show HasFDerivAt (Φ θ) (fderiv ℝ (Φ θ) x) (x + (0 : ℝ) • basisVec4 0) by
      simpa using hΦθ_d.hasFDerivAt).comp_hasDerivAt 0 hline
    have hfl_eq : (fun s : ℝ => Φ θ (x + s • basisVec4 0)) =
        fun s : ℝ => Φ θ x + s • basisVec4 0 := by
      funext s
      have h1 : x + s • basisVec4 0 = stationaryFlow4 s x := by ext μ; simp [stationaryFlow4]
      have h2 : Φ θ x + s • basisVec4 0 = stationaryFlow4 s (Φ θ x) := by ext μ; simp [stationaryFlow4]
      rw [h1, h2, hFlow.flow_stationary θ s x hx]
    have hd2 : HasDerivAt (fun s : ℝ => Φ θ x + s • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add (Φ θ x)
    rw [← hfl_eq] at hd2
    exact hc.unique hd2
  have hfv_Z : fderiv ℝ (Φ θ) x (Z x) = Z (Φ θ x) := by
    have horb0 : HasDerivAt (fun τ : ℝ => Φ τ x) (Z x) 0 := by
      have h := hasDerivAt_stationaryEffectivePeriodicFlow4 hFlow hx 0
      rwa [hFlow.flow_zero x hx] at h
    have hc := (show HasFDerivAt (Φ θ) (fderiv ℝ (Φ θ) x) (Φ 0 x) by
      rw [hFlow.flow_zero x hx]; exact hΦθ_d.hasFDerivAt).comp_hasDerivAt 0 horb0
    have hev_add : (fun τ : ℝ => Φ θ (Φ τ x)) =ᶠ[𝓝 (0 : ℝ)] fun τ : ℝ => Φ (θ + τ) x := by
      filter_upwards with τ
      exact (hFlow.flow_add θ τ x hx).symm
    have hadd_hd : HasDerivAt (fun τ : ℝ => θ + τ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add θ
    have horbθ := HasDerivAt.scomp_of_eq (0 : ℝ)
      (hasDerivAt_stationaryEffectivePeriodicFlow4 hFlow hx θ) hadd_hd (add_zero θ).symm
    rw [one_smul] at horbθ
    exact hc.unique (horbθ.congr_of_eventuallyEq hev_add)
  -- Metric pairings via pullbackSym2_4_bilinForm4_eq
  have hTT : killingNorm4 stationaryVec4 S.g (Φ θ x) = killingNorm4 stationaryVec4 S.g x := by
    have h := pullbackSym2_4_bilinForm4_eq (g := S.g) hΦθ_d (basisVec4 0) (basisVec4 0)
    rw [hpb_eq, hfv_T] at h
    exact h.symm
  have hTZ : bilinForm4 (S.g (Φ θ x)) (stationaryVec4 (Φ θ x)) (Z (Φ θ x)) =
      bilinForm4 (S.g x) (stationaryVec4 x) (Z x) := by
    have h := pullbackSym2_4_bilinForm4_eq (g := S.g) hΦθ_d (basisVec4 0) (Z x)
    rw [hpb_eq, hfv_T, hfv_Z] at h
    exact h.symm
  have hZZ : killingNorm4 Z S.g (Φ θ x) = killingNorm4 Z S.g x := by
    have h := pullbackSym2_4_bilinForm4_eq (g := S.g) hΦθ_d (Z x) (Z x)
    rw [hpb_eq, hfv_Z] at h
    exact h.symm
  -- Shift Φ θ x to (0, q_θ) using t-independence of S.g and Z
  have hq_θ_Ω : q_θ ∈ S.Ω₃ := S.Q_sub_Ω₃ (hW_sub_Q hq_θ_W)
  have hg_0_eq : S.g (spacetimePoint4 0 q_θ) = S.g (Φ θ x) := by
    have hpt : spacetimePoint4 (Φ θ x 0) q_θ = Φ θ x :=
      spacetimePoint4_spatialProj4_e4 (Φ θ x)
    exact (S.g_spacetimePoint4_eq hq_θ_Ω (Φ θ x 0)).symm.trans (congrArg S.g hpt)
  have hTT_0 : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_θ) =
      killingNorm4 stationaryVec4 S.g x := by
    unfold killingNorm4 quadForm4 stationaryVec4 at hTT ⊢
    rw [hg_0_eq]; exact hTT
  have hW_0 : orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q_θ) =
      orbitAreaInvariant4 stationaryVec4 Z S.g x := by
    unfold orbitAreaInvariant4 killingNorm4 quadForm4
    change (bilinForm4 (S.g (spacetimePoint4 0 q_θ)) (basisVec4 0) (Z (spacetimePoint4 0 q_θ))) ^ 2 -
        bilinForm4 (S.g (spacetimePoint4 0 q_θ)) (basisVec4 0) (basisVec4 0) *
          bilinForm4 (S.g (spacetimePoint4 0 q_θ)) (Z (spacetimePoint4 0 q_θ))
            (Z (spacetimePoint4 0 q_θ)) = _
    rw [hg_0_eq, hZ_eq]
    change (bilinForm4 (S.g (Φ θ x)) (stationaryVec4 (Φ θ x)) (Z (Φ θ x))) ^ 2 -
        killingNorm4 stationaryVec4 S.g (Φ θ x) * killingNorm4 Z S.g (Φ θ x) = _
    rw [hTZ, hTT, hZZ]
    rfl
  exact ⟨hq_θ_W, hZ_eq, hTT_0, hW_0⟩

/-- **Periodic Ergoregion Orbit Exit & Velocity-Supremum Lower Bound**:
around every spatial point `p ∈ S.Q` in the open ergoregion (`0 < g_{(0, p)}(T, T)`), there exists a
radius `r_p > 0` (`ball p (2 * r_p) ⊆ {q ∈ S.Q | 0 < g_{(0, q)}(T, T)}`) depending **only on `S`
and `p`** such that for ANY open `W ⊆ S.Q`, ANY `2π`-periodic stationary Killing flow `(Z, Φ)` on
`stationaryCylinder4 W`, and ANY `q₀ ∈ W` with `0 < W[T, Z](0, q₀)`:
1. The `2π`-orbit `θ ↦ spatialProj4 (Φ θ (0, q₀))` exits `ball p (2 * r_p)` at some
   `θ_* ∈ Ioo 0 (2 * Real.pi)` (`2 * r_p ≤ dist (spatialProj4 (Φ θ_* (0, q₀))) p`);
2. If `q₀ ∈ ball p r_p`, there exists `θ_max ∈ Icc 0 (2 * Real.pi)` such that
   `r_p / (2 * Real.pi) < ‖spatialProj4 (Z (spacetimePoint4 0 (spatialProj4 (Φ θ_max (0, q₀)))))‖`. -/
theorem periodic_ergoregion_orbit_exit_and_sup_lower_bound
    {p : Vec3} (hp_Q : p ∈ S.Q)
    (hp_ergo : 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 p)) :
    ∃ r_p > 0,
      Metric.ball p (2 * r_p) ⊆
        {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} ∧
      ∀ {W : Set Vec3}, IsOpen W → W ⊆ S.Q →
        ∀ {Z : VecField4} {Φ : ℝ → Vec4 → Vec4},
          IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W) →
          ∀ {q₀ : Vec3}, q₀ ∈ W →
            0 < orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q₀) →
            (∃ θ_exit ∈ Ioo (0 : ℝ) (2 * Real.pi),
              2 * r_p ≤ dist (spatialProj4 (Φ θ_exit (spacetimePoint4 0 q₀))) p) ∧
            (q₀ ∈ Metric.ball p r_p →
              ∃ θ_max ∈ Icc (0 : ℝ) (2 * Real.pi),
                r_p / (2 * Real.pi) <
                  ‖spatialProj4 (Z (spacetimePoint4 0
                    (spatialProj4 (Φ θ_max (spacetimePoint4 0 q₀)))))‖) := by
  let x_p : Vec4 := spacetimePoint4 0 p
  have hxp_E : x_p ∈ S.exteriorDomain := by
    change spatialProj4 x_p ∈ S.Q; dsimp [x_p]; rwa [spatialProj4_spacetimePoint4_e4]
  let M_p : Matrix (Fin 4) (Fin 4) ℝ := S.g x_p
  have hlor_p : IsLorentzianMatrix4 M_p :=
    S.horizon_data.vacuum.lorentzian x_p (S.exteriorDomain_sub_ambient hxp_E)
  let X_p : ℝ := killingNorm4 stationaryVec4 S.g x_p
  have hXp_pos : 0 < X_p := hp_ergo
  have hMp_T : quadForm4 M_p (basisVec4 0) = X_p := rfl
  -- Construct M_p-unit timelike vector w₀ orthogonal to basisVec4 0
  let N_ϑ : Vec4 := lorentzGrad4 S.g S.ϑ x_p
  have hNϑ_T : bilinForm4 M_p N_ϑ (basisVec4 0) = 1 := by
    dsimp [M_p, N_ϑ]
    rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_p]
    exact S.ϑ_stationary_rate x_p hxp_E
  have hNϑ_tl : quadForm4 M_p N_ϑ < 0 := by
    dsimp [M_p, N_ϑ]; rw [quadForm4_lorentzGrad4_self hlor_p]
    exact S.ϑ_timelike_gradient x_p hxp_E
  let U₀ : Vec4 := N_ϑ - (1 / X_p) • basisVec4 0
  have hU₀_orth_T : bilinForm4 M_p U₀ (basisVec4 0) = 0 := by
    dsimp [U₀]
    rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh, hNϑ_T]
    change 1 - 1 / X_p * quadForm4 M_p (basisVec4 0) = 0
    rw [hMp_T, one_div_mul_cancel hXp_pos.ne', sub_self]
  have hU₀_tl : quadForm4 M_p U₀ < 0 := by
    have hq_sub : quadForm4 M_p U₀ =
        quadForm4 M_p N_ϑ - (1 / X_p) * bilinForm4 M_p (basisVec4 0) N_ϑ := by
      dsimp [U₀]
      unfold quadForm4
      rw [bilinForm4_symm_of_isSymm hlor_p.isSymm U₀ U₀]
      nth_rw 1 [show U₀ = N_ϑ - (1 / X_p) • basisVec4 0 from rfl]
      rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
          bilinForm4_symm_of_isSymm hlor_p.isSymm (basisVec4 0) U₀, hU₀_orth_T,
          mul_zero, sub_zero, bilinForm4_symm_of_isSymm hlor_p.isSymm N_ϑ U₀]
      change bilinForm4 M_p (N_ϑ - (1 / X_p) • basisVec4 0) N_ϑ = _
      rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh]
    rw [hq_sub, bilinForm4_symm_of_isSymm hlor_p.isSymm (basisVec4 0) N_ϑ, hNϑ_T, mul_one]
    have hinv_pos : 0 < 1 / X_p := one_div_pos.mpr hXp_pos
    linarith
  let w₀ : Vec4 := (1 / Real.sqrt (-quadForm4 M_p U₀)) • U₀
  have hw₀_orth_T : bilinForm4 M_p w₀ (basisVec4 0) = 0 := by
    dsimp [w₀]; rw [bilinForm4_smul_left_qh, hU₀_orth_T, mul_zero]
  have hw₀_unit_tl : quadForm4 M_p w₀ = -1 := by
    dsimp [w₀]; unfold quadForm4
    rw [bilinForm4_smul_left_qh, bilinForm4_smul_right_qh]
    have hpos : 0 < -quadForm4 M_p U₀ := neg_pos.mpr hU₀_tl
    have hsq : Real.sqrt (-quadForm4 M_p U₀) * Real.sqrt (-quadForm4 M_p U₀) = -quadForm4 M_p U₀ :=
      Real.mul_self_sqrt hpos.le
    have hne : Real.sqrt (-quadForm4 M_p U₀) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    change 1 / Real.sqrt (-quadForm4 M_p U₀) *
      (1 / Real.sqrt (-quadForm4 M_p U₀) * quadForm4 M_p U₀) = -1
    field_simp [hne]
    linarith
  -- Positive-definite quadratic form Q_pos v = quadForm4 M_p v + 2 * (bilinForm4 M_p w₀ v)^2
  let Q_pos : Vec4 → ℝ := fun v => quadForm4 M_p v + 2 * (bilinForm4 M_p w₀ v) ^ 2
  have hQ_pos_cont : Continuous Q_pos := by
    dsimp [Q_pos]; unfold quadForm4 bilinForm4
    refine (continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
      ((continuous_const.mul (vec4CoordCLM μ).continuous).mul (vec4CoordCLM ν).continuous)).add ?_
    exact continuous_const.mul ((continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
      (continuous_const.mul (vec4CoordCLM ν).continuous)).pow 2)
  have hQ_pos_strict : ∀ v : Vec4, v ≠ 0 → 0 < Q_pos v := by
    intro v hv
    let t_v : ℝ := bilinForm4 M_p w₀ v
    let v_perp : Vec4 := v + t_v • w₀
    have hv_perp_orth : bilinForm4 M_p w₀ v_perp = 0 := by
      dsimp [v_perp]
      rw [bilinForm4_add_right_qh, bilinForm4_smul_right_qh]
      change t_v + t_v * quadForm4 M_p w₀ = 0
      rw [hw₀_unit_tl]; ring
    have hdecomp : Q_pos v = quadForm4 M_p v_perp + t_v ^ 2 := by
      have hv_eq : v = v_perp - t_v • w₀ := by dsimp [v_perp]; abel
      have hq_v : quadForm4 M_p v = quadForm4 M_p v_perp - t_v ^ 2 := by
        nth_rw 1 [hv_eq]
        unfold quadForm4
        rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
            bilinForm4_symm_of_isSymm hlor_p.isSymm v_perp (v_perp - t_v • w₀),
            bilinForm4_sub_left_qh, bilinForm4_smul_left_qh, hv_perp_orth,
            mul_zero, sub_zero,
            bilinForm4_symm_of_isSymm hlor_p.isSymm w₀ (v_perp - t_v • w₀),
            bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
            bilinForm4_symm_of_isSymm hlor_p.isSymm v_perp w₀, hv_perp_orth]
        change quadForm4 M_p v_perp - t_v * (0 - t_v * quadForm4 M_p w₀) = _
        rw [hw₀_unit_tl]; unfold quadForm4; ring
      change quadForm4 M_p v + 2 * t_v ^ 2 = quadForm4 M_p v_perp + t_v ^ 2
      rw [hq_v]; ring
    rw [hdecomp]
    by_cases hvp0 : v_perp = 0
    · have htv_ne : t_v ≠ 0 := by
        intro h0
        apply hv
        have : v + 0 = 0 := by simpa [v_perp, h0] using hvp0
        simpa using this
      rw [hvp0]
      have hq0 : quadForm4 M_p 0 = 0 := by unfold quadForm4 bilinForm4; simp
      rw [hq0, zero_add]
      exact sq_pos_of_ne_zero htv_ne
    · have hvp_pos := spacelike_of_lorentzian_orth_timelike_ci hlor_p
        (by rw [hw₀_unit_tl]; norm_num) hv_perp_orth hvp0
      nlinarith [sq_nonneg t_v]
  -- Attain minimum c₀ > 0 of Q_pos on Metric.sphere (0 : Vec4) 1
  have hb0_norm : ‖(basisVec4 0 : Vec4)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ μ : Fin 4, ‖(basisVec4 0 : Vec4) μ‖ ^ 2) = 1 := by
      simp [basisVec4_coord_ite]
    rw [hsum, Real.sqrt_one]
  have hb0_sph : (basisVec4 0 : Vec4) ∈ Metric.sphere (0 : Vec4) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; exact hb0_norm
  obtain ⟨c₀, ⟨v_min, hv_min_sph, hv_min_eq⟩, hc₀_bot⟩ :=
    ((isCompact_sphere (0 : Vec4) 1).image hQ_pos_cont).exists_isLeast
      ⟨Q_pos (basisVec4 0), ⟨basisVec4 0, hb0_sph, rfl⟩⟩
  have hv_min_norm : ‖v_min‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv_min_sph
  have hc₀_pos : 0 < c₀ := by
    rw [← hv_min_eq]
    exact hQ_pos_strict v_min (fun h0 => by rw [h0, norm_zero] at hv_min_norm; norm_num at hv_min_norm)
  have hQ_coercive : ∀ v : Vec4, c₀ * ‖v‖ ^ 2 ≤ Q_pos v := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0
      have h0 : Q_pos 0 = 0 := by dsimp [Q_pos]; unfold quadForm4 bilinForm4; simp
      rw [norm_zero, h0]; norm_num
    · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : Vec4 := (1 / ‖v‖) • v
      have hu_sph : u ∈ Metric.sphere (0 : Vec4) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hnv_pos),
          one_div_mul_cancel hnv_pos.ne']
      have hle : c₀ ≤ Q_pos u := hc₀_bot ⟨u, hu_sph, rfl⟩
      have hhom : Q_pos u = (1 / ‖v‖) ^ 2 * Q_pos v := by
        dsimp [Q_pos, u]
        unfold quadForm4
        rw [bilinForm4_smul_left_qh, bilinForm4_smul_right_qh, bilinForm4_smul_right_qh]
        ring
      rw [hhom] at hle
      have hm := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
      have hcancel : ‖v‖ ^ 2 * ((1 / ‖v‖) ^ 2 * Q_pos v) = Q_pos v := by
        field_simp [hnv_pos.ne']
      rw [hcancel] at hm
      linarith
  -- Choose radius r_p > 0 around p ∈ S.Q so ball p (2 * r_p) ⊆ {X > 0} and |g(0, q) - M_p| ≤ c₀ / 32
  have hp_Ω : p ∈ S.Ω₃ := S.Q_sub_Ω₃ hp_Q
  let U_near : Set Vec3 :=
    {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) ∧
      ∀ μ ν : Fin 4, |S.g (spacetimePoint4 0 q) μ ν - M_p μ ν| < c₀ / 32}
  have hp_U_near : p ∈ U_near := by
    refine ⟨hp_Q, hp_ergo, fun μ ν => ?_⟩
    change |M_p μ ν - M_p μ ν| < c₀ / 32
    rw [sub_self, abs_zero]; linarith
  have hU_near_nhds : U_near ∈ 𝓝 p := by
    have hQ_nhds : S.Q ∈ 𝓝 p := S.isOpen_Q.mem_nhds hp_Q
    have hpt_cont : ContinuousAt (spacetimePoint4 0) p :=
      (continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)).continuousAt
    have hg_cont : ∀ μ ν : Fin 4, ContinuousAt (fun q : Vec3 => S.g (spacetimePoint4 0 q) μ ν) p := by
      intro μ ν
      exact (((S.horizon_data.vacuum.smooth μ ν).contDiffAt
        ((isOpen_stationaryCylinder4_e4 S.isOpen_Ω₃).mem_nhds
          (S.exteriorDomain_sub_ambient hxp_E))).continuousAt).comp
        (x := p) hpt_cont
    have hev_ergo : ∀ᶠ q : Vec3 in 𝓝 p,
        0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) := by
      have hk_cont : ContinuousAt (fun q : Vec3 =>
          killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) p := by
        have heq : (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) =
            fun q : Vec3 => S.g (spacetimePoint4 0 q) 0 0 := by
          funext q; exact S.killingNorm_stationary_eq_g00 (spacetimePoint4 0 q)
        rw [heq]; exact hg_cont 0 0
      exact hk_cont.eventually (lt_mem_nhds hp_ergo)
    have hev_mat : ∀ᶠ q : Vec3 in 𝓝 p,
        ∀ μ ν : Fin 4, |S.g (spacetimePoint4 0 q) μ ν - M_p μ ν| < c₀ / 32 := by
      rw [Filter.eventually_all]; intro μ
      rw [Filter.eventually_all]; intro ν
      have h0 : |S.g (spacetimePoint4 0 p) μ ν - M_p μ ν| < c₀ / 32 := by
        change |M_p μ ν - M_p μ ν| < c₀ / 32; rw [sub_self, abs_zero]; linarith
      exact ((hg_cont μ ν).sub continuousAt_const).abs.eventually (gt_mem_nhds h0)
    filter_upwards [hQ_nhds, hev_ergo, hev_mat] with q hq1 hq2 hq3
    exact ⟨hq1, hq2, hq3⟩
  obtain ⟨R_near, hR_near_pos, hball_near⟩ := Metric.mem_nhds_iff.mp hU_near_nhds
  let r_p : ℝ := R_near / 2
  have hr_p_pos : 0 < r_p := half_pos hR_near_pos
  have h2rp_eq : 2 * r_p = R_near := by dsimp [r_p]; ring
  refine ⟨r_p, hr_p_pos, ?_, ?_⟩
  · intro q hq
    rw [h2rp_eq] at hq
    exact ⟨(hball_near hq).1, (hball_near hq).2.1⟩
  -- Quadratic perturbation bound on ball p (2 * r_p)
  have hquad_diff : ∀ q ∈ Metric.ball p (2 * r_p), ∀ v : Vec4,
      |quadForm4 (S.g (spacetimePoint4 0 q)) v - quadForm4 M_p v| ≤ (c₀ / 2) * ‖v‖ ^ 2 := by
    intro q hq v
    rw [h2rp_eq] at hq
    have hmat := (hball_near hq).2.2
    have hcoord_le : ∀ μ : Fin 4, |v μ| ≤ ‖v‖ := fun μ => by
      have hsq : (v μ) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have h1 : (v μ) ^ 2 ≤ ∑ ν : Fin 4, (v ν) ^ 2 :=
          Finset.single_le_sum (fun ν _ => sq_nonneg (v ν)) (Finset.mem_univ μ)
        simpa [Real.norm_eq_abs] using h1
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg v))
    have hrew : quadForm4 (S.g (spacetimePoint4 0 q)) v - quadForm4 M_p v =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (S.g (spacetimePoint4 0 q) μ ν - M_p μ ν) * v μ * v ν := by
      unfold quadForm4 bilinForm4
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hrew]
    calc |∑ μ : Fin 4, ∑ ν : Fin 4,
            (S.g (spacetimePoint4 0 q) μ ν - M_p μ ν) * v μ * v ν|
        ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
            |(S.g (spacetimePoint4 0 q) μ ν - M_p μ ν) * v μ * v ν| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, (c₀ / 32) * ‖v‖ * ‖v‖ := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |S.g (spacetimePoint4 0 q) μ ν - M_p μ ν| * |v μ| ≤ (c₀ / 32) * ‖v‖ :=
            mul_le_mul (hmat μ ν).le (hcoord_le μ) (abs_nonneg _) (by linarith)
          exact mul_le_mul h1 (hcoord_le ν) (abs_nonneg _) (by positivity)
      _ = (c₀ / 2) * ‖v‖ ^ 2 := by simp; ring
  -- Constant linear functional ℓ₃ : Vec3 →L[ℝ] ℝ
  let pt0_lm : Vec3 →ₗ[ℝ] Vec4 :=
    { toFun := fun u => spacetimePoint4 0 u
      map_add' := fun u₁ u₂ => by
        ext μ; cases μ using Fin.cases with
        | zero => simp [spacetimePoint4_zero_coord_e4]
        | succ i => simp [spacetimePoint4_succ_coord_e4]
      map_smul' := fun c u => by
        ext μ; cases μ using Fin.cases with
        | zero => simp [spacetimePoint4_zero_coord_e4]
        | succ i =>
          change (spacetimePoint4 0 (c • u)) i.succ = c * (spacetimePoint4 0 u) i.succ
          rw [spacetimePoint4_succ_coord_e4, spacetimePoint4_succ_coord_e4]
          rfl }
  let ℓ₃ : Vec3 →L[ℝ] ℝ :=
    (matrixBilinCLM4 M_p w₀).comp
      ⟨pt0_lm, continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)⟩
  have hℓ₃_apply : ∀ u : Vec3, ℓ₃ u = bilinForm4 M_p w₀ (spacetimePoint4 0 u) := by
    intro u; dsimp [ℓ₃]; rw [matrixBilinCLM4_apply]; rfl
  have hbilin_w₀_eq : ∀ V : Vec4, bilinForm4 M_p w₀ V = ℓ₃ (spatialProj4 V) := by
    intro V
    have hV_split : V = (V 0) • basisVec4 0 + spacetimePoint4 0 (spatialProj4 V) := by
      ext μ; cases μ using Fin.cases with
      | zero =>
        change V 0 = V 0 * (basisVec4 0 : Vec4) 0 + (spacetimePoint4 0 (spatialProj4 V)) 0
        rw [basisVec4_coord_ite, spacetimePoint4_zero_coord_e4]; simp
      | succ i =>
        change V i.succ = V 0 * (basisVec4 0 : Vec4) i.succ +
          (spacetimePoint4 0 (spatialProj4 V)) i.succ
        rw [basisVec4_coord_ite, spacetimePoint4_succ_coord_e4]; simp; rfl
    nth_rw 1 [hV_split]
    rw [bilinForm4_add_right_qh, bilinForm4_smul_right_qh, hw₀_orth_T, mul_zero, zero_add,
        hℓ₃_apply]
  -- Main orbit exit and supremum bound for any (W, Z, Φ, q₀)
  intro W hW_open hW_sub_Q Z Φ hFlow q₀ hq₀_W hW_pos
  let x₀ : Vec4 := spacetimePoint4 0 q₀
  have hx₀_U : x₀ ∈ stationaryCylinder4 W := by
    change spatialProj4 x₀ ∈ W; dsimp [x₀]; rwa [spatialProj4_spacetimePoint4_e4]
  let γ_orb : ℝ → Vec3 := fun θ => spatialProj4 (Φ θ x₀)
  have hγ_orb_hd : ∀ θ : ℝ, HasDerivAt γ_orb (spatialProj4 (Z (Φ θ x₀))) θ := by
    intro θ
    let hsp_clm : Vec4 →L[ℝ] Vec3 :=
      ContinuousLinearMap.mk
        { toFun := spatialProj4
          map_add' := fun a b => by ext i; rfl
          map_smul' := fun c a => by ext i; rfl }
        continuous_spatialProj4_e4
    exact hsp_clm.hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_stationaryEffectivePeriodicFlow4 hFlow hx₀_U θ)
  let f_orb : ℝ → ℝ := fun θ => ℓ₃ (γ_orb θ)
  have hf_orb_hd : ∀ θ : ℝ, HasDerivAt f_orb (ℓ₃ (spatialProj4 (Z (Φ θ x₀)))) θ :=
    fun θ => ℓ₃.hasFDerivAt.comp_hasDerivAt θ (hγ_orb_hd θ)
  have hf_orb_per : f_orb 0 = f_orb (2 * Real.pi) := by
    dsimp [f_orb, γ_orb]
    rw [hFlow.flow_zero x₀ hx₀_U, hFlow.flow_period x₀ hx₀_U]
  obtain ⟨θ_exit, hθ_exit_ioo, hdf_zero⟩ :=
    exists_deriv_eq_zero (f := f_orb) (a := 0) (b := 2 * Real.pi) (by positivity)
      (fun θ _ => (hf_orb_hd θ).continuousAt.continuousWithinAt) hf_orb_per
  rw [(hf_orb_hd θ_exit).deriv] at hdf_zero
  -- Prove γ_orb θ_exit ∉ ball p (2 * r_p)
  have hexit_dist : 2 * r_p ≤ dist (γ_orb θ_exit) p := by
    by_contra hlt; push Not at hlt
    have hinv := S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow
      hW_open hW_sub_Q hFlow hx₀_U θ_exit
    obtain ⟨hq_ex_W, hZ_ex_eq, hX_ex_eq, hW_ex_eq⟩ := hinv
    let q_ex : Vec3 := γ_orb θ_exit
    let x_ex : Vec4 := spacetimePoint4 0 q_ex
    have hq_ex_ball : q_ex ∈ Metric.ball p (2 * r_p) := hlt
    have hX_ex_pos : 0 < killingNorm4 stationaryVec4 S.g x_ex := by
      have hsub : q_ex ∈ Metric.ball p R_near := by rwa [← h2rp_eq]
      exact (hball_near hsub).2.1
    have hW_ex_pos : 0 < orbitAreaInvariant4 stationaryVec4 Z S.g x_ex := by
      dsimp [x_ex, q_ex, γ_orb]; rw [hW_ex_eq]; exact hW_pos
    let X_ex : ℝ := killingNorm4 stationaryVec4 S.g x_ex
    let TZ_ex : ℝ := bilinForm4 (S.g x_ex) (basisVec4 0) (Z x_ex)
    let V_ex : Vec4 := Z x_ex - (TZ_ex / X_ex) • basisVec4 0
    have hlor_ex : IsLorentzianMatrix4 (S.g x_ex) :=
      S.horizon_data.vacuum.lorentzian x_ex (S.Q_sub_Ω₃ (hW_sub_Q hq_ex_W))
    have hV_ex_orth : bilinForm4 (S.g x_ex) V_ex (basisVec4 0) = 0 := by
      dsimp [V_ex]
      rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
          bilinForm4_symm_of_isSymm hlor_ex.isSymm (Z x_ex) (basisVec4 0)]
      change TZ_ex - (TZ_ex / X_ex) * X_ex = 0
      rw [div_mul_cancel₀ _ hX_ex_pos.ne', sub_self]
    have hV_ex_quad : quadForm4 (S.g x_ex) V_ex =
        -orbitAreaInvariant4 stationaryVec4 Z S.g x_ex / X_ex := by
      have h1 : quadForm4 (S.g x_ex) V_ex =
          killingNorm4 Z S.g x_ex - (TZ_ex / X_ex) * TZ_ex := by
        unfold quadForm4
        rw [bilinForm4_symm_of_isSymm hlor_ex.isSymm V_ex V_ex]
        nth_rw 1 [show V_ex = Z x_ex - (TZ_ex / X_ex) • basisVec4 0 from rfl]
        rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
            bilinForm4_symm_of_isSymm hlor_ex.isSymm (basisVec4 0) V_ex, hV_ex_orth,
            mul_zero, sub_zero, bilinForm4_symm_of_isSymm hlor_ex.isSymm (Z x_ex) V_ex]
        change bilinForm4 (S.g x_ex) (Z x_ex - (TZ_ex / X_ex) • basisVec4 0) (Z x_ex) = _
        rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh]; rfl
      rw [h1]
      unfold orbitAreaInvariant4
      change killingNorm4 Z S.g x_ex - (TZ_ex / X_ex) * TZ_ex =
        -(TZ_ex ^ 2 - X_ex * killingNorm4 Z S.g x_ex) / X_ex
      have hXe_ne : X_ex ≠ 0 := hX_ex_pos.ne'
      rw [eq_div_iff hXe_ne, sub_mul, mul_right_comm (TZ_ex / X_ex) TZ_ex X_ex,
        div_mul_cancel₀ _ hXe_ne]
      ring
    have hV_ex_tl : quadForm4 (S.g x_ex) V_ex < 0 := by
      rw [hV_ex_quad]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hW_ex_pos) hX_ex_pos
    have hV_ex_ne : V_ex ≠ 0 := by
      intro h0; rw [h0] at hV_ex_tl
      have hq0 : quadForm4 (S.g x_ex) 0 = 0 := by unfold quadForm4 bilinForm4; simp
      linarith
    have hsp_V : spatialProj4 V_ex = spatialProj4 (Z (Φ θ_exit x₀)) := by
      have hsp_sub : spatialProj4 V_ex = spatialProj4 (Z x_ex) := by
        ext i; change (Z x_ex) i.succ - (TZ_ex / X_ex) * (basisVec4 0 : Vec4) i.succ = (Z x_ex) i.succ
        rw [basisVec4_coord_ite]; simp
      rw [hsp_sub]; dsimp [x_ex, q_ex, γ_orb]; rw [hZ_ex_eq]
    have hbilin0 : bilinForm4 M_p w₀ V_ex = 0 := by
      rw [hbilin_w₀_eq, hsp_V]; exact hdf_zero
    have hcoer := hQ_coercive V_ex
    dsimp [Q_pos] at hcoer
    rw [hbilin0] at hcoer
    have hdiff := (abs_le.mp (hquad_diff q_ex hq_ex_ball V_ex)).1
    have hnorm_pos : 0 < ‖V_ex‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV_ex_ne)
    nlinarith
  refine ⟨⟨θ_exit, hθ_exit_ioo, hexit_dist⟩, ?_⟩
  intro hq₀_ball
  -- Mean-value inequality on [0, θ_exit] ⊆ [0, 2π]
  have hγ_0 : γ_orb 0 = q₀ := by
    dsimp [γ_orb, x₀]; rw [hFlow.flow_zero (spacetimePoint4 0 q₀) hx₀_U, spatialProj4_spacetimePoint4_e4]
  have hchord_gt : r_p < ‖γ_orb θ_exit - γ_orb 0‖ := by
    rw [← dist_eq_norm, hγ_0]
    have htri := dist_triangle (γ_orb θ_exit) q₀ p
    have hd_q₀ : dist q₀ p < r_p := hq₀_ball
    linarith
  -- Continuous speed θ ↦ ‖spatialProj4 (Z (Φ θ x₀))‖ on compact [0, 2π]
  let spd : ℝ → ℝ := fun θ => ‖spatialProj4 (Z (Φ θ x₀))‖
  have hspd_cont : Continuous spd := by
    have hΦ_cont : Continuous (fun θ : ℝ => Φ θ x₀) := by
      have hfn : (fun θ : ℝ => Φ θ x₀) = Function.uncurry Φ ∘ fun θ : ℝ => (θ, x₀) := rfl
      rw [hfn]
      exact hFlow.smooth_flow.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) (fun θ => ⟨mem_univ θ, hx₀_U⟩)
    have hZ_cont : Continuous (fun θ : ℝ => Z (Φ θ x₀)) :=
      hFlow.smooth_Z.continuousOn.comp_continuous hΦ_cont (fun θ => hFlow.flow_maps θ hx₀_U)
    exact (continuous_spatialProj4_e4.comp hZ_cont).norm
  have h0_icc : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  obtain ⟨M_max, ⟨θ_max, hθ_max_icc, hθ_max_eq⟩, hM_max_top⟩ :=
    (isCompact_Icc.image hspd_cont).exists_isGreatest ⟨spd 0, ⟨0, h0_icc, rfl⟩⟩
  have hM_max_nn : 0 ≤ M_max := by rw [← hθ_max_eq]; exact norm_nonneg _
  have hmvt : ‖γ_orb θ_exit - γ_orb 0‖ ≤ M_max * ‖θ_exit - (0 : ℝ)‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) θ_exit)
      (fun θ _ => (hγ_orb_hd θ).differentiableAt)
      (fun θ hθ => by
        rw [(hγ_orb_hd θ).deriv]
        exact hM_max_top ⟨θ, ⟨hθ.1, hθ.2.trans hθ_exit_ioo.2.le⟩, rfl⟩)
      (convex_Icc 0 θ_exit) ⟨le_rfl, hθ_exit_ioo.1.le⟩ ⟨hθ_exit_ioo.1.le, le_rfl⟩
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos hθ_exit_ioo.1] at hmvt
  have hle_2pi : M_max * θ_exit ≤ M_max * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_left hθ_exit_ioo.2.le hM_max_nn
  have hgt_div : r_p / (2 * Real.pi) < M_max := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨θ_max, hθ_max_icc, ?_⟩
  have hinv_max := S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow
    hW_open hW_sub_Q hFlow hx₀_U θ_max
  rw [hinv_max.2.1]
  simpa [spd, hθ_max_eq] using hgt_div

end NontrappingFreeRotatingDegenerateVacuumExterior4

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
