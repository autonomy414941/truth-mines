module

public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.PrehorizonAndCircularity

/-!
# Directed Periodic-Flow Unions, Cone-Transverse Corner Carleman Continuation, and Ergosurface Crossing

Establishes the gluing, corner-continuation, and ergosurface-crossing infrastructure for
`S : NontrappingFreeRotatingDegenerateVacuumExterior4` without assuming orthogonal non-trapping (`NT`):
1. **Directed Union & Spatial ODE Uniqueness for `2π`-Periodic Stationary Flows**: glues compatible
   families of `IsStationaryEffectivePeriodicFlow4` across arbitrary open unions and proves ODE
   trajectory uniqueness on compact intervals via exponential energy monotonicity.
2. **Vacuous Strict `T`-Null Convexity on `{g(T, T) < 0}` & Uniform Ernst Gram Band**: proves
   vacuous strict `T`-null convexity wherever `T` is timelike and extracts a uniform band
   `{|X| ≤ δ₂} \ W₁` where `-X`, `-2 X + Y`, and `-2 X - Y` are strictly `T`-null convex and
   `(dX, dY)` has a strictly positive-definite inverse-metric Gram matrix.
3. **Finite-Union Cone-Transverse Carleman Continuation & Final `{X = 0}` Ergosurface Crossing**:
   proves local Killing unique continuation across finite-union V-valley corners without
   corner-rounding mollifiers (`local_killing_extension_of_union_strict_T_null_convex`) and
   assembles `NontrappingFreeErgoregionKillingExtension4 S` from threshold sweeps across `{X > 3 δ_*}`.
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

/-! ### 1. Directed Union of `2π`-Periodic Flows and Local Spatial ODE Uniqueness -/

/-- Gluing of a family of `2π`-periodic stationary Killing flows `(Z_i, Φ_i)` on open cylinders
`stationaryCylinder4 (W_i)` agreeing pairwise on overlaps. -/
lemma stationary_periodic_flow_iUnion
    {ι : Type*} [Nonempty ι]
    {W : ι → Set Vec3} (hW_open : ∀ i : ι, IsOpen (W i))
    {Z : ι → VecField4} {Φ : ι → ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (hFlow : ∀ i : ι, IsStationaryEffectivePeriodicFlow4 (Z i) (Φ i) g (stationaryCylinder4 (W i)))
    (hagree_Z : ∀ i j : ι, ∀ x ∈ stationaryCylinder4 (W i ∩ W j), Z i x = Z j x)
    (hagree_Φ : ∀ i j : ι, ∀ x ∈ stationaryCylinder4 (W i ∩ W j), ∀ θ : ℝ, Φ i θ x = Φ j θ x) :
    ∃ (Z_u : VecField4) (Φ_u : ℝ → Vec4 → Vec4),
      IsStationaryEffectivePeriodicFlow4 Z_u Φ_u g (stationaryCylinder4 (⋃ i : ι, W i)) ∧
      ∀ i : ι, ∀ x ∈ stationaryCylinder4 (W i),
        Z_u x = Z i x ∧ ∀ θ : ℝ, Φ_u θ x = Φ i θ x := by
  classical
  let U_all : Set Vec4 := stationaryCylinder4 (⋃ i : ι, W i)
  have hmem_iff : ∀ x : Vec4, x ∈ U_all ↔ ∃ i : ι, x ∈ stationaryCylinder4 (W i) := by
    intro x
    change spatialProj4 x ∈ ⋃ i : ι, W i ↔ ∃ i : ι, spatialProj4 x ∈ W i
    exact Set.mem_iUnion
  let idxOf : Vec4 → ι := fun x =>
    if hx : ∃ i : ι, x ∈ stationaryCylinder4 (W i) then Classical.choose hx else Classical.arbitrary ι
  have hidx_mem : ∀ {x : Vec4}, x ∈ U_all → x ∈ stationaryCylinder4 (W (idxOf x)) := by
    intro x hx
    have hex : ∃ i : ι, x ∈ stationaryCylinder4 (W i) := (hmem_iff x).mp hx
    dsimp [idxOf]
    split_ifs
    exact Classical.choose_spec hex
  let Z_u : VecField4 := fun x =>
    if x ∈ U_all then Z (idxOf x) x else 0
  let Φ_u : ℝ → Vec4 → Vec4 := fun θ x =>
    if x ∈ U_all then Φ (idxOf x) θ x else x
  have hag : ∀ i : ι, ∀ x ∈ stationaryCylinder4 (W i),
      Z_u x = Z i x ∧ ∀ θ : ℝ, Φ_u θ x = Φ i θ x := by
    intro i x hxi
    have hxU : x ∈ U_all := (hmem_iff x).mpr ⟨i, hxi⟩
    have hidx : x ∈ stationaryCylinder4 (W (idxOf x)) := hidx_mem hxU
    have hinter : x ∈ stationaryCylinder4 (W (idxOf x) ∩ W i) := ⟨hidx, hxi⟩
    refine ⟨?_, fun θ => ?_⟩
    · dsimp [Z_u]; split_ifs; exact hagree_Z (idxOf x) i x hinter
    · dsimp [Φ_u]; split_ifs; exact hagree_Φ (idxOf x) i x hinter θ
  have hOpen_i : ∀ i : ι, IsOpen (stationaryCylinder4 (W i)) :=
    fun i => isOpen_stationaryCylinder4_e4 (hW_open i)
  have hOpen_U : IsOpen U_all := isOpen_stationaryCylinder4_e4 (isOpen_iUnion hW_open)
  have hZu_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_u U_all := by
    intro x hxU
    obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (Z i) x :=
      (hFlow i).smooth_Z.contDiffAt ((hOpen_i i).mem_nhds hxi)
    have hev : Z_u =ᶠ[𝓝 x] Z i := by
      filter_upwards [(hOpen_i i).mem_nhds hxi] with y hy
      exact (hag i y hy).1
    exact (h1.congr_of_eventuallyEq hev).contDiffWithinAt
  have hZu_kill : IsKillingField4 Z_u g U_all := by
    intro x hxU μ ν
    obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
    have hev : Z_u =ᶠ[𝓝 x] Z i := by
      filter_upwards [(hOpen_i i).mem_nhds hxi] with y hy
      exact (hag i y hy).1
    have hp : ∀ α ρ : Fin 4,
        pderiv4 α (fun y => Z_u y ρ) x = pderiv4 α (fun y => Z i y ρ) x := by
      intro α ρ
      have hev_ρ : (fun y => Z_u y ρ) =ᶠ[𝓝 x] (fun y => Z i y ρ) :=
        hev.mono fun y hy => congr_fun (congr_arg WithLp.ofLp hy) ρ
      unfold pderiv4
      rw [Filter.EventuallyEq.fderiv_eq hev_ρ]
    unfold lieDerivMetric4
    rw [(hag i x hxi).1]
    simp_rw [hp]
    exact (hFlow i).killing_Z x hxi μ ν
  have hZu_comm : ∀ x ∈ U_all, lieBracket4 stationaryVec4 Z_u x = 0 := by
    intro x hxU
    obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
    have hev : Z_u =ᶠ[𝓝 x] Z i := by
      filter_upwards [(hOpen_i i).mem_nhds hxi] with y hy
      exact (hag i y hy).1
    have hp : ∀ α ρ : Fin 4,
        pderiv4 α (fun y => Z_u y ρ) x = pderiv4 α (fun y => Z i y ρ) x := by
      intro α ρ
      have hev_ρ : (fun y => Z_u y ρ) =ᶠ[𝓝 x] (fun y => Z i y ρ) :=
        hev.mono fun y hy => congr_fun (congr_arg WithLp.ofLp hy) ρ
      unfold pderiv4
      rw [Filter.EventuallyEq.fderiv_eq hev_ρ]
    ext σ
    change (∑ μ : Fin 4, (stationaryVec4 x μ * pderiv4 μ (fun y => Z_u y σ) x -
      Z_u x μ * pderiv4 μ (fun y => stationaryVec4 y σ) x)) = 0
    rw [(hag i x hxi).1]
    simp_rw [hp]
    exact congr_fun (congr_arg WithLp.ofLp ((hFlow i).commutes_stationary x hxi)) σ
  have hΦu_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_u) (Set.univ ×ˢ U_all) := by
    rintro ⟨θ, x⟩ ⟨_, hxU⟩
    obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
    have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ stationaryCylinder4 (W i)) :=
      isOpen_univ.prod (hOpen_i i)
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (Φ i)) (θ, x) :=
      (hFlow i).smooth_flow.contDiffAt (hOpenP.mem_nhds ⟨Set.mem_univ θ, hxi⟩)
    have hev : Function.uncurry Φ_u =ᶠ[𝓝 (θ, x)] Function.uncurry (Φ i) := by
      filter_upwards [hOpenP.mem_nhds ⟨Set.mem_univ θ, hxi⟩] with p hp
      exact (hag i p.2 hp.2).2 p.1
    exact (h1.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨Z_u, Φ_u,
    { smooth_Z := hZu_sm
      killing_Z := hZu_kill
      commutes_stationary := hZu_comm
      smooth_flow := hΦu_sm
      flow_maps := fun θ x hxU => by
        obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
        rw [(hag i x hxi).2 θ]
        exact (hmem_iff _).mpr ⟨i, (hFlow i).flow_maps θ hxi⟩
      flow_zero := fun x hxU => by
        obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
        rw [(hag i x hxi).2 0, (hFlow i).flow_zero x hxi]
      flow_add := fun θ₁ θ₂ x hxU => by
        obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
        have hxi₂ : Φ i θ₂ x ∈ stationaryCylinder4 (W i) := (hFlow i).flow_maps θ₂ hxi
        rw [(hag i x hxi).2 (θ₁ + θ₂), (hag i x hxi).2 θ₂,
            (hag i (Φ i θ₂ x) hxi₂).2 θ₁, (hFlow i).flow_add θ₁ θ₂ x hxi]
      flow_stationary := fun θ s x hxU => by
        obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
        have hxs : stationaryFlow4 s x ∈ stationaryCylinder4 (W i) := by
          change spatialProj4 (stationaryFlow4 s x) ∈ W i
          rwa [spatialProj4_stationaryFlow4_e4]
        rw [(hag i (stationaryFlow4 s x) hxs).2 θ, (hag i x hxi).2 θ,
            (hFlow i).flow_stationary θ s x hxi]
      flow_generator := fun x hxU σ => by
        obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
        have hfn : (fun θ : ℝ => Φ_u θ x σ) = fun θ : ℝ => Φ i θ x σ := by
          funext θ; rw [(hag i x hxi).2 θ]
        rw [hfn, (hag i x hxi).1]
        exact (hFlow i).flow_generator x hxi σ
      flow_period := fun x hxU => by
        obtain ⟨i, hxi⟩ := (hmem_iff x).mp hxU
        rw [(hag i x hxi).2 (2 * Real.pi), (hFlow i).flow_period x hxi]
      effective_period := fun θ hθ => by
        let i₀ : ι := Classical.arbitrary ι
        obtain ⟨x, hxi, hne⟩ := (hFlow i₀).effective_period θ hθ
        refine ⟨x, (hmem_iff x).mpr ⟨i₀, hxi⟩, ?_⟩
        rw [(hag i₀ x hxi).2 θ]; exact hne },
    hag⟩

/-- Local uniqueness of `C¹` ODE trajectories `η' = F(η)` on a compact interval `[a, b]`
matching at any `t₀ ∈ [a, b]`, proved directly via the exponential energy functional
`u ↦ exp(∓ 2 L (u - t₀)) ‖η₁ u - η₂ u‖²`. -/
lemma ode_unique_on_Icc_normed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Set E} (hV_open : IsOpen V)
    {F : E → E} (hF_cd : ContDiffOn ℝ 1 F V)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {η₁ η₂ : ℝ → E}
    (hη₁_V : ∀ u ∈ Icc a b, η₁ u ∈ V)
    (_hη₂_V : ∀ u ∈ Icc a b, η₂ u ∈ V)
    (hη₁_hd : ∀ u ∈ Icc a b, HasDerivAt η₁ (F (η₁ u)) u)
    (hη₂_hd : ∀ u ∈ Icc a b, HasDerivAt η₂ (F (η₂ u)) u)
    (hmatch : η₁ t₀ = η₂ t₀) :
    ∀ u ∈ Icc a b, η₁ u = η₂ u := by
  have hη₁_cont : ContinuousOn η₁ (Icc a b) :=
    fun u hu => (hη₁_hd u hu).continuousAt.continuousWithinAt
  have hη₂_cont : ContinuousOn η₂ (Icc a b) :=
    fun u hu => (hη₂_hd u hu).continuousAt.continuousWithinAt
  have hloc_eq : ∀ s ∈ Icc a b, η₁ s = η₂ s →
      ∃ δ > 0, ∀ u ∈ Icc a b, |u - s| ≤ δ → η₁ u = η₂ u := by
    intro s hs heq_s
    let p : E := η₁ s
    have hp_V : p ∈ V := hη₁_V s hs
    obtain ⟨K_lip, V_lip, hV_lip_nhds, hlip⟩ :=
      (hF_cd.contDiffAt (hV_open.mem_nhds hp_V)).exists_lipschitzOnWith
    obtain ⟨r_b, hr_b_pos, hball_lip⟩ := Metric.mem_nhds_iff.mp hV_lip_nhds
    have h1_ev : ∀ᶠ u in 𝓝[Icc a b] s, η₁ u ∈ Metric.ball p r_b :=
      (hη₁_cont s hs).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_b_pos))
    have h2_ev : ∀ᶠ u in 𝓝[Icc a b] s, η₂ u ∈ Metric.ball p r_b := by
      have hp2 : η₂ s ∈ Metric.ball p r_b := by
        rw [← heq_s]; exact Metric.mem_ball_self hr_b_pos
      exact (hη₂_cont s hs).eventually (Metric.isOpen_ball.mem_nhds hp2)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp (h1_ev.and h2_ev)
    let δ : ℝ := δ₀ / 2
    have hδ_pos : 0 < δ := half_pos hδ₀_pos
    let L : ℝ := (K_lip : ℝ) + 1
    have hball_in : ∀ u ∈ Icc a b, |u - s| ≤ δ →
        η₁ u ∈ V_lip ∧ η₂ u ∈ V_lip := by
      intro u hu hdu
      have hlt : dist u s < δ₀ := by rw [Real.dist_eq]; dsimp [δ] at hdu; linarith
      obtain ⟨hb1, hb2⟩ := hδ₀_sub ⟨hlt, hu⟩
      exact ⟨hball_lip hb1, hball_lip hb2⟩
    have hlip_bound : ∀ u ∈ Icc a b, |u - s| ≤ δ →
        ‖F (η₁ u) - F (η₂ u)‖ ≤ (K_lip : ℝ) * ‖η₁ u - η₂ u‖ := by
      intro u hu hdu
      obtain ⟨h1, h2⟩ := hball_in u hu hdu
      simpa [dist_eq_norm] using hlip.dist_le_mul (η₁ u) h1 (η₂ u) h2
    refine ⟨δ, hδ_pos, fun u hu hdu => ?_⟩
    let d : ℝ → E := fun τ => η₁ τ - η₂ τ
    have hd_s : d s = 0 := sub_eq_zero.mpr heq_s
    have hd_norm_sq_hd : ∀ τ ∈ Icc a b,
        HasDerivAt (fun r => ‖d r‖ ^ 2) (2 * @inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ))) τ := by
      intro τ hτ
      have hd_hd : HasDerivAt d (F (η₁ τ) - F (η₂ τ)) τ :=
        (hη₁_hd τ hτ).sub (hη₂_hd τ hτ)
      have hinner := hd_hd.inner (𝕜 := ℝ) hd_hd
      have hfn : (fun r => @inner ℝ E _ (d r) (d r)) = fun r => ‖d r‖ ^ 2 := by
        funext r; exact real_inner_self_eq_norm_sq (d r)
      have hval : @inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ)) +
          @inner ℝ E _ (F (η₁ τ) - F (η₂ τ)) (d τ) =
          2 * @inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ)) := by
        rw [real_inner_comm (F (η₁ τ) - F (η₂ τ)) (d τ)]; ring
      rwa [hfn, hval] at hinner
    rcases le_or_gt s u with hsu | hus
    · let E_fwd : ℝ → ℝ := fun τ => Real.exp (-2 * L * (τ - s)) * ‖d τ‖ ^ 2
      have hIcc_sub : Icc s u ⊆ Icc a b := fun τ hτ => ⟨hs.1.trans hτ.1, hτ.2.trans hu.2⟩
      have hE_hd : ∀ τ ∈ Icc s u,
          HasDerivAt E_fwd
            (Real.exp (-2 * L * (τ - s)) *
              (-2 * L * ‖d τ‖ ^ 2 + 2 * @inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ)))) τ := by
        intro τ hτ
        have hexp : HasDerivAt (fun r => Real.exp (-2 * L * (r - s)))
            (Real.exp (-2 * L * (τ - s)) * (-2 * L)) τ := by
          have hlin : HasDerivAt (fun r => -2 * L * (r - s)) (-2 * L) τ := by
            simpa using ((hasDerivAt_id τ).sub_const s).const_mul (-2 * L)
          exact hlin.exp
        convert hexp.mul (hd_norm_sq_hd τ (hIcc_sub hτ)) using 1; ring
      have hanti : AntitoneOn E_fwd (Icc s u) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s u)
          (fun τ hτ => (hE_hd τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ => (hE_hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) ?_
        intro τ hτ
        rw [interior_Icc] at hτ
        have hτ_cc : τ ∈ Icc s u := ⟨hτ.1.le, hτ.2.le⟩
        rw [(hE_hd τ hτ_cc).deriv]
        have hdu_τ : |τ - s| ≤ δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hτ_cc.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hsu)] at hdu
          linarith [hτ_cc.2]
        have hcs : |@inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ))| ≤ L * ‖d τ‖ ^ 2 := by
          calc |@inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ))|
              ≤ ‖d τ‖ * ‖F (η₁ τ) - F (η₂ τ)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖d τ‖ * ((K_lip : ℝ) * ‖d τ‖) :=
                mul_le_mul_of_nonneg_left (hlip_bound τ (hIcc_sub hτ_cc) hdu_τ) (norm_nonneg _)
            _ ≤ L * ‖d τ‖ ^ 2 := by
                have hKL : (K_lip : ℝ) ≤ L := by dsimp [L]; linarith
                have h1 := mul_le_mul_of_nonneg_right hKL (sq_nonneg ‖d τ‖)
                linarith [show ‖d τ‖ * ((K_lip : ℝ) * ‖d τ‖) = (K_lip : ℝ) * ‖d τ‖ ^ 2 by ring]
        have hneg : -2 * L * ‖d τ‖ ^ 2 + 2 * @inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ)) ≤ 0 := by
          linarith [(abs_le.mp hcs).2]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
      have hle0 : E_fwd u ≤ E_fwd s := hanti ⟨le_rfl, hsu⟩ ⟨hsu, le_rfl⟩ hsu
      have hEs : E_fwd s = 0 := by simp [E_fwd, hd_s]
      rw [hEs] at hle0
      have hge0 : 0 ≤ E_fwd u := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have h0 : ‖d u‖ ^ 2 = 0 := by
        have hEu0 : E_fwd u = 0 := le_antisymm hle0 hge0
        exact (mul_eq_zero.mp hEu0).resolve_left (Real.exp_pos _).ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    · let E_bwd : ℝ → ℝ := fun τ => Real.exp (2 * L * (τ - s)) * ‖d τ‖ ^ 2
      have hIcc_sub : Icc u s ⊆ Icc a b := fun τ hτ => ⟨hu.1.trans hτ.1, hτ.2.trans hs.2⟩
      have hE_hd : ∀ τ ∈ Icc u s,
          HasDerivAt E_bwd
            (Real.exp (2 * L * (τ - s)) *
              (2 * L * ‖d τ‖ ^ 2 + 2 * @inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ)))) τ := by
        intro τ hτ
        have hexp : HasDerivAt (fun r => Real.exp (2 * L * (r - s)))
            (Real.exp (2 * L * (τ - s)) * (2 * L)) τ := by
          have hlin : HasDerivAt (fun r => 2 * L * (r - s)) (2 * L) τ := by
            simpa using ((hasDerivAt_id τ).sub_const s).const_mul (2 * L)
          exact hlin.exp
        convert hexp.mul (hd_norm_sq_hd τ (hIcc_sub hτ)) using 1; ring
      have hmono : MonotoneOn E_bwd (Icc u s) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc u s)
          (fun τ hτ => (hE_hd τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ => (hE_hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) ?_
        intro τ hτ
        rw [interior_Icc] at hτ
        have hτ_cc : τ ∈ Icc u s := ⟨hτ.1.le, hτ.2.le⟩
        rw [(hE_hd τ hτ_cc).deriv]
        have hdu_τ : |τ - s| ≤ δ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hτ_cc.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hus.le)] at hdu
          linarith [hτ_cc.1]
        have hcs : |@inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ))| ≤ L * ‖d τ‖ ^ 2 := by
          calc |@inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ))|
              ≤ ‖d τ‖ * ‖F (η₁ τ) - F (η₂ τ)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖d τ‖ * ((K_lip : ℝ) * ‖d τ‖) :=
                mul_le_mul_of_nonneg_left (hlip_bound τ (hIcc_sub hτ_cc) hdu_τ) (norm_nonneg _)
            _ ≤ L * ‖d τ‖ ^ 2 := by
                have hKL : (K_lip : ℝ) ≤ L := by dsimp [L]; linarith
                have h1 := mul_le_mul_of_nonneg_right hKL (sq_nonneg ‖d τ‖)
                linarith [show ‖d τ‖ * ((K_lip : ℝ) * ‖d τ‖) = (K_lip : ℝ) * ‖d τ‖ ^ 2 by ring]
        have hnn : 0 ≤ 2 * L * ‖d τ‖ ^ 2 + 2 * @inner ℝ E _ (d τ) (F (η₁ τ) - F (η₂ τ)) := by
          linarith [(abs_le.mp hcs).1]
        exact mul_nonneg (Real.exp_pos _).le hnn
      have hle0 : E_bwd u ≤ E_bwd s := hmono ⟨le_rfl, hus.le⟩ ⟨hus.le, le_rfl⟩ hus.le
      have hEs : E_bwd s = 0 := by simp [E_bwd, hd_s]
      rw [hEs] at hle0
      have hge0 : 0 ≤ E_bwd u := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have h0 : ‖d u‖ ^ 2 = 0 := by
        have hEu0 : E_bwd u = 0 := le_antisymm hle0 hge0
        exact (mul_eq_zero.mp hEu0).resolve_left (Real.exp_pos _).ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  let S_eq : Set (Icc a b) := {x : Icc a b | η₁ x.1 = η₂ x.1}
  have hS_closed : IsClosed S_eq :=
    isClosed_eq (hη₁_cont.comp_continuous continuous_subtype_val fun x => x.2)
      (hη₂_cont.comp_continuous continuous_subtype_val fun x => x.2)
  have hS_open : IsOpen S_eq := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨δ, hδ_pos, hδ_eq⟩ := hloc_eq x.1 x.2 hx
    refine ⟨δ, hδ_pos, fun y hy => ?_⟩
    have hdist : |y.1 - x.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
    exact hδ_eq y.1 y.2 hdist.le
  have hconn : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hS_univ : S_eq = Set.univ :=
    @IsClopen.eq_univ _ _ hconn _ ⟨hS_closed, hS_open⟩ ⟨⟨t₀, ht₀⟩, hmatch⟩
  intro u hu
  have hmem : (⟨u, hu⟩ : Icc a b) ∈ S_eq := by rw [hS_univ]; exact Set.mem_univ _
  exact hmem

/-- If `(Z₁, Φ₁)` on `stationaryCylinder4 W₁` and `(Z₂, Φ₂)` on `stationaryCylinder4 W₂` are
`2π`-periodic stationary Killing flows with `W₁ ⊆ W₂` and `Z₁ = Z₂` on `stationaryCylinder4 W₁`,
then `Φ₁ θ x = Φ₂ θ x` for all `x ∈ stationaryCylinder4 W₁` and `θ ∈ ℝ`. -/
lemma stationary_periodic_flow_eq_of_subset
    {W₁ W₂ : Set Vec3} (hW₂_open : IsOpen W₂) (hsub : W₁ ⊆ W₂)
    {Z₁ Z₂ : VecField4} {Φ₁ Φ₂ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (h₁ : IsStationaryEffectivePeriodicFlow4 Z₁ Φ₁ g (stationaryCylinder4 W₁))
    (h₂ : IsStationaryEffectivePeriodicFlow4 Z₂ Φ₂ g (stationaryCylinder4 W₂))
    (hag_Z : ∀ x ∈ stationaryCylinder4 W₁, Z₁ x = Z₂ x) :
    ∀ x ∈ stationaryCylinder4 W₁, ∀ θ : ℝ, Φ₁ θ x = Φ₂ θ x := by
  intro x hx θ
  let a : ℝ := min 0 θ
  let b : ℝ := max 0 θ
  have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left 0 θ, le_max_left 0 θ⟩
  have hθ_ab : θ ∈ Icc a b := ⟨min_le_right 0 θ, le_max_right 0 θ⟩
  have hU₂_open : IsOpen (stationaryCylinder4 W₂) := isOpen_stationaryCylinder4_e4 hW₂_open
  have hhd₁ : ∀ u ∈ Icc a b, HasDerivAt (fun τ => Φ₁ τ x) (Z₂ (Φ₁ u x)) u := by
    intro u _
    rw [← hag_Z (Φ₁ u x) (h₁.flow_maps u hx)]
    exact NontrappingFreeRotatingDegenerateVacuumExterior4.hasDerivAt_stationaryEffectivePeriodicFlow4
      h₁ hx u
  have hhd₂ : ∀ u ∈ Icc a b, HasDerivAt (fun τ => Φ₂ τ x) (Z₂ (Φ₂ u x)) u := by
    intro u _
    exact NontrappingFreeRotatingDegenerateVacuumExterior4.hasDerivAt_stationaryEffectivePeriodicFlow4
      h₂ (hsub hx) u
  exact ode_unique_on_Icc_normed hU₂_open (h₂.smooth_Z.of_le (by simp)) h0_ab
    (fun u _ => hsub (h₁.flow_maps u hx))
    (fun u _ => h₂.flow_maps u (hsub hx))
    hhd₁ hhd₂
    (by rw [h₁.flow_zero x hx, h₂.flow_zero x (hsub hx)])
    θ hθ_ab

/-! ### 2. Vacuous Strict `T`-Null Convexity on `{X < 0}` and Positive-Definite Ernst Gram Band -/

namespace NontrappingFreeRotatingDegenerateVacuumExterior4

variable (S : NontrappingFreeRotatingDegenerateVacuumExterior4)

/-- Wherever `g_x(T, T) < 0` (`T` is strictly timelike), every `T`-invariant scalar function with
nonvanishing differential is vacuously strictly `T`-null convex. -/
lemma vacuous_strict_T_null_convex_of_timelike_T
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃)
    (hT_neg : killingNorm4 stationaryVec4 S.g x < 0)
    {f : Vec4 → ℝ}
    (hf_stat : dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f x ≠ 0) :
    IsStrictlyTNullConvexAt4 S.g stationaryVec4 f x := by
  refine ⟨hf_stat, hf_grad, fun u hu_ne _ hu_null hu_orth => ?_⟩
  have hlor := S.horizon_data.vacuum.lorentzian x hx
  have hpos := spacelike_of_lorentzian_orth_timelike_ci hlor hT_neg hu_orth hu_ne
  linarith

/-- Continuity of inverse metric components `q ↦ (S.g (0, q))⁻¹ μ ν` on `S.Ω₃`. -/
lemma continuousOn_inv_metric_slice0 (μ ν : Fin 4) :
    ContinuousOn (fun q : Vec3 => (S.g (spacetimePoint4 0 q))⁻¹ μ ν) S.Ω₃ := by
  intro q hq
  have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := by
    simpa [stationaryCylinder4] using hq
  have hOpen_leg : IsOpen (toLeg4 '' stationaryCylinder4 S.Ω₃) :=
    toLeg4.toHomeomorph.isOpenMap _ S.horizon_data.vacuum.isOpen_domain
  have hM : ∀ a b : Fin 4,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y => toLegMetric4 S.g y a b) (toLeg4 (spacetimePoint4 0 q)) :=
    fun a b => ((toLeg_isSmoothLorentzianMetric4 S.horizon_data.vacuum.isOpen_domain
      S.horizon_data.vacuum.smooth S.horizon_data.vacuum.lorentzian).smooth a b).contDiffAt
      (hOpen_leg.mem_nhds ⟨_, hx, rfl⟩)
  have hdet : (toLegMetric4 S.g (toLeg4 (spacetimePoint4 0 q))).det ≠ 0 := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]
    exact (S.horizon_data.vacuum.lorentzian _ hx).det_neg.ne
  have hinv_ca := (TruthMines.DegenerateErgoregionKillingExtension.contDiffAt_matrix_inv_entry4
    hM hdet μ ν).continuousAt
  have hin_ca : ContinuousAt (fun q' : Vec3 => toLeg4 (spacetimePoint4 0 q')) q :=
    (toLeg4.continuous.comp (continuous_spacetimePoint4_e4.comp
      (continuous_const.prodMk continuous_id))).continuousAt
  have hcomp : ContinuousAt (fun q' : Vec3 => (S.g (spacetimePoint4 0 q'))⁻¹ μ ν) q :=
    (hinv_ca.comp (x := q) hin_ca).congr (Filter.Eventually.of_forall fun q' => by
      dsimp [Function.comp, toLegMetric4]; rw [toLeg4.symm_apply_apply])
  exact hcomp.continuousWithinAt

/-- Uniform band `δ₂ ∈ (0, 1/4]` outside an open horizon neighborhood `W₁` on which `-X`,
`-2 X + Y`, and `-2 X - Y` are simultaneously strictly `T`-null convex and `(dX, dY)` has a
strictly positive-definite inverse-metric Gram matrix (so `a dX + b dY ≠ 0` for every
`(a, b) ≠ (0, 0)`). -/
theorem exists_uniform_ernst_gram_and_convex_band
    {W₁ : Set Vec3} (hW₁_open : IsOpen W₁) (hH_sub : S.horizonSection3 ⊆ W₁)
    {Y₃ : Vec3 → ℝ} (hY₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃)
    (hY_pd : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ (fun z => Y₃ (spatialProj4 z)) x = twistOneForm4 S.g stationaryVec4 x μ) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ 1 / 4 ∧
      ∀ q ∈ S.Q \ W₁,
        |killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)| ≤ δ₂ →
        IsStrictlyTNullConvexAt4 S.g stationaryVec4
          (fun z => -killingNorm4 stationaryVec4 S.g z) (spacetimePoint4 0 q) ∧
        IsStrictlyTNullConvexAt4 S.g stationaryVec4
          (fun z => -2 * killingNorm4 stationaryVec4 S.g z + Y₃ (spatialProj4 z))
          (spacetimePoint4 0 q) ∧
        IsStrictlyTNullConvexAt4 S.g stationaryVec4
          (fun z => -2 * killingNorm4 stationaryVec4 S.g z - Y₃ (spatialProj4 z))
          (spacetimePoint4 0 q) ∧
        (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
          ∃ i : Fin 3,
            a * pderiv4 i.succ (killingNorm4 stationaryVec4 S.g) (spacetimePoint4 0 q) +
              b * pderiv4 i.succ (fun z => Y₃ (spatialProj4 z)) (spacetimePoint4 0 q) ≠ 0) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hconv₁⟩ :=
    S.exists_uniform_strict_T_null_convex_band hW₁_open hH_sub hY₃_cd hY_pd
  let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  let Y : Vec4 → ℝ := fun z => Y₃ (spatialProj4 z)
  have hpt0_cont : Continuous (fun q : Vec3 => spacetimePoint4 0 q) :=
    continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
    have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]; exact S.horizon_data.vacuum.smooth 0 0
  have hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (stationaryCylinder4 S.Ω₃) :=
    hY₃_cd.comp contDiff_spatialProj4_e4.contDiffOn fun _ hz => hz
  have hpdX_cont : ∀ μ : Fin 4,
      ContinuousOn (fun q : Vec3 => pderiv4 μ X (spacetimePoint4 0 q)) S.Ω₃ := by
    intro μ
    have hpd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ X) (stationaryCylinder4 S.Ω₃) := by
      intro x hx
      have hfat := hX_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
        (hfat.fderiv_right (by simp))).contDiffWithinAt
    exact hpd.continuousOn.comp hpt0_cont.continuousOn fun q hq => by
      simpa [stationaryCylinder4] using hq
  have hpdY_cont : ∀ μ : Fin 4,
      ContinuousOn (fun q : Vec3 => pderiv4 μ Y (spacetimePoint4 0 q)) S.Ω₃ := by
    intro μ
    have hpd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ Y) (stationaryCylinder4 S.Ω₃) := by
      intro x hx
      have hfat := hY_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
        (hfat.fderiv_right (by simp))).contDiffWithinAt
    exact hpd.continuousOn.comp hpt0_cont.continuousOn fun q hq => by
      simpa [stationaryCylinder4] using hq
  let gramXX : Vec3 → ℝ := fun q => gradNormSq4 S.g X (spacetimePoint4 0 q)
  let gramYY : Vec3 → ℝ := fun q => gradNormSq4 S.g Y (spacetimePoint4 0 q)
  let gramXY : Vec3 → ℝ := fun q =>
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
        pderiv4 μ X (spacetimePoint4 0 q) * pderiv4 ν Y (spacetimePoint4 0 q)
  let gramDet : Vec3 → ℝ := fun q => gramXX q * gramYY q - (gramXY q) ^ 2
  have hXX_cont : ContinuousOn gramXX S.Ω₃ :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((S.continuousOn_inv_metric_slice0 μ ν).mul (hpdX_cont μ)).mul (hpdX_cont ν)
  have hYY_cont : ContinuousOn gramYY S.Ω₃ :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((S.continuousOn_inv_metric_slice0 μ ν).mul (hpdY_cont μ)).mul (hpdY_cont ν)
  have hXY_cont : ContinuousOn gramXY S.Ω₃ :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((S.continuousOn_inv_metric_slice0 μ ν).mul (hpdX_cont μ)).mul (hpdY_cont ν)
  have hDet_cont : ContinuousOn gramDet S.Ω₃ := (hXX_cont.mul hYY_cont).sub (hXY_cont.pow 2)
  let U_gram : Set Vec3 := {q ∈ S.Ω₃ | 0 < gramXX q ∧ 0 < gramDet q}
  have hU_gram_open : IsOpen U_gram := by
    have h1 : IsOpen {q ∈ S.Ω₃ | 0 < gramXX q} :=
      hXX_cont.isOpen_inter_preimage S.isOpen_Ω₃ isOpen_Ioi
    have h2 : IsOpen {q ∈ S.Ω₃ | 0 < gramDet q} :=
      hDet_cont.isOpen_inter_preimage S.isOpen_Ω₃ isOpen_Ioi
    have heq : U_gram = {q ∈ S.Ω₃ | 0 < gramXX q} ∩ {q ∈ S.Ω₃ | 0 < gramDet q} := by
      ext q; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
    rw [heq]; exact h1.inter h2
  have hergo_gram : ∀ q ∈ S.Q, X (spacetimePoint4 0 q) = 0 → q ∈ U_gram := by
    intro q hq h0
    have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq
    have hx0_E : spacetimePoint4 0 q ∈ S.exteriorDomain := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ S.Q
      rwa [spatialProj4_spacetimePoint4_e4]
    have hx0_Ω : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx0_E
    have hXX_pos : 0 < gramXX q := S.ergosurface_gradNormSq_pos hx0_E h0
    obtain ⟨h_orth, h_norm⟩ := S.ernst_grad_orth_and_norm_eq hx0_Ω
    have h0' : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) = 0 := h0
    have hXY_eq : gramXY q = 0 := by
      have hrew : gramXY q = invBilinForm4 (S.g (spacetimePoint4 0 q))
          (toLeg4.symm fun μ => pderiv4 μ (killingNorm4 stationaryVec4 S.g) (spacetimePoint4 0 q))
          (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) ν) := by
        unfold invBilinForm4
        dsimp only [gramXY, X]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        change _ = (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
            pderiv4 μ (killingNorm4 stationaryVec4 S.g) (spacetimePoint4 0 q) *
            twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) ν
        rw [hY_pd _ hx0_Ω ν]
      rw [hrew, h_orth, h0', mul_zero]
    have hYY_eq : gramYY q = gramXX q := by
      have hrew : gramYY q = invBilinForm4 (S.g (spacetimePoint4 0 q))
          (toLeg4.symm fun μ => twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) μ)
          (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) ν) := by
        unfold invBilinForm4
        dsimp only [gramYY, gradNormSq4, Y]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        change _ = (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
            twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) μ *
            twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) ν
        rw [hY_pd _ hx0_Ω μ, hY_pd _ hx0_Ω ν]
      rw [hrew, h_norm, h0', mul_zero, add_zero]
    refine ⟨hqΩ, hXX_pos, ?_⟩
    dsimp [gramDet]; rw [hYY_eq, hXY_eq]
    have : 0 < (gramXX q) ^ 2 := sq_pos_of_pos hXX_pos
    linarith
  have hlin_indep_of_gram : ∀ q ∈ U_gram, ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      ∃ i : Fin 3,
        a * pderiv4 i.succ X (spacetimePoint4 0 q) +
          b * pderiv4 i.succ Y (spacetimePoint4 0 q) ≠ 0 := by
    intro q ⟨hqΩ, hXX_pos, hDet_pos⟩ a b hab
    by_contra hall; push Not at hall
    have hx0_Ω : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := by
      simpa [stationaryCylinder4] using hqΩ
    have hp0_X : pderiv4 0 X (spacetimePoint4 0 q) = 0 :=
      S.pderiv4_zero_killingNorm_stationary hx0_Ω
    have hp0_Y : pderiv4 0 Y (spacetimePoint4 0 q) = 0 := by
      rw [hY_pd _ hx0_Ω 0]; exact S.twistOneForm4_stationary_zero_comp hx0_Ω
    have hall4 : ∀ μ : Fin 4,
        a * pderiv4 μ X (spacetimePoint4 0 q) + b * pderiv4 μ Y (spacetimePoint4 0 q) = 0 := by
      intro μ; cases μ using Fin.cases with
      | zero => rw [hp0_X, hp0_Y]; ring
      | succ i => exact hall i
    have hlor := S.horizon_data.vacuum.lorentzian _ hx0_Ω
    have hinv_symm : ∀ μ ν : Fin 4,
        (S.g (spacetimePoint4 0 q))⁻¹ ν μ = (S.g (spacetimePoint4 0 q))⁻¹ μ ν := by
      intro μ ν
      have hIs : (S.g (spacetimePoint4 0 q))⁻¹.IsSymm := by
        change (S.g (spacetimePoint4 0 q))⁻¹ᵀ = (S.g (spacetimePoint4 0 q))⁻¹
        rw [Matrix.transpose_nonsing_inv, hlor.isSymm]
      have := congr_fun (congr_fun hIs μ) ν
      simpa [Matrix.transpose_apply] using this
    have hquad0 : a ^ 2 * gramXX q + 2 * a * b * gramXY q + b ^ 2 * gramYY q = 0 := by
      have hsum0 : (∑ μ : Fin 4, ∑ ν : Fin 4,
          (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
            (a * pderiv4 μ X (spacetimePoint4 0 q) + b * pderiv4 μ Y (spacetimePoint4 0 q)) *
            (a * pderiv4 ν X (spacetimePoint4 0 q) + b * pderiv4 ν Y (spacetimePoint4 0 q))) = 0 := by
        simp [hall4]
      have hexp : (∑ μ : Fin 4, ∑ ν : Fin 4,
          (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
            (a * pderiv4 μ X (spacetimePoint4 0 q) + b * pderiv4 μ Y (spacetimePoint4 0 q)) *
            (a * pderiv4 ν X (spacetimePoint4 0 q) + b * pderiv4 ν Y (spacetimePoint4 0 q))) =
          a ^ 2 * gramXX q + 2 * a * b * gramXY q + b ^ 2 * gramYY q := by
        have hYX : (∑ μ : Fin 4, ∑ ν : Fin 4,
            (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
              pderiv4 μ Y (spacetimePoint4 0 q) * pderiv4 ν X (spacetimePoint4 0 q)) = gramXY q := by
          dsimp [gramXY]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
          rw [hinv_symm ν μ]; ring
        calc (∑ μ : Fin 4, ∑ ν : Fin 4,
                (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
                  (a * pderiv4 μ X (spacetimePoint4 0 q) + b * pderiv4 μ Y (spacetimePoint4 0 q)) *
                  (a * pderiv4 ν X (spacetimePoint4 0 q) + b * pderiv4 ν Y (spacetimePoint4 0 q)))
            = a ^ 2 * gramXX q + a * b * gramXY q +
              a * b * (∑ μ : Fin 4, ∑ ν : Fin 4,
                (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
                  pderiv4 μ Y (spacetimePoint4 0 q) * pderiv4 ν X (spacetimePoint4 0 q)) +
              b ^ 2 * gramYY q := by
              dsimp [gramXX, gramYY, gramXY, gradNormSq4]
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
          _ = a ^ 2 * gramXX q + 2 * a * b * gramXY q + b ^ 2 * gramYY q := by
              rw [hYX]; ring
      rw [← hexp, hsum0]
    have hsq_id : gramXX q * (a ^ 2 * gramXX q + 2 * a * b * gramXY q + b ^ 2 * gramYY q) =
        (a * gramXX q + b * gramXY q) ^ 2 + b ^ 2 * gramDet q := by
      dsimp [gramDet]; ring
    rw [hquad0, mul_zero] at hsq_id
    have hb0 : b = 0 := by
      by_contra hb_ne
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb_ne
      have hpos : 0 < b ^ 2 * gramDet q := mul_pos hb2 hDet_pos
      linarith [sq_nonneg (a * gramXX q + b * gramXY q)]
    have ha0 : a = 0 := by
      rw [hb0] at hquad0
      have ha2_mul : a ^ 2 * gramXX q = 0 := by linarith
      have ha2 : a ^ 2 = 0 := (mul_eq_zero.mp ha2_mul).resolve_right hXX_pos.ne'
      exact sq_eq_zero_iff.mp ha2
    rcases hab with ha | hb
    · exact ha ha0
    · exact hb hb0
  have hband_cpt : IsCompact {q ∈ S.Q \ W₁ | -(1 / 4 : ℝ) ≤ X (spacetimePoint4 0 q)} :=
    S.isCompact_ergoregionBand3_diff_open hW₁_open hH_sub le_rfl
  let K_bad : Set Vec3 :=
    {q ∈ S.Q \ W₁ | -(1 / 4 : ℝ) ≤ X (spacetimePoint4 0 q)} ∩ U_gramᶜ
  have hK_bad_cpt : IsCompact K_bad := hband_cpt.inter_right hU_gram_open.isClosed_compl
  have hX0_cont : ContinuousOn (fun q : Vec3 => |X (spacetimePoint4 0 q)|) S.Ω₃ :=
    continuous_abs.comp_continuousOn ((hX_cd.continuousOn).comp hpt0_cont.continuousOn
      fun q hq => by simpa [stationaryCylinder4] using hq)
  by_cases hne : K_bad.Nonempty
  · obtain ⟨q_min, hq_min, hmin⟩ := hK_bad_cpt.exists_isMinOn hne
      (hX0_cont.mono fun q hq => S.Q_sub_Ω₃ hq.1.1.1)
    have hpos_min : 0 < |X (spacetimePoint4 0 q_min)| :=
      abs_pos.mpr fun h0 => hq_min.2 (hergo_gram q_min hq_min.1.1.1 h0)
    let δ₂ : ℝ := min δ₁ (|X (spacetimePoint4 0 q_min)| / 2)
    have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos (half_pos hpos_min)
    have hδ₂_le₁ : δ₂ ≤ δ₁ := min_le_left _ _
    refine ⟨δ₂, hδ₂_pos, hδ₂_le₁.trans hδ₁_le, fun q hq hle => ?_⟩
    obtain ⟨hc0, hc1, hc2⟩ := hconv₁ q hq (hle.trans hδ₂_le₁)
    have hq_gram : q ∈ U_gram := by
      by_contra hnot
      have hge_q : -(1 / 4 : ℝ) ≤ X (spacetimePoint4 0 q) := by
        have := (abs_le.mp (hle.trans (hδ₂_le₁.trans hδ₁_le))).1; linarith
      have hmin_le : |X (spacetimePoint4 0 q_min)| ≤ |X (spacetimePoint4 0 q)| :=
        hmin ⟨⟨hq, hge_q⟩, hnot⟩
      have hle_half : |X (spacetimePoint4 0 q)| ≤ |X (spacetimePoint4 0 q_min)| / 2 :=
        hle.trans (min_le_right _ _)
      linarith
    exact ⟨hc0, hc1, hc2, hlin_indep_of_gram q hq_gram⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨δ₁, hδ₁_pos, hδ₁_le, fun q hq hle => ?_⟩
    obtain ⟨hc0, hc1, hc2⟩ := hconv₁ q hq hle
    have hq_gram : q ∈ U_gram := by
      by_contra hnot
      have hge_q : -(1 / 4 : ℝ) ≤ X (spacetimePoint4 0 q) :=
        (abs_le.mp (hle.trans hδ₁_le)).1
      have hmem : q ∈ K_bad := ⟨⟨hq, hge_q⟩, hnot⟩
      rw [hne] at hmem; exact hmem
    exact ⟨hc0, hc1, hc2, hlin_indep_of_gram q hq_gram⟩

end NontrappingFreeRotatingDegenerateVacuumExterior4

/-! ### 3. Finite-Union Cone-Transverse Corner Carleman Continuation & Ergosurface Crossing -/

/-- **Finite-Union Cone-Transverse Local Carleman Killing Continuation**:
given a finite nonempty family `{f k}_{k ∈ I}` of smooth `T`-invariant functions on
`stationaryCylinder4 V` vanishing and strictly `T`-null convex at `(0, q₀)` such that
`V ∩ W_orig = {q ∈ V | ∃ k ∈ I, f k (0, q) < 0}` and admitting a common inward spatial vector `v`
with `dirDeriv4 (f k) (0, q₀) (0, v) < 0` for all `k ∈ I`, any smooth Killing field `Z_orig` on
`stationaryCylinder4 W_orig` commuting with `stationaryVec4` extends to a smooth time-independent
Killing field `Z_q` on `stationaryCylinder4 W_q` over an open neighborhood `W_q ⊆ V` of `q₀`
agreeing with `Z_orig` throughout `stationaryCylinder4 (W_q ∩ W_orig)`. -/
theorem local_killing_extension_of_union_strict_T_null_convex
    {W_amb V W_orig : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV : IsOpen V) (hW_orig : IsOpen W_orig)
    (hV_sub : V ⊆ W_amb) (_hWorig_sub : W_orig ⊆ W_amb)
    {g : Sym2Field4}
    (hvac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V)
    {ι : Type*} (I : Finset ι) (hI_ne : I.Nonempty)
    {f : ι → Vec4 → ℝ}
    (hf_cd : ∀ k ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (f k) (stationaryCylinder4 V))
    (hf_stat : ∀ k ∈ I, ∀ x ∈ stationaryCylinder4 V, dirDeriv4 (f k) x (stationaryVec4 x) = 0)
    (hf_zero : ∀ k ∈ I, f k (spacetimePoint4 0 q₀) = 0)
    (hf_conv : ∀ k ∈ I, IsStrictlyTNullConvexAt4 g stationaryVec4 (f k) (spacetimePoint4 0 q₀))
    (hunion_iff : ∀ q ∈ V, q ∈ W_orig ↔ ∃ k ∈ I, f k (spacetimePoint4 0 q) < 0)
    (hcone : ∃ v : Vec3, ∀ k ∈ I,
      dirDeriv4 (f k) (spacetimePoint4 0 q₀) (spacetimePoint4 0 v) < 0)
    {Z_orig : VecField4}
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_orig (stationaryCylinder4 W_orig))
    (hZ_kill : IsKillingField4 Z_orig g (stationaryCylinder4 W_orig))
    (hZ_comm : ∀ x ∈ stationaryCylinder4 W_orig, lieBracket4 stationaryVec4 Z_orig x = 0) :
    ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q₀ ∈ W_q ∧ W_q ⊆ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_q (stationaryCylinder4 W_q) ∧
      IsKillingField4 Z_q g (stationaryCylinder4 W_q) ∧
      (∀ q ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t q) = Z_q (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 W_q, lieBracket4 stationaryVec4 Z_q x = 0) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ W_orig), Z_q x = Z_orig x) := by
  classical
  obtain ⟨k₀, hk₀⟩ := hI_ne
  obtain ⟨v, hv_neg⟩ := hcone
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hsp0 : spacetimePoint4 0 v = 0 := by
      ext μ; cases μ using Fin.cases with
      | zero => simp [spacetimePoint4]
      | succ i => simp [spacetimePoint4, hv0]
    have hlt := hv_neg k₀ hk₀
    rw [hsp0] at hlt
    unfold dirDeriv4 at hlt
    simp at hlt
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_norm_pos
  let W_neg : Set Vec3 := V ∩ W_orig
  have hW_neg_open : IsOpen W_neg := hV.inter hW_orig
  have hsub_neg : ∀ q ∈ V,
      f k₀ (spacetimePoint4 0 q) < f k₀ (spacetimePoint4 0 q₀) → q ∈ W_neg := by
    intro q hq hlt
    rw [hf_zero k₀ hk₀] at hlt
    exact ⟨hq, (hunion_iff q hq).mpr ⟨k₀, hk₀, hlt⟩⟩
  have hsub_cyl_neg : stationaryCylinder4 W_neg ⊆ stationaryCylinder4 W_orig :=
    fun _ hx => hx.2
  obtain ⟨W_ext, Z_ext, hW_ext_open, hq₀_ext, hW_ext_sub_V, hZ_ext_sm, hZ_ext_kill,
      hZ_ext_time, hZ_ext_comm, hZ_ext_ag₀⟩ :=
    local_killing_extension_of_strict_T_null_convex_e4 hW_amb hV hW_neg_open
      hV_sub inter_subset_left hvac hT_kill hq₀ (hf_cd k₀ hk₀) (hf_stat k₀ hk₀)
      (hf_conv k₀ hk₀) hsub_neg
      (hZ_sm.mono hsub_cyl_neg) (fun x hx => hZ_kill x hx.2) (fun x hx => hZ_comm x hx.2)
  let F : ι → Vec3 → ℝ := fun k q => f k (spacetimePoint4 0 q)
  let DF : ι → Vec3 → ℝ := fun k q =>
    dirDeriv4 (f k) (spacetimePoint4 0 q) (spacetimePoint4 0 v)
  have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) :=
    contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)
  have hV_cyl_open : IsOpen (stationaryCylinder4 V) := isOpen_stationaryCylinder4_e4 hV
  have hF_cd : ∀ k ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (F k) V := fun k hk =>
    (hf_cd k hk).comp hpt0_cd.contDiffOn fun q hq => by
      change spatialProj4 (spacetimePoint4 0 q) ∈ V; rwa [spatialProj4_spacetimePoint4_e4]
  have hDF_cont : ∀ k ∈ I, ContinuousOn (DF k) V := by
    intro k hk
    dsimp [DF]
    unfold dirDeriv4
    refine continuousOn_finsetSum _ fun μ _ => continuousOn_const.mul ?_
    have hpd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ (f k)) (stationaryCylinder4 V) := by
      intro x hx
      have hfat := (hf_cd k hk).contDiffAt (hV_cyl_open.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
        (hfat.fderiv_right (by simp))).contDiffWithinAt
    exact hpd_cd.continuousOn.comp hpt0_cd.continuous.continuousOn fun q hq => by
      change spatialProj4 (spacetimePoint4 0 q) ∈ V; rwa [spatialProj4_spacetimePoint4_e4]
  have hF_ray_hd : ∀ k ∈ I, ∀ q ∈ V,
      HasDerivAt (fun τ : ℝ => F k (q + τ • v)) (DF k q) 0 := by
    intro k hk q hq
    have hxV : spacetimePoint4 0 q ∈ stationaryCylinder4 V := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ V; rwa [spatialProj4_spacetimePoint4_e4]
    have hfk_d : DifferentiableAt ℝ (f k) (spacetimePoint4 0 q) :=
      (((hf_cd k hk).contDiffAt (hV_cyl_open.mem_nhds hxV)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hray4 : HasDerivAt (fun τ : ℝ => spacetimePoint4 0 (q + τ • v))
        (spacetimePoint4 0 v) 0 := by
      rw [vec4_hasDerivAt_iff_coords]
      intro μ; cases μ using Fin.cases with
      | zero =>
          simpa [spacetimePoint4] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      | succ i =>
          simpa [spacetimePoint4] using
            ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (q i)
    have hat : HasFDerivAt (f k) (fderiv ℝ (f k) (spacetimePoint4 0 q))
        (spacetimePoint4 0 (q + (0 : ℝ) • v)) := by
      rw [zero_smul, add_zero]; exact hfk_d.hasFDerivAt
    have hcomp := hat.comp_hasDerivAt 0 hray4
    rwa [← dirDeriv4_eq_fderiv_apply (spacetimePoint4 0 v)] at hcomp
  let U_neg_dir : Set Vec3 :=
    W_ext ∩ ⋂ k ∈ (I : Set ι), {q : Vec3 | DF k q < 0}
  have hU_neg_open : IsOpen U_neg_dir := by
    have hfin : (I : Set ι).Finite := I.finite_toSet
    have h1 : ∀ k ∈ (I : Set ι), IsOpen (W_ext ∩ {q : Vec3 | DF k q < 0}) := fun k hk =>
      ((hDF_cont k hk).mono hW_ext_sub_V).isOpen_inter_preimage hW_ext_open isOpen_Iio
    have heq : U_neg_dir = W_ext ∩ ⋂ k ∈ (I : Set ι), (W_ext ∩ {q : Vec3 | DF k q < 0}) := by
      ext q
      exact ⟨fun h => ⟨h.1, Set.mem_iInter₂.mpr fun k hk => ⟨h.1, Set.mem_iInter₂.mp h.2 k hk⟩⟩,
             fun h => ⟨h.1, Set.mem_iInter₂.mpr fun k hk => (Set.mem_iInter₂.mp h.2 k hk).2⟩⟩
    rw [heq]
    exact hW_ext_open.inter (hfin.isOpen_biInter h1)
  have hq₀_Udir : q₀ ∈ U_neg_dir :=
    ⟨hq₀_ext, Set.mem_iInter₂.mpr fun k hk => hv_neg k hk⟩
  obtain ⟨r₁, hr₁_pos, hball_r₁⟩ := Metric.isOpen_iff.mp hU_neg_open q₀ hq₀_Udir
  have hDF_ball : ∀ k ∈ I, ∀ q ∈ Metric.ball q₀ r₁, DF k q < 0 :=
    fun k hk q hq => Set.mem_iInter₂.mp (hball_r₁ hq).2 k hk
  have hray_anti : ∀ k ∈ I, ∀ {q : Vec3} {a b : ℝ},
      a ≤ b →
      (∀ τ ∈ Icc a b, q + τ • v ∈ Metric.ball q₀ r₁) →
      StrictAntiOn (fun τ : ℝ => F k (q + τ • v)) (Icc a b) := by
    intro k hk q a b _ hmem_b
    have hhd : ∀ τ ∈ Icc a b,
        HasDerivAt (fun s : ℝ => F k (q + s • v)) (DF k (q + τ • v)) τ := by
      intro τ hτ
      have hqτ_V : q + τ • v ∈ V := hW_ext_sub_V (hball_r₁ (hmem_b τ hτ)).1
      have h0 := hF_ray_hd k hk (q + τ • v) hqτ_V
      have hsh : HasDerivAt (fun s : ℝ => s - τ) 1 τ := by
        simpa using (hasDerivAt_id τ).sub_const τ
      have hc := HasDerivAt.scomp_of_eq τ h0 hsh (sub_self τ).symm
      have hfn : ((fun u : ℝ => F k ((q + τ • v) + u • v)) ∘ fun s : ℝ => s - τ) =
          fun s : ℝ => F k (q + s • v) := by
        funext s; dsimp [Function.comp]
        have : (q + τ • v) + (s - τ) • v = q + s • v := by
          rw [sub_smul]; abel
        rw [this]
      rw [hfn, one_smul] at hc; exact hc
    refine strictAntiOn_of_deriv_neg (convex_Icc a b)
      (fun τ hτ => (hhd τ hτ).continuousAt.continuousWithinAt) fun τ hτ => ?_
    rw [interior_Icc] at hτ
    have hτ_cc : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.le⟩
    rw [(hhd τ hτ_cc).deriv]
    exact hDF_ball k hk (q + τ • v) (hmem_b τ hτ_cc)
  let ε : ℝ := r₁ / (4 * ‖v‖)
  have hε_pos : 0 < ε := div_pos hr₁_pos (by positivity)
  have hεv_eq : ε * ‖v‖ = r₁ / 4 := by
    dsimp [ε]; field_simp [hv_norm_pos.ne']
  let q_in : Vec3 := q₀ + (ε / 2) • v
  have hqin_ball : q_in ∈ Metric.ball q₀ r₁ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
    linarith [hεv_eq]
  have hF_qin_neg : ∀ k ∈ I, F k q_in < 0 := by
    intro k hk
    have hmem_seg : ∀ τ ∈ Icc (0 : ℝ) (ε / 2), q₀ + τ • v ∈ Metric.ball q₀ r₁ := by
      intro τ hτ
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hτ.1]
      have h1 : τ * ‖v‖ ≤ (ε / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hτ.2 hv_norm_pos.le
      linarith [hεv_eq]
    have hlt := hray_anti k hk (half_pos hε_pos).le hmem_seg
      ⟨le_rfl, (half_pos hε_pos).le⟩ ⟨(half_pos hε_pos).le, le_rfl⟩ (half_pos hε_pos)
    simpa [q_in, F, hf_zero k hk] using hlt
  let U_in : Set Vec3 :=
    W_ext ∩ ⋂ k ∈ (I : Set ι), {q : Vec3 | F k q < 0}
  have hU_in_open : IsOpen U_in := by
    have hfin : (I : Set ι).Finite := I.finite_toSet
    have h1 : ∀ k ∈ (I : Set ι), IsOpen (W_ext ∩ {q : Vec3 | F k q < 0}) := fun k hk =>
      ((hF_cd k hk).continuousOn.mono hW_ext_sub_V).isOpen_inter_preimage hW_ext_open isOpen_Iio
    have heq : U_in = W_ext ∩ ⋂ k ∈ (I : Set ι), (W_ext ∩ {q : Vec3 | F k q < 0}) := by
      ext q
      exact ⟨fun h => ⟨h.1, Set.mem_iInter₂.mpr fun k hk => ⟨h.1, Set.mem_iInter₂.mp h.2 k hk⟩⟩,
             fun h => ⟨h.1, Set.mem_iInter₂.mpr fun k hk => (Set.mem_iInter₂.mp h.2 k hk).2⟩⟩
    rw [heq]
    exact hW_ext_open.inter (hfin.isOpen_biInter h1)
  have hqin_Uin : q_in ∈ U_in :=
    ⟨(hball_r₁ hqin_ball).1, Set.mem_iInter₂.mpr fun k hk => hF_qin_neg k hk⟩
  obtain ⟨δ₀, hδ₀_pos, hball_δ₀⟩ := Metric.isOpen_iff.mp hU_in_open q_in hqin_Uin
  let δ : ℝ := min (δ₀ / 2) (r₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hr₁_pos)
  let coord_s : Vec3 → ℝ := fun q => @inner ℝ Vec3 _ (q - q₀) v / ‖v‖ ^ 2
  let proj_perp : Vec3 → Vec3 := fun q => (q - q₀) - (coord_s q) • v
  have hcoord_cont : Continuous coord_s :=
    ((continuous_id.sub continuous_const).inner continuous_const).div_const _
  have hperp_cont : Continuous proj_perp :=
    (continuous_id.sub continuous_const).sub (hcoord_cont.smul continuous_const)
  let W_q : Set Vec3 := {q : Vec3 | |coord_s q| < ε ∧ ‖proj_perp q‖ < δ}
  have hWq_open : IsOpen W_q :=
    (isOpen_lt (continuous_abs.comp hcoord_cont) continuous_const).inter
      (isOpen_lt (continuous_norm.comp hperp_cont) continuous_const)
  have hq₀_Wq : q₀ ∈ W_q := by
    dsimp [W_q, coord_s, proj_perp]
    simp [hε_pos, hδ_pos]
  have hWq_decomp : ∀ q : Vec3, q = q₀ + (coord_s q) • v + proj_perp q := by
    intro q; dsimp [proj_perp]; abel
  have hperp_orth : ∀ q : Vec3, @inner ℝ Vec3 _ (proj_perp q) v = 0 := by
    intro q
    dsimp [proj_perp, coord_s]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    rw [div_mul_cancel₀ _ hv_sq_pos.ne', sub_self]
  have hcoord_eval : ∀ (s : ℝ) (w : Vec3), @inner ℝ Vec3 _ w v = 0 →
      coord_s (q₀ + s • v + w) = s ∧ proj_perp (q₀ + s • v + w) = w := by
    intro s w hw
    have hsub : (q₀ + s • v + w) - q₀ = s • v + w := by abel
    have hcs : coord_s (q₀ + s • v + w) = s := by
      dsimp [coord_s]
      rw [hsub, inner_add_left, inner_smul_left, hw, add_zero, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      exact mul_div_cancel_right₀ s hv_sq_pos.ne'
    refine ⟨hcs, ?_⟩
    dsimp [proj_perp]; rw [hsub, hcs]; abel
  have hWq_sub_ball : W_q ⊆ Metric.ball q₀ r₁ := by
    intro q ⟨hs_lt, hw_lt⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - q₀ = (coord_s q) • v + proj_perp q := by dsimp [proj_perp]; abel
    rw [hsub]
    calc ‖(coord_s q) • v + proj_perp q‖
        ≤ ‖(coord_s q) • v‖ + ‖proj_perp q‖ := norm_add_le _ _
      _ = |coord_s q| * ‖v‖ + ‖proj_perp q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < ε * ‖v‖ + δ := add_lt_add (mul_lt_mul_of_pos_right hs_lt hv_norm_pos) hw_lt
      _ ≤ r₁ / 4 + r₁ / 2 := by rw [hεv_eq]; linarith [min_le_right (δ₀ / 2) (r₁ / 2)]
      _ < r₁ := by linarith
  have hWq_sub_ext : W_q ⊆ W_ext := fun q hq => (hball_r₁ (hWq_sub_ball hq)).1
  have hWq_sub_V : W_q ⊆ V := hWq_sub_ext.trans hW_ext_sub_V
  -- Prove `W_q ∩ W_orig` is nonempty and connected via the convex cap at `s = ε / 2`
  have hqin_Wq : q_in ∈ W_q := by
    have hev := hcoord_eval (ε / 2) 0 (inner_zero_left v)
    rw [add_zero] at hev
    refine ⟨?_, ?_⟩
    · rw [hev.1, abs_of_pos (half_pos hε_pos)]; linarith
    · rw [hev.2, norm_zero]; exact hδ_pos
  have hqin_orig : q_in ∈ W_orig :=
    (hunion_iff q_in (hWq_sub_V hqin_Wq)).mpr ⟨k₀, hk₀, hF_qin_neg k₀ hk₀⟩
  let W_perp_ball : Set Vec3 := {w : Vec3 | ‖w‖ < δ ∧ @inner ℝ Vec3 _ w v = 0}
  have hWperp_conv : Convex ℝ W_perp_ball := by
    have hc1 : Convex ℝ {w : Vec3 | ‖w‖ < δ} := by
      simpa [Metric.ball, dist_eq_norm] using convex_ball (0 : Vec3) δ
    have hlin : IsLinearMap ℝ (fun w : Vec3 => @inner ℝ Vec3 _ w v) :=
      { map_add := fun x y => inner_add_left x y v
        map_smul := fun c x => by rw [inner_smul_left]; simp }
    exact hc1.inter (convex_hyperplane hlin 0)
  let C_cap : Set Vec3 := (fun w : Vec3 => q_in + w) '' W_perp_ball
  have hC_cap_pre : IsPreconnected C_cap :=
    (hWperp_conv.isPreconnected).image _ (continuous_const.add continuous_id).continuousOn
  have hqin_cap : q_in ∈ C_cap :=
    ⟨0, ⟨by simp [hδ_pos], inner_zero_left v⟩, by simp⟩
  have hcap_F_neg : ∀ w ∈ W_perp_ball, ∀ k ∈ I, F k (q_in + w) < 0 := by
    intro w ⟨hw_lt, _⟩ k hk
    have hmem_δ₀ : q_in + w ∈ Metric.ball q_in δ₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hw_lt ((min_le_left _ _).trans (half_lt_self hδ₀_pos).le)
    exact Set.mem_iInter₂.mp (hball_δ₀ hmem_δ₀).2 k hk
  have hC_cap_sub : C_cap ⊆ W_q ∩ W_orig := by
    rintro _ ⟨w, hw, rfl⟩
    have hev := hcoord_eval (ε / 2) w hw.2
    have hWq_mem : q_in + w ∈ W_q := by
      dsimp [q_in]
      refine ⟨?_, ?_⟩
      · rw [hev.1, abs_of_pos (half_pos hε_pos)]; linarith
      · rw [hev.2]; exact hw.1
    refine ⟨hWq_mem, (hunion_iff (q_in + w) (hWq_sub_V hWq_mem)).mpr
      ⟨k₀, hk₀, hcap_F_neg w hw k₀ hk₀⟩⟩
  have hWq_inter_conn : IsConnected (W_q ∩ W_orig) := by
    refine ⟨⟨q_in, hqin_Wq, hqin_orig⟩, ?_⟩
    have hcap_sub_cc : C_cap ⊆ connectedComponentIn (W_q ∩ W_orig) q_in :=
      hC_cap_pre.subset_connectedComponentIn hqin_cap hC_cap_sub
    have hall_cc : W_q ∩ W_orig ⊆ connectedComponentIn (W_q ∩ W_orig) q_in := by
      intro q ⟨hq_Wq, hq_orig⟩
      let s : ℝ := coord_s q
      let w : Vec3 := proj_perp q
      have hw_perp : w ∈ W_perp_ball := ⟨hq_Wq.2, hperp_orth q⟩
      have hq_eq : q = q₀ + s • v + w := hWq_decomp q
      have hbase_cc : q_in + w ∈ connectedComponentIn (W_q ∩ W_orig) q_in :=
        hcap_sub_cc ⟨w, hw_perp, rfl⟩
      let γ_seg : ℝ → Vec3 := fun τ => q₀ + τ • v + w
      have hγ_cont : Continuous γ_seg :=
        (continuous_const.add (continuous_id.smul continuous_const)).add continuous_const
      have hγ_s : γ_seg s = q := hq_eq.symm
      have hγ_half : γ_seg (ε / 2) = q_in + w := rfl
      have hγ_in_Wq : ∀ τ : ℝ, |τ| < ε → γ_seg τ ∈ W_q := by
        intro τ hτ
        have hev := hcoord_eval τ w hw_perp.2
        exact ⟨by dsimp [γ_seg]; rwa [hev.1], by dsimp [γ_seg]; rw [hev.2]; exact hw_perp.1⟩
      rcases le_or_gt s (ε / 2) with hle | hgt
      · obtain ⟨k₁, hk₁, hFk₁_neg⟩ := (hunion_iff q (hWq_sub_V hq_Wq)).mp hq_orig
        have hIcc_abs : ∀ τ ∈ Icc s (ε / 2), |τ| < ε := by
          intro τ hτ
          have hs_abs : |s| < ε := hq_Wq.1
          rw [abs_lt] at hs_abs ⊢
          exact ⟨lt_of_lt_of_le hs_abs.1 hτ.1, lt_of_le_of_lt hτ.2 (half_lt_self hε_pos)⟩
        have hmem_ball : ∀ τ ∈ Icc s (ε / 2), (q₀ + w) + τ • v ∈ Metric.ball q₀ r₁ := by
          intro τ hτ
          have hrew : (q₀ + w) + τ • v = γ_seg τ := by dsimp [γ_seg]; abel
          rw [hrew]; exact hWq_sub_ball (hγ_in_Wq τ (hIcc_abs τ hτ))
        have hanti := hray_anti k₁ hk₁ hle hmem_ball
        have hseg_sub : γ_seg '' Icc s (ε / 2) ⊆ W_q ∩ W_orig := by
          rintro _ ⟨τ, hτ, rfl⟩
          have hWq_τ := hγ_in_Wq τ (hIcc_abs τ hτ)
          refine ⟨hWq_τ, (hunion_iff (γ_seg τ) (hWq_sub_V hWq_τ)).mpr ⟨k₁, hk₁, ?_⟩⟩
          rcases eq_or_lt_of_le hτ.1 with rfl | hlt_s
          · rwa [hγ_s]
          · have hlt_F : F k₁ ((q₀ + w) + τ • v) < F k₁ ((q₀ + w) + s • v) :=
              hanti ⟨le_rfl, hle⟩ hτ hlt_s
            have h1 : (q₀ + w) + s • v = q := by rw [hq_eq]; abel
            have h2 : (q₀ + w) + τ • v = γ_seg τ := by dsimp [γ_seg]; abel
            rw [h1, h2] at hlt_F
            exact hlt_F.trans hFk₁_neg
        have hseg_pre : IsPreconnected (γ_seg '' Icc s (ε / 2)) :=
          isPreconnected_Icc.image γ_seg hγ_cont.continuousOn
        have hhalf_img : q_in + w ∈ γ_seg '' Icc s (ε / 2) :=
          ⟨ε / 2, ⟨hle, le_rfl⟩, hγ_half⟩
        have hq_img : q ∈ γ_seg '' Icc s (ε / 2) :=
          ⟨s, ⟨le_rfl, hle⟩, hγ_s⟩
        have hsub_cc := hseg_pre.subset_connectedComponentIn hhalf_img hseg_sub
        rw [← connectedComponentIn_eq hbase_cc] at hsub_cc
        exact hsub_cc hq_img
      · have hIcc_abs : ∀ τ ∈ Icc (ε / 2) s, |τ| < ε := by
          intro τ hτ
          have hs_abs : |s| < ε := hq_Wq.1
          rw [abs_lt] at hs_abs ⊢
          exact ⟨by linarith [hε_pos, hτ.1], lt_of_le_of_lt hτ.2 hs_abs.2⟩
        have hmem_ball : ∀ τ ∈ Icc (ε / 2) s, (q₀ + w) + τ • v ∈ Metric.ball q₀ r₁ := by
          intro τ hτ
          have hrew : (q₀ + w) + τ • v = γ_seg τ := by dsimp [γ_seg]; abel
          rw [hrew]; exact hWq_sub_ball (hγ_in_Wq τ (hIcc_abs τ hτ))
        have hanti := hray_anti k₀ hk₀ hgt.le hmem_ball
        have hFk₀_half : F k₀ (q_in + w) < 0 := hcap_F_neg w hw_perp k₀ hk₀
        have hseg_sub : γ_seg '' Icc (ε / 2) s ⊆ W_q ∩ W_orig := by
          rintro _ ⟨τ, hτ, rfl⟩
          have hWq_τ := hγ_in_Wq τ (hIcc_abs τ hτ)
          refine ⟨hWq_τ, (hunion_iff (γ_seg τ) (hWq_sub_V hWq_τ)).mpr ⟨k₀, hk₀, ?_⟩⟩
          rcases eq_or_lt_of_le hτ.1 with rfl | hlt_h
          · rwa [hγ_half]
          · have hlt_F : F k₀ ((q₀ + w) + τ • v) < F k₀ ((q₀ + w) + (ε / 2) • v) :=
              hanti ⟨le_rfl, hgt.le⟩ hτ hlt_h
            have h1 : (q₀ + w) + (ε / 2) • v = q_in + w := by dsimp [q_in]; abel
            have h2 : (q₀ + w) + τ • v = γ_seg τ := by dsimp [γ_seg]; abel
            rw [h1, h2] at hlt_F
            exact hlt_F.trans hFk₀_half
        have hseg_pre : IsPreconnected (γ_seg '' Icc (ε / 2) s) :=
          isPreconnected_Icc.image γ_seg hγ_cont.continuousOn
        have hhalf_img : q_in + w ∈ γ_seg '' Icc (ε / 2) s :=
          ⟨ε / 2, ⟨le_rfl, hgt.le⟩, hγ_half⟩
        have hq_img : q ∈ γ_seg '' Icc (ε / 2) s :=
          ⟨s, ⟨hgt.le, le_rfl⟩, hγ_s⟩
        have hsub_cc := hseg_pre.subset_connectedComponentIn hhalf_img hseg_sub
        rw [← connectedComponentIn_eq hbase_cc] at hsub_cc
        exact hsub_cc hq_img
    have heq_cc : W_q ∩ W_orig = connectedComponentIn (W_q ∩ W_orig) q_in :=
      Subset.antisymm hall_cc (connectedComponentIn_subset _ _)
    rw [heq_cc]; exact isPreconnected_connectedComponentIn
  -- Conclude `Z_ext = Z_orig` on all of `stationaryCylinder4 (W_q ∩ W_orig)` via 1-jet agreement at `(0, q_in)`
  let U_inter : Set Vec4 := stationaryCylinder4 (W_q ∩ W_orig)
  have hU_inter_open : IsOpen U_inter := isOpen_stationaryCylinder4_e4 (hWq_open.inter hW_orig)
  have hU_inter_conn : IsConnected U_inter := isConnected_stationaryCylinder4_e4 hWq_inter_conn
  have hU_inter_sub_amb : U_inter ⊆ stationaryCylinder4 W_amb :=
    fun _ hx => hV_sub (hWq_sub_V hx.1)
  have hU_inter_sub_ext : U_inter ⊆ stationaryCylinder4 W_ext :=
    fun _ hx => hWq_sub_ext hx.1
  have hU_inter_sub_orig : U_inter ⊆ stationaryCylinder4 W_orig :=
    fun _ hx => hx.2
  let p_in : Vec4 := spacetimePoint4 0 q_in
  have hp_in_mem : p_in ∈ U_inter := by
    change spatialProj4 p_in ∈ W_q ∩ W_orig
    rw [spatialProj4_spacetimePoint4_e4]
    exact ⟨hqin_Wq, hqin_orig⟩
  have hev_ag : Z_ext =ᶠ[𝓝 p_in] Z_orig := by
    let U_fk0 : Set Vec4 :=
      {x ∈ stationaryCylinder4 W_q | f k₀ x < 0}
    have hfk0_open : IsOpen U_fk0 :=
      ((hf_cd k₀ hk₀).continuousOn.mono
        (fun _ hx => hWq_sub_V hx)).isOpen_inter_preimage
        (isOpen_stationaryCylinder4_e4 hWq_open) isOpen_Iio
    have hp_fk0 : p_in ∈ U_fk0 :=
      ⟨hp_in_mem.1, hF_qin_neg k₀ hk₀⟩
    filter_upwards [hfk0_open.mem_nhds hp_fk0] with x ⟨hx_Wq, hx_lt⟩
    rw [← hf_zero k₀ hk₀] at hx_lt
    exact hZ_ext_ag₀ x (hWq_sub_ext hx_Wq) hx_lt
  have hjet_val : Z_ext p_in = Z_orig p_in := hev_ag.eq_of_nhds
  have hjet_cov : ∀ a b : Fin 4,
      covDerivCovec4 g Z_ext p_in a b = covDerivCovec4 g Z_orig p_in a b := by
    intro a b
    have hev_low : (fun y => covectorLower4 g Z_ext y b) =ᶠ[𝓝 p_in]
        fun y => covectorLower4 g Z_orig y b :=
      hev_ag.mono fun y hy => by
        change covectorLower4 g Z_ext y b = covectorLower4 g Z_orig y b
        unfold covectorLower4; simp_rw [hy]
    have hlow_pt : ∀ σ : Fin 4,
        covectorLower4 g Z_ext p_in σ = covectorLower4 g Z_orig p_in σ := fun σ => by
      unfold covectorLower4; simp_rw [hjet_val]
    have hp_eq : pderiv4 a (fun y => covectorLower4 g Z_ext y b) p_in =
        pderiv4 a (fun y => covectorLower4 g Z_orig y b) p_in := by
      unfold pderiv4; rw [hev_low.fderiv_eq]
    unfold covDerivCovec4
    simp_rw [hlow_pt, hp_eq]
  have hag_all : ∀ x ∈ U_inter, Z_ext x = Z_orig x :=
    killing_eq_on_connected_of_jet_eq_e4 hU_inter_open
      (fun μ ν => (hvac.smooth μ ν).mono hU_inter_sub_amb)
      (fun x hx => hvac.lorentzian x (hU_inter_sub_amb hx))
      hU_inter_conn.isPreconnected
      (hZ_ext_sm.mono hU_inter_sub_ext)
      (fun x hx => hZ_ext_kill x (hU_inter_sub_ext hx))
      (hZ_sm.mono hU_inter_sub_orig)
      (fun x hx => hZ_kill x (hU_inter_sub_orig hx))
      hp_in_mem hjet_val hjet_cov
  exact ⟨W_q, Z_ext, hWq_open, hq₀_Wq, hWq_sub_V,
    hZ_ext_sm.mono (fun _ hx => hWq_sub_ext hx),
    fun x hx => hZ_ext_kill x (hWq_sub_ext hx),
    fun q hq => hZ_ext_time q (hWq_sub_ext hq),
    fun x hx => hZ_ext_comm x (hWq_sub_ext hx),
    hag_all⟩

/-! ### 4. Connected-Component Threshold-Sweep Gluing and `{X = 0}` Ergosurface Crossing -/

/-- Every connected component of an open subset `U ⊆ Vec3` is open in `Vec3`. -/
lemma isOpen_connectedComponentIn_vec3 {U : Set Vec3} (hU : IsOpen U) (q₀ : Vec3) :
    IsOpen (connectedComponentIn U q₀) := by
  rw [Metric.isOpen_iff]
  intro q hq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU q (connectedComponentIn_subset U q₀ hq)
  refine ⟨r, hr, ?_⟩
  have hsub :=
    (convex_ball q r).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hr) hball
  rwa [← connectedComponentIn_eq hq] at hsub

/-- Restriction of an `IsStationaryEffectivePeriodicFlow4` from `stationaryCylinder4 W` to an
invariant open subset `stationaryCylinder4 W'` admitting a witness of period effectiveness. -/
lemma stationaryPeriodicFlow_restrict
    {W W' : Set Vec3} (hsub : W' ⊆ W)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ g (stationaryCylinder4 W))
    (hmaps : ∀ θ : ℝ, MapsTo (Φ θ) (stationaryCylinder4 W') (stationaryCylinder4 W'))
    (heff : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ stationaryCylinder4 W', Φ θ x ≠ x) :
    IsStationaryEffectivePeriodicFlow4 Z Φ g (stationaryCylinder4 W') where
  smooth_Z := hFlow.smooth_Z.mono (fun _ hx => hsub hx)
  killing_Z := fun x hx => hFlow.killing_Z x (hsub hx)
  commutes_stationary := fun x hx => hFlow.commutes_stationary x (hsub hx)
  smooth_flow := hFlow.smooth_flow.mono (Set.prod_mono Subset.rfl (fun _ hx => hsub hx))
  flow_maps := hmaps
  flow_zero := fun x hx => hFlow.flow_zero x (hsub hx)
  flow_add := fun θ₁ θ₂ x hx => hFlow.flow_add θ₁ θ₂ x (hsub hx)
  flow_stationary := fun θ s x hx => hFlow.flow_stationary θ s x (hsub hx)
  flow_generator := fun x hx => hFlow.flow_generator x (hsub hx)
  flow_period := fun x hx => hFlow.flow_period x (hsub hx)
  effective_period := heff

/-- On a connected open domain `W_big`, an effective `2π`-periodic stationary Killing flow moves at
least one point in `stationaryCylinder4 V_sub` for every nonempty open `V_sub ⊆ W_big` and every
`θ ∈ (0, 2π)`. -/
lemma effective_on_nonempty_open_subset_of_connected
    {W_big V_sub : Set Vec3}
    (hW_open : IsOpen W_big) (hW_conn : IsConnected W_big)
    (hV_open : IsOpen V_sub) (hV_ne : V_sub.Nonempty) (hV_sub : V_sub ⊆ W_big)
    {g : Sym2Field4}
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) (stationaryCylinder4 W_big))
    (hg_lor : IsLorentzianMetric4 g (stationaryCylinder4 W_big))
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ g (stationaryCylinder4 W_big))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    ∃ x ∈ stationaryCylinder4 V_sub, Φ θ x ≠ x := by
  by_contra hno
  push Not at hno
  obtain ⟨q₀, hq₀⟩ := hV_ne
  let U_big : Set Vec4 := stationaryCylinder4 W_big
  have hU_open : IsOpen U_big := isOpen_stationaryCylinder4_e4 hW_open
  have hU_conn : IsConnected U_big := isConnected_stationaryCylinder4_e4 hW_conn
  let U_leg : Set LegVec4 := toLeg4 '' U_big
  have hU_leg_open : IsOpen U_leg := toLeg4.toHomeomorph.isOpenMap U_big hU_open
  have hU_leg_conn : IsConnected U_leg := hU_conn.image toLeg4 toLeg4.continuous.continuousOn
  have hg_leg : TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLorentzianMetric4
      (toLegMetric4 g) U_leg :=
    toLeg_isSmoothLorentzianMetric4 hU_open hg_sm hg_lor
  have hFlow_leg := toLeg_stationaryEffectivePeriodicFlow4 hFlow
  let Φ_leg : ℝ → LegVec4 → LegVec4 := fun τ y => toLeg4 (Φ τ (toLeg4.symm y))
  have hΦθ_cd : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun y => Φ_leg θ y m) U_leg := by
    intro m
    have hin : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : LegVec4 => (θ, y)) U_leg :=
      contDiffOn_const.prodMk contDiffOn_id
    exact ((hFlow_leg.flow_smooth m).comp hin fun _ hy => ⟨trivial, hy⟩).of_le (by simp)
  have hpb_leg : ∀ y ∈ U_leg,
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        (Φ_leg θ) (toLegMetric4 g) y = toLegMetric4 g y := by
    rintro _ ⟨x, hx, rfl⟩
    have hpb := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4 hW_open hg_sm hg_lor hFlow θ x hx
    rw [← leg_pullbackSym2_4_eq (Φ θ) g x] at hpb
    simpa [Φ_leg, toLegMetric4] using hpb
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hp₀_V : p₀ ∈ stationaryCylinder4 V_sub := by
    change spatialProj4 p₀ ∈ V_sub; dsimp [p₀]; rwa [spatialProj4_spacetimePoint4_e4]
  have hp₀_U : p₀ ∈ U_big := hV_sub hp₀_V
  let y₀ : LegVec4 := toLeg4 p₀
  have hy₀_U : y₀ ∈ U_leg := ⟨p₀, hp₀_U, rfl⟩
  let V_leg : Set LegVec4 := toLeg4 '' stationaryCylinder4 V_sub
  have hV_leg_open : IsOpen V_leg :=
    toLeg4.toHomeomorph.isOpenMap _ (isOpen_stationaryCylinder4_e4 hV_open)
  have hev_id : Φ_leg θ =ᶠ[𝓝 y₀] id := by
    filter_upwards [hV_leg_open.mem_nhds ⟨p₀, hp₀_V, rfl⟩] with y hy
    rcases hy with ⟨x, hxV, rfl⟩
    dsimp [Φ_leg]
    rw [toLeg4.symm_apply_apply, hno x hxV]
  have hjac_one : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (Φ_leg θ) y₀ = 1 := by
    ext m b
    unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4
    simp only [Matrix.of_apply, Matrix.one_apply]
    have hev_m : (fun y : LegVec4 => Φ_leg θ y m) =ᶠ[𝓝 y₀] fun y : LegVec4 => y m :=
      hev_id.mono fun y hy => congr_fun hy m
    rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq hev_m b,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4_coord]
  have hid_all :=
    TruthMines.DegenerateErgoregionKillingExtension.isometry_eq_id_on_connected_of_fix_and_jacobian_one4
      hg_leg hU_leg_open hU_leg_conn.isPreconnected Subset.rfl hΦθ_cd
      (fun y hy => hFlow_leg.flow_maps θ y hy) hpb_leg hy₀_U
      (hev_id.self_of_nhds) hjac_one
  obtain ⟨x_eff, hx_eff, hne_eff⟩ := hFlow.effective_period θ hθ
  have heq_leg := hid_all (toLeg4 x_eff) ⟨x_eff, hx_eff, rfl⟩
  dsimp [Φ_leg] at heq_leg
  rw [toLeg4.symm_apply_apply] at heq_leg
  exact hne_eff (toLeg4.injective heq_leg)

namespace NontrappingFreeRotatingDegenerateVacuumExterior4

variable (S : NontrappingFreeRotatingDegenerateVacuumExterior4)

/-- Nonzero horizon rotation (`S.horizon_data.rotating`) forces `g(T, T) > 0` at at least one point
`q_H ∈ S.horizonSection3 = ∂Q` on the degenerate Killing horizon. -/
lemma exists_horizon_ergoregion_point (C : CalibratedHawkingCollar4 S) :
    ∃ q_H ∈ S.horizonSection3,
      0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_H) := by
  obtain ⟨x_H, hx_H, hrot⟩ := S.horizon_data.rotating
  let K_c : VecField4 := fun x => stationaryVec4 x - C.Ω_rot • C.Z_col x
  have hx_col : x_H ∈ stationaryCylinder4 C.W_col :=
    C.effective_periodic_flow.horizon_subset hx_H
  have hx_Ω : x_H ∈ stationaryCylinder4 S.Ω₃ := C.W_col_sub hx_col
  have hlor : IsLorentzianMatrix4 (S.g x_H) :=
    S.horizon_data.vacuum.lorentzian x_H hx_Ω
  let v_H : Vec4 := lorentzGrad4 S.g S.f_H x_H
  have hv_H_null : quadForm4 (S.g x_H) v_H = 0 := by
    dsimp [v_H]; rw [quadForm4_lorentzGrad4_self hlor]
    exact S.horizon_data.fH_null x_H hx_H
  have hv_H_ne : v_H ≠ 0 := by
    obtain ⟨μ, hμ⟩ := S.horizon_data.fH_regular x_H hx_H
    intro hv0
    apply hμ
    have hpair := bilinForm4_lorentzGrad4_eq_dirDeriv4 (ϑ := S.f_H) (v := basisVec4 μ) hlor
    change bilinForm4 (S.g x_H) v_H (basisVec4 μ) = dirDeriv4 S.f_H x_H (basisVec4 μ) at hpair
    rw [hv0] at hpair
    have h0 : bilinForm4 (S.g x_H) 0 (basisVec4 μ) = 0 := by unfold bilinForm4; simp
    have hd : dirDeriv4 S.f_H x_H (basisVec4 μ) = pderiv4 μ S.f_H x_H := by
      unfold dirDeriv4; simp [basisVec4_coord_ite]
    rw [h0, hd] at hpair
    exact hpair.symm
  have hK_ne : K_c x_H ≠ 0 := C.degenerate_killing_horizon.generator_nonvanishing x_H hx_H
  have hK_null : quadForm4 (S.g x_H) (K_c x_H) = 0 :=
    C.degenerate_killing_horizon.null_on_horizon x_H hx_H
  have hfH_diff : DifferentiableAt ℝ S.f_H x_H :=
    ((S.horizon_data.smooth_fH.contDiffAt
      (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx_Ω)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hT_fH : dirDeriv4 S.f_H x_H (stationaryVec4 x_H) = 0 := by
    have hγ : HasDerivAt (fun s : ℝ => stationaryFlow4 s x_H) (stationaryVec4 x_H) 0 := by
      rw [vec4_hasDerivAt_iff_coords]
      intro σ; exact S.horizon_data.flow_generator x_H hx_Ω σ
    have hat : HasFDerivAt S.f_H (fderiv ℝ S.f_H x_H) (stationaryFlow4 0 x_H) := by
      rw [S.horizon_data.flow_zero x_H hx_Ω]; exact hfH_diff.hasFDerivAt
    have hc := hat.comp_hasDerivAt (0 : ℝ) hγ
    have hconst : (S.f_H ∘ fun s : ℝ => stationaryFlow4 s x_H) = fun _ => S.f_H x_H := by
      funext s; exact S.horizon_data.fH_stationary s x_H hx_Ω
    rw [hconst] at hc
    have h0 := hc.unique (hasDerivAt_const (0 : ℝ) (S.f_H x_H))
    rw [fderiv_apply_eq_sum_pderiv4_qh hfH_diff] at h0
    exact h0
  have hZ_fH : dirDeriv4 S.f_H x_H (C.Z_col x_H) = 0 := by
    have hγ : HasDerivAt (fun θ : ℝ => C.ΦZ_col θ x_H) (C.Z_col x_H) 0 := by
      rw [vec4_hasDerivAt_iff_coords]
      intro σ; exact C.effective_periodic_flow.flow_generator x_H hx_col σ
    have hat : HasFDerivAt S.f_H (fderiv ℝ S.f_H x_H) (C.ΦZ_col 0 x_H) := by
      rw [C.effective_periodic_flow.flow_zero x_H hx_col]; exact hfH_diff.hasFDerivAt
    have hc := hat.comp_hasDerivAt (0 : ℝ) hγ
    have hconst : (S.f_H ∘ fun θ : ℝ => C.ΦZ_col θ x_H) = fun _ => (0 : ℝ) := by
      funext θ
      have hmem : C.ΦZ_col θ x_H ∈ stationaryCylinder4 (S.Ψ₃ '' unitSphere2) :=
        C.effective_periodic_flow.horizon_mapsTo θ hx_H
      rw [S.horizon_data.horizon_def] at hmem
      exact hmem.2
    rw [hconst] at hc
    have h0 := hc.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [fderiv_apply_eq_sum_pderiv4_qh hfH_diff] at h0
    exact h0
  have horth_vK : bilinForm4 (S.g x_H) v_H (K_c x_H) = 0 := by
    dsimp [v_H, K_c]
    rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor]
    unfold dirDeriv4
    have hlin : (∑ μ : Fin 4, (stationaryVec4 x_H - C.Ω_rot • C.Z_col x_H) μ * pderiv4 μ S.f_H x_H) =
        dirDeriv4 S.f_H x_H (stationaryVec4 x_H) - C.Ω_rot * dirDeriv4 S.f_H x_H (C.Z_col x_H) := by
      unfold dirDeriv4
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change (stationaryVec4 x_H μ - C.Ω_rot * C.Z_col x_H μ) * pderiv4 μ S.f_H x_H = _
      ring
    rw [hlin, hT_fH, hZ_fH]; ring
  obtain ⟨α, hα_ne, hK_eq⟩ :=
    null_collinear_of_orth_null4 hlor hv_H_ne hv_H_null hK_ne hK_null horth_vK
  have horth_KZ : bilinForm4 (S.g x_H) (K_c x_H) (C.Z_col x_H) = 0 := by
    rw [hK_eq, bilinForm4_smul_left_qh, bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor, hZ_fH, mul_zero]
  have hK_leg_ne : toLeg4 (K_c x_H) ≠ 0 :=
    fun h0 => hK_ne (toLeg4.injective (h0.trans (map_zero toLeg4).symm))
  have hK_leg_null :
      TruthMines.DegenerateErgoregionKillingExtension.quadForm4 (S.g x_H) (toLeg4 (K_c x_H)) = 0 := by
    rwa [leg_quadForm4_eq]
  have horth_leg :
      TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 (S.g x_H)
        (toLeg4 (K_c x_H)) (toLeg4 (C.Z_col x_H)) = 0 := by
    rwa [leg_bilinForm4_eq]
  obtain ⟨hZ_nn_leg, hZ_zero_iff⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.lorentzian_null_orth_nonneg_iff_collinear
      (toLeg_isLorentzianMatrix4 hlor) hK_leg_ne hK_leg_null horth_leg
  rw [leg_quadForm4_eq] at hZ_nn_leg hZ_zero_iff
  have hZ_pos : 0 < quadForm4 (S.g x_H) (C.Z_col x_H) := by
    rcases lt_or_eq_of_le hZ_nn_leg with hpos | hzero
    · exact hpos
    · obtain ⟨β, hβ_leg⟩ := hZ_zero_iff.mp hzero.symm
      have hZ_eq : C.Z_col x_H = β • K_c x_H :=
        toLeg4.injective (hβ_leg.trans (map_smul toLeg4 β (K_c x_H)).symm)
      exfalso; apply hrot
      refine ⟨(1 + C.Ω_rot * β) * α, ?_⟩
      have hT_decomp : stationaryVec4 x_H = K_c x_H + C.Ω_rot • C.Z_col x_H := by
        dsimp [K_c]; abel
      rw [hT_decomp, hZ_eq, hK_eq]
      ext μ
      change α * v_H μ + C.Ω_rot * (β * (α * v_H μ)) = ((1 + C.Ω_rot * β) * α) * v_H μ
      ring
  have hT_pos : 0 < killingNorm4 stationaryVec4 S.g x_H := by
    have hT_decomp : stationaryVec4 x_H = K_c x_H + C.Ω_rot • C.Z_col x_H := by
      dsimp [K_c]; abel
    change 0 < quadForm4 (S.g x_H) (stationaryVec4 x_H)
    rw [hT_decomp]
    unfold quadForm4
    rw [bilinForm4_add_left_qh, bilinForm4_add_right_qh, bilinForm4_add_right_qh,
      bilinForm4_smul_left_qh, bilinForm4_smul_right_qh, bilinForm4_smul_right_qh,
      bilinForm4_symm_of_isSymm hlor.isSymm (C.Z_col x_H) (K_c x_H),
      bilinForm4_smul_left_qh]
    change 0 < quadForm4 (S.g x_H) (K_c x_H) + C.Ω_rot * bilinForm4 (S.g x_H) (K_c x_H) (C.Z_col x_H) +
      (C.Ω_rot * bilinForm4 (S.g x_H) (K_c x_H) (C.Z_col x_H) +
        C.Ω_rot * (C.Ω_rot * quadForm4 (S.g x_H) (C.Z_col x_H)))
    rw [hK_null, horth_KZ]
    have hΩ2 : 0 < C.Ω_rot ^ 2 := sq_pos_of_ne_zero C.Ω_rot_ne_zero
    nlinarith
  let q_H : Vec3 := spatialProj4 x_H
  have hq_H : q_H ∈ S.horizonSection3 := hx_H
  refine ⟨q_H, hq_H, ?_⟩
  have hq_Ω : q_H ∈ S.Ω₃ := S.horizonSection3_sub_Ω₃ hq_H
  have hEq := S.killingNorm_stationary_spacetimePoint4_eq hq_Ω (x_H 0)
  dsimp [q_H] at hEq
  rw [spacetimePoint4_spatialProj4_e4] at hEq
  rwa [← hEq]

/-- Invariance of `killingNorm4 stationaryVec4 S.g` along any `IsStationaryEffectivePeriodicFlow4`
on `stationaryCylinder4 W` (`W ⊆ S.Ω₃`). -/
lemma killingNorm_stationary_flow_eq
    {W : Set Vec3} (hW_open : IsOpen W) (hW_sub : W ⊆ S.Ω₃)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
    {x : Vec4} (hx : x ∈ stationaryCylinder4 W) (θ : ℝ) :
    killingNorm4 stationaryVec4 S.g (Φ θ x) = killingNorm4 stationaryVec4 S.g x := by
  have hU_sub : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Ω₃ := fun _ hz => hW_sub hz
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g z μ ν) (stationaryCylinder4 W) :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hU_sub
  have hg_lor : IsLorentzianMetric4 S.g (stationaryCylinder4 W) :=
    fun z hz => S.horizon_data.vacuum.lorentzian z (hU_sub hz)
  have hpb := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4 hW_open hg_sm hg_lor hFlow θ x hx
  have hpb00 := congr_fun (congr_fun hpb 0) 0
  have hjac0 : ∀ m : Fin 4, jacobianMat4 (Φ θ) x m 0 = if m = 0 then (1 : ℝ) else 0 := by
    intro m
    unfold jacobianMat4 pderiv4
    have hU_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4_e4 hW_open
    have hΦ_diff : DifferentiableAt ℝ (fun z => Φ θ z m) x := by
      have hin : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (θ, z)) (stationaryCylinder4 W) :=
        contDiffOn_const.prodMk contDiffOn_id
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Φ θ z m) (stationaryCylinder4 W) :=
        (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.comp_contDiffOn
          (hFlow.smooth_flow.comp hin fun _ hz => ⟨trivial, hz⟩)
      exact ((hcd.contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hcurve : HasDerivAt (fun s : ℝ => stationaryFlow4 s x) (basisVec4 0) 0 := by
      simpa [stationaryFlow4] using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x
    have hat : HasFDerivAt (fun z => Φ θ z m) (fderiv ℝ (fun z => Φ θ z m) x)
        (stationaryFlow4 0 x) := by
      have h0 : stationaryFlow4 0 x = x := by simp [stationaryFlow4]
      rw [h0]; exact hΦ_diff.hasFDerivAt
    have hc := hat.comp_hasDerivAt (0 : ℝ) hcurve
    have hfn : ((fun z => Φ θ z m) ∘ fun s : ℝ => stationaryFlow4 s x) =
        fun s : ℝ => Φ θ x m + s * (basisVec4 0 m) := by
      funext s
      dsimp [Function.comp]
      rw [hFlow.flow_stationary θ s x hx]
      simp [stationaryFlow4]
    rw [hfn] at hc
    have hrhs : HasDerivAt (fun s : ℝ => Φ θ x m + s * (basisVec4 0 m)) (basisVec4 0 m) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 m)).const_add (Φ θ x m)
    rw [hc.unique hrhs, basisVec4_coord_ite]
  rw [S.killingNorm_stationary_eq_g00 (Φ θ x), S.killingNorm_stationary_eq_g00 x, ← hpb00]
  unfold pullbackSym2_4
  simp [Matrix.mul_apply, Matrix.transpose_apply, hjac0]

/-- Glues threshold periodic-flow sweeps across arbitrarily small `δ > 0` with the calibrated
Hawking collar `C` to produce an effective `2π`-periodic stationary Killing flow `(Z₃, Φ₃)` on
`stationaryCylinder4 (C.W_col ∪ E₃)` (`E₃ = {q ∈ S.Q | 0 < X(0, q)}`), agreeing with
`(C.Z_col, C.ΦZ_col)` on `stationaryCylinder4 C.W_col` and satisfying `0 < W[T, Z₃]` across
`S.openErgoregion`. -/
theorem open_ergoregion_periodic_flow_of_threshold_sweeps
    (C : CalibratedHawkingCollar4 S)
    (h_sweep : ∀ ε > 0,
      ∃ (δ : ℝ) (W_δ W_s : Set Vec3) (Z_δ : VecField4) (Φ_δ : ℝ → Vec4 → Vec4),
        δ ∈ Ioo (0 : ℝ) ε ∧
        IsOpen W_δ ∧ W_δ ⊆ S.Q ∧
        IsOpen W_s ∧ S.horizonSection3 ⊆ W_s ∧ W_s ⊆ C.W_col ∧
        IsStationaryEffectivePeriodicFlow4 Z_δ Φ_δ S.g (stationaryCylinder4 W_δ) ∧
        (∀ q ∈ W_δ,
          0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) ∧
          0 < orbitAreaInvariant4 stationaryVec4 Z_δ S.g (spacetimePoint4 0 q)) ∧
        {q ∈ S.Q | δ < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} ⊆ W_δ ∧
        (∀ x ∈ stationaryCylinder4
            (W_s ∩ {q ∈ S.Q | δ < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}),
          Z_δ x = C.Z_col x)) :
    let E₃ : Set Vec3 := {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}
    ∃ (q_base : Vec3) (Z₃ : VecField4) (Φ₃ : ℝ → Vec4 → Vec4),
      q_base ∈ C.W_col ∩ E₃ ∧
      IsOpen E₃ ∧ IsConnected E₃ ∧
      stationaryCylinder4 E₃ = S.openErgoregion ∧
      IsStationaryEffectivePeriodicFlow4 Z₃ Φ₃ S.g (stationaryCylinder4 (C.W_col ∪ E₃)) ∧
      (∀ x ∈ stationaryCylinder4 C.W_col,
        Z₃ x = C.Z_col x ∧ ∀ θ : ℝ, Φ₃ θ x = C.ΦZ_col θ x) ∧
      (∀ θ : ℝ, MapsTo (Φ₃ θ) S.openErgoregion S.openErgoregion) ∧
      (∀ x ∈ S.openErgoregion,
        0 < orbitAreaInvariant4 stationaryVec4 Z₃ S.g x) := by
  classical
  let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  let X₃ : Vec3 → ℝ := fun q => X (spacetimePoint4 0 q)
  let E₃ : Set Vec3 := {q ∈ S.Q | 0 < X₃ q}
  have hpt0_cont : Continuous (fun q : Vec3 => spacetimePoint4 0 q) :=
    continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)
  have hX₃_cont : ContinuousOn X₃ S.Ω₃ := by
    have hfn : X₃ = fun q => S.g (spacetimePoint4 0 q) 0 0 :=
      funext fun q => S.killingNorm_stationary_eq_g00 _
    rw [hfn]
    exact (S.horizon_data.vacuum.smooth 0 0).continuousOn.comp hpt0_cont.continuousOn
      fun q hq => by simpa [stationaryCylinder4] using hq
  have hE₃_cyl : stationaryCylinder4 E₃ = S.openErgoregion := by
    ext x; constructor
    · rintro ⟨hqQ, hpos⟩
      refine ⟨hqQ, ?_⟩
      have hEq := S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hqQ) (x 0)
      rw [spacetimePoint4_spatialProj4_e4] at hEq
      rwa [hEq]
    · rintro ⟨hxE, hpos⟩
      have hqQ : spatialProj4 x ∈ S.Q := hxE
      refine ⟨hqQ, ?_⟩
      have hEq := S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hqQ) (x 0)
      rw [spacetimePoint4_spatialProj4_e4] at hEq
      dsimp only [X₃, X]; rwa [← hEq]
  have hE₃_open : IsOpen E₃ :=
    (hX₃_cont.mono S.Q_sub_Ω₃).isOpen_inter_preimage S.isOpen_Q isOpen_Ioi
  have hE₃_img : spatialProj4 '' S.openErgoregion = E₃ := by
    ext q; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hE₃_cyl] at hx; exact hx
    · intro hq
      refine ⟨spacetimePoint4 0 q, ?_, spatialProj4_spacetimePoint4_e4 0 q⟩
      rw [← hE₃_cyl]; change spatialProj4 (spacetimePoint4 0 q) ∈ E₃
      rwa [spatialProj4_spacetimePoint4_e4]
  have hE₃_conn : IsConnected E₃ := by
    rw [← hE₃_img]
    exact S.isConnected_openErgoregion.image spatialProj4 continuous_spatialProj4_e4.continuousOn
  -- Construct fixed exterior ray `q_ray` from `q_H ∈ S.horizonSection3` (`X₃ q_H > 0`) to `q_base`
  obtain ⟨q_H, hq_H, hXH_pos⟩ := S.exists_horizon_ergoregion_point C
  let X_H : ℝ := X₃ q_H
  have hXH_pos' : 0 < X_H := hXH_pos
  rcases hq_H with ⟨u_H, hu_H, hq_H_eq⟩
  have hu_H_norm : ‖u_H‖ = 1 := hu_H
  let q_ray : ℝ → Vec3 := fun t => S.Ψ₃ ((1 + t) • u_H)
  have hray_in_rin : ∀ {t : ℝ}, 0 ≤ t → (1 + t) • u_H ∈ exteriorBall3 S.r_in := by
    intro t ht
    change S.r_in < ‖(1 + t) • u_H‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_H_norm, mul_one]
    linarith [S.r_in_lt_one]
  have hray_in_Q : ∀ {t : ℝ}, 0 < t → q_ray t ∈ S.Q := by
    intro t ht
    rw [S.Q_eq_image]
    refine ⟨(1 + t) • u_H, ?_, rfl⟩
    change (1 : ℝ) < ‖(1 + t) • u_H‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_H_norm, mul_one]
    linarith
  have hray_cont0 : ContinuousAt q_ray 0 := by
    have hu0 : (1 + (0 : ℝ)) • u_H ∈ exteriorBall3 S.r_in := hray_in_rin le_rfl
    have hΨ_ca : ContinuousAt S.Ψ₃ ((1 + (0 : ℝ)) • u_H) :=
      S.Ψ₃_smooth.continuousOn.continuousAt ((isOpen_exteriorBall3_e3 S.r_in).mem_nhds hu0)
    have hlin_c : Continuous (fun t : ℝ => (1 + t) • u_H) :=
      (continuous_const.add continuous_id).smul continuous_const
    exact ContinuousAt.comp (x := (0 : ℝ)) hΨ_ca hlin_c.continuousAt
  have hq_ray0 : q_ray 0 = q_H := by dsimp [q_ray]; simp [hq_H_eq]
  have hXray_cont0 : ContinuousAt (fun t : ℝ => X₃ (q_ray t)) 0 := by
    have hqH_Ω : q_ray 0 ∈ S.Ω₃ := by
      rw [hq_ray0]; exact S.horizonSection3_sub_Ω₃ ⟨u_H, hu_H, hq_H_eq⟩
    exact (hX₃_cont.continuousAt (S.isOpen_Ω₃.mem_nhds hqH_Ω)).comp hray_cont0
  have hev_ray : ∀ᶠ t : ℝ in 𝓝 0, q_ray t ∈ C.W_col ∧ X_H / 2 < X₃ (q_ray t) := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, q_ray t ∈ C.W_col :=
      hray_cont0.eventually (C.W_col_open.mem_nhds (by
        rw [hq_ray0]; exact C.horizon_sub_W_col ⟨u_H, hu_H, hq_H_eq⟩))
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, X_H / 2 < X₃ (q_ray t) :=
      hXray_cont0.eventually (isOpen_Ioi.mem_nhds (by
        dsimp only; rw [hq_ray0]; exact half_lt_self hXH_pos'))
    exact h1.and h2
  obtain ⟨r_t, hr_t_pos, hball_t⟩ := Metric.eventually_nhds_iff.mp hev_ray
  let t_H : ℝ := r_t / 2
  have ht_H_pos : 0 < t_H := half_pos hr_t_pos
  have hray_props : ∀ t ∈ Icc (0 : ℝ) t_H, q_ray t ∈ C.W_col ∧ X_H / 2 < X₃ (q_ray t) := by
    intro t ht
    apply hball_t
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (half_lt_self hr_t_pos)
  let q_base : Vec3 := q_ray t_H
  have hq_base_col : q_base ∈ C.W_col := (hray_props t_H ⟨ht_H_pos.le, le_rfl⟩).1
  have hq_base_Q : q_base ∈ S.Q := hray_in_Q ht_H_pos
  have hq_base_X : X_H / 2 < X₃ q_base := (hray_props t_H ⟨ht_H_pos.le, le_rfl⟩).2
  have hq_base_E₃ : q_base ∈ E₃ := ⟨hq_base_Q, lt_trans (half_pos hXH_pos') hq_base_X⟩
  -- Sequence of threshold sweeps at `ε_n = (X_H / 2) / (n + 1)`
  have hex_seq : ∀ n : ℕ,
      ∃ (δ : ℝ) (W_δ W_s : Set Vec3) (Z_δ : VecField4) (Φ_δ : ℝ → Vec4 → Vec4),
        δ ∈ Ioo (0 : ℝ) ((X_H / 2) / (n + 1 : ℝ)) ∧
        IsOpen W_δ ∧ W_δ ⊆ S.Q ∧
        IsOpen W_s ∧ S.horizonSection3 ⊆ W_s ∧ W_s ⊆ C.W_col ∧
        IsStationaryEffectivePeriodicFlow4 Z_δ Φ_δ S.g (stationaryCylinder4 W_δ) ∧
        (∀ q ∈ W_δ, 0 < X₃ q ∧
          0 < orbitAreaInvariant4 stationaryVec4 Z_δ S.g (spacetimePoint4 0 q)) ∧
        {q ∈ S.Q | δ < X₃ q} ⊆ W_δ ∧
        (∀ x ∈ stationaryCylinder4 (W_s ∩ {q ∈ S.Q | δ < X₃ q}),
          Z_δ x = C.Z_col x) :=
    fun n => h_sweep ((X_H / 2) / (n + 1 : ℝ))
      (div_pos (half_pos hXH_pos') (Nat.cast_add_one_pos n))
  choose δ_n W_n Ws_n Z_n Φ_n hδ_n hWn_open hWn_sub_Q hWsn_open hH_Wsn hWsn_sub_col
    hFlow_n hPos_n hEn_sub_Wn hAg_Wsn using hex_seq
  have hδn_lt_half : ∀ n : ℕ, δ_n n < X_H / 2 := fun n => by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
    exact lt_of_lt_of_le (hδ_n n).2 (div_le_self (half_pos hXH_pos').le h1)
  let E_n : ℕ → Set Vec3 := fun n => {q ∈ S.Q | δ_n n < X₃ q}
  have hEn_open : ∀ n : ℕ, IsOpen (E_n n) := fun n =>
    (hX₃_cont.mono S.Q_sub_Ω₃).isOpen_inter_preimage S.isOpen_Q isOpen_Ioi
  have hq_base_En : ∀ n : ℕ, q_base ∈ E_n n :=
    fun n => ⟨hq_base_Q, lt_trans (hδn_lt_half n) hq_base_X⟩
  let C_n : ℕ → Set Vec3 := fun n => connectedComponentIn (E_n n) q_base
  have hCn_open : ∀ n : ℕ, IsOpen (C_n n) := fun n => isOpen_connectedComponentIn_vec3 (hEn_open n) q_base
  have hq_base_Cn : ∀ n : ℕ, q_base ∈ C_n n := fun n => mem_connectedComponentIn (hq_base_En n)
  have hCn_conn : ∀ n : ℕ, IsConnected (C_n n) :=
    fun n => ⟨⟨q_base, hq_base_Cn n⟩, isPreconnected_connectedComponentIn⟩
  have hCn_sub_En : ∀ n : ℕ, C_n n ⊆ E_n n := fun n => connectedComponentIn_subset (E_n n) q_base
  have hCn_sub_Wn : ∀ n : ℕ, C_n n ⊆ W_n n := fun n => (hCn_sub_En n).trans (hEn_sub_Wn n)
  have hCn_sub_E₃ : ∀ n : ℕ, C_n n ⊆ E₃ := fun n q hq =>
    ⟨(hCn_sub_En n hq).1, lt_trans (hδ_n n).1 (hCn_sub_En n hq).2⟩
  -- Agreement `Z_n n =ᶠ[𝓝 (0, q_base)] C.Z_col` along `q_ray`
  have hZn_ag_base : ∀ n : ℕ,
      ∃ U_ov : Set Vec3,
        IsOpen U_ov ∧ q_base ∈ U_ov ∧ U_ov ⊆ C_n n ∩ C.W_col ∧
        ∀ x ∈ stationaryCylinder4 U_ov, Z_n n x = C.Z_col x := by
    intro n
    have hev_ws : ∀ᶠ t : ℝ in 𝓝 0, q_ray t ∈ Ws_n n :=
      hray_cont0.eventually ((hWsn_open n).mem_nhds (by
        rw [hq_ray0]; exact hH_Wsn n ⟨u_H, hu_H, hq_H_eq⟩))
    obtain ⟨r_s, hr_s_pos, hball_s⟩ := Metric.eventually_nhds_iff.mp hev_ws
    let t_s : ℝ := min (t_H / 2) (r_s / 2)
    have ht_s_pos : 0 < t_s := lt_min (half_pos ht_H_pos) (half_pos hr_s_pos)
    have ht_s_le : t_s ≤ t_H := le_trans (min_le_left _ _) (half_lt_self ht_H_pos).le
    let q_s : Vec3 := q_ray t_s
    have hq_s_Ws : q_s ∈ Ws_n n := by
      apply hball_s
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_s_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_s_pos)
    have hseg_in : ∀ t ∈ Icc t_s t_H, q_ray t ∈ E_n n ∩ C.W_col := by
      intro t ht
      have ht0 : t ∈ Icc (0 : ℝ) t_H := ⟨le_trans ht_s_pos.le ht.1, ht.2⟩
      exact ⟨⟨hray_in_Q (lt_of_lt_of_le ht_s_pos ht.1),
        lt_trans (hδn_lt_half n) (hray_props t ht0).2⟩, (hray_props t ht0).1⟩
    have hseg_cont : ContinuousOn q_ray (Icc t_s t_H) :=
      (S.Ψ₃_smooth.continuousOn.comp
        ((continuous_const.add continuous_id).smul continuous_const).continuousOn
        fun t ht => hray_in_rin (le_trans ht_s_pos.le ht.1))
    let U_comp : Set Vec3 := connectedComponentIn (E_n n ∩ C.W_col) q_s
    have hUcomp_open : IsOpen U_comp :=
      isOpen_connectedComponentIn_vec3 ((hEn_open n).inter C.W_col_open) q_s
    have hqs_Ucomp : q_s ∈ U_comp :=
      mem_connectedComponentIn (hseg_in t_s ⟨le_rfl, ht_s_le⟩)
    have hUcomp_conn : IsConnected U_comp := ⟨⟨q_s, hqs_Ucomp⟩, isPreconnected_connectedComponentIn⟩
    have hqbase_Ucomp : q_base ∈ U_comp :=
      (isPreconnected_Icc.image q_ray hseg_cont).subset_connectedComponentIn
        ⟨t_s, ⟨le_rfl, ht_s_le⟩, rfl⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact hseg_in t ht)
        ⟨t_H, ⟨ht_s_le, le_rfl⟩, rfl⟩
    have hUcomp_sub_Cn : U_comp ⊆ C_n n := by
      have hsub := hUcomp_conn.isPreconnected.subset_connectedComponentIn hqbase_Ucomp
        ((connectedComponentIn_subset _ _).trans inter_subset_left)
      exact hsub
    have hUcomp_sub_col : U_comp ⊆ C.W_col :=
      (connectedComponentIn_subset _ _).trans inter_subset_right
    have hUcomp_sub_Wn : U_comp ⊆ W_n n := hUcomp_sub_Cn.trans (hCn_sub_Wn n)
    -- 1-jet agreement of `Z_n n` and `C.Z_col` at `p_s = (0, q_s) ∈ stationaryCylinder4 (Ws_n n ∩ E_n n)`
    let p_s : Vec4 := spacetimePoint4 0 q_s
    have hps_Ucomp : p_s ∈ stationaryCylinder4 U_comp := by
      change spatialProj4 p_s ∈ U_comp; dsimp [p_s]; rwa [spatialProj4_spacetimePoint4_e4]
    have hps_WsEn : p_s ∈ stationaryCylinder4 (Ws_n n ∩ E_n n) := by
      change spatialProj4 p_s ∈ Ws_n n ∩ E_n n; dsimp [p_s]; rw [spatialProj4_spacetimePoint4_e4]
      exact ⟨hq_s_Ws, (hseg_in t_s ⟨le_rfl, ht_s_le⟩).1⟩
    have hev_ps : Z_n n =ᶠ[𝓝 p_s] C.Z_col := by
      filter_upwards [(isOpen_stationaryCylinder4_e4 ((hWsn_open n).inter (hEn_open n))).mem_nhds
        hps_WsEn] with x hx
      exact hAg_Wsn n x hx
    have hjet_val : Z_n n p_s = C.Z_col p_s := hev_ps.eq_of_nhds
    have hjet_cov : ∀ a b : Fin 4,
        covDerivCovec4 S.g (Z_n n) p_s a b = covDerivCovec4 S.g C.Z_col p_s a b := by
      intro a b
      have hev_low : (fun y => covectorLower4 S.g (Z_n n) y b) =ᶠ[𝓝 p_s]
          fun y => covectorLower4 S.g C.Z_col y b :=
        hev_ps.mono fun y hy => by unfold covectorLower4; simp_rw [hy]
      have hlow_pt : ∀ σ : Fin 4,
          covectorLower4 S.g (Z_n n) p_s σ = covectorLower4 S.g C.Z_col p_s σ := fun σ => by
        unfold covectorLower4; simp_rw [hjet_val]
      have hp_eq : pderiv4 a (fun y => covectorLower4 S.g (Z_n n) y b) p_s =
          pderiv4 a (fun y => covectorLower4 S.g C.Z_col y b) p_s := by
        unfold pderiv4; rw [hev_low.fderiv_eq]
      unfold covDerivCovec4; simp_rw [hlow_pt, hp_eq]
    have hU_sub_Ω : stationaryCylinder4 U_comp ⊆ stationaryCylinder4 S.Ω₃ :=
      fun _ hx => C.W_col_sub (hUcomp_sub_col hx)
    have hag_Ucomp : ∀ x ∈ stationaryCylinder4 U_comp, Z_n n x = C.Z_col x :=
      killing_eq_on_connected_of_jet_eq_e4
        (isOpen_stationaryCylinder4_e4 hUcomp_open)
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hU_sub_Ω)
        (fun x hx => S.horizon_data.vacuum.lorentzian x (hU_sub_Ω hx))
        (isConnected_stationaryCylinder4_e4 hUcomp_conn).isPreconnected
        ((hFlow_n n).smooth_Z.mono fun _ hx => hUcomp_sub_Wn hx)
        (fun x hx => (hFlow_n n).killing_Z x (hUcomp_sub_Wn hx))
        (C.stationary_periodic_flow.smooth_Z.mono fun _ hx => hUcomp_sub_col hx)
        (fun x hx => C.stationary_periodic_flow.killing_Z x (hUcomp_sub_col hx))
        hps_Ucomp hjet_val hjet_cov
    exact ⟨U_comp, hUcomp_open, hqbase_Ucomp, subset_inter hUcomp_sub_Cn hUcomp_sub_col, hag_Ucomp⟩
  -- Restrict `(Z_n n, Φ_n n)` to `stationaryCylinder4 (C_n n)`
  have hFlow_Cn : ∀ n : ℕ,
      IsStationaryEffectivePeriodicFlow4 (Z_n n) (Φ_n n) S.g (stationaryCylinder4 (C_n n)) := by
    intro n
    have hEn_maps : ∀ τ : ℝ, MapsTo (Φ_n n τ) (stationaryCylinder4 (E_n n))
        (stationaryCylinder4 (E_n n)) := by
      intro τ x hx
      have hx_W : x ∈ stationaryCylinder4 (W_n n) := hEn_sub_Wn n hx
      obtain ⟨hqτ_W, _, hX_eq, _⟩ :=
        S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow
          (hWn_open n) (hWn_sub_Q n) (hFlow_n n) hx_W τ
      refine ⟨hWn_sub_Q n hqτ_W, ?_⟩
      dsimp only [X₃, X]
      rw [hX_eq]
      have hEq := S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hx.1) (x 0)
      rw [spacetimePoint4_spatialProj4_e4] at hEq
      rw [hEq]; exact hx.2
    have hCn_maps : ∀ τ : ℝ, MapsTo (Φ_n n τ) (stationaryCylinder4 (C_n n))
        (stationaryCylinder4 (C_n n)) := by
      intro τ x hx
      have hx_W : x ∈ stationaryCylinder4 (W_n n) := hCn_sub_Wn n hx
      have horb_cont : Continuous (fun u : ℝ => spatialProj4 (Φ_n n u x)) := by
        refine continuous_spatialProj4_e4.comp ?_
        exact Differentiable.continuous fun u =>
          (hasDerivAt_stationaryEffectivePeriodicFlow4 (hFlow_n n) hx_W u).differentiableAt
      have hseg_sub : (fun u : ℝ => spatialProj4 (Φ_n n u x)) '' Set.uIcc 0 τ ⊆ E_n n := by
        rintro _ ⟨u, _, rfl⟩; exact hEn_maps u (hCn_sub_En n hx)
      have h0_img : spatialProj4 x ∈ (fun u : ℝ => spatialProj4 (Φ_n n u x)) '' Set.uIcc 0 τ :=
        ⟨0, Set.left_mem_uIcc, by dsimp only; rw [(hFlow_n n).flow_zero x hx_W]⟩
      have hτ_img : spatialProj4 (Φ_n n τ x) ∈
          (fun u : ℝ => spatialProj4 (Φ_n n u x)) '' Set.uIcc 0 τ :=
        ⟨τ, Set.right_mem_uIcc, rfl⟩
      have hsub :=
        (isPreconnected_uIcc.image _ horb_cont.continuousOn).subset_connectedComponentIn
          h0_img hseg_sub
      rw [← connectedComponentIn_eq hx] at hsub
      exact hsub hτ_img
    -- Period effectiveness on `C_n n` via `V_orb = connectedComponentIn (C.W_col ∩ E_n n) q_base`
    refine stationaryPeriodicFlow_restrict (hCn_sub_Wn n) (hFlow_n n) hCn_maps ?_
    intro θ hθ
    let V_orb : Set Vec3 := connectedComponentIn (C.W_col ∩ E_n n) q_base
    have hVorb_open : IsOpen V_orb :=
      isOpen_connectedComponentIn_vec3 (C.W_col_open.inter (hEn_open n)) q_base
    have hqb_Vorb : q_base ∈ V_orb := mem_connectedComponentIn ⟨hq_base_col, hq_base_En n⟩
    have hVorb_conn : IsConnected V_orb := ⟨⟨q_base, hqb_Vorb⟩, isPreconnected_connectedComponentIn⟩
    have hVorb_sub_col : V_orb ⊆ C.W_col :=
      (connectedComponentIn_subset _ _).trans inter_subset_left
    have hVorb_sub_Cn : V_orb ⊆ C_n n :=
      hVorb_conn.isPreconnected.subset_connectedComponentIn hqb_Vorb
        ((connectedComponentIn_subset _ _).trans inter_subset_right)
    have hcolEn_maps : ∀ τ : ℝ, MapsTo (C.ΦZ_col τ)
        (stationaryCylinder4 (C.W_col ∩ E_n n))
        (stationaryCylinder4 (C.W_col ∩ E_n n)) := by
      intro τ x hx
      have hpres := S.periodic_flow_preserves_exterior C.W_col_sub C.effective_periodic_flow
        ⟨hx.1, hx.2.1⟩ τ
      refine ⟨hpres.1, hpres.2, ?_⟩
      have hX_eq := S.killingNorm_stationary_flow_eq C.W_col_open C.W_col_sub
        C.stationary_periodic_flow hx.1 τ
      have h1 := S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hpres.2) (C.ΦZ_col τ x 0)
      rw [spacetimePoint4_spatialProj4_e4] at h1
      have h2 := S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hx.2.1) (x 0)
      rw [spacetimePoint4_spatialProj4_e4] at h2
      dsimp only [X₃, X]
      rw [← h1, hX_eq, h2]; exact hx.2.2
    have hVorb_maps : ∀ τ : ℝ, MapsTo (C.ΦZ_col τ)
        (stationaryCylinder4 V_orb) (stationaryCylinder4 V_orb) := by
      intro τ x hx
      have hx_col : x ∈ stationaryCylinder4 C.W_col := hVorb_sub_col hx
      have horb_cont : Continuous (fun u : ℝ => spatialProj4 (C.ΦZ_col u x)) := by
        refine continuous_spatialProj4_e4.comp ?_
        exact Differentiable.continuous fun u =>
          (hasDerivAt_stationaryEffectivePeriodicFlow4 C.stationary_periodic_flow hx_col u).differentiableAt
      have hseg_sub :
          (fun u : ℝ => spatialProj4 (C.ΦZ_col u x)) '' Set.uIcc 0 τ ⊆ C.W_col ∩ E_n n := by
        rintro _ ⟨u, _, rfl⟩
        exact hcolEn_maps u (connectedComponentIn_subset (C.W_col ∩ E_n n) q_base hx)
      have h0_img : spatialProj4 x ∈
          (fun u : ℝ => spatialProj4 (C.ΦZ_col u x)) '' Set.uIcc 0 τ :=
        ⟨0, Set.left_mem_uIcc, by dsimp only; rw [C.stationary_periodic_flow.flow_zero x hx_col]⟩
      have hτ_img : spatialProj4 (C.ΦZ_col τ x) ∈
          (fun u : ℝ => spatialProj4 (C.ΦZ_col u x)) '' Set.uIcc 0 τ :=
        ⟨τ, Set.right_mem_uIcc, rfl⟩
      have hsub :=
        (isPreconnected_uIcc.image _ horb_cont.continuousOn).subset_connectedComponentIn
          h0_img hseg_sub
      rw [← connectedComponentIn_eq hx] at hsub
      exact hsub hτ_img
    obtain ⟨U_ov, hUov_open, hqb_Uov, _, hag_Uov⟩ := hZn_ag_base n
    let p_b : Vec4 := spacetimePoint4 0 q_base
    have hpb_Vorb : p_b ∈ stationaryCylinder4 V_orb := by
      change spatialProj4 p_b ∈ V_orb; dsimp [p_b]; rwa [spatialProj4_spacetimePoint4_e4]
    have hpb_Uov : p_b ∈ stationaryCylinder4 U_ov := by
      change spatialProj4 p_b ∈ U_ov; dsimp [p_b]; rwa [spatialProj4_spacetimePoint4_e4]
    have hev_pb : Z_n n =ᶠ[𝓝 p_b] C.Z_col := by
      filter_upwards [(isOpen_stationaryCylinder4_e4 hUov_open).mem_nhds hpb_Uov] with x hx
      exact hag_Uov x hx
    have hjet_v : Z_n n p_b = C.Z_col p_b := hev_pb.eq_of_nhds
    have hjet_c : ∀ a b : Fin 4,
        covDerivCovec4 S.g (Z_n n) p_b a b = covDerivCovec4 S.g C.Z_col p_b a b := by
      intro a b
      have hev_low : (fun y => covectorLower4 S.g (Z_n n) y b) =ᶠ[𝓝 p_b]
          fun y => covectorLower4 S.g C.Z_col y b :=
        hev_pb.mono fun y hy => by unfold covectorLower4; simp_rw [hy]
      have hlow_pt : ∀ σ : Fin 4,
          covectorLower4 S.g (Z_n n) p_b σ = covectorLower4 S.g C.Z_col p_b σ := fun σ => by
        unfold covectorLower4; simp_rw [hjet_v]
      have hp_eq : pderiv4 a (fun y => covectorLower4 S.g (Z_n n) y b) p_b =
          pderiv4 a (fun y => covectorLower4 S.g C.Z_col y b) p_b := by
        unfold pderiv4; rw [hev_low.fderiv_eq]
      unfold covDerivCovec4; simp_rw [hlow_pt, hp_eq]
    have hVorb_sub_Ω : stationaryCylinder4 V_orb ⊆ stationaryCylinder4 S.Ω₃ :=
      fun _ hx => C.W_col_sub (hVorb_sub_col hx)
    have hag_Vorb : ∀ x ∈ stationaryCylinder4 V_orb, Z_n n x = C.Z_col x :=
      killing_eq_on_connected_of_jet_eq_e4
        (isOpen_stationaryCylinder4_e4 hVorb_open)
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hVorb_sub_Ω)
        (fun x hx => S.horizon_data.vacuum.lorentzian x (hVorb_sub_Ω hx))
        (isConnected_stationaryCylinder4_e4 hVorb_conn).isPreconnected
        ((hFlow_n n).smooth_Z.mono fun _ hx => hCn_sub_Wn n (hVorb_sub_Cn hx))
        (fun x hx => (hFlow_n n).killing_Z x (hCn_sub_Wn n (hVorb_sub_Cn hx)))
        (C.stationary_periodic_flow.smooth_Z.mono fun _ hx => hVorb_sub_col hx)
        (fun x hx => C.stationary_periodic_flow.killing_Z x (hVorb_sub_col hx))
        hpb_Vorb hjet_v hjet_c
    obtain ⟨x_eff, hx_Vorb, hne_col⟩ :=
      effective_on_nonempty_open_subset_of_connected
        C.W_col_open C.W_col_connected hVorb_open ⟨q_base, hqb_Vorb⟩ hVorb_sub_col
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => C.W_col_sub hz)
        (fun z hz => S.horizon_data.vacuum.lorentzian z (C.W_col_sub hz))
        C.stationary_periodic_flow hθ
    have hΦ_eq : Φ_n n θ x_eff = C.ΦZ_col θ x_eff := by
      let a : ℝ := min 0 θ
      let b : ℝ := max 0 θ
      have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left 0 θ, le_max_left 0 θ⟩
      have hθ_ab : θ ∈ Icc a b := ⟨min_le_right 0 θ, le_max_right 0 θ⟩
      exact ode_unique_on_Icc_normed
        (isOpen_stationaryCylinder4_e4 (hCn_open n))
        (((hFlow_n n).smooth_Z.mono fun _ hx => hCn_sub_Wn n hx).of_le (by simp))
        h0_ab
        (fun u _ => hCn_maps u (hVorb_sub_Cn hx_Vorb))
        (fun u _ => hVorb_sub_Cn (hVorb_maps u hx_Vorb))
        (fun u _ => hasDerivAt_stationaryEffectivePeriodicFlow4 (hFlow_n n)
          (hCn_sub_Wn n (hVorb_sub_Cn hx_Vorb)) u)
        (fun u _ => by
          rw [hag_Vorb (C.ΦZ_col u x_eff) (hVorb_maps u hx_Vorb)]
          exact hasDerivAt_stationaryEffectivePeriodicFlow4 C.stationary_periodic_flow
            (hVorb_sub_col hx_Vorb) u)
        (by
          rw [(hFlow_n n).flow_zero x_eff (hCn_sub_Wn n (hVorb_sub_Cn hx_Vorb)),
            C.stationary_periodic_flow.flow_zero x_eff (hVorb_sub_col hx_Vorb)])
        θ hθ_ab
    refine ⟨x_eff, hVorb_sub_Cn hx_Vorb, ?_⟩
    rw [hΦ_eq]; exact hne_col
  -- Monotonicity & pairwise agreement via common refinement `k` with `δ_n k < min (δ_n i) (δ_n j)`
  have hCn_mono : ∀ {i k : ℕ}, δ_n k ≤ δ_n i → C_n i ⊆ C_n k := by
    intro i k hle
    exact (hCn_conn i).isPreconnected.subset_connectedComponentIn (hq_base_Cn i)
      ((hCn_sub_En i).trans fun q hq => ⟨hq.1, lt_of_le_of_lt hle hq.2⟩)
  have hZn_Φn_mono : ∀ {i k : ℕ}, δ_n k ≤ δ_n i →
      ∀ x ∈ stationaryCylinder4 (C_n i),
        Z_n i x = Z_n k x ∧ ∀ θ : ℝ, Φ_n i θ x = Φ_n k θ x := by
    intro i k hle
    have hsub : C_n i ⊆ C_n k := hCn_mono hle
    obtain ⟨U_i, hUi_open, hqb_Ui, _, hag_Ui⟩ := hZn_ag_base i
    obtain ⟨U_k, hUk_open, hqb_Uk, _, hag_Uk⟩ := hZn_ag_base k
    let p_b : Vec4 := spacetimePoint4 0 q_base
    have hpb_Ci : p_b ∈ stationaryCylinder4 (C_n i) := by
      change spatialProj4 p_b ∈ C_n i; dsimp [p_b]
      rw [spatialProj4_spacetimePoint4_e4]; exact hq_base_Cn i
    have hpb_Uik : p_b ∈ stationaryCylinder4 (U_i ∩ U_k) := by
      change spatialProj4 p_b ∈ U_i ∩ U_k; dsimp [p_b]; rw [spatialProj4_spacetimePoint4_e4]
      exact ⟨hqb_Ui, hqb_Uk⟩
    have hev_ik : Z_n i =ᶠ[𝓝 p_b] Z_n k := by
      filter_upwards [(isOpen_stationaryCylinder4_e4 (hUi_open.inter hUk_open)).mem_nhds
        hpb_Uik] with x hx
      rw [hag_Ui x hx.1, hag_Uk x hx.2]
    have hjet_v : Z_n i p_b = Z_n k p_b := hev_ik.eq_of_nhds
    have hjet_c : ∀ a b : Fin 4,
        covDerivCovec4 S.g (Z_n i) p_b a b = covDerivCovec4 S.g (Z_n k) p_b a b := by
      intro a b
      have hev_low : (fun y => covectorLower4 S.g (Z_n i) y b) =ᶠ[𝓝 p_b]
          fun y => covectorLower4 S.g (Z_n k) y b :=
        hev_ik.mono fun y hy => by unfold covectorLower4; simp_rw [hy]
      have hlow_pt : ∀ σ : Fin 4,
          covectorLower4 S.g (Z_n i) p_b σ = covectorLower4 S.g (Z_n k) p_b σ := fun σ => by
        unfold covectorLower4; simp_rw [hjet_v]
      have hp_eq : pderiv4 a (fun y => covectorLower4 S.g (Z_n i) y b) p_b =
          pderiv4 a (fun y => covectorLower4 S.g (Z_n k) y b) p_b := by
        unfold pderiv4; rw [hev_low.fderiv_eq]
      unfold covDerivCovec4; simp_rw [hlow_pt, hp_eq]
    have hCi_sub_Ω : stationaryCylinder4 (C_n i) ⊆ stationaryCylinder4 S.Ω₃ :=
      fun _ hx => S.Q_sub_Ω₃ (hWn_sub_Q i (hCn_sub_Wn i hx))
    have hag_Z : ∀ x ∈ stationaryCylinder4 (C_n i), Z_n i x = Z_n k x :=
      killing_eq_on_connected_of_jet_eq_e4
        (isOpen_stationaryCylinder4_e4 (hCn_open i))
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hCi_sub_Ω)
        (fun x hx => S.horizon_data.vacuum.lorentzian x (hCi_sub_Ω hx))
        (isConnected_stationaryCylinder4_e4 (hCn_conn i)).isPreconnected
        (hFlow_Cn i).smooth_Z (hFlow_Cn i).killing_Z
        ((hFlow_Cn k).smooth_Z.mono fun _ hx => hsub hx)
        (fun x hx => (hFlow_Cn k).killing_Z x (hsub hx))
        hpb_Ci hjet_v hjet_c
    have hag_Φ := stationary_periodic_flow_eq_of_subset (hCn_open k) hsub (hFlow_Cn i) (hFlow_Cn k) hag_Z
    exact fun x hx => ⟨hag_Z x hx, hag_Φ x hx⟩
  have hex_smaller : ∀ η > 0, ∃ k : ℕ, δ_n k < η := by
    intro η hη
    obtain ⟨k, hk⟩ := exists_nat_gt ((X_H / 2) / η)
    refine ⟨k, lt_trans (hδ_n k).2 ?_⟩
    have hk_pos : 0 < (k : ℝ) + 1 := Nat.cast_add_one_pos k
    have hgt : (X_H / 2) / η < (k : ℝ) + 1 := lt_trans hk (by linarith)
    rw [div_lt_iff₀ hη] at hgt
    rw [div_lt_iff₀ hk_pos, mul_comm]
    exact hgt
  -- Show `(⋃ n : ℕ, C_n n) = E₃` by clopenness in connected `E₃`
  have hiUnion_eq_E₃ : (⋃ n : ℕ, C_n n) = E₃ := by
    let U_all : Set Vec3 := ⋃ n : ℕ, C_n n
    have hU_sub : U_all ⊆ E₃ := iUnion_subset hCn_sub_E₃
    have hU_open : IsOpen U_all := isOpen_iUnion hCn_open
    have hU_comp_open : IsOpen (E₃ \ U_all) := by
      rw [Metric.isOpen_iff]
      rintro q ⟨hq_E₃, hq_not⟩
      have hXq_pos : 0 < X₃ q := hq_E₃.2
      obtain ⟨m, hm⟩ := hex_smaller (X₃ q / 2) (half_pos hXq_pos)
      have hq_Em : q ∈ E_n m := ⟨hq_E₃.1, lt_trans hm (half_lt_self hXq_pos)⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hEn_open m) q hq_Em
      refine ⟨r, hr, fun q' hq'_ball => ⟨⟨(hball hq'_ball).1,
        lt_trans (hδ_n m).1 (hball hq'_ball).2⟩, ?_⟩⟩
      intro hq'_U
      rcases Set.mem_iUnion.mp hq'_U with ⟨j, hq'_Cj⟩
      obtain ⟨k, hk⟩ := hex_smaller (min (δ_n m) (δ_n j)) (lt_min (hδ_n m).1 (hδ_n j).1)
      have hball_Ek : Metric.ball q r ⊆ E_n k :=
        hball.trans fun z hz => ⟨hz.1, lt_trans (lt_of_lt_of_le hk (min_le_left _ _)) hz.2⟩
      have hq'_Ck : q' ∈ C_n k :=
        hCn_mono (lt_of_lt_of_le hk (min_le_right _ _)).le hq'_Cj
      have hsub :=
        (convex_ball q r).isPreconnected.subset_connectedComponentIn hq'_ball hball_Ek
      rw [← connectedComponentIn_eq hq'_Ck] at hsub
      exact hq_not (Set.mem_iUnion.mpr ⟨k, hsub (Metric.mem_ball_self hr)⟩)
    by_contra hne
    have hdiff_ne : (E₃ \ U_all).Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h0
      exact hne (Subset.antisymm hU_sub h0)
    have hinter := hE₃_conn.isPreconnected U_all (E₃ \ U_all) hU_open hU_comp_open
      (fun q hq => by by_cases h : q ∈ U_all; exact Or.inl h; exact Or.inr ⟨hq, h⟩)
      ⟨q_base, hq_base_E₃, Set.mem_iUnion.mpr ⟨0, hq_base_Cn 0⟩⟩
      ⟨hdiff_ne.some, hdiff_ne.some_mem.1, hdiff_ne.some_mem⟩
    rcases hinter with ⟨z, _, hzU, _, hznot⟩
    exact hznot hzU
  -- Glue `(C_n n, Z_n n, Φ_n n)` across `n : ℕ` onto `stationaryCylinder4 E₃ = S.openErgoregion`
  have hag_ij : ∀ i j : ℕ, ∀ x ∈ stationaryCylinder4 (C_n i ∩ C_n j),
      Z_n i x = Z_n j x ∧ ∀ θ : ℝ, Φ_n i θ x = Φ_n j θ x := by
    intro i j x hx
    obtain ⟨k, hk⟩ := hex_smaller (min (δ_n i) (δ_n j)) (lt_min (hδ_n i).1 (hδ_n j).1)
    have hik := hZn_Φn_mono (lt_of_lt_of_le hk (min_le_left _ _)).le x hx.1
    have hjk := hZn_Φn_mono (lt_of_lt_of_le hk (min_le_right _ _)).le x hx.2
    exact ⟨hik.1.trans hjk.1.symm, fun θ => (hik.2 θ).trans (hjk.2 θ).symm⟩
  obtain ⟨Z_E, Φ_E, hFlow_E_raw, hag_E_n⟩ :=
    stationary_periodic_flow_iUnion hCn_open hFlow_Cn
      (fun i j x hx => (hag_ij i j x hx).1)
      (fun i j x hx => (hag_ij i j x hx).2)
  rw [hiUnion_eq_E₃] at hFlow_E_raw
  -- Glue `(C.W_col, C.Z_col, C.ΦZ_col)` and `(E₃, Z_E, Φ_E)` on `C.W_col ∪ E₃`
  have hcol_E₃_cyl : stationaryCylinder4 (C.W_col ∩ E₃) =
      stationaryCylinder4 C.W_col ∩ S.openErgoregion := by
    rw [← hE₃_cyl]; rfl
  have hcol_E₃_conn : IsConnected (stationaryCylinder4 (C.W_col ∩ E₃)) := by
    rw [hcol_E₃_cyl]; exact C.collar_open_ergoregion_connected
  obtain ⟨U_0, hU0_open, hqb_U0, hU0_sub, hag_U0⟩ := hZn_ag_base 0
  let p_b : Vec4 := spacetimePoint4 0 q_base
  have hpb_colE₃ : p_b ∈ stationaryCylinder4 (C.W_col ∩ E₃) := by
    change spatialProj4 p_b ∈ C.W_col ∩ E₃; dsimp [p_b]; rw [spatialProj4_spacetimePoint4_e4]
    exact ⟨hq_base_col, hq_base_E₃⟩
  have hpb_U0 : p_b ∈ stationaryCylinder4 U_0 := by
    change spatialProj4 p_b ∈ U_0; dsimp [p_b]; rwa [spatialProj4_spacetimePoint4_e4]
  have hev_colE : C.Z_col =ᶠ[𝓝 p_b] Z_E := by
    filter_upwards [(isOpen_stationaryCylinder4_e4 hU0_open).mem_nhds hpb_U0] with x hx
    rw [← hag_U0 x hx, (hag_E_n 0 x (hU0_sub hx).1).1]
  have hjet_vE : C.Z_col p_b = Z_E p_b := hev_colE.eq_of_nhds
  have hjet_cE : ∀ a b : Fin 4,
      covDerivCovec4 S.g C.Z_col p_b a b = covDerivCovec4 S.g Z_E p_b a b := by
    intro a b
    have hev_low : (fun y => covectorLower4 S.g C.Z_col y b) =ᶠ[𝓝 p_b]
        fun y => covectorLower4 S.g Z_E y b :=
      hev_colE.mono fun y hy => by unfold covectorLower4; simp_rw [hy]
    have hlow_pt : ∀ σ : Fin 4,
        covectorLower4 S.g C.Z_col p_b σ = covectorLower4 S.g Z_E p_b σ := fun σ => by
      unfold covectorLower4; simp_rw [hjet_vE]
    have hp_eq : pderiv4 a (fun y => covectorLower4 S.g C.Z_col y b) p_b =
        pderiv4 a (fun y => covectorLower4 S.g Z_E y b) p_b := by
      unfold pderiv4; rw [hev_low.fderiv_eq]
    unfold covDerivCovec4; simp_rw [hlow_pt, hp_eq]
  have hcolE₃_sub_Ω : stationaryCylinder4 (C.W_col ∩ E₃) ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => C.W_col_sub hx.1
  have hag_col_E₃ : ∀ x ∈ stationaryCylinder4 (C.W_col ∩ E₃), C.Z_col x = Z_E x :=
    killing_eq_on_connected_of_jet_eq_e4
      (isOpen_stationaryCylinder4_e4 (C.W_col_open.inter hE₃_open))
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hcolE₃_sub_Ω)
      (fun x hx => S.horizon_data.vacuum.lorentzian x (hcolE₃_sub_Ω hx))
      hcol_E₃_conn.isPreconnected
      (C.stationary_periodic_flow.smooth_Z.mono fun _ hx => hx.1)
      (fun x hx => C.stationary_periodic_flow.killing_Z x hx.1)
      (hFlow_E_raw.smooth_Z.mono fun _ hx => hx.2)
      (fun x hx => hFlow_E_raw.killing_Z x hx.2)
      hpb_colE₃ hjet_vE hjet_cE
  obtain ⟨Z₃, Φ₃, hFlow₃, hag₃_col, hag₃_E₃⟩ :=
    periodic_killing_flow_union_e4 C.W_col_open hE₃_open
      C.stationary_periodic_flow hFlow_E_raw hag_col_E₃
  refine ⟨q_base, Z₃, Φ₃, ⟨hq_base_col, hq_base_E₃⟩, hE₃_open, hE₃_conn, hE₃_cyl,
    hFlow₃, hag₃_col,
    fun θ x hx => by
      rw [← hE₃_cyl] at hx ⊢
      rw [(hag₃_E₃ x hx).2 θ]
      exact hFlow_E_raw.flow_maps θ hx,
    ?_⟩
  intro x hx_open
  rw [← hE₃_cyl] at hx_open
  have hq_E₃ : spatialProj4 x ∈ E₃ := hx_open
  rw [← hiUnion_eq_E₃] at hq_E₃
  rcases Set.mem_iUnion.mp hq_E₃ with ⟨n, hq_Cn⟩
  have hx_Cn : x ∈ stationaryCylinder4 (C_n n) := hq_Cn
  have hx_Wn : x ∈ stationaryCylinder4 (W_n n) := hCn_sub_Wn n hx_Cn
  obtain ⟨_, _, _, horb_eq⟩ :=
    S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow
      (hWn_open n) (hWn_sub_Q n) (hFlow_n n) hx_Wn 0
  rw [(hFlow_n n).flow_zero x hx_Wn] at horb_eq
  have horb_pos_n : 0 < orbitAreaInvariant4 stationaryVec4 (Z_n n) S.g x := by
    rw [← horb_eq]; exact (hPos_n n (spatialProj4 x) (hCn_sub_Wn n hq_Cn)).2
  have hZ_eq : Z₃ x = Z_n n x :=
    (hag₃_E₃ x hx_open).1.trans (hag_E_n n x hx_Cn).1
  unfold orbitAreaInvariant4 killingNorm4 at horb_pos_n ⊢
  rwa [hZ_eq]

/-- Constructs an open `C.ΦZ_col`-invariant subcollar `W_hor ⊆ W_sub` around `S.horizonSection3`
such that both `W_hor` and its exterior half `W_hor ∩ S.Q` are connected. -/
lemma exists_invariant_connected_horizon_collar
    (C : CalibratedHawkingCollar4 S)
    {W_sub : Set Vec3} (hW_sub_open : IsOpen W_sub) (hW_sub_col : W_sub ⊆ C.W_col)
    (hH_sub : S.horizonSection3 ⊆ W_sub)
    (hW_sub_inv : ∀ θ : ℝ, MapsTo (C.ΦZ_col θ)
      (stationaryCylinder4 W_sub) (stationaryCylinder4 W_sub)) :
    ∃ W_hor : Set Vec3,
      IsOpen W_hor ∧
      IsConnected W_hor ∧
      IsConnected (W_hor ∩ S.Q) ∧
      S.horizonSection3 ⊆ W_hor ∧
      W_hor ⊆ W_sub ∧
      (∀ θ : ℝ, MapsTo (C.ΦZ_col θ)
        (stationaryCylinder4 W_hor) (stationaryCylinder4 W_hor)) := by
  let δ₀ : ℝ := (1 - S.r_in) / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (sub_pos.mpr S.r_in_lt_one)
  have h1m_gt_rin : S.r_in < 1 - δ₀ := by dsimp only [δ₀]; linarith [S.r_in_lt_one]
  let K_u : Set Vec3 := {u : Vec3 | 1 - δ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + δ₀}
  have hKu_cpt : IsCompact K_u := isCompact_closedShell3_e3 (1 - δ₀) (1 + δ₀)
  have hKu_sub : K_u ⊆ exteriorBall3 S.r_in :=
    fun _ hu => lt_of_lt_of_le h1m_gt_rin hu.1
  let K_ann : Set Vec3 := S.Ψ₃ '' K_u
  have hKann_cpt : IsCompact K_ann :=
    hKu_cpt.image_of_continuousOn (S.Ψ₃_smooth.continuousOn.mono hKu_sub)
  let K_bad : Set Vec3 := K_ann ∩ W_subᶜ
  have hKbad_cpt : IsCompact K_bad := hKann_cpt.inter_right hW_sub_open.isClosed_compl
  let d_fn : Vec3 → ℝ := fun q => |‖S.Ψ₃_inv q‖ - 1|
  have hd_cont : ContinuousOn d_fn S.Ω₃ :=
    continuous_abs.comp_continuousOn
      ((continuous_norm.comp_continuousOn S.Ψ₃_inv_smooth.continuousOn).sub continuousOn_const)
  have hKann_sub_Ω : K_ann ⊆ S.Ω₃ := by
    rintro _ ⟨u, hu, rfl⟩; exact S.Ψ₃_maps_ambient (hKu_sub hu)
  have hex_δh : ∃ δ_h : ℝ, 0 < δ_h ∧ δ_h ≤ δ₀ ∧
      {q ∈ S.Ω₃ | 1 - δ_h < ‖S.Ψ₃_inv q‖ ∧ ‖S.Ψ₃_inv q‖ < 1 + δ_h} ⊆ W_sub := by
    by_cases hne : K_bad.Nonempty
    · obtain ⟨q_m, hq_m, hmin⟩ := hKbad_cpt.exists_isMinOn hne
        (hd_cont.mono fun q hq => hKann_sub_Ω hq.1)
      have hpos_m : 0 < d_fn q_m := by
        refine abs_pos.mpr fun h0 => hq_m.2 (hH_sub ?_)
        exact (S.mem_horizonSection3_iff q_m).mpr ⟨hKann_sub_Ω hq_m.1, sub_eq_zero.mp h0⟩
      let δ_h : ℝ := min δ₀ (d_fn q_m / 2)
      refine ⟨δ_h, lt_min hδ₀_pos (half_pos hpos_m), min_le_left _ _, ?_⟩
      rintro q ⟨hq_Ω, hgt, hlt⟩
      by_contra hnot
      have hδh_le0 : δ_h ≤ δ₀ := min_le_left _ _
      have hu_Ku : S.Ψ₃_inv q ∈ K_u := ⟨by linarith, by linarith⟩
      have hq_Kann : q ∈ K_ann := ⟨S.Ψ₃_inv q, hu_Ku, S.Ψ₃_right_inv q hq_Ω⟩
      have hle_m : d_fn q_m ≤ d_fn q := hmin ⟨hq_Kann, hnot⟩
      have hd_lt : d_fn q < δ_h := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hδh_le2 : δ_h ≤ d_fn q_m / 2 := min_le_right _ _
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨δ₀, hδ₀_pos, le_rfl, ?_⟩
      rintro q ⟨hq_Ω, hgt, hlt⟩
      by_contra hnot
      have hu_Ku : S.Ψ₃_inv q ∈ K_u := ⟨hgt.le, hlt.le⟩
      have hmem : q ∈ K_bad := ⟨⟨S.Ψ₃_inv q, hu_Ku, S.Ψ₃_right_inv q hq_Ω⟩, hnot⟩
      rw [hne] at hmem; exact hmem
  obtain ⟨δ_h, hδh_pos, hδh_le, hshell_sub⟩ := hex_δh
  let W_sh : Set Vec3 := {q ∈ S.Ω₃ | 1 - δ_h < ‖S.Ψ₃_inv q‖ ∧ ‖S.Ψ₃_inv q‖ < 1 + δ_h}
  have hWsh_open : IsOpen W_sh := by
    have hnorm_c : ContinuousOn (fun q : Vec3 => ‖S.Ψ₃_inv q‖) S.Ω₃ :=
      continuous_norm.comp_continuousOn S.Ψ₃_inv_smooth.continuousOn
    exact hnorm_c.isOpen_inter_preimage S.isOpen_Ω₃ isOpen_Ioo
  have h1m_pos : 0 < 1 - δ_h := lt_of_lt_of_le (lt_trans S.r_in_pos h1m_gt_rin) (by linarith)
  let rayMap : ℝ × Vec3 → Vec3 := fun p => S.Ψ₃ (p.1 • p.2)
  have hray_cont : ∀ {a b : ℝ}, S.r_in < a →
      ContinuousOn rayMap (Ioo a b ×ˢ unitSphere2) := by
    intro a b ha
    refine S.Ψ₃_smooth.continuousOn.comp (continuous_fst.smul continuous_snd).continuousOn ?_
    rintro ⟨ρ, u⟩ ⟨hρ, hu⟩
    change S.r_in < ‖ρ • u‖
    have hu1 : ‖u‖ = 1 := hu
    have hρ_pos : 0 < ρ := lt_trans (lt_trans S.r_in_pos ha) hρ.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hu1, mul_one]
    exact lt_trans ha hρ.1
  have hWsh_img : W_sh = rayMap '' (Ioo (1 - δ_h) (1 + δ_h) ×ˢ unitSphere2) := by
    ext q; constructor
    · rintro ⟨hq_Ω, hgt, hlt⟩
      let u := S.Ψ₃_inv q
      let ρ := ‖u‖
      have hρ_pos : 0 < ρ := lt_trans h1m_pos hgt
      let w : Vec3 := (1 / ρ) • u
      have hw_S2 : w ∈ unitSphere2 := by
        change ‖(1 / ρ) • u‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hρ_pos)]
        exact one_div_mul_cancel hρ_pos.ne'
      refine ⟨(ρ, w), ⟨⟨hgt, hlt⟩, hw_S2⟩, ?_⟩
      change S.Ψ₃ (ρ • ((1 / ρ) • u)) = q
      rw [smul_smul, mul_one_div_cancel hρ_pos.ne', one_smul]
      exact S.Ψ₃_right_inv q hq_Ω
    · rintro ⟨⟨ρ, w⟩, ⟨hρ, hw⟩, rfl⟩
      have hw1 : ‖w‖ = 1 := hw
      have hρ_pos : 0 < ρ := lt_trans h1m_pos hρ.1
      have hnorm : ‖ρ • w‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hw1, mul_one]
      have hin : ρ • w ∈ exteriorBall3 S.r_in := by
        change S.r_in < ‖ρ • w‖; rw [hnorm]
        exact lt_trans (lt_of_lt_of_le h1m_gt_rin (by linarith)) hρ.1
      refine ⟨S.Ψ₃_maps_ambient hin, ?_⟩
      rw [S.Ψ₃_left_inv _ hin, hnorm]; exact hρ
  have hWsh_Q_img : W_sh ∩ S.Q = rayMap '' (Ioo (1 : ℝ) (1 + δ_h) ×ˢ unitSphere2) := by
    ext q; constructor
    · rintro ⟨⟨hq_Ω, _, hlt⟩, hq_Q⟩
      have hgt1 : (1 : ℝ) < ‖S.Ψ₃_inv q‖ := ((S.mem_Q_iff q).mp hq_Q).2
      let u := S.Ψ₃_inv q
      let ρ := ‖u‖
      have hρ_pos : 0 < ρ := lt_trans zero_lt_one hgt1
      let w : Vec3 := (1 / ρ) • u
      have hw_S2 : w ∈ unitSphere2 := by
        change ‖(1 / ρ) • u‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hρ_pos)]
        exact one_div_mul_cancel hρ_pos.ne'
      refine ⟨(ρ, w), ⟨⟨hgt1, hlt⟩, hw_S2⟩, ?_⟩
      change S.Ψ₃ (ρ • ((1 / ρ) • u)) = q
      rw [smul_smul, mul_one_div_cancel hρ_pos.ne', one_smul]
      exact S.Ψ₃_right_inv q hq_Ω
    · rintro ⟨⟨ρ, w⟩, ⟨hρ, hw⟩, rfl⟩
      have hw1 : ‖w‖ = 1 := hw
      have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ.1
      have hnorm : ‖ρ • w‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hw1, mul_one]
      have hin : ρ • w ∈ exteriorBall3 S.r_in := by
        change S.r_in < ‖ρ • w‖; rw [hnorm]; exact lt_trans S.r_in_lt_one hρ.1
      have hΩ : S.Ψ₃ (ρ • w) ∈ S.Ω₃ := S.Ψ₃_maps_ambient hin
      refine ⟨⟨hΩ, ?_⟩, (S.mem_Q_iff _).mpr ⟨hΩ, ?_⟩⟩
      · rw [S.Ψ₃_left_inv _ hin, hnorm]; exact ⟨by linarith [hρ.1], hρ.2⟩
      · rw [S.Ψ₃_left_inv _ hin, hnorm]; exact hρ.1
  have hWsh_conn : IsConnected W_sh := by
    rw [hWsh_img]
    exact ((isConnected_Ioo (by linarith : 1 - δ_h < 1 + δ_h)).prod
      isConnected_unitSphere2_ci).image _
      (hray_cont (lt_of_lt_of_le h1m_gt_rin (by linarith)))
  have hWsh_Q_conn : IsConnected (W_sh ∩ S.Q) := by
    rw [hWsh_Q_img]
    exact ((isConnected_Ioo (by linarith : (1 : ℝ) < 1 + δ_h)).prod
      isConnected_unitSphere2_ci).image _ (hray_cont S.r_in_lt_one)
  -- Sweep `W_sh` by `C.ΦZ_col` inside `W_sub`
  let actMap : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (C.ΦZ_col θ (spacetimePoint4 0 q))
  have hact_sp : ∀ (θ : ℝ) {x : Vec4}, x ∈ stationaryCylinder4 C.W_col →
      spatialProj4 (C.ΦZ_col θ x) = actMap θ (spatialProj4 x) := by
    intro θ x hx
    have hx_eq : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      rw [stationaryFlow4_spacetimePoint4_e4, zero_add, spacetimePoint4_spatialProj4_e4]
    have hx0_col : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 C.W_col := by
      change spatialProj4 (spacetimePoint4 0 (spatialProj4 x)) ∈ C.W_col
      rw [spatialProj4_spacetimePoint4_e4]; exact hx
    conv_lhs => rw [hx_eq]
    rw [C.stationary_periodic_flow.flow_stationary θ (x 0) _ hx0_col,
        spatialProj4_stationaryFlow4_e4]
  have hact_cont : ContinuousOn (fun p : ℝ × Vec3 => actMap p.1 p.2)
      (Set.univ ×ˢ C.W_col) := by
    refine continuous_spatialProj4_e4.comp_continuousOn
      (C.stationary_periodic_flow.smooth_flow.continuousOn.comp
        (continuous_fst.prodMk
          (continuous_spacetimePoint4_e4.comp
            (continuous_const.prodMk continuous_snd))).continuousOn ?_)
    rintro ⟨θ, q⟩ ⟨_, hq⟩
    refine ⟨trivial, ?_⟩
    change spatialProj4 (spacetimePoint4 0 q) ∈ C.W_col
    rwa [spatialProj4_spacetimePoint4_e4]
  let W_hor : Set Vec3 := ⋃ θ : ℝ, {q ∈ W_sub | actMap (-θ) q ∈ W_sh}
  have hWhor_open : IsOpen W_hor := by
    refine isOpen_iUnion fun θ => ?_
    have hc : ContinuousOn (actMap (-θ)) W_sub :=
      (hact_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun q hq => ⟨trivial, hW_sub_col hq⟩)
    exact hc.isOpen_inter_preimage hW_sub_open hWsh_open
  have hWhor_sub : W_hor ⊆ W_sub := iUnion_subset fun _ _ hq => hq.1
  have hH_Whor : S.horizonSection3 ⊆ W_hor := by
    intro q hq
    refine Set.mem_iUnion.mpr ⟨0, hH_sub hq, ?_⟩
    dsimp only [actMap]; rw [neg_zero]
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 C.W_col := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ C.W_col
      rw [spatialProj4_spacetimePoint4_e4]; exact hW_sub_col (hH_sub hq)
    rw [C.stationary_periodic_flow.flow_zero _ hx0, spatialProj4_spacetimePoint4_e4]
    obtain ⟨hq_Ω, hnorm1⟩ := (S.mem_horizonSection3_iff q).mp hq
    exact ⟨hq_Ω, by rw [hnorm1]; linarith, by rw [hnorm1]; linarith⟩
  have hWhor_inv : ∀ α : ℝ, MapsTo (C.ΦZ_col α)
      (stationaryCylinder4 W_hor) (stationaryCylinder4 W_hor) := by
    intro α x hx
    rcases Set.mem_iUnion.mp hx with ⟨θ, hx_sub, hact_sh⟩
    have hx_col : x ∈ stationaryCylinder4 C.W_col := hW_sub_col hx_sub
    refine Set.mem_iUnion.mpr ⟨θ + α, hW_sub_inv α hx_sub, ?_⟩
    have hα_col : C.ΦZ_col α x ∈ stationaryCylinder4 C.W_col :=
      C.stationary_periodic_flow.flow_maps α hx_col
    rw [← hact_sp (-(θ + α)) hα_col,
        ← C.stationary_periodic_flow.flow_add (-(θ + α)) α x hx_col,
        show -(θ + α) + α = -θ by ring,
        hact_sp (-θ) hx_col]
    exact hact_sh
  have hWhor_img : W_hor = (fun p : ℝ × Vec3 => actMap p.1 p.2) '' (Set.univ ×ˢ W_sh) := by
    ext q; constructor
    · intro hq
      rcases Set.mem_iUnion.mp hq with ⟨θ, hq_sub, hy_sh⟩
      refine ⟨(θ, actMap (-θ) q), ⟨trivial, hy_sh⟩, ?_⟩
      have hx0_col : spacetimePoint4 0 q ∈ stationaryCylinder4 C.W_col := by
        change spatialProj4 (spacetimePoint4 0 q) ∈ C.W_col
        rw [spatialProj4_spacetimePoint4_e4]; exact hW_sub_col hq_sub
      have hm_col : C.ΦZ_col (-θ) (spacetimePoint4 0 q) ∈ stationaryCylinder4 C.W_col :=
        C.stationary_periodic_flow.flow_maps (-θ) hx0_col
      dsimp only
      rw [← hact_sp θ hm_col,
          ← C.stationary_periodic_flow.flow_add θ (-θ) _ hx0_col,
          add_neg_cancel, C.stationary_periodic_flow.flow_zero _ hx0_col,
          spatialProj4_spacetimePoint4_e4]
    · rintro ⟨⟨θ, y⟩, ⟨_, hy_sh⟩, rfl⟩
      have hy_sub : y ∈ W_sub := hshell_sub hy_sh
      have hy0_sub : spacetimePoint4 0 y ∈ stationaryCylinder4 W_sub := by
        change spatialProj4 (spacetimePoint4 0 y) ∈ W_sub
        rwa [spatialProj4_spacetimePoint4_e4]
      have hy0_col : spacetimePoint4 0 y ∈ stationaryCylinder4 C.W_col := hW_sub_col hy0_sub
      have hθ_sub : actMap θ y ∈ W_sub := hW_sub_inv θ hy0_sub
      have hθ_col : C.ΦZ_col θ (spacetimePoint4 0 y) ∈ stationaryCylinder4 C.W_col :=
        C.stationary_periodic_flow.flow_maps θ hy0_col
      refine Set.mem_iUnion.mpr ⟨θ, hθ_sub, ?_⟩
      dsimp only [actMap] at hact_sp ⊢
      rw [← hact_sp (-θ) hθ_col,
          ← C.stationary_periodic_flow.flow_add (-θ) θ _ hy0_col,
          neg_add_cancel, C.stationary_periodic_flow.flow_zero _ hy0_col,
          spatialProj4_spacetimePoint4_e4]
      exact hy_sh
  have hWhor_Q_img : W_hor ∩ S.Q =
      (fun p : ℝ × Vec3 => actMap p.1 p.2) '' (Set.univ ×ˢ (W_sh ∩ S.Q)) := by
    ext q; constructor
    · rintro ⟨hq_hor, hq_Q⟩
      rw [hWhor_img] at hq_hor
      rcases hq_hor with ⟨⟨θ, y⟩, ⟨_, hy_sh⟩, hEq⟩
      refine ⟨(θ, y), ⟨trivial, hy_sh, ?_⟩, hEq⟩
      have hy0_col : spacetimePoint4 0 y ∈ stationaryCylinder4 C.W_col := by
        change spatialProj4 (spacetimePoint4 0 y) ∈ C.W_col
        rw [spatialProj4_spacetimePoint4_e4]; exact hW_sub_col (hshell_sub hy_sh)
      have hθ_col : C.ΦZ_col θ (spacetimePoint4 0 y) ∈ stationaryCylinder4 C.W_col :=
        C.stationary_periodic_flow.flow_maps θ hy0_col
      have hθ_E : C.ΦZ_col θ (spacetimePoint4 0 y) ∈ S.exteriorDomain := by
        change actMap θ y ∈ S.Q
        have hEq' : actMap θ y = q := hEq
        rwa [hEq']
      have hback := S.periodic_flow_preserves_exterior C.W_col_sub C.effective_periodic_flow
        ⟨hθ_col, hθ_E⟩ (-θ)
      rw [← C.stationary_periodic_flow.flow_add (-θ) θ _ hy0_col,
          neg_add_cancel, C.stationary_periodic_flow.flow_zero _ hy0_col] at hback
      have hy_E : spacetimePoint4 0 y ∈ S.exteriorDomain := hback.2
      change spatialProj4 (spacetimePoint4 0 y) ∈ S.Q at hy_E
      rwa [spatialProj4_spacetimePoint4_e4] at hy_E
    · rintro ⟨⟨θ, y⟩, ⟨_, hy_sh, hy_Q⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hWhor_img]; exact ⟨(θ, y), ⟨trivial, hy_sh⟩, rfl⟩
      · have hy0_col : spacetimePoint4 0 y ∈ stationaryCylinder4 C.W_col := by
          change spatialProj4 (spacetimePoint4 0 y) ∈ C.W_col
          rw [spatialProj4_spacetimePoint4_e4]; exact hW_sub_col (hshell_sub hy_sh)
        have hy0_E : spacetimePoint4 0 y ∈ S.exteriorDomain := by
          change spatialProj4 (spacetimePoint4 0 y) ∈ S.Q
          rwa [spatialProj4_spacetimePoint4_e4]
        exact (S.periodic_flow_preserves_exterior C.W_col_sub C.effective_periodic_flow
          ⟨hy0_col, hy0_E⟩ θ).2
  have hWhor_conn : IsConnected W_hor := by
    rw [hWhor_img]
    exact (isConnected_univ.prod hWsh_conn).image _
      (hact_cont.mono (Set.prod_mono Subset.rfl (hshell_sub.trans hW_sub_col)))
  have hWhor_Q_conn : IsConnected (W_hor ∩ S.Q) := by
    rw [hWhor_Q_img]
    exact (isConnected_univ.prod hWsh_Q_conn).image _
      (hact_cont.mono (Set.prod_mono Subset.rfl
        (inter_subset_left.trans (hshell_sub.trans hW_sub_col))))
  exact ⟨W_hor, hWhor_open, hWhor_conn, hWhor_Q_conn, hH_Whor, hWhor_sub, hWhor_inv⟩

/-- Transfers `IsDegenerateKillingHorizon4` from `C` to any open cylinder `stationaryCylinder4 W_tot`
(`W_tot ⊆ S.Ω₃`) carrying a Killing field `Z` that agrees with `C.Z_col` on an open subcollar
`W_hor ⊆ W_tot ∩ C.W_col` around `S.horizonSection3`. -/
lemma degenerateKillingHorizon_of_agree_on_collar
    (C : CalibratedHawkingCollar4 S)
    {W_tot W_hor : Set Vec3}
    (hW_tot_open : IsOpen W_tot) (hW_tot_sub : W_tot ⊆ S.Ω₃)
    (hW_hor_open : IsOpen W_hor) (hH_hor : S.horizonSection3 ⊆ W_hor)
    (hW_hor_tot : W_hor ⊆ W_tot) (hW_hor_col : W_hor ⊆ C.W_col)
    {Z : VecField4}
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z (stationaryCylinder4 W_tot))
    (hZ_kill : IsKillingField4 Z S.g (stationaryCylinder4 W_tot))
    (hag_hor : ∀ x ∈ stationaryCylinder4 W_hor, Z x = C.Z_col x) :
    IsDegenerateKillingHorizon4 S.g
      (fun x => stationaryVec4 x - C.Ω_rot • Z x)
      (stationaryCylinder4 W_tot) S.horizonCylinder := by
  let U_tot : Set Vec4 := stationaryCylinder4 W_tot
  let U_hor : Set Vec4 := stationaryCylinder4 W_hor
  let K : VecField4 := fun x => stationaryVec4 x - C.Ω_rot • Z x
  let K_c : VecField4 := fun x => stationaryVec4 x - C.Ω_rot • C.Z_col x
  have hU_tot_open : IsOpen U_tot := isOpen_stationaryCylinder4_e4 hW_tot_open
  have hU_hor_open : IsOpen U_hor := isOpen_stationaryCylinder4_e4 hW_hor_open
  have hH_Uhor : S.horizonCylinder ⊆ U_hor := fun _ hx => hH_hor hx
  have hH_Utot : S.horizonCylinder ⊆ U_tot := fun _ hx => hW_hor_tot (hH_hor hx)
  have hUtot_sub_Ω : U_tot ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hW_tot_sub hx
  have hK_ev : ∀ x ∈ S.horizonCylinder, K =ᶠ[𝓝 x] K_c := by
    intro x hx
    filter_upwards [hU_hor_open.mem_nhds (hH_Uhor hx)] with y hy
    dsimp only [K, K_c]
    rw [hag_hor y hy]
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K U_tot :=
    contDiffOn_const.sub (hZ_sm.const_smul C.Ω_rot)
  have hK_kill : IsKillingField4 K S.g U_tot := by
    intro x hx μ ν
    have hT_k := S.horizon_data.killing_T x (hUtot_sub_Ω hx) μ ν
    have hZ_k := hZ_kill x hx μ ν
    have hZ_d : ∀ σ : Fin 4, DifferentiableAt ℝ (fun y => Z y σ) x := fun σ =>
      ((((EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ_sm).contDiffAt
        (hU_tot_open.mem_nhds hx)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hpK : ∀ (α σ : Fin 4), pderiv4 α (fun y => K y σ) x = -C.Ω_rot * pderiv4 α (fun y => Z y σ) x := by
      intro α σ
      unfold pderiv4
      have hhd_Z : HasFDerivAt (fun y => Z y σ) (fderiv ℝ (fun y => Z y σ) x) x :=
        (hZ_d σ).hasFDerivAt
      have hhd_K : HasFDerivAt (fun y => K y σ) (0 - C.Ω_rot • fderiv ℝ (fun y => Z y σ) x) x :=
        (hasFDerivAt_const (basisVec4 0 σ) x).sub (hhd_Z.const_smul C.Ω_rot)
      rw [hhd_K.fderiv]
      simp only [zero_sub, _root_.neg_apply, _root_.smul_apply, smul_eq_mul, neg_mul]
    unfold lieDerivMetric4 at hT_k hZ_k ⊢
    simp_rw [hpK]
    have hlin :
        (∑ ρ : Fin 4, K x ρ * pderiv4 ρ (fun y => S.g y μ ν) x) +
        (∑ ρ : Fin 4, S.g x ρ ν * (-C.Ω_rot * pderiv4 μ (fun y => Z y ρ) x)) +
        (∑ ρ : Fin 4, S.g x μ ρ * (-C.Ω_rot * pderiv4 ν (fun y => Z y ρ) x)) =
        ((∑ ρ : Fin 4, stationaryVec4 x ρ * pderiv4 ρ (fun y => S.g y μ ν) x) +
          (∑ ρ : Fin 4, S.g x ρ ν * pderiv4 μ (fun y => stationaryVec4 y ρ) x) +
          (∑ ρ : Fin 4, S.g x μ ρ * pderiv4 ν (fun y => stationaryVec4 y ρ) x)) -
        C.Ω_rot * ((∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => S.g y μ ν) x) +
          (∑ ρ : Fin 4, S.g x ρ ν * pderiv4 μ (fun y => Z y ρ) x) +
          (∑ ρ : Fin 4, S.g x μ ρ * pderiv4 ν (fun y => Z y ρ) x)) := by
      have hpT : ∀ (α ρ : Fin 4), pderiv4 α (fun y => stationaryVec4 y ρ) x = 0 := by
        intro α ρ; unfold pderiv4 stationaryVec4; rw [fderiv_const_apply]; rfl
      simp_rw [hpT, mul_zero, Finset.sum_const_zero, add_zero]
      dsimp only [K]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [hlin, hT_k, hZ_k]; ring
  refine
    { isOpen_domain := hU_tot_open
      subset_domain := hH_Utot
      nonempty_horizon := C.degenerate_killing_horizon.nonempty_horizon
      embedded_null_hypersurface := ?_
      smooth_K := hK_sm
      killing_K := hK_kill
      generator_nonvanishing := fun x hx => by
        change K x ≠ 0; rw [(hK_ev x hx).eq_of_nhds]
        exact C.degenerate_killing_horizon.generator_nonvanishing x hx
      null_on_horizon := fun x hx => by
        change killingNorm4 K S.g x = 0
        unfold killingNorm4; rw [(hK_ev x hx).eq_of_nhds]
        exact C.degenerate_killing_horizon.null_on_horizon x hx
      zero_surface_gravity := fun x hx μ => by
        change pderiv4 μ (killingNorm4 K S.g) x = 0
        have hev_kn : killingNorm4 K S.g =ᶠ[𝓝 x] killingNorm4 K_c S.g :=
          (hK_ev x hx).mono fun y hy => by unfold killingNorm4; rw [hy]
        unfold pderiv4; rw [hev_kn.fderiv_eq]
        exact C.degenerate_killing_horizon.zero_surface_gravity x hx μ
      affinely_geodesic := fun x hx => by
        change covDerivVec4 S.g K K x = 0
        have hp_eq : ∀ (μ σ : Fin 4),
            pderiv4 μ (fun y => K y σ) x = pderiv4 μ (fun y => K_c y σ) x := by
          intro μ σ
          have hev_σ : (fun y => K y σ) =ᶠ[𝓝 x] (fun y => K_c y σ) :=
            (hK_ev x hx).mono fun y hy => congr_arg (fun v : Vec4 => v σ) hy
          unfold pderiv4; rw [hev_σ.fderiv_eq]
        have hval_coord : ∀ ν : Fin 4, K x ν = K_c x ν :=
          fun ν => congr_arg (fun v : Vec4 => v ν) (hK_ev x hx).eq_of_nhds
        ext σ
        have h0 := congr_arg (fun v : Vec4 => v σ)
          (C.degenerate_killing_horizon.affinely_geodesic x hx)
        change covDerivVec4 S.g K K x σ = 0
        change covDerivVec4 S.g K_c K_c x σ = 0 at h0
        unfold covDerivVec4 covDerivAlongVec4 at h0 ⊢
        simp_rw [hval_coord, hp_eq]
        exact h0 }
  refine ⟨S.f_H, S.horizon_data.smooth_fH.mono hUtot_sub_Ω, ?_,
    S.horizon_data.fH_regular, S.horizon_data.fH_null, ?_⟩
  · ext x; constructor
    · intro hx
      refine ⟨hH_Utot hx, ?_⟩
      change x ∈ stationaryCylinder4 (S.Ψ₃ '' unitSphere2) at hx
      rw [S.horizon_data.horizon_def] at hx; exact hx.2
    · rintro ⟨hx_tot, hf0⟩
      change x ∈ stationaryCylinder4 (S.Ψ₃ '' unitSphere2)
      rw [S.horizon_data.horizon_def]
      exact ⟨hUtot_sub_Ω hx_tot, hf0⟩
  · intro x hx
    have hx_col : x ∈ stationaryCylinder4 C.W_col := hW_hor_col (hH_Uhor hx)
    have hx_Ω : x ∈ stationaryCylinder4 S.Ω₃ := C.W_col_sub hx_col
    have hlor : IsLorentzianMatrix4 (S.g x) := S.horizon_data.vacuum.lorentzian x hx_Ω
    let v_H : Vec4 := lorentzGrad4 S.g S.f_H x
    have hv_null : quadForm4 (S.g x) v_H = 0 := by
      dsimp only [v_H]; rw [quadForm4_lorentzGrad4_self hlor]
      exact S.horizon_data.fH_null x hx
    have hv_ne : v_H ≠ 0 := by
      obtain ⟨μ, hμ⟩ := S.horizon_data.fH_regular x hx
      intro hv0; apply hμ
      have hpair := bilinForm4_lorentzGrad4_eq_dirDeriv4 (ϑ := S.f_H) (v := basisVec4 μ) hlor
      change bilinForm4 (S.g x) v_H (basisVec4 μ) = dirDeriv4 S.f_H x (basisVec4 μ) at hpair
      rw [hv0] at hpair
      have h0 : bilinForm4 (S.g x) 0 (basisVec4 μ) = 0 := by
        unfold bilinForm4; simp only [PiLp.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]
      have hd : dirDeriv4 S.f_H x (basisVec4 μ) = pderiv4 μ S.f_H x := by
        unfold dirDeriv4
        simp only [basisVec4_coord_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [h0, hd] at hpair; exact hpair.symm
    have hKc_ne : K_c x ≠ 0 := C.degenerate_killing_horizon.generator_nonvanishing x hx
    have hKc_null : quadForm4 (S.g x) (K_c x) = 0 :=
      C.degenerate_killing_horizon.null_on_horizon x hx
    have hfH_diff : DifferentiableAt ℝ S.f_H x :=
      ((S.horizon_data.smooth_fH.contDiffAt
        (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx_Ω)).of_le (by norm_num)).differentiableAt
        one_ne_zero
    have hT_fH : dirDeriv4 S.f_H x (stationaryVec4 x) = 0 := by
      have hγ : HasDerivAt (fun s : ℝ => stationaryFlow4 s x) (stationaryVec4 x) 0 := by
        rw [vec4_hasDerivAt_iff_coords]
        intro σ; exact S.horizon_data.flow_generator x hx_Ω σ
      have hat : HasFDerivAt S.f_H (fderiv ℝ S.f_H x) (stationaryFlow4 0 x) := by
        rw [S.horizon_data.flow_zero x hx_Ω]; exact hfH_diff.hasFDerivAt
      have hc := hat.comp_hasDerivAt (0 : ℝ) hγ
      have hconst : (S.f_H ∘ fun s : ℝ => stationaryFlow4 s x) = fun _ => S.f_H x :=
        funext fun s => S.horizon_data.fH_stationary s x hx_Ω
      rw [hconst] at hc
      have h0 := hc.unique (hasDerivAt_const (0 : ℝ) (S.f_H x))
      rwa [fderiv_apply_eq_sum_pderiv4_qh hfH_diff] at h0
    have hZ_fH : dirDeriv4 S.f_H x (C.Z_col x) = 0 := by
      have hγ : HasDerivAt (fun θ : ℝ => C.ΦZ_col θ x) (C.Z_col x) 0 := by
        rw [vec4_hasDerivAt_iff_coords]
        intro σ; exact C.effective_periodic_flow.flow_generator x hx_col σ
      have hat : HasFDerivAt S.f_H (fderiv ℝ S.f_H x) (C.ΦZ_col 0 x) := by
        rw [C.effective_periodic_flow.flow_zero x hx_col]; exact hfH_diff.hasFDerivAt
      have hc := hat.comp_hasDerivAt (0 : ℝ) hγ
      have hconst : (S.f_H ∘ fun θ : ℝ => C.ΦZ_col θ x) = fun _ => (0 : ℝ) := by
        funext θ
        have hmem : C.ΦZ_col θ x ∈ stationaryCylinder4 (S.Ψ₃ '' unitSphere2) :=
          C.effective_periodic_flow.horizon_mapsTo θ hx
        rw [S.horizon_data.horizon_def] at hmem; exact hmem.2
      rw [hconst] at hc
      have h0 := hc.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      rwa [fderiv_apply_eq_sum_pderiv4_qh hfH_diff] at h0
    have horth : bilinForm4 (S.g x) v_H (K_c x) = 0 := by
      dsimp only [v_H, K_c]
      rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor]
      have hlin : (∑ μ : Fin 4, (stationaryVec4 x - C.Ω_rot • C.Z_col x) μ * pderiv4 μ S.f_H x) =
          dirDeriv4 S.f_H x (stationaryVec4 x) - C.Ω_rot * dirDeriv4 S.f_H x (C.Z_col x) := by
        unfold dirDeriv4
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        change (stationaryVec4 x μ - C.Ω_rot * C.Z_col x μ) * pderiv4 μ S.f_H x = _
        ring
      unfold dirDeriv4; rw [hlin, hT_fH, hZ_fH]; ring
    obtain ⟨α, hα_ne, hKc_eq⟩ :=
      null_collinear_of_orth_null4 hlor hv_ne hv_null hKc_ne hKc_null horth
    have hK_x : K x = K_c x := (hK_ev x hx).eq_of_nhds
    refine ⟨α, hα_ne, fun ν => ?_⟩
    change (∑ μ : Fin 4, S.g x μ ν * K x μ) = α * pderiv4 ν S.f_H x
    rw [hK_x, hKc_eq]
    have hpair := bilinForm4_lorentzGrad4_eq_dirDeriv4 (ϑ := S.f_H) (v := basisVec4 ν) hlor
    have hlhs : bilinForm4 (S.g x) v_H (basisVec4 ν) = ∑ μ : Fin 4, S.g x μ ν * v_H μ := by
      unfold bilinForm4
      simp only [basisVec4_coord_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hrhs : dirDeriv4 S.f_H x (basisVec4 ν) = pderiv4 ν S.f_H x := by
      unfold dirDeriv4
      simp only [basisVec4_coord_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hlhs, hrhs] at hpair
    calc (∑ μ : Fin 4, S.g x μ ν * (α • v_H) μ)
        = α * ∑ μ : Fin 4, S.g x μ ν * v_H μ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_
            simp only [PiLp.smul_apply, smul_eq_mul]; ring
      _ = α * pderiv4 ν S.f_H x := by rw [hpair]

/-- Deduces `everywhere_locally_timelike_killing` across `S.exteriorDomain` from a smooth
time-independent Killing field `Z` on `stationaryCylinder4 W_tot` (`S.closedErgoregion ⊆
stationaryCylinder4 (W_tot ∩ S.Q)`) satisfying `0 < g(Z, Z)` and `0 < W[T, Z]` throughout
`S.closedErgoregion`. -/
lemma locally_timelike_killing_of_closed_ergoregion_pos
    {W_tot : Set Vec3} (hW_tot_open : IsOpen W_tot) (hW_tot_sub : W_tot ⊆ S.Ω₃)
    (hcl_sub : S.closedErgoregion ⊆ stationaryCylinder4 (W_tot ∩ S.Q))
    {Z : VecField4}
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z (stationaryCylinder4 W_tot))
    (hZ_kill : IsKillingField4 Z S.g (stationaryCylinder4 W_tot))
    (hZ_time : ∀ q ∈ W_tot, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q))
    (hcl_pos : ∀ x ∈ S.closedErgoregion,
      0 < killingNorm4 Z S.g x ∧ 0 < orbitAreaInvariant4 stationaryVec4 Z S.g x) :
    ∀ p ∈ S.exteriorDomain,
      ∃ (V : Set Vec3) (K_p : VecField4),
        IsOpen V ∧ V ⊆ S.Q ∧ spatialProj4 p ∈ V ∧
        ContDiffOn ℝ (⊤ : ℕ∞) K_p (stationaryCylinder4 V) ∧
        IsKillingField4 K_p S.g (stationaryCylinder4 V) ∧
        ∀ x ∈ stationaryCylinder4 V, killingNorm4 K_p S.g x < 0 := by
  let W_ext : Set Vec3 := W_tot ∩ S.Q
  have hW_ext_open : IsOpen W_ext := hW_tot_open.inter S.isOpen_Q
  have hU_tot_open : IsOpen (stationaryCylinder4 W_tot) := isOpen_stationaryCylinder4_e4 hW_tot_open
  have hpt0_cont : Continuous (fun q : Vec3 => spacetimePoint4 0 q) :=
    continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)
  have hlin_kill : ∀ (c : ℝ) {V : Set Vec3}, V ⊆ W_ext →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => stationaryVec4 x + c • Z x) (stationaryCylinder4 V) ∧
      IsKillingField4 (fun x => stationaryVec4 x + c • Z x) S.g (stationaryCylinder4 V) := by
    intro c V hV_sub
    have hU_sub_tot : stationaryCylinder4 V ⊆ stationaryCylinder4 W_tot :=
      fun _ hx => (hV_sub hx).1
    have hU_sub_Ω : stationaryCylinder4 V ⊆ stationaryCylinder4 S.Ω₃ :=
      fun _ hx => hW_tot_sub (hU_sub_tot hx)
    refine ⟨contDiffOn_const.add ((hZ_sm.mono hU_sub_tot).const_smul c), ?_⟩
    intro x hx μ ν
    have hT_k := S.horizon_data.killing_T x (hU_sub_Ω hx) μ ν
    have hZ_k := hZ_kill x (hU_sub_tot hx) μ ν
    have hZ_d : ∀ σ : Fin 4, DifferentiableAt ℝ (fun y => Z y σ) x := fun σ =>
      ((((EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ_sm).contDiffAt
        (hU_tot_open.mem_nhds (hU_sub_tot hx))).of_le (by norm_num)).differentiableAt one_ne_zero
    have hpK : ∀ (α σ : Fin 4),
        pderiv4 α (fun y => (stationaryVec4 y + c • Z y) σ) x =
          c * pderiv4 α (fun y => Z y σ) x := by
      intro α σ
      unfold pderiv4
      have hhd_Z : HasFDerivAt (fun y => Z y σ) (fderiv ℝ (fun y => Z y σ) x) x :=
        (hZ_d σ).hasFDerivAt
      have hhd_K : HasFDerivAt (fun y => (stationaryVec4 y + c • Z y) σ)
          (0 + c • fderiv ℝ (fun y => Z y σ) x) x :=
        (hasFDerivAt_const (basisVec4 0 σ) x).add (hhd_Z.const_smul c)
      rw [hhd_K.fderiv]
      simp only [zero_add, _root_.smul_apply, smul_eq_mul]
    have hpT : ∀ (α ρ : Fin 4), pderiv4 α (fun y => stationaryVec4 y ρ) x = 0 := by
      intro α ρ; unfold pderiv4 stationaryVec4; rw [fderiv_const_apply]; rfl
    unfold lieDerivMetric4 at hT_k hZ_k ⊢
    simp_rw [hpK]
    simp_rw [hpT, mul_zero, Finset.sum_const_zero, add_zero] at hT_k
    have hlin :
        (∑ ρ : Fin 4, (stationaryVec4 x + c • Z x) ρ * pderiv4 ρ (fun y => S.g y μ ν) x) +
        (∑ ρ : Fin 4, S.g x ρ ν * (c * pderiv4 μ (fun y => Z y ρ) x)) +
        (∑ ρ : Fin 4, S.g x μ ρ * (c * pderiv4 ν (fun y => Z y ρ) x)) =
        (∑ ρ : Fin 4, stationaryVec4 x ρ * pderiv4 ρ (fun y => S.g y μ ν) x) +
        c * ((∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => S.g y μ ν) x) +
          (∑ ρ : Fin 4, S.g x ρ ν * pderiv4 μ (fun y => Z y ρ) x) +
          (∑ ρ : Fin 4, S.g x μ ρ * pderiv4 ν (fun y => Z y ρ) x)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [hlin, hT_k, hZ_k]; ring
  intro p hp_E
  by_cases hneg : killingNorm4 stationaryVec4 S.g p < 0
  · let f3 : Vec3 → ℝ := fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)
    have hf3_cont : ContinuousOn f3 S.Q := by
      have hfn : f3 = fun y => S.g (spacetimePoint4 0 y) 0 0 :=
        funext fun y => S.killingNorm_stationary_eq_g00 _
      rw [hfn]
      exact ((S.horizon_data.vacuum.smooth 0 0).continuousOn.comp hpt0_cont.continuousOn
        fun y hy => S.Q_sub_Ω₃ hy)
    let V : Set Vec3 := {y ∈ S.Q | f3 y < 0}
    have hV_open : IsOpen V := hf3_cont.isOpen_inter_preimage S.isOpen_Q isOpen_Iio
    have hp_f3 : killingNorm4 stationaryVec4 S.g p = f3 (spatialProj4 p) := by
      dsimp only [f3]
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 p]
      exact S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hp_E) (p 0)
    refine ⟨V, stationaryVec4, hV_open, inter_subset_left, ⟨hp_E, by rwa [← hp_f3]⟩,
      contDiffOn_const,
      fun x hx => S.horizon_data.killing_T x (S.Q_sub_Ω₃ hx.1),
      fun x hx => ?_⟩
    conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x]
    rw [S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hx.1) (x 0)]
    exact hx.2
  · have hp_cl : p ∈ S.closedErgoregion := ⟨hp_E, not_lt.mp hneg⟩
    have hp_W : p ∈ stationaryCylinder4 W_ext := hcl_sub hp_cl
    obtain ⟨hZ_pos, hW_pos⟩ := hcl_pos p hp_cl
    let β : ℝ := bilinForm4 (S.g p) (stationaryVec4 p) (Z p)
    let γ_Z : ℝ := killingNorm4 Z S.g p
    let c : ℝ := -β / γ_Z
    let K_p : VecField4 := fun x => stationaryVec4 x + c • Z x
    have hK_time : ∀ x ∈ stationaryCylinder4 W_ext,
        killingNorm4 K_p S.g x = killingNorm4 K_p S.g (spacetimePoint4 0 (spatialProj4 x)) := by
      intro x hx
      have hq_Ω : spatialProj4 x ∈ S.Ω₃ := S.Q_sub_Ω₃ hx.2
      have hg_t : S.g x = S.g (spacetimePoint4 0 (spatialProj4 x)) := by
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x]
        exact S.g_spacetimePoint4_eq hq_Ω (x 0)
      have hZ_t : Z x = Z (spacetimePoint4 0 (spatialProj4 x)) := by
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x]
        exact hZ_time (spatialProj4 x) hx.1 (x 0)
      have hT_t : stationaryVec4 x = stationaryVec4 (spacetimePoint4 0 (spatialProj4 x)) := rfl
      unfold killingNorm4 quadForm4 bilinForm4
      dsimp only [K_p]; rw [hg_t, hZ_t, hT_t]
    have hneg_p : killingNorm4 K_p S.g p < 0 := by
      have hlor := S.horizon_data.vacuum.lorentzian p (S.Q_sub_Ω₃ hp_E)
      have hgs : ∀ a b : Fin 4, S.g p b a = S.g p a b := fun a b => by
        have := congr_fun (congr_fun hlor.isSymm a) b
        simpa only [Matrix.transpose_apply] using this
      have hexp : killingNorm4 K_p S.g p =
          killingNorm4 stationaryVec4 S.g p + 2 * c * β + c ^ 2 * γ_Z := by
        dsimp only [K_p, β, γ_Z]
        unfold killingNorm4 quadForm4 bilinForm4
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
        simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
        ring
      have hγ_ne : γ_Z ≠ 0 := hZ_pos.ne'
      have hcalc : killingNorm4 stationaryVec4 S.g p + 2 * c * β + c ^ 2 * γ_Z =
          -orbitAreaInvariant4 stationaryVec4 Z S.g p / γ_Z := by
        dsimp only [c, β, γ_Z]; unfold orbitAreaInvariant4
        field_simp [hγ_ne]; ring
      rw [hexp, hcalc]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hW_pos) hZ_pos
    let k3 : Vec3 → ℝ := fun y => killingNorm4 K_p S.g (spacetimePoint4 0 y)
    have hk3_cont : ContinuousOn k3 W_ext := by
      unfold k3 killingNorm4 quadForm4 bilinForm4
      have hmaps_tot : MapsTo (spacetimePoint4 0) W_ext (stationaryCylinder4 W_tot) :=
        fun y hy => by
          change spatialProj4 (spacetimePoint4 0 y) ∈ W_tot
          rw [spatialProj4_spacetimePoint4_e4]; exact hy.1
      have hK_c : ∀ μ : Fin 4, ContinuousOn (fun y => K_p (spacetimePoint4 0 y) μ) W_ext :=
        fun μ => continuousOn_const.add
          (continuousOn_const.mul
            ((((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ_sm).continuousOn).comp
              hpt0_cont.continuousOn hmaps_tot))
      refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
      have hg_c : ContinuousOn (fun y => S.g (spacetimePoint4 0 y) μ ν) W_ext :=
        ((S.horizon_data.vacuum.smooth μ ν).continuousOn).comp hpt0_cont.continuousOn
          fun y hy => S.Q_sub_Ω₃ hy.2
      exact (hg_c.mul (hK_c μ)).mul (hK_c ν)
    let V : Set Vec3 := {y ∈ W_ext | k3 y < 0}
    have hV_open : IsOpen V := hk3_cont.isOpen_inter_preimage hW_ext_open isOpen_Iio
    have hV_sub_Wext : V ⊆ W_ext := fun _ hy => hy.1
    have hq_V : spatialProj4 p ∈ V := ⟨hp_W, by dsimp only [k3]; rwa [← hK_time p hp_W]⟩
    obtain ⟨hKp_sm, hKp_kill⟩ := hlin_kill c hV_sub_Wext
    exact ⟨V, K_p, hV_open, fun _ hy => hy.1.2, hq_V, hKp_sm, hKp_kill,
      fun x hx => by rw [hK_time x hx.1]; exact hx.2⟩

/-- Crosses the compact exterior ergosurface slice `C_slice = {q ∈ S.Q \ W_sub2 | X(0, q) = 0}`
from `(W_sub3 ∪ E₃, Z₃, Φ₃)` via `compact_slice_periodic_killing_extension_e4`. -/
lemma ergosurface_compact_slice_extension
    (C : CalibratedHawkingCollar4 S)
    {r₂ r₃ : ℝ} (_hr₂_pos : 0 < r₂) (hr₂_lt_r₃ : r₂ < r₃)
    {W_sub2 W_sub3 : Set Vec3}
    (hW_sub2_open : IsOpen W_sub2) (hH_sub2 : S.horizonSection3 ⊆ W_sub2)
    (hcl_sub2_col : closure W_sub2 ⊆ C.W_col)
    (hW_sub2_eq : stationaryCylinder4 W_sub2 =
      {x ∈ stationaryCylinder4 C.W_col | |C.r_ext x| < r₂})
    (hW_sub3_open : IsOpen W_sub3) (_hW_sub3_conn : IsConnected W_sub3)
    (hcl_sub3_col : closure W_sub3 ⊆ C.W_col)
    (hW_sub3_eq : stationaryCylinder4 W_sub3 =
      {x ∈ stationaryCylinder4 C.W_col | |C.r_ext x| < r₃})
    {q_base : Vec3} {Z₃ : VecField4} {Φ₃ : ℝ → Vec4 → Vec4}
    (hq_base_sub3 : q_base ∈ W_sub3)
    (hq_base_E₃ : q_base ∈ {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)})
    (hFlow₃ : IsStationaryEffectivePeriodicFlow4 Z₃ Φ₃ S.g
      (stationaryCylinder4
        (C.W_col ∪ {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)})))
    (hag₃_col : ∀ x ∈ stationaryCylinder4 C.W_col,
      Z₃ x = C.Z_col x ∧ ∀ θ : ℝ, Φ₃ θ x = C.ΦZ_col θ x)
    (hΦ₃_ergo : ∀ θ : ℝ, MapsTo (Φ₃ θ) S.openErgoregion S.openErgoregion) :
    let E₃ : Set Vec3 := {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}
    let W_orig : Set Vec3 := W_sub3 ∪ E₃
    let C_slice : Set Vec3 :=
      {q ∈ S.Q \ W_sub2 | killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) = 0}
    ∃ (W_tube : Set Vec3) (Z_ext : VecField4) (Φ_ext : ℝ → Vec4 → Vec4),
      IsOpen W_tube ∧ C_slice ⊆ W_tube ∧ W_tube ⊆ S.Q ∧
      W_sub2 ⊆ W_sub3 ∧
      IsStationaryEffectivePeriodicFlow4 Z_ext Φ_ext S.g
        (stationaryCylinder4 (W_orig ∪ W_tube)) ∧
      (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube, Φ_ext θ x ∈ stationaryCylinder4 W_tube) ∧
      (∀ x ∈ stationaryCylinder4 W_orig,
        Z_ext x = Z₃ x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ₃ θ x) := by
  let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  let X₃ : Vec3 → ℝ := fun q => X (spacetimePoint4 0 q)
  let E₃ : Set Vec3 := {q ∈ S.Q | 0 < X₃ q}
  let W_orig : Set Vec3 := W_sub3 ∪ E₃
  let C_slice : Set Vec3 := {q ∈ S.Q \ W_sub2 | X₃ q = 0}
  have hpt0_cont : Continuous (fun q : Vec3 => spacetimePoint4 0 q) :=
    continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
    have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]; exact S.horizon_data.vacuum.smooth 0 0
  have hX₃_cont : ContinuousOn X₃ S.Ω₃ :=
    hX_cd.continuousOn.comp hpt0_cont.continuousOn fun q hq => hq
  have hE₃_open : IsOpen E₃ :=
    (hX₃_cont.mono S.Q_sub_Ω₃).isOpen_inter_preimage S.isOpen_Q isOpen_Ioi
  have hE₃_cyl : stationaryCylinder4 E₃ = S.openErgoregion := by
    ext x; constructor
    · rintro ⟨hqQ, hpos⟩
      refine ⟨hqQ, ?_⟩
      have hEq := S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hqQ) (x 0)
      rw [spacetimePoint4_spatialProj4_e4] at hEq; rwa [hEq]
    · rintro ⟨hxE, hpos⟩
      refine ⟨hxE, ?_⟩
      have hEq := S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hxE) (x 0)
      rw [spacetimePoint4_spatialProj4_e4] at hEq
      dsimp only [X₃, X]; rwa [← hEq]
  have hW_sub3_col : W_sub3 ⊆ C.W_col := subset_closure.trans hcl_sub3_col
  have hcl_sub2_sub3 : closure W_sub2 ⊆ W_sub3 := by
    intro q hq_cl
    have hq_col : q ∈ C.W_col := hcl_sub2_col hq_cl
    have hrext_cont : ContinuousOn (fun y : Vec3 => |C.r_ext (spacetimePoint4 0 y)|) C.W_col :=
      continuous_abs.comp_continuousOn
        (C.r_ext_smooth.continuousOn.comp hpt0_cont.continuousOn fun y hy => hy)
    have hle_r2 : |C.r_ext (spacetimePoint4 0 q)| ≤ r₂ := by
      by_contra hgt; push Not at hgt
      have hU_gt : IsOpen {y ∈ C.W_col | r₂ < |C.r_ext (spacetimePoint4 0 y)|} :=
        hrext_cont.isOpen_inter_preimage C.W_col_open isOpen_Ioi
      obtain ⟨y, hy_gt, hy_sub2⟩ :=
        mem_closure_iff.mp hq_cl _ hU_gt ⟨hq_col, hgt⟩
      have hy0_sub2 : spacetimePoint4 0 y ∈ stationaryCylinder4 W_sub2 := by
        change spatialProj4 (spacetimePoint4 0 y) ∈ W_sub2
        rwa [spatialProj4_spacetimePoint4_e4]
      rw [hW_sub2_eq] at hy0_sub2
      linarith [hy_gt.2, hy0_sub2.2]
    have hx0_sub3 : spacetimePoint4 0 q ∈ stationaryCylinder4 W_sub3 := by
      rw [hW_sub3_eq]
      refine ⟨?_, lt_of_le_of_lt hle_r2 hr₂_lt_r₃⟩
      change spatialProj4 (spacetimePoint4 0 q) ∈ C.W_col
      rwa [spatialProj4_spacetimePoint4_e4]
    change spatialProj4 (spacetimePoint4 0 q) ∈ W_sub3 at hx0_sub3
    rwa [spatialProj4_spacetimePoint4_e4] at hx0_sub3
  have hW_sub2_sub3 : W_sub2 ⊆ W_sub3 := subset_closure.trans hcl_sub2_sub3
  have hW_orig_open : IsOpen W_orig := hW_sub3_open.union hE₃_open
  have hW_orig_sub_colE : W_orig ⊆ C.W_col ∪ E₃ :=
    Set.union_subset_union_left E₃ hW_sub3_col
  have hW_orig_sub_Ω : W_orig ⊆ S.Ω₃ :=
    Set.union_subset (hW_sub3_col.trans C.W_col_sub) (fun _ hq => S.Q_sub_Ω₃ hq.1)
  have hE₃_conn : IsConnected E₃ := by
    have himg : spatialProj4 '' S.openErgoregion = E₃ := by
      ext q; constructor
      · rintro ⟨x, hx, rfl⟩; rw [← hE₃_cyl] at hx; exact hx
      · intro hq
        refine ⟨spacetimePoint4 0 q, ?_, spatialProj4_spacetimePoint4_e4 0 q⟩
        rw [← hE₃_cyl]; change spatialProj4 (spacetimePoint4 0 q) ∈ E₃
        rwa [spatialProj4_spacetimePoint4_e4]
    rw [← himg]
    exact S.isConnected_openErgoregion.image spatialProj4 continuous_spatialProj4_e4.continuousOn
  have hcolE_conn : IsConnected (C.W_col ∪ E₃) :=
    ⟨⟨q_base, Or.inl (hW_sub3_col hq_base_sub3)⟩,
     C.W_col_connected.isPreconnected.union'
       ⟨q_base, hW_sub3_col hq_base_sub3, hq_base_E₃⟩ hE₃_conn.isPreconnected⟩
  have hcolE_sub_Ω : stationaryCylinder4 (C.W_col ∪ E₃) ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => hx.elim (fun h => C.W_col_sub h) (fun h => S.Q_sub_Ω₃ h.1)
  have hFlow_orig : IsStationaryEffectivePeriodicFlow4 Z₃ Φ₃ S.g (stationaryCylinder4 W_orig) := by
    refine stationaryPeriodicFlow_restrict hW_orig_sub_colE hFlow₃ (fun θ x hx => ?_)
      (fun θ hθ => effective_on_nonempty_open_subset_of_connected
        (C.W_col_open.union hE₃_open) hcolE_conn hW_orig_open ⟨q_base, Or.inl hq_base_sub3⟩
        hW_orig_sub_colE
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hcolE_sub_Ω)
        (fun z hz => S.horizon_data.vacuum.lorentzian z (hcolE_sub_Ω hz))
        hFlow₃ hθ)
    rcases hx with hx_sub3 | hx_E₃
    · left
      have hx3 : x ∈ stationaryCylinder4 W_sub3 := hx_sub3
      rw [hW_sub3_eq] at hx3
      change Φ₃ θ x ∈ stationaryCylinder4 W_sub3
      rw [hW_sub3_eq, (hag₃_col x hx3.1).2 θ]
      exact ⟨C.stationary_periodic_flow.flow_maps θ hx3.1,
        by rw [C.r_ext_axial θ x hx3.1]; exact hx3.2⟩
    · right
      have hxE : x ∈ stationaryCylinder4 E₃ := hx_E₃
      rw [hE₃_cyl] at hxE
      change Φ₃ θ x ∈ stationaryCylinder4 E₃
      rw [hE₃_cyl]
      exact hΦ₃_ergo θ hxE
  -- Compactness and closure inclusion of `C_slice`
  let K_band : Set Vec3 := {q ∈ S.Q \ W_sub2 | -(0 : ℝ) ≤ X₃ q}
  have hK_band_cpt : IsCompact K_band :=
    S.isCompact_ergoregionBand3_diff_open hW_sub2_open hH_sub2 (by norm_num)
  have hC_slice_cpt : IsCompact C_slice := by
    have hC_eq : C_slice = K_band ∩ X₃ ⁻¹' {(0 : ℝ)} := by
      ext q
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, by rw [neg_zero]; exact h2.symm.le⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [hC_eq]
    have hcl_C : IsClosed (K_band ∩ X₃ ⁻¹' {(0 : ℝ)}) :=
      (hX₃_cont.mono fun q hq => S.Q_sub_Ω₃ hq.1.1).preimage_isClosed_of_isClosed
        hK_band_cpt.isClosed isClosed_singleton
    exact hK_band_cpt.of_isClosed_subset hcl_C Set.inter_subset_left
  have hC_slice_cl : C_slice ⊆ closure W_orig := by
    rintro q ⟨⟨hq_Q, _⟩, hX0⟩
    have hx0_cl : spacetimePoint4 0 q ∈ closure (stationaryCylinder4 E₃) := by
      rw [hE₃_cyl]
      exact S.closedErgoregion_sub_closure_openErgoregion ⟨hq_Q, hX0.symm.le⟩
    have hsp_cl : q ∈ closure E₃ := by
      have himg := image_closure_subset_closure_image continuous_spatialProj4_e4
        ⟨spacetimePoint4 0 q, hx0_cl, spatialProj4_spacetimePoint4_e4 0 q⟩
      exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx) himg
    exact closure_mono Set.subset_union_right hsp_cl
  -- Local Carleman extension around each `q₀ ∈ C_slice`
  obtain ⟨Y₃, hY₃_cd, _, hY_pd⟩ := S.exists_global_twist_potential
  obtain ⟨δ₁, hδ₁_pos, _, hconv₁⟩ :=
    S.exists_uniform_strict_T_null_convex_band hW_sub2_open hH_sub2 hY₃_cd hY_pd
  have hZ₃_time : ∀ q ∈ C.W_col ∪ E₃, ∀ t : ℝ,
      Z₃ (spacetimePoint4 t q) = Z₃ (spacetimePoint4 0 q) :=
    stationaryEffectivePeriodicFlow4_time_indep (C.W_col_open.union hE₃_open) hFlow₃
  have h_loc : ∀ q₀ ∈ C_slice, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q₀ ∈ W_q ∧ W_q ⊆ S.Ω₃ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_q (stationaryCylinder4 W_q) ∧
      IsKillingField4 Z_q S.g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ W_orig), Z_q x = Z₃ x) := by
    intro q₀ hq₀
    by_cases hq₀_col : q₀ ∈ C.W_col
    · exact ⟨C.W_col, Z₃, C.W_col_open, hq₀_col, C.W_col_sub,
        hFlow₃.smooth_Z.mono (fun _ hx => Or.inl hx),
        fun x hx => hFlow₃.killing_Z x (Or.inl hx),
        fun y hy t => hZ₃_time y (Or.inl hy) t,
        fun _ _ => rfl⟩
    · have hq₀_not_cl3 : q₀ ∉ closure W_sub3 := fun hcl => hq₀_col (hcl_sub3_col hcl)
      let V_f : Set Vec3 := S.Q \ closure W_sub3
      have hVf_open : IsOpen V_f := S.isOpen_Q.sdiff isClosed_closure
      have hq₀_Vf : q₀ ∈ V_f := ⟨hq₀.1.1, hq₀_not_cl3⟩
      have hVf_sub_Ω : V_f ⊆ S.Ω₃ := fun _ hq => S.Q_sub_Ω₃ hq.1
      let W_neg : Set Vec3 := V_f ∩ W_orig
      have hWneg_open : IsOpen W_neg := hVf_open.inter hW_orig_open
      let f_neg : Vec4 → ℝ := fun z => -killingNorm4 stationaryVec4 S.g z
      have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_neg (stationaryCylinder4 V_f) :=
        (hX_cd.mono fun _ hx => hVf_sub_Ω hx).neg
      have hf_stat : ∀ x ∈ stationaryCylinder4 V_f,
          dirDeriv4 f_neg x (stationaryVec4 x) = 0 := by
        intro x hx
        have hx_Ω : x ∈ stationaryCylinder4 S.Ω₃ := hVf_sub_Ω hx
        have hp0 : pderiv4 0 f_neg x = 0 := by
          unfold pderiv4
          have hX_d : DifferentiableAt ℝ X x :=
            ((hX_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx_Ω)).of_le
              (by norm_num)).differentiableAt one_ne_zero
          have hf_hd : HasFDerivAt f_neg (-fderiv ℝ X x) x := hX_d.hasFDerivAt.neg
          rw [hf_hd.fderiv, _root_.neg_apply]
          exact neg_eq_zero.mpr (S.pderiv4_zero_killingNorm_stationary hx_Ω)
        unfold dirDeriv4 stationaryVec4
        simp only [basisVec4_coord_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        exact hp0
      have hX_q0 : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) = 0 := hq₀.2
      have hf_q0 : f_neg (spacetimePoint4 0 q₀) = 0 := by
        dsimp only [f_neg]; rw [hX_q0, neg_zero]
      have hf_conv : IsStrictlyTNullConvexAt4 S.g stationaryVec4 f_neg (spacetimePoint4 0 q₀) :=
        (hconv₁ q₀ hq₀.1 (by rw [hX_q0, abs_zero]; exact hδ₁_pos.le)).1
      have hsub_neg : ∀ q ∈ V_f,
          f_neg (spacetimePoint4 0 q) < f_neg (spacetimePoint4 0 q₀) → q ∈ W_neg := by
        intro q hq hlt
        rw [hf_q0] at hlt
        dsimp only [f_neg] at hlt
        exact ⟨hq, Or.inr ⟨hq.1, neg_neg_iff_pos.mp hlt⟩⟩
      obtain ⟨W_ext, Z_ext, hWext_open, hq₀_ext, hWext_sub, hZext_sm, hZext_kill,
          hZext_time, _, hZext_ag⟩ :=
        local_killing_extension_of_strict_T_null_convex_e4
          S.isOpen_Ω₃ hVf_open hWneg_open hVf_sub_Ω
          Set.inter_subset_left
          S.horizon_data.vacuum S.horizon_data.killing_T hq₀_Vf
          hf_cd hf_stat hf_conv hsub_neg
          (hFlow_orig.smooth_Z.mono fun _ hx => hx.2)
          (fun x hx => hFlow_orig.killing_Z x hx.2)
          (fun x hx => hFlow_orig.commutes_stationary x hx.2)
      refine ⟨W_ext, Z_ext, hWext_open, hq₀_ext, hWext_sub.trans hVf_sub_Ω,
        hZext_sm, hZext_kill, hZext_time, fun x hx => ?_⟩
      have hq_Vf : spatialProj4 x ∈ V_f := hWext_sub hx.1
      have hq_E₃ : spatialProj4 x ∈ E₃ := by
        rcases hx.2 with hsub3 | hE
        · exact False.elim (hq_Vf.2 (subset_closure hsub3))
        · exact hE
      apply hZext_ag x hx.1
      rw [hf_q0]
      dsimp only [f_neg]
      have hEq := S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hq_E₃.1) (x 0)
      rw [spacetimePoint4_spatialProj4_e4] at hEq
      rw [hEq]; exact neg_lt_zero.mpr hq_E₃.2
  -- Trajectory invariance of `C_slice` under any local extension `Z_loc`
  have h_inv : ∀ (V : Set Vec3) (Z_loc : VecField4),
      IsOpen V → V ⊆ S.Q → C_slice ⊆ V →
      ContDiffOn ℝ (⊤ : ℕ∞) Z_loc (stationaryCylinder4 V) →
      IsKillingField4 Z_loc S.g (stationaryCylinder4 V) →
      (∀ q ∈ V, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) →
      (∀ x ∈ stationaryCylinder4 (V ∩ W_orig), Z_loc x = Z₃ x) →
      ∀ (η : ℝ → Vec3) (T : ℝ), 0 ≤ T →
        η 0 ∈ C_slice →
        (∀ s ∈ Icc 0 T, η s ∈ V) →
        (∀ s ∈ Icc 0 T, ∀ i : Fin 3,
          HasDerivAt (fun u => η u i) (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) s) →
        ∀ s ∈ Icc 0 T, η s ∈ C_slice := by
    intro V Z_loc hV_open hV_Q _hC_V hZl_sm hZl_kill hZl_time hZl_ag η T hT hη0 hηV hη_hd
    have hη_vec_hd : ∀ s ∈ Icc 0 T,
        HasDerivAt η (spatialProj4 (Z_loc (spacetimePoint4 0 (η s)))) s := by
      intro s hs
      have hsum : HasDerivAt (fun u : ℝ => ∑ i : Fin 3, (η u i) • basisVec3 i)
          (∑ i : Fin 3, (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) • basisVec3 i) s :=
        HasDerivAt.fun_sum fun i _ => (hη_hd s hs i).smul_const (basisVec3 i)
      have hb : ∀ v : Vec3, (∑ i : Fin 3, (v i) • basisVec3 i) = v := by
        intro v; ext j
        have hbi : ∀ i : Fin 3, (basisVec3 i : Vec3) j = if i = j then 1 else 0 := by
          intro i; change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = _
          simp only [Pi.single_apply, eq_comm]
        change (∑ i : Fin 3, v i * (basisVec3 i : Vec3) j) = v j
        simp only [hbi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simpa only [hb] using hsum
    let pt0_clm : Vec3 →L[ℝ] Vec4 :=
      ContinuousLinearMap.mk
        { toFun := spacetimePoint4 0
          map_add' := fun a b => by
            ext μ; cases μ using Fin.cases with
            | zero => change (0 : ℝ) = 0 + 0; ring
            | succ i => rfl
          map_smul' := fun c a => by
            ext μ; cases μ using Fin.cases with
            | zero => change (0 : ℝ) = c * 0; ring
            | succ i => rfl }
        hpt0_cont
    -- 1. `X₃ (η s) = 0` for all `s ∈ Icc 0 T`
    have hXη_hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun u => X₃ (η u)) 0 s := by
      intro s hs
      let q := η s
      have hq_V : q ∈ V := hηV s hs
      have hq_Ω : q ∈ S.Ω₃ := S.Q_sub_Ω₃ (hV_Q hq_V)
      let x₀ : Vec4 := spacetimePoint4 0 q
      have hx₀_V : x₀ ∈ stationaryCylinder4 V := by
        change spatialProj4 x₀ ∈ V; dsimp only [x₀]; rwa [spatialProj4_spacetimePoint4_e4]
      have hx₀_Ω : x₀ ∈ stationaryCylinder4 S.Ω₃ := hq_Ω
      have hp0_Zl : ∀ σ : Fin 4, pderiv4 0 (fun z => Z_loc z σ) x₀ = 0 := by
        intro σ
        have hZd : DifferentiableAt ℝ (fun z => Z_loc z σ) x₀ :=
          ((((EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZl_sm).contDiffAt
            ((isOpen_stationaryCylinder4_e4 hV_open).mem_nhds hx₀_V)).of_le
            (by norm_num)).differentiableAt one_ne_zero
        have hcurve : HasDerivAt (fun t : ℝ => stationaryFlow4 t x₀) (basisVec4 0) 0 := by
          rw [vec4_hasDerivAt_iff_coords]
          intro μ; exact S.horizon_data.flow_generator x₀ hx₀_Ω μ
        have hat : HasFDerivAt (fun z => Z_loc z σ) (fderiv ℝ (fun z => Z_loc z σ) x₀)
            (stationaryFlow4 0 x₀) := by
          rw [S.horizon_data.flow_zero x₀ hx₀_Ω]; exact hZd.hasFDerivAt
        have hc := hat.comp_hasDerivAt (0 : ℝ) hcurve
        have hfn : ((fun z => Z_loc z σ) ∘ fun t : ℝ => stationaryFlow4 t x₀) =
            fun _ => Z_loc x₀ σ := by
          funext t
          change Z_loc (stationaryFlow4 t (spacetimePoint4 0 q)) σ = Z_loc x₀ σ
          rw [stationaryFlow4_spacetimePoint4_e4, zero_add, hZl_time q hq_V t]
        rw [hfn] at hc
        exact hc.unique (hasDerivAt_const (0 : ℝ) (Z_loc x₀ σ))
      have hZX0 : (∑ i : Fin 3,
          spatialProj4 (Z_loc x₀) i * pderiv4 i.succ X x₀) = 0 := by
        have hkill00 := hZl_kill x₀ hx₀_V 0 0
        unfold lieDerivMetric4 at hkill00
        simp_rw [hp0_Zl, mul_zero, Finset.sum_const_zero, add_zero] at hkill00
        have hX_g00 : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
        rw [← hX_g00, Fin.sum_univ_succ, S.pderiv4_zero_killingNorm_stationary hx₀_Ω,
            mul_zero, zero_add] at hkill00
        exact hkill00
      have hX_d : DifferentiableAt ℝ X x₀ :=
        ((hX_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx₀_Ω)).of_le
          (by norm_num)).differentiableAt one_ne_zero
      have hX_at : HasFDerivAt X (fderiv ℝ X x₀) (pt0_clm (η s)) := hX_d.hasFDerivAt
      have hcomp :=
        hX_at.comp_hasDerivAt s
          (pt0_clm.hasFDerivAt.comp_hasDerivAt s (hη_vec_hd s hs))
      have hval0 : fderiv ℝ X x₀ (pt0_clm (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))))) = 0 := by
        have hv : pt0_clm (spatialProj4 (Z_loc x₀)) =
            ∑ i : Fin 3, (spatialProj4 (Z_loc x₀) i) • basisVec4 i.succ := by
          ext μ; cases μ using Fin.cases with
          | zero =>
            change (0 : ℝ) = ∑ i : Fin 3, spatialProj4 (Z_loc x₀) i * (basisVec4 i.succ) 0
            simp only [basisVec4_coord_ite, eq_comm, Fin.succ_ne_zero, ↓reduceIte, mul_zero,
              Finset.sum_const_zero]
          | succ j =>
            change spatialProj4 (Z_loc x₀) j =
              ∑ i : Fin 3, spatialProj4 (Z_loc x₀) i * (basisVec4 i.succ) j.succ
            simp only [basisVec4_coord_ite, Fin.succ_inj, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        change fderiv ℝ X x₀ (pt0_clm (spatialProj4 (Z_loc x₀))) = 0
        rw [hv, map_sum]
        simp_rw [map_smul, smul_eq_mul]
        exact hZX0
      rw [hval0] at hcomp
      exact hcomp
    have hXη_zero : ∀ s ∈ Icc 0 T, X₃ (η s) = 0 := by
      intro s hs
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => X₃ (η u))
        (s := Icc 0 T) (C := 0)
        (fun u hu => (hXη_hd u hu).differentiableAt)
        (fun u hu => by rw [(hXη_hd u hu).deriv, norm_zero])
        (convex_Icc 0 T) ⟨le_rfl, hT⟩ hs
      rw [zero_mul] at hmvt
      rw [sub_eq_zero.mp (norm_le_zero_iff.mp hmvt)]
      exact hη0.2
    -- 2. `η s ∉ W_sub2` for all `s ∈ Icc 0 T`
    have hη_not_sub2 : ∀ s₁ ∈ Icc 0 T, η s₁ ∉ W_sub2 := by
      intro s₁ hs₁ h_in2
      have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁.1 fun h0 => hη0.1.2 (h0 ▸ h_in2)
      have hη_cont1 : ContinuousOn η (Icc 0 s₁) :=
        fun u hu => (hη_vec_hd u ⟨hu.1, hu.2.trans hs₁.2⟩).continuousAt.continuousWithinAt
      let B : Set ℝ := Icc 0 s₁ ∩ η ⁻¹' W_sub2ᶜ
      have hB_closed : IsClosed B :=
        hη_cont1.preimage_isClosed_of_isClosed isClosed_Icc hW_sub2_open.isClosed_compl
      have hB_cpt : IsCompact B := isCompact_Icc.of_isClosed_subset hB_closed inter_subset_left
      have h0_B : (0 : ℝ) ∈ B := ⟨⟨le_rfl, hs₁_pos.le⟩, hη0.1.2⟩
      let s₀ : ℝ := sSup B
      have hs₀_B : s₀ ∈ B := hB_cpt.sSup_mem ⟨0, h0_B⟩
      have hs₀_lt : s₀ < s₁ := lt_of_le_of_ne hs₀_B.1.2 fun hEq => hs₀_B.2 (hEq ▸ h_in2)
      have hIoc_in2 : ∀ u ∈ Ioc s₀ s₁, η u ∈ W_sub2 := by
        intro u hu
        by_contra hnot2
        have hu_B : u ∈ B := ⟨⟨hs₀_B.1.1.trans hu.1.le, hu.2⟩, hnot2⟩
        exact hu.1.not_ge (le_csSup hB_cpt.bddAbove hu_B)
      have hηs₀_cl2 : η s₀ ∈ closure W_sub2 := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hca := (hη_vec_hd s₀ ⟨hs₀_B.1.1, hs₀_lt.le.trans hs₁.2⟩).continuousAt
        obtain ⟨δ_c, hδc_pos, hδc⟩ := Metric.continuousAt_iff.mp hca ε hε
        let u := s₀ + min (δ_c / 2) ((s₁ - s₀) / 2)
        have hu_ioc : u ∈ Ioc s₀ s₁ :=
          ⟨lt_add_of_pos_right s₀ (lt_min (half_pos hδc_pos) (half_pos (sub_pos.mpr hs₀_lt))),
           by dsimp only [u]; linarith [min_le_right (δ_c / 2) ((s₁ - s₀) / 2)]⟩
        refine ⟨η u, hIoc_in2 u hu_ioc, ?_⟩
        rw [dist_comm]
        apply hδc
        rw [Real.dist_eq, show u - s₀ = min (δ_c / 2) ((s₁ - s₀) / 2) by dsimp only [u]; ring,
            abs_of_pos (lt_min (half_pos hδc_pos) (half_pos (sub_pos.mpr hs₀_lt)))]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδc_pos)
      have hIcc_sub3 : ∀ u ∈ Icc s₀ s₁, η u ∈ W_sub3 := by
        intro u hu
        rcases eq_or_lt_of_le hu.1 with rfl | hgt
        · exact hcl_sub2_sub3 hηs₀_cl2
        · exact hW_sub2_sub3 (hIoc_in2 u ⟨hgt, hu.2⟩)
      -- `C.r_ext (0, η u)` has derivative `0` on `Icc s₀ s₁`
      have hrext_hd : ∀ u ∈ Icc s₀ s₁,
          HasDerivAt (fun w => C.r_ext (spacetimePoint4 0 (η w))) 0 u := by
        intro u hu
        have hu_0T : u ∈ Icc 0 T := ⟨hs₀_B.1.1.trans hu.1, hu.2.trans hs₁.2⟩
        let q := η u
        have hq_sub3 : q ∈ W_sub3 := hIcc_sub3 u hu
        have hq_col : q ∈ C.W_col := hW_sub3_col hq_sub3
        have hq_V : q ∈ V := hηV u hu_0T
        let x₀ : Vec4 := spacetimePoint4 0 q
        have hx₀_col : x₀ ∈ stationaryCylinder4 C.W_col := by
          change spatialProj4 x₀ ∈ C.W_col; dsimp only [x₀]; rwa [spatialProj4_spacetimePoint4_e4]
        have hx₀_VW : x₀ ∈ stationaryCylinder4 (V ∩ W_orig) := by
          change spatialProj4 x₀ ∈ V ∩ W_orig; dsimp only [x₀]; rw [spatialProj4_spacetimePoint4_e4]
          exact ⟨hq_V, Or.inl hq_sub3⟩
        have hZl_eq_col : Z_loc x₀ = C.Z_col x₀ :=
          (hZl_ag x₀ hx₀_VW).trans (hag₃_col x₀ hx₀_col).1
        have hr_d : DifferentiableAt ℝ C.r_ext x₀ :=
          ((C.r_ext_smooth.contDiffAt
            ((isOpen_stationaryCylinder4_e4 C.W_col_open).mem_nhds hx₀_col)).of_le
            (by norm_num)).differentiableAt one_ne_zero
        have hT_r : fderiv ℝ C.r_ext x₀ (basisVec4 0) = 0 := by
          have hγT : HasDerivAt (fun s : ℝ => stationaryFlow4 s x₀) (basisVec4 0) 0 := by
            rw [vec4_hasDerivAt_iff_coords]
            intro μ; exact S.horizon_data.flow_generator x₀ (C.W_col_sub hx₀_col) μ
          have hatT : HasFDerivAt C.r_ext (fderiv ℝ C.r_ext x₀) (stationaryFlow4 0 x₀) := by
            rw [S.horizon_data.flow_zero x₀ (C.W_col_sub hx₀_col)]; exact hr_d.hasFDerivAt
          have hc1 := hatT.comp_hasDerivAt (0 : ℝ) hγT
          rw [show (C.r_ext ∘ fun s : ℝ => stationaryFlow4 s x₀) = fun _ => C.r_ext x₀ from
            funext fun s => C.r_ext_stationary s x₀ hx₀_col] at hc1
          exact hc1.unique (hasDerivAt_const (0 : ℝ) (C.r_ext x₀))
        have hZ_r : fderiv ℝ C.r_ext x₀ (C.Z_col x₀) = 0 := by
          have hγZ : HasDerivAt (fun θ : ℝ => C.ΦZ_col θ x₀) (C.Z_col x₀) 0 := by
            rw [vec4_hasDerivAt_iff_coords]
            exact C.stationary_periodic_flow.flow_generator x₀ hx₀_col
          have hatZ : HasFDerivAt C.r_ext (fderiv ℝ C.r_ext x₀) (C.ΦZ_col 0 x₀) := by
            rw [C.stationary_periodic_flow.flow_zero x₀ hx₀_col]; exact hr_d.hasFDerivAt
          have hcZ := hatZ.comp_hasDerivAt (0 : ℝ) hγZ
          rw [show (C.r_ext ∘ fun θ : ℝ => C.ΦZ_col θ x₀) = fun _ => C.r_ext x₀ from
            funext fun θ => C.r_ext_axial θ x₀ hx₀_col] at hcZ
          exact hcZ.unique (hasDerivAt_const (0 : ℝ) (C.r_ext x₀))
        have hcomp : HasDerivAt (fun w => C.r_ext (spacetimePoint4 0 (η w)))
            (fderiv ℝ C.r_ext x₀ (pt0_clm (spatialProj4 (Z_loc x₀)))) u :=
          hr_d.hasFDerivAt.comp_hasDerivAt u
            (pt0_clm.hasFDerivAt.comp_hasDerivAt u (hη_vec_hd u hu_0T))
        have hsp_split : pt0_clm (spatialProj4 (Z_loc x₀)) =
            C.Z_col x₀ - (C.Z_col x₀ 0) • basisVec4 0 := by
          rw [hZl_eq_col]
          ext μ; cases μ using Fin.cases with
          | zero =>
            change (0 : ℝ) = C.Z_col x₀ 0 - C.Z_col x₀ 0 * (basisVec4 0) 0
            rw [basisVec4_coord_ite]; simp only [↓reduceIte, mul_one, sub_self]
          | succ j =>
            change spatialProj4 (C.Z_col x₀) j =
              C.Z_col x₀ j.succ - C.Z_col x₀ 0 * (basisVec4 0) j.succ
            rw [basisVec4_coord_ite]
            simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, sub_zero]
            rfl
        have hval0 : fderiv ℝ C.r_ext x₀ (pt0_clm (spatialProj4 (Z_loc x₀))) = 0 := by
          rw [hsp_split, map_sub, map_smul, hZ_r, hT_r, smul_zero, sub_zero]
        rwa [hval0] at hcomp
      have hrext_eq : C.r_ext (spacetimePoint4 0 (η s₀)) =
          C.r_ext (spacetimePoint4 0 (η s₁)) := by
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
          (f := fun w => C.r_ext (spacetimePoint4 0 (η w))) (s := Icc s₀ s₁) (C := 0)
          (fun u hu => (hrext_hd u hu).differentiableAt)
          (fun u hu => by rw [(hrext_hd u hu).deriv, norm_zero])
          (convex_Icc s₀ s₁) ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩
        rw [zero_mul] at hmvt
        exact (sub_eq_zero.mp (norm_le_zero_iff.mp hmvt)).symm
      have hx₁_sub2 : spacetimePoint4 0 (η s₁) ∈ stationaryCylinder4 W_sub2 := by
        change spatialProj4 (spacetimePoint4 0 (η s₁)) ∈ W_sub2
        rwa [spatialProj4_spacetimePoint4_e4]
      rw [hW_sub2_eq] at hx₁_sub2
      have hx₀_sub2 : spacetimePoint4 0 (η s₀) ∈ stationaryCylinder4 W_sub2 := by
        rw [hW_sub2_eq]
        refine ⟨?_, by rw [hrext_eq]; exact hx₁_sub2.2⟩
        change spatialProj4 (spacetimePoint4 0 (η s₀)) ∈ C.W_col
        rw [spatialProj4_spacetimePoint4_e4]
        exact hW_sub3_col (hIcc_sub3 s₀ ⟨le_rfl, hs₀_lt.le⟩)
      change spatialProj4 (spacetimePoint4 0 (η s₀)) ∈ W_sub2 at hx₀_sub2
      rw [spatialProj4_spacetimePoint4_e4] at hx₀_sub2
      exact hs₀_B.2 hx₀_sub2
    exact fun s hs => ⟨⟨hV_Q (hηV s hs), hη_not_sub2 s hs⟩, hXη_zero s hs⟩
  obtain ⟨W_tube, Z_ext, Φ_ext, hWt_open, hC_Wt, hWt_Q, hFlow_ext, hWt_inv, hOrig_ag, _, _⟩ :=
    compact_slice_periodic_killing_extension_e4
      S.isOpen_Ω₃ hW_orig_open hW_orig_sub_Ω S.isOpen_Q S.Q_sub_Ω₃
      hC_slice_cpt (fun _ hq => hq.1.1) hC_slice_cl
      S.horizon_data.vacuum.smooth S.horizon_data.vacuum.lorentzian
      hFlow_orig h_loc h_inv
  exact ⟨W_tube, Z_ext, Φ_ext, hWt_open, hC_Wt, hWt_Q, hW_sub2_sub3, hFlow_ext, hWt_inv, hOrig_ag⟩

/-- **Complete Closed-Ergoregion Assembly from Threshold Periodic-Flow Sweeps**:
assembles `NontrappingFreeErgoregionKillingExtension4 S` from a calibrated Hawking collar `C`,
a horizon axis zero `x_ax ∈ S.horizonCylinder` (`C.Z_col x_ax = 0`), and threshold periodic-flow
sweeps across `{X > δ}` for arbitrarily small `δ > 0`. -/
theorem nontrappingFreeErgoregionExtension_of_threshold_sweeps
    (C : CalibratedHawkingCollar4 S)
    (h_axis_H : ∃ x_ax ∈ S.horizonCylinder, C.Z_col x_ax = 0)
    (h_sweep : ∀ ε > 0,
      ∃ (δ : ℝ) (W_δ W_s : Set Vec3) (Z_δ : VecField4) (Φ_δ : ℝ → Vec4 → Vec4),
        δ ∈ Ioo (0 : ℝ) ε ∧
        IsOpen W_δ ∧ W_δ ⊆ S.Q ∧
        IsOpen W_s ∧ S.horizonSection3 ⊆ W_s ∧ W_s ⊆ C.W_col ∧
        IsStationaryEffectivePeriodicFlow4 Z_δ Φ_δ S.g (stationaryCylinder4 W_δ) ∧
        (∀ q ∈ W_δ,
          0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) ∧
          0 < orbitAreaInvariant4 stationaryVec4 Z_δ S.g (spacetimePoint4 0 q)) ∧
        {q ∈ S.Q | δ < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} ⊆ W_δ ∧
        (∀ x ∈ stationaryCylinder4
            (W_s ∩ {q ∈ S.Q | δ < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}),
          Z_δ x = C.Z_col x)) :
    Nonempty (NontrappingFreeErgoregionKillingExtension4 S) := by
  let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  let X₃ : Vec3 → ℝ := fun q => X (spacetimePoint4 0 q)
  let E₃ : Set Vec3 := {q ∈ S.Q | 0 < X₃ q}
  obtain ⟨q_base, Z₃, Φ₃, ⟨hq_base_col, hq_base_E₃⟩, hE₃_open, hE₃_conn, hE₃_cyl,
      hFlow₃, hag₃_col, hΦ₃_ergo, hOrb₃_open⟩ :=
    S.open_ergoregion_periodic_flow_of_threshold_sweeps C h_sweep
  have hx0_base_col : spacetimePoint4 0 q_base ∈ stationaryCylinder4 C.W_col := by
    change spatialProj4 (spacetimePoint4 0 q_base) ∈ C.W_col
    rwa [spatialProj4_spacetimePoint4_e4]
  have hrb_lt : |C.r_ext (spacetimePoint4 0 q_base)| < C.r_c :=
    C.r_ext_abs_lt _ hx0_base_col
  let r₃ : ℝ := (max (C.r_c / 2) |C.r_ext (spacetimePoint4 0 q_base)| + C.r_c) / 2
  have hr₃_pos : 0 < r₃ := by
    dsimp only [r₃]
    have h1 : C.r_c / 2 ≤ max (C.r_c / 2) |C.r_ext (spacetimePoint4 0 q_base)| := le_max_left _ _
    linarith [C.r_c_pos]
  have hr₃_lt_rc : r₃ < C.r_c := by
    dsimp only [r₃]
    have h1 : max (C.r_c / 2) |C.r_ext (spacetimePoint4 0 q_base)| < C.r_c :=
      max_lt (half_lt_self C.r_c_pos) hrb_lt
    linarith
  have hrb_lt_r3 : |C.r_ext (spacetimePoint4 0 q_base)| < r₃ := by
    dsimp only [r₃]
    have h1 : |C.r_ext (spacetimePoint4 0 q_base)| ≤
        max (C.r_c / 2) |C.r_ext (spacetimePoint4 0 q_base)| := le_max_right _ _
    linarith
  let r₂ : ℝ := r₃ / 2
  have hr₂_pos : 0 < r₂ := half_pos hr₃_pos
  have hr₂_lt_r₃ : r₂ < r₃ := half_lt_self hr₃_pos
  obtain ⟨W_sub2, hW_sub2_open, _, _, hH_sub2, _, hcl_sub2_col, hW_sub2_eq⟩ :=
    C.subcollar_exists r₂ ⟨hr₂_pos, lt_trans hr₂_lt_r₃ hr₃_lt_rc⟩
  obtain ⟨W_sub3, hW_sub3_open, hW_sub3_conn, hW_sub3_col, hH_sub3, _, hcl_sub3_col, hW_sub3_eq⟩ :=
    C.subcollar_exists r₃ ⟨hr₃_pos, hr₃_lt_rc⟩
  have hq_base_sub3 : q_base ∈ W_sub3 := by
    have hx : spacetimePoint4 0 q_base ∈ stationaryCylinder4 W_sub3 := by
      rw [hW_sub3_eq]; exact ⟨hx0_base_col, hrb_lt_r3⟩
    change spatialProj4 (spacetimePoint4 0 q_base) ∈ W_sub3 at hx
    rwa [spatialProj4_spacetimePoint4_e4] at hx
  obtain ⟨W_tube, Z_ext, Φ_ext, hWt_open, hC_Wt, hWt_Q, hW_sub2_sub3,
      hFlow_ext, hWt_inv, hOrig_ag⟩ :=
    S.ergosurface_compact_slice_extension C hr₂_pos hr₂_lt_r₃
      hW_sub2_open hH_sub2 hcl_sub2_col hW_sub2_eq
      hW_sub3_open hW_sub3_conn hcl_sub3_col hW_sub3_eq
      hq_base_sub3 hq_base_E₃ hFlow₃ hag₃_col hΦ₃_ergo
  have hW_sub3_inv : ∀ θ : ℝ, MapsTo (C.ΦZ_col θ)
      (stationaryCylinder4 W_sub3) (stationaryCylinder4 W_sub3) := by
    intro θ x hx
    rw [hW_sub3_eq] at hx ⊢
    exact ⟨C.stationary_periodic_flow.flow_maps θ hx.1,
      by rw [C.r_ext_axial θ x hx.1]; exact hx.2⟩
  obtain ⟨W_hor, hW_hor_open, hW_hor_conn, hW_hor_Q_conn, hH_Whor, hW_hor_sub3, hW_hor_inv⟩ :=
    S.exists_invariant_connected_horizon_collar C hW_sub3_open hW_sub3_col hH_sub3 hW_sub3_inv
  -- Choose `q_in ∈ W_hor ∩ E₃` near `q_H ∈ S.horizonSection3 ∩ {X₃ > 0}`
  obtain ⟨q_H, hq_H, hXH_pos⟩ := S.exists_horizon_ergoregion_point C
  rcases hq_H with ⟨u_H, hu_H, hq_H_eq⟩
  have hu_H_norm : ‖u_H‖ = 1 := hu_H
  let q_ray : ℝ → Vec3 := fun t => S.Ψ₃ ((1 + t) • u_H)
  have hray_in_rin : ∀ {t : ℝ}, 0 ≤ t → (1 + t) • u_H ∈ exteriorBall3 S.r_in := by
    intro t ht; change S.r_in < ‖(1 + t) • u_H‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_H_norm, mul_one]
    linarith [S.r_in_lt_one]
  have hray_cont0 : ContinuousAt q_ray 0 :=
    ContinuousAt.comp (x := (0 : ℝ))
      (S.Ψ₃_smooth.continuousOn.continuousAt
        ((isOpen_exteriorBall3_e3 S.r_in).mem_nhds (hray_in_rin le_rfl)))
      ((continuous_const.add continuous_id).smul continuous_const).continuousAt
  have hq_ray0 : q_ray 0 = q_H := by dsimp only [q_ray]; rw [add_zero, one_smul, hq_H_eq]
  have hX₃_cont : ContinuousOn X₃ S.Ω₃ := by
    have hfn : X₃ = fun q => S.g (spacetimePoint4 0 q) 0 0 :=
      funext fun q => S.killingNorm_stationary_eq_g00 _
    rw [hfn]
    exact (S.horizon_data.vacuum.smooth 0 0).continuousOn.comp
      (continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun q hq => hq
  have hXray_cont0 : ContinuousAt (fun t : ℝ => X₃ (q_ray t)) 0 :=
    (hX₃_cont.continuousAt (S.isOpen_Ω₃.mem_nhds (by
      rw [hq_ray0]; exact S.horizonSection3_sub_Ω₃ ⟨u_H, hu_H, hq_H_eq⟩))).comp hray_cont0
  have hev_in : ∀ᶠ t : ℝ in 𝓝 0, q_ray t ∈ W_hor ∧ 0 < X₃ (q_ray t) :=
    (hray_cont0.eventually (hW_hor_open.mem_nhds (by
      rw [hq_ray0]; exact hH_Whor ⟨u_H, hu_H, hq_H_eq⟩))).and
      (hXray_cont0.eventually (isOpen_Ioi.mem_nhds (by
        dsimp only; rw [hq_ray0]; exact hXH_pos)))
  obtain ⟨r_in_t, hr_in_pos, hball_in⟩ := Metric.eventually_nhds_iff.mp hev_in
  let t_in : ℝ := r_in_t / 2
  have ht_in_pos : 0 < t_in := half_pos hr_in_pos
  let q_in : Vec3 := q_ray t_in
  have hq_in_props : q_in ∈ W_hor ∧ 0 < X₃ q_in := by
    apply hball_in
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_in_pos]
    exact half_lt_self hr_in_pos
  have hq_in_Q : q_in ∈ S.Q := by
    rw [S.Q_eq_image]
    refine ⟨(1 + t_in) • u_H, ?_, rfl⟩
    change (1 : ℝ) < ‖(1 + t_in) • u_H‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_H_norm, mul_one]
    linarith
  have hq_in_E₃ : q_in ∈ E₃ := ⟨hq_in_Q, hq_in_props.2⟩
  -- Build `W_Q = connectedComponentIn (W_raw ∩ S.Q) q_in` and `W_tot = W_hor ∪ W_Q`
  let W_orig : Set Vec3 := W_sub3 ∪ E₃
  let W_raw : Set Vec3 := W_orig ∪ W_tube
  have hW_raw_open : IsOpen W_raw := (hW_sub3_open.union hE₃_open).union hWt_open
  have hW_raw_sub_Ω : W_raw ⊆ S.Ω₃ :=
    Set.union_subset (Set.union_subset (hW_sub3_col.trans C.W_col_sub)
      (fun _ hq => S.Q_sub_Ω₃ hq.1)) (hWt_Q.trans S.Q_sub_Ω₃)
  have hq_in_rawQ : q_in ∈ W_raw ∩ S.Q := ⟨Or.inl (Or.inr hq_in_E₃), hq_in_Q⟩
  let W_Q : Set Vec3 := connectedComponentIn (W_raw ∩ S.Q) q_in
  have hW_Q_open : IsOpen W_Q := isOpen_connectedComponentIn_vec3 (hW_raw_open.inter S.isOpen_Q) q_in
  have hW_Q_conn : IsConnected W_Q := ⟨⟨q_in, mem_connectedComponentIn hq_in_rawQ⟩,
    isPreconnected_connectedComponentIn⟩
  have hW_Q_sub_rawQ : W_Q ⊆ W_raw ∩ S.Q := connectedComponentIn_subset _ _
  have hW_hor_Q_sub_WQ : W_hor ∩ S.Q ⊆ W_Q :=
    hW_hor_Q_conn.isPreconnected.subset_connectedComponentIn ⟨hq_in_props.1, hq_in_Q⟩
      fun q hq => ⟨Or.inl (Or.inl (hW_hor_sub3 hq.1)), hq.2⟩
  have hE₃_sub_WQ : E₃ ⊆ W_Q :=
    hE₃_conn.isPreconnected.subset_connectedComponentIn hq_in_E₃
      fun q hq => ⟨Or.inl (Or.inr hq), hq.1⟩
  let W_tot : Set Vec3 := W_hor ∪ W_Q
  have hW_tot_open : IsOpen W_tot := hW_hor_open.union hW_Q_open
  have hW_tot_sub_raw : W_tot ⊆ W_raw :=
    Set.union_subset (fun _ hq => Or.inl (Or.inl (hW_hor_sub3 hq)))
      (fun _ hq => (hW_Q_sub_rawQ hq).1)
  have hW_tot_sub_Ω : W_tot ⊆ S.Ω₃ := hW_tot_sub_raw.trans hW_raw_sub_Ω
  have hW_tot_conn : IsConnected W_tot :=
    ⟨⟨q_in, Or.inl hq_in_props.1⟩,
     hW_hor_conn.isPreconnected.union'
       ⟨q_in, hq_in_props.1, mem_connectedComponentIn hq_in_rawQ⟩
       hW_Q_conn.isPreconnected⟩
  have hW_tot_inter_Q : W_tot ∩ S.Q = W_Q := by
    ext q; constructor
    · rintro ⟨hq_hor | hq_WQ, hq_Q⟩
      · exact hW_hor_Q_sub_WQ ⟨hq_hor, hq_Q⟩
      · exact hq_WQ
    · intro hq_WQ
      exact ⟨Or.inr hq_WQ, (hW_Q_sub_rawQ hq_WQ).2⟩
  have hW_tot_Q_conn : IsConnected (W_tot ∩ S.Q) := by
    rw [hW_tot_inter_Q]; exact hW_Q_conn
  have hH_Wtot : S.horizonSection3 ⊆ W_tot := hH_Whor.trans subset_union_left
  have hcl_sub_WQ : S.closedErgoregion ⊆ stationaryCylinder4 (W_tot ∩ S.Q) := by
    rw [hW_tot_inter_Q]
    rintro x ⟨hx_E, hX_nn⟩
    let q : Vec3 := spatialProj4 x
    have hq_Q : q ∈ S.Q := hx_E
    have hXq_nn : 0 ≤ X₃ q := by
      have hEq := S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hq_Q) (x 0)
      rw [spacetimePoint4_spatialProj4_e4] at hEq
      dsimp only [X₃, X, q]; rwa [← hEq]
    have hq_rawQ : q ∈ W_raw ∩ S.Q := by
      refine ⟨?_, hq_Q⟩
      rcases lt_or_eq_of_le hXq_nn with hpos | hzero
      · exact Or.inl (Or.inr ⟨hq_Q, hpos⟩)
      · by_cases hsub2 : q ∈ W_sub2
        · exact Or.inl (Or.inl (hW_sub2_sub3 hsub2))
        · exact Or.inr (hC_Wt ⟨⟨hq_Q, hsub2⟩, hzero.symm⟩)
    have hq_cl_E₃ : q ∈ closure E₃ := by
      have hx0_cl : spacetimePoint4 0 q ∈ closure (stationaryCylinder4 E₃) := by
        rw [hE₃_cyl]
        exact S.closedErgoregion_sub_closure_openErgoregion ⟨hq_Q, hXq_nn⟩
      have himg := image_closure_subset_closure_image continuous_spatialProj4_e4
        ⟨spacetimePoint4 0 q, hx0_cl, spatialProj4_spacetimePoint4_e4 0 q⟩
      exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy) himg
    let C_q : Set Vec3 := connectedComponentIn (W_raw ∩ S.Q) q
    have hCq_open : IsOpen C_q :=
      isOpen_connectedComponentIn_vec3 (hW_raw_open.inter S.isOpen_Q) q
    obtain ⟨w, hw_Cq, hw_E₃⟩ :=
      mem_closure_iff.mp hq_cl_E₃ C_q hCq_open (mem_connectedComponentIn hq_rawQ)
    have hEq_comp : C_q = W_Q :=
      (connectedComponentIn_eq hw_Cq).trans (connectedComponentIn_eq (hE₃_sub_WQ hw_E₃)).symm
    change q ∈ W_Q
    rw [← hEq_comp]
    exact mem_connectedComponentIn hq_rawQ
  -- Flow invariance of `W_tot` under `Φ_ext`
  have hrawQ_maps : ∀ τ : ℝ, MapsTo (Φ_ext τ)
      (stationaryCylinder4 (W_raw ∩ S.Q)) (stationaryCylinder4 (W_raw ∩ S.Q)) := by
    intro τ x ⟨hx_raw, hx_Q⟩
    rcases hx_raw with (hx_sub3 | hx_E₃) | hx_Wt
    · have hx_orig : x ∈ stationaryCylinder4 W_orig := Or.inl hx_sub3
      have hx_col : x ∈ stationaryCylinder4 C.W_col := hW_sub3_col hx_sub3
      rw [(hOrig_ag x hx_orig).2 τ, (hag₃_col x hx_col).2 τ]
      exact ⟨Or.inl (Or.inl (hW_sub3_inv τ hx_sub3)),
        (S.periodic_flow_preserves_exterior C.W_col_sub C.effective_periodic_flow
          ⟨hx_col, hx_Q⟩ τ).2⟩
    · have hx_orig : x ∈ stationaryCylinder4 W_orig := Or.inr hx_E₃
      rw [(hOrig_ag x hx_orig).2 τ]
      have hxE : x ∈ stationaryCylinder4 E₃ := hx_E₃
      rw [hE₃_cyl] at hxE
      have hmem : Φ₃ τ x ∈ stationaryCylinder4 E₃ := by
        rw [hE₃_cyl]; exact hΦ₃_ergo τ hxE
      exact ⟨Or.inl (Or.inr hmem), hmem.1⟩
    · have hmem := hWt_inv τ x hx_Wt
      exact ⟨Or.inr hmem, hWt_Q hmem⟩
  have hWQ_maps : ∀ τ : ℝ, MapsTo (Φ_ext τ)
      (stationaryCylinder4 W_Q) (stationaryCylinder4 W_Q) := by
    intro τ x hx_WQ
    have hx_raw : x ∈ stationaryCylinder4 W_raw := (hW_Q_sub_rawQ hx_WQ).1
    have horb_cont : Continuous (fun u : ℝ => spatialProj4 (Φ_ext u x)) :=
      continuous_spatialProj4_e4.comp
        (Differentiable.continuous fun u =>
          (hasDerivAt_stationaryEffectivePeriodicFlow4 hFlow_ext hx_raw u).differentiableAt)
    have hseg_sub : (fun u : ℝ => spatialProj4 (Φ_ext u x)) '' Set.uIcc 0 τ ⊆ W_raw ∩ S.Q := by
      rintro _ ⟨u, _, rfl⟩; exact hrawQ_maps u (hW_Q_sub_rawQ hx_WQ)
    have h0_img : spatialProj4 x ∈ (fun u : ℝ => spatialProj4 (Φ_ext u x)) '' Set.uIcc 0 τ :=
      ⟨0, Set.left_mem_uIcc, by dsimp only; rw [hFlow_ext.flow_zero x hx_raw]⟩
    have hsub :=
      (isPreconnected_uIcc.image _ horb_cont.continuousOn).subset_connectedComponentIn
        h0_img hseg_sub
    rw [← connectedComponentIn_eq hx_WQ] at hsub
    exact hsub ⟨τ, Set.right_mem_uIcc, rfl⟩
  have hag_Whor : ∀ x ∈ stationaryCylinder4 W_hor,
      Z_ext x = C.Z_col x ∧ ∀ θ : ℝ, Φ_ext θ x = C.ΦZ_col θ x := by
    intro x hx
    have hx_sub3 : x ∈ stationaryCylinder4 W_sub3 := hW_hor_sub3 hx
    have hx_col : x ∈ stationaryCylinder4 C.W_col := hW_sub3_col hx_sub3
    obtain ⟨hZ1, hΦ1⟩ := hOrig_ag x (Or.inl hx_sub3)
    obtain ⟨hZ2, hΦ2⟩ := hag₃_col x hx_col
    exact ⟨hZ1.trans hZ2, fun θ => (hΦ1 θ).trans (hΦ2 θ)⟩
  have hWtot_maps : ∀ τ : ℝ, MapsTo (Φ_ext τ)
      (stationaryCylinder4 W_tot) (stationaryCylinder4 W_tot) := by
    intro τ x hx
    rcases hx with hx_hor | hx_WQ
    · left
      rw [(hag_Whor x hx_hor).2 τ]
      exact hW_hor_inv τ hx_hor
    · exact Or.inr (hWQ_maps τ hx_WQ)
  have hH_maps_ext : ∀ θ : ℝ, MapsTo (Φ_ext θ) S.horizonCylinder S.horizonCylinder := by
    intro θ x hxH
    rw [(hag_Whor x (hH_Whor hxH)).2 θ]
    exact C.effective_periodic_flow.horizon_mapsTo θ hxH
  have hH_eff_ext : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ S.horizonCylinder, Φ_ext θ x ≠ x := by
    intro θ hθ
    obtain ⟨x, hxH, hne⟩ := C.effective_periodic_flow.flow_effective_on_horizon θ hθ
    exact ⟨x, hxH, by rw [(hag_Whor x (hH_Whor hxH)).2 θ]; exact hne⟩
  have hFlow_tot_stat : IsStationaryEffectivePeriodicFlow4 Z_ext Φ_ext S.g
      (stationaryCylinder4 W_tot) :=
    stationaryPeriodicFlow_restrict hW_tot_sub_raw hFlow_ext hWtot_maps
      fun θ hθ => by
        obtain ⟨x, hxH, hne⟩ := hH_eff_ext θ hθ
        exact ⟨x, hH_Wtot hxH, hne⟩
  have hEff_tot : IsEffectivePeriodicKillingFlow4 S.g stationaryVec4 stationaryFlow4
      Z_ext Φ_ext (stationaryCylinder4 W_tot) S.horizonCylinder :=
    hFlow_tot_stat.toEffectivePeriodicKillingFlow4 hW_tot_open
      (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hx => hW_tot_sub_Ω hx)
      (fun x hx => S.horizon_data.vacuum.lorentzian x (hW_tot_sub_Ω hx))
      (fun _ hx => hH_Wtot hx) hH_maps_ext hH_eff_ext
  have hDeg_tot : IsDegenerateKillingHorizon4 S.g
      (fun x => stationaryVec4 x - C.Ω_rot • Z_ext x)
      (stationaryCylinder4 W_tot) S.horizonCylinder :=
    S.degenerateKillingHorizon_of_agree_on_collar C hW_tot_open hW_tot_sub_Ω
      hW_hor_open hH_Whor subset_union_left (hW_hor_sub3.trans hW_sub3_col)
      hFlow_tot_stat.smooth_Z hFlow_tot_stat.killing_Z (fun x hx => (hag_Whor x hx).1)
  obtain ⟨x_ax, hx_ax_H, hZ_ax_col⟩ := h_axis_H
  have hx_ax_tot : x_ax ∈ stationaryCylinder4 W_tot := hH_Wtot hx_ax_H
  have hZ_ax_ext : Z_ext x_ax = 0 := (hag_Whor x_ax (hH_Whor hx_ax_H)).1.trans hZ_ax_col
  have hCirc : SatisfiesPapapetrouCircularity4 stationaryVec4 Z_ext S.g
      (stationaryCylinder4 W_tot) :=
    (S.circularity_of_connected_axis_zero hW_tot_open hW_tot_conn hW_tot_sub_Ω
      hFlow_tot_stat.smooth_Z hFlow_tot_stat.killing_Z hFlow_tot_stat.commutes_stationary
      hx_ax_tot hZ_ax_ext).1
  have hPos_closed : ∀ x ∈ S.closedErgoregion,
      0 < killingNorm4 Z_ext S.g x ∧ 0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x := by
    intro x hx_cl
    have hx_WQ : x ∈ stationaryCylinder4 (W_tot ∩ S.Q) := hcl_sub_WQ hx_cl
    rcases lt_or_eq_of_le hx_cl.2 with hpos | hzero
    · have hx_open : x ∈ S.openErgoregion := ⟨hx_cl.1, hpos⟩
      have hx_E₃ : x ∈ stationaryCylinder4 E₃ := by rwa [hE₃_cyl]
      have hZ_eq : Z_ext x = Z₃ x := (hOrig_ag x (Or.inr hx_E₃)).1
      have horb_pos : 0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x := by
        unfold orbitAreaInvariant4 killingNorm4; rw [hZ_eq]
        exact hOrb₃_open x hx_open
      have hZ_ne : Z_ext x ≠ 0 := by
        intro h0
        unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 at horb_pos
        simp only [h0, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0),
          sub_self, lt_self_iff_false] at horb_pos
      exact ⟨S.periodic_killing_spacelike_on_exterior_of_ne_zero hW_tot_sub_Ω hEff_tot
        ⟨hx_WQ.1, hx_cl.1⟩ hZ_ne, horb_pos⟩
    · obtain ⟨_, hZZ_pos, _, hW_pos⟩ :=
        S.ergosurface_orbit_area_pos_of_periodic_flow hW_tot_open hW_tot_conn hW_tot_sub_Ω
          hEff_tot hx_ax_tot hZ_ax_ext ⟨hx_WQ.1, hx_cl.1⟩ hzero.symm
      exact ⟨hZZ_pos, hW_pos⟩
  have hZ_ext_time : ∀ q ∈ W_tot, ∀ t : ℝ,
      Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q) :=
    stationaryEffectivePeriodicFlow4_time_indep hW_tot_open hFlow_tot_stat
  exact ⟨{
    open_ergoregion_connected := S.isConnected_openErgoregion
    closed_ergoregion_connected := S.isConnected_closedErgoregion
    closed_ergoregion_sub_closure_open := S.closedErgoregion_sub_closure_openErgoregion
    W_tot := W_tot
    W_tot_open := hW_tot_open
    W_tot_connected := hW_tot_conn
    W_tot_inter_Q_connected := hW_tot_Q_conn
    W_tot_sub := hW_tot_sub_Ω
    horizon_sub_W_tot := hH_Wtot
    closed_ergoregion_sub_W_tot := hcl_sub_WQ
    Z := Z_ext
    ΦZ := Φ_ext
    Ω_rot := C.Ω_rot
    Ω_rot_ne_zero := C.Ω_rot_ne_zero
    periodic_flow := hEff_tot
    degenerate_killing_horizon := hDeg_tot
    circularity := hCirc
    spacelike_and_orbit_area_pos_on_open_ergoregion :=
      fun x hx => hPos_closed x ⟨hx.1, hx.2.le⟩
    everywhere_locally_timelike_killing :=
      S.locally_timelike_killing_of_closed_ergoregion_pos
        hW_tot_open hW_tot_sub_Ω hcl_sub_WQ
        hFlow_tot_stat.smooth_Z hFlow_tot_stat.killing_Z hZ_ext_time hPos_closed
  }⟩

end NontrappingFreeRotatingDegenerateVacuumExterior4

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
