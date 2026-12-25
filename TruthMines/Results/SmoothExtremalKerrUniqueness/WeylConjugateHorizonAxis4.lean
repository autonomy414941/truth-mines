module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylConjugatePotential4

/-!
# Covariant `σ_3²` Horizon Cancellation, Global `C^∞` Weyl Potential `z_Weyl`, & Axis Decomposition

Completes Stage IIa (Milestones 2 & 3) of `SmoothExtremalKerrUniqueness`:

1. **1-Order & 2-Order Spherical Tubular Hadamard Factorization (`tubular_hadamard_one3`,
   `tubular_hadamard_two3`)**:
   Using `radInterpSin3 θ u = (cos² θ) • radialProj3 u + (sin² θ) • u` on `tubShell3 r_hor`,
   factors `C^∞` functions vanishing to first or second order on `unitSphere3` by
   `euclidNorm3 u - 1` (and `(euclidNorm3 u - 1) ^ 2`) without shrinking `tubShell3 r_hor`.
2. **Covariant `σ_3²` Horizon Cancellation (`exists_horizon_weyl_collar_factorization4`)**:
   Constructs an `S¹`-invariant open horizon collar `W_hor` on which `W₃ = σ_3² * W_til₃`
   (`W_til₃(S₀.Ψ₃ w) = 4 * (1 - y_S w ^ 2)`) and `B_σ(0, q) γ = σ_3 q * N_B q γ`, splitting
   `weylConjugateOneForm4` into `N_B` (already `C^∞` across `∂Q` and both `κ = 0` pole corners) plus
   `crossQuotientForm4 ... W_til₄`, and verifies `(∂_2² + ∂_3²)(W_til₄ ∘ Φ_chart)(0) > 0` at every
   horizon–axis pole corner.
3. **Global Smooth Integration, Horizon Radial Jet, & Two-Component Axis Calibration
   (`WeylConjugatePotentialData4`, `exists_weyl_conjugate_potential_data4`)**:
   Glues all local `C^∞` witnesses across `W_ball' = S₀.Ψ₃ '' exteriorBall3 r_ball'` via
   `exists_smooth_extension_from_open_dense3`, integrates via `exists_smooth_potential_on_exteriorBall3`
   to obtain `z_Weyl ∈ C^∞(W_ball')` with `z_Weyl|_{∂Q} ≡ 0`, outward null radial derivative
   `2 * y_W w / (1 + y_W w ^ 2)`, `fderiv ℝ z_Weyl q ≠ 0` on `(S₀.Q ∪ ∂Q) ∩ Axis₃`, and decomposes
   `{q ∈ S₀.Q | A.Z (0, q) = 0} = Γ_+ ⊔ Γ_-` with `z_Weyl > 0`, `u₃ ≡ +4 M a_W` on `Γ_+` and
   `z_Weyl < 0`, `u₃ ≡ -4 M a_W` on `Γ_-`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4

/-! ### 1. 1-order & 2-order tubular Hadamard factorization on `tubShell3` -/

/-- Smooth radial interpolation `(cos² θ) • radialProj3 u + (sin² θ) • u` between `radialProj3 u`
(`θ = 0`) and `u` (`θ = π / 2`) keeping every `u ∈ tubShell3 r_hor` inside `tubShell3 r_hor`. -/
def radInterpSin3 (θ : ℝ) (u : Vec3) : Vec3 :=
  (Real.cos θ ^ 2) • radialProj3 u + (Real.sin θ ^ 2) • u

lemma radInterpSin3_eq_smul_radialProj3 {u : Vec3} (hu : 0 < euclidNormSq3 u) (θ : ℝ) :
    radInterpSin3 θ u = (1 + (Real.sin θ ^ 2) * (euclidNorm3 u - 1)) • radialProj3 u := by
  have hn_pos : 0 < euclidNorm3 u := Real.sqrt_pos.mpr hu
  have hu_eq : u = (euclidNorm3 u) • radialProj3 u := by
    ext i; dsimp [radialProj3]; simp [mul_inv_cancel_left₀ (ne_of_gt hn_pos)]
  have hu_smul : (Real.sin θ ^ 2) • u = (Real.sin θ ^ 2 * euclidNorm3 u) • radialProj3 u := by
    conv_lhs => rw [hu_eq]
    rw [smul_smul]
  ext i
  dsimp only [radInterpSin3]
  rw [hu_smul]
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (radialProj3 u i) * Real.cos_sq_add_sin_sq θ

lemma radInterpSin3_mem_tubShell3 {r_hor : ℝ} (hr_pos : 0 < r_hor) (hr_le : r_hor ≤ 1 / 4)
    (θ : ℝ) {u : Vec3} (hu : u ∈ tubShell3 r_hor) :
    radInterpSin3 θ u ∈ tubShell3 r_hor := by
  have hu_half : u ∈ exteriorBall3 (1 / 2 : ℝ) :=
    tubShell3_sub_exteriorBall3_half (hr_le.trans (by norm_num)) hu
  have hsq_pos : 0 < euclidNormSq3 u := euclidNormSq3_pos_of_mem_exteriorBall3 hu_half
  rw [radInterpSin3_eq_smul_radialProj3 hsq_pos θ]
  have hw : radialProj3 u ∈ unitSphere3 := radialProj3_mem_unitSphere3 hsq_pos
  have hw1 : euclidNormSq3 (radialProj3 u) = 1 := hw
  have habs_lt : |euclidNorm3 u - 1| < r_hor := hu
  have hsin_bounds : 0 ≤ Real.sin θ ^ 2 ∧ Real.sin θ ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, Real.sin_sq_le_one θ⟩
  let c : ℝ := 1 + (Real.sin θ ^ 2) * (euclidNorm3 u - 1)
  have hc_pos : 0 < c := by
    have hlo : -(1 / 4 : ℝ) < euclidNorm3 u - 1 := by
      have := (abs_lt.mp habs_lt).1; linarith
    dsimp only [c]; nlinarith [hsin_bounds.1, hsin_bounds.2]
  change |euclidNorm3 (c • radialProj3 u) - 1| < r_hor
  have hnorm_smul : euclidNorm3 (c • radialProj3 u) = c := by
    unfold euclidNorm3
    rw [euclidNormSq3_smul, hw1, mul_one, Real.sqrt_sq (le_of_lt hc_pos)]
  rw [hnorm_smul]
  have hsub : c - 1 = (Real.sin θ ^ 2) * (euclidNorm3 u - 1) := by dsimp only [c]; ring
  rw [hsub, abs_mul, abs_of_nonneg hsin_bounds.1]
  calc (Real.sin θ ^ 2) * |euclidNorm3 u - 1|
      ≤ 1 * |euclidNorm3 u - 1| := mul_le_mul_of_nonneg_right hsin_bounds.2 (abs_nonneg _)
    _ < r_hor := by simpa using habs_lt

lemma contDiffOn_radInterpSin3 {r_hor : ℝ} (hr_le : r_hor ≤ 1 / 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => radInterpSin3 p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ tubShell3 r_hor) := by
  have hsub : tubShell3 r_hor ⊆ exteriorBall3 (1 / 2 : ℝ) :=
    tubShell3_sub_exteriorBall3_half (hr_le.trans (by norm_num))
  have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Real.cos p.1 ^ 2)
      ((Set.univ : Set ℝ) ×ˢ tubShell3 r_hor) :=
    ((Real.contDiff_cos.pow 2).comp (contDiff_fst (E := ℝ) (F := Vec3))).contDiffOn
  have hs2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Real.sin p.1 ^ 2)
      ((Set.univ : Set ℝ) ×ˢ tubShell3 r_hor) :=
    ((Real.contDiff_sin.pow 2).comp (contDiff_fst (E := ℝ) (F := Vec3))).contDiffOn
  have hrad : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => radialProj3 p.2)
      ((Set.univ : Set ℝ) ×ˢ tubShell3 r_hor) :=
    (contDiffOn_radialProj3.mono hsub).comp (contDiff_snd (E := ℝ) (F := Vec3)).contDiffOn
      fun _ hp => hp.2
  have hsnd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2)
      ((Set.univ : Set ℝ) ×ˢ tubShell3 r_hor) :=
    (contDiff_snd (E := ℝ) (F := Vec3)).contDiffOn
  exact (hc2.smul hrad).add (hs2.smul hsnd)

/-- 1-order spherical tubular Hadamard factorization on `tubShell3 r_hor` (`0 < r_hor ≤ 1 / 4`):
if `F` is `C^∞` on `tubShell3 r_hor` and vanishes on `unitSphere3`, then
`F u = (euclidNorm3 u - 1) * Q_F u` for a `C^∞` function `Q_F` on `tubShell3 r_hor` satisfying
`Q_F w = fderiv ℝ F w w` on `unitSphere3`. -/
lemma tubular_hadamard_one3
    {r_hor : ℝ} (hr_pos : 0 < r_hor) (hr_le : r_hor ≤ 1 / 4)
    {F : Vec3 → ℝ} (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (tubShell3 r_hor))
    (hF_sph : ∀ w ∈ unitSphere3, F w = 0) :
    ∃ Q_F : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Q_F (tubShell3 r_hor) ∧
      (∀ u ∈ tubShell3 r_hor, F u = (euclidNorm3 u - 1) * Q_F u) ∧
      (∀ w ∈ unitSphere3, Q_F w = fderiv ℝ F w w) := by
  let Sh := tubShell3 r_hor
  have hSh_open : IsOpen Sh := isOpen_tubShell3 r_hor
  have hSh_half : Sh ⊆ exteriorBall3 (1 / 2 : ℝ) :=
    tubShell3_sub_exteriorBall3_half (hr_le.trans (by norm_num))
  have hfd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) Sh :=
    hF_cd.fderiv_of_isOpen hSh_open (by simp)
  have hrad_cd : ContDiffOn ℝ (⊤ : ℕ∞) radialProj3 Sh := contDiffOn_radialProj3.mono hSh_half
  have hinterp_cd := contDiffOn_radInterpSin3 hr_le
  have hinterp_maps : MapsTo (fun p : ℝ × Vec3 => radInterpSin3 p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Sh) Sh :=
    fun ⟨θ, u⟩ ⟨_, hu⟩ => radInterpSin3_mem_tubShell3 hr_pos hr_le θ hu
  let I_F : ℝ × Vec3 → ℝ := fun p =>
    2 * Real.sin p.1 * Real.cos p.1 * fderiv ℝ F (radInterpSin3 p.1 p.2) (radialProj3 p.2)
  have hI_cd : ContDiffOn ℝ (⊤ : ℕ∞) I_F ((Set.univ : Set ℝ) ×ˢ Sh) := by
    have htrig : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => 2 * Real.sin p.1 * Real.cos p.1)
        ((Set.univ : Set ℝ) ×ˢ Sh) :=
      (((contDiff_const.mul Real.contDiff_sin).mul Real.contDiff_cos).comp
        (contDiff_fst (E := ℝ) (F := Vec3))).contDiffOn
    have hfd_comp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => fderiv ℝ F (radInterpSin3 p.1 p.2))
        ((Set.univ : Set ℝ) ×ˢ Sh) := hfd_cd.comp hinterp_cd hinterp_maps
    have hrad_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => radialProj3 p.2)
        ((Set.univ : Set ℝ) ×ˢ Sh) :=
      hrad_cd.comp (contDiff_snd (E := ℝ) (F := Vec3)).contDiffOn fun _ hp => hp.2
    exact htrig.mul (hfd_comp.clm_apply hrad_comp)
  let Q_F : Vec3 → ℝ := fun u => ∫ θ in (0 : ℝ)..(Real.pi / 2), I_F (θ, u)
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_F Sh :=
    contDiffOn_top_intervalIntegral_fin hSh_open hI_cd 0 (Real.pi / 2)
  have hsin2_hd : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    intro θ
    have h1 := (Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_sin θ)
    exact (h1.congr_of_eventuallyEq
      (Eventually.of_forall fun t => sq (Real.sin t))).congr_deriv (by ring)
  have hfac : ∀ u ∈ Sh, F u = (euclidNorm3 u - 1) * Q_F u := by
    intro u hu
    have hsq_pos : 0 < euclidNormSq3 u := euclidNormSq3_pos_of_mem_exteriorBall3 (hSh_half hu)
    let g_θ : ℝ → ℝ := fun θ => F (radInterpSin3 θ u)
    have hg_hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt g_θ ((euclidNorm3 u - 1) * I_F (θ, u)) θ := by
      intro θ _
      let v_θ := radInterpSin3 θ u
      have hv_Sh : v_θ ∈ Sh := radInterpSin3_mem_tubShell3 hr_pos hr_le θ hu
      have hdF : DifferentiableAt ℝ F v_θ :=
        ((hF_cd.contDiffAt (hSh_open.mem_nhds hv_Sh)).of_le (by simp)).differentiableAt one_ne_zero
      have hcurve_hd : HasDerivAt (fun t : ℝ => radInterpSin3 t u)
          ((2 * Real.sin θ * Real.cos θ * (euclidNorm3 u - 1)) • radialProj3 u) θ := by
        have hfn : (fun t : ℝ => radInterpSin3 t u) =
            fun t : ℝ => (1 + (Real.sin t ^ 2) * (euclidNorm3 u - 1)) • radialProj3 u := by
          ext t; rw [radInterpSin3_eq_smul_radialProj3 hsq_pos t]
        rw [hfn]
        simpa using (((hsin2_hd θ).mul_const (euclidNorm3 u - 1)).const_add 1).smul_const
          (radialProj3 u)
      have hc := hdF.hasFDerivAt.comp_hasDerivAt θ hcurve_hd
      refine hc.congr_deriv ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [I_F]; ring
    have hcont : Continuous (fun θ : ℝ => (euclidNorm3 u - 1) * I_F (θ, u)) :=
      continuous_const.mul (hI_cd.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun θ => ⟨trivial, hu⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_hd (hcont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hftc
    have hg0 : g_θ 0 = 0 := by
      have hr0 : radInterpSin3 0 u = radialProj3 u := by
        ext i; simp [radInterpSin3]
      dsimp [g_θ]; rw [hr0]; exact hF_sph _ (radialProj3_mem_unitSphere3 hsq_pos)
    have hg1 : g_θ (Real.pi / 2) = F u := by
      have hr1 : radInterpSin3 (Real.pi / 2) u = u := by
        ext i; simp [radInterpSin3, Real.cos_pi_div_two, Real.sin_pi_div_two]
      dsimp [g_θ]; rw [hr1]
    rw [hg0, hg1, sub_zero] at hftc
    exact hftc.symm
  have hsph_val : ∀ w ∈ unitSphere3, Q_F w = fderiv ℝ F w w := by
    intro w hw
    have hrad_w : radialProj3 w = w := radialProj3_eq_self hw
    have hint_w : ∀ θ : ℝ, radInterpSin3 θ w = w := by
      intro θ
      have hw1 : euclidNormSq3 w = 1 := hw
      have hsq_pos : 0 < euclidNormSq3 w := by linarith
      rw [radInterpSin3_eq_smul_radialProj3 hsq_pos θ, hrad_w]
      have hn1 : euclidNorm3 w = 1 := by simp [euclidNorm3, hw1]
      rw [hn1]; simp
    dsimp only [Q_F, I_F]
    simp_rw [hint_w, hrad_w, intervalIntegral.integral_mul_const]
    have hint_trig : (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * Real.sin θ * Real.cos θ) = 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Real.pi / 2)
        (fun θ _ => hsin2_hd θ)
        (((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).intervalIntegrable _ _)
      simpa [Real.sin_pi_div_two] using hftc
    rw [hint_trig, one_mul]
  exact ⟨Q_F, hQ_cd, hfac, hsph_val⟩

private lemma exists_ball_contDiffOn_two_zero {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    ∃ r > (0 : ℝ), ContDiffOn ℝ 2 g (Metric.ball 0 r) := by
  obtain ⟨U, hU_nhds, hg_U⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  exact ⟨r, hr_pos, hg_U.mono hr_sub⟩

/-- 1D second derivative at `0` of a function locally equal to `t ^ 2 * g t`:
`deriv (deriv f) 0 = 2 * g 0`. -/
lemma second_deriv_sq_mul_zero
    {f g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hev : f =ᶠ[nhds (0 : ℝ)] fun t : ℝ => t ^ 2 * g t) :
    deriv (deriv f) 0 = 2 * g 0 := by
  obtain ⟨r, hr_pos, hr_eq⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r₁, hr₁_pos, hg_cd_on⟩ := exists_ball_contDiffOn_two_zero hg
  let δ := min r r₁
  have hδ_pos : 0 < δ := lt_min hr_pos hr₁_pos
  have hball_open : IsOpen (Metric.ball (0 : ℝ) δ) := Metric.isOpen_ball
  have hg_cd : ContDiffOn ℝ 2 g (Metric.ball 0 δ) :=
    hg_cd_on.mono fun t ht => Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
  have hd_g : ∀ t ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ g t := fun t ht =>
    ((hg_cd.contDiffAt (hball_open.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
  have hd1 : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun s : ℝ => s ^ 2 * g s) (2 * t * g t + t ^ 2 * deriv g t) t := by
    intro t ht
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa [sq] using ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).congr_deriv (by dsimp; ring)
    exact (hsq.fun_mul (hd_g t ht).hasDerivAt).congr_deriv (by ring)
  have hev_ball : f =ᶠ[nhds (0 : ℝ)] fun s : ℝ => s ^ 2 * g s := by
    filter_upwards [hball_open.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
    exact hr_eq (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
  have hev_d1 : deriv f =ᶠ[nhds (0 : ℝ)] fun t : ℝ => 2 * t * g t + t ^ 2 * deriv g t := by
    have h1 : deriv f =ᶠ[nhds (0 : ℝ)] deriv (fun s : ℝ => s ^ 2 * g s) := hev_ball.deriv
    refine h1.trans ?_
    filter_upwards [hball_open.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
    exact (hd1 t ht).deriv
  rw [hev_d1.deriv_eq]
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ_pos
  have hg'_diff0 : DifferentiableAt ℝ (deriv g) 0 := by
    have hca := hg_cd.contDiffAt (hball_open.mem_nhds h0_ball)
    have heq_d : deriv g = fun s => fderiv ℝ g s 1 := by ext s; rfl
    rw [heq_d]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have ht1 : HasDerivAt (fun t : ℝ => 2 * t * g t) (2 * g 0) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    simpa using hlin.fun_mul (hd_g 0 h0_ball).hasDerivAt
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2 * deriv g t) 0 0 := by
    have hsq0 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
      simpa [sq] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
    simpa using hsq0.fun_mul hg'_diff0.hasDerivAt
  simpa using (ht1.fun_add ht2).deriv

/-- 1D second derivative at `0` of `a t * b t` when `a 0 = 0`, `deriv a 0 = 0`, and `b 0 = 0`. -/
lemma second_deriv_mul_vanish_zero
    {f a b : ℝ → ℝ} (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0)
    (ha0 : a 0 = 0) (hda0 : deriv a 0 = 0) (hb0 : b 0 = 0)
    (hev : f =ᶠ[nhds (0 : ℝ)] fun t : ℝ => a t * b t) :
    deriv (deriv f) 0 = 0 := by
  obtain ⟨r, hr_pos, hr_eq⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨ra, hra_pos, ha_on⟩ := exists_ball_contDiffOn_two_zero ha
  obtain ⟨rb, hrb_pos, hb_on⟩ := exists_ball_contDiffOn_two_zero hb
  let δ := min r (min ra rb)
  have hδ_pos : 0 < δ := lt_min hr_pos (lt_min hra_pos hrb_pos)
  have hball_open : IsOpen (Metric.ball (0 : ℝ) δ) := Metric.isOpen_ball
  have ha_cd : ContDiffOn ℝ 2 a (Metric.ball 0 δ) :=
    ha_on.mono fun t ht => Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp ht) ((min_le_right _ _).trans (min_le_left _ _)))
  have hb_cd : ContDiffOn ℝ 2 b (Metric.ball 0 δ) :=
    hb_on.mono fun t ht => Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp ht) ((min_le_right _ _).trans (min_le_right _ _)))
  have hda : ∀ t ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ a t := fun t ht =>
    ((ha_cd.contDiffAt (hball_open.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
  have hdb : ∀ t ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ b t := fun t ht =>
    ((hb_cd.contDiffAt (hball_open.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
  have hev_d1 : deriv f =ᶠ[nhds (0 : ℝ)] fun t : ℝ => deriv a t * b t + a t * deriv b t := by
    have h1 : deriv f =ᶠ[nhds (0 : ℝ)] deriv (fun t : ℝ => a t * b t) := by
      refine Filter.EventuallyEq.deriv ?_
      filter_upwards [hball_open.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
      exact hr_eq (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
    refine h1.trans ?_
    filter_upwards [hball_open.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
    exact ((hda t ht).hasDerivAt.fun_mul (hdb t ht).hasDerivAt).deriv
  rw [hev_d1.deriv_eq]
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ_pos
  have ha'_diff0 : DifferentiableAt ℝ (deriv a) 0 := by
    have hca := ha_cd.contDiffAt (hball_open.mem_nhds h0_ball)
    have heq_d : deriv a = fun s => fderiv ℝ a s 1 := by ext s; rfl
    rw [heq_d]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hb'_diff0 : DifferentiableAt ℝ (deriv b) 0 := by
    have hcb := hb_cd.contDiffAt (hball_open.mem_nhds h0_ball)
    have heq_d : deriv b = fun s => fderiv ℝ b s 1 := by ext s; rfl
    rw [heq_d]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hcb.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hsum := (ha'_diff0.hasDerivAt.fun_mul (hdb 0 h0_ball).hasDerivAt).fun_add
    ((hda 0 h0_ball).hasDerivAt.fun_mul hb'_diff0.hasDerivAt)
  rw [hsum.deriv, ha0, hda0, hb0]; ring

/-- Second coordinate partial `pderiv4 a (pderiv4 a F) 0` equals the 1D second derivative along
`t ↦ t • basisVec4 a`. -/
lemma pderiv4_self_eq_second_deriv_basisVec4
    {U : Set Vec4} (hU : IsOpen U) (h0 : (0 : Vec4) ∈ U)
    {F : Vec4 → ℝ} (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F U) (a : Fin 4) :
    pderiv4 a (pderiv4 a F) 0 = deriv (deriv (fun t : ℝ => F (t • basisVec4 a))) 0 := by
  let γ : ℝ → Vec4 := fun t => t • basisVec4 a
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  have hγ0 : γ 0 = 0 := zero_smul ℝ (basisVec4 a)
  have hpre : γ ⁻¹' U ∈ nhds (0 : ℝ) := by
    apply hγ_cont.continuousAt.preimage_mem_nhds; rw [hγ0]; exact hU.mem_nhds h0
  have hγ_coords : ∀ (t : ℝ) (μ : Fin 4),
      HasDerivAt (fun s : ℝ => γ s μ) (basisVec4 a μ) t := fun t μ => by
    simpa [γ, Pi.smul_apply, smul_eq_mul, one_mul] using
      (hasDerivAt_id t).mul_const (basisVec4 a μ)
  have hev1 : deriv (fun t : ℝ => F (γ t)) =ᶠ[nhds (0 : ℝ)]
      fun t : ℝ => pderiv4 a F (γ t) := by
    filter_upwards [hpre] with t ht
    have hd : DifferentiableAt ℝ F (γ t) :=
      ((hF_cd.contDiffAt (hU.mem_nhds ht)).of_le (by simp)).differentiableAt one_ne_zero
    have hc := hasDerivAt_comp_vec4_curve hd (hγ_coords t)
    have hsum : dirDeriv4 F (γ t) (basisVec4 a) = pderiv4 a F (γ t) := by
      unfold dirDeriv4; simp [basisVec4_apply]
    unfold dirDeriv4 at hsum
    rw [hsum] at hc
    exact hc.deriv
  rw [hev1.deriv_eq]
  have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 a F) U := contDiffOn_pderiv4_top a hU hF_cd
  have hdp : DifferentiableAt ℝ (pderiv4 a F) (γ 0) := by
    rw [hγ0]; exact ((hp_cd.contDiffAt (hU.mem_nhds h0)).of_le (by simp)).differentiableAt one_ne_zero
  have hc2 := hasDerivAt_comp_vec4_curve hdp (hγ_coords 0)
  have hsum2 : dirDeriv4 (pderiv4 a F) (γ 0) (basisVec4 a) = pderiv4 a (pderiv4 a F) 0 := by
    rw [hγ0]; unfold dirDeriv4; simp [basisVec4_apply]
  unfold dirDeriv4 at hsum2
  rw [hsum2] at hc2
  exact hc2.deriv.symm

/-- 2-order spherical tubular Hadamard factorization on `tubShell3 r_hor` (`0 < r_hor ≤ 1 / 4`):
if `F` is `C^∞` on `tubShell3 r_hor` with `F w = 0` and `fderiv ℝ F w w = 0` for all
`w ∈ unitSphere3`, then `F u = (euclidNorm3 u - 1) ^ 2 * Q₂ u` for a `C^∞` function `Q₂` on
`tubShell3 r_hor` satisfying `Q₂ w = (1 / 2) * deriv (deriv (fun R => F ((1 + R) • w))) 0`. -/
lemma tubular_hadamard_two3
    {r_hor : ℝ} (hr_pos : 0 < r_hor) (hr_le : r_hor ≤ 1 / 4)
    {F : Vec3 → ℝ} (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (tubShell3 r_hor))
    (hF_sph : ∀ w ∈ unitSphere3, F w = 0)
    (hF_d1 : ∀ w ∈ unitSphere3, fderiv ℝ F w w = 0) :
    ∃ Q₂ : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Q₂ (tubShell3 r_hor) ∧
      (∀ u ∈ tubShell3 r_hor, F u = (euclidNorm3 u - 1) ^ 2 * Q₂ u) ∧
      (∀ w ∈ unitSphere3,
        Q₂ w = (1 / 2 : ℝ) * deriv (deriv (fun R : ℝ => F ((1 + R) • w))) 0) := by
  obtain ⟨Q₁, hQ₁_cd, hF_fac1, hQ₁_sph_eq⟩ := tubular_hadamard_one3 hr_pos hr_le hF_cd hF_sph
  have hQ₁_sph : ∀ w ∈ unitSphere3, Q₁ w = 0 := fun w hw => (hQ₁_sph_eq w hw).trans (hF_d1 w hw)
  obtain ⟨Q₂, hQ₂_cd, hQ₁_fac, _⟩ := tubular_hadamard_one3 hr_pos hr_le hQ₁_cd hQ₁_sph
  refine ⟨Q₂, hQ₂_cd, fun u hu => ?_, fun w hw => ?_⟩
  · rw [hF_fac1 u hu, hQ₁_fac u hu]; ring
  · have hw1 : euclidNormSq3 w = 1 := hw
    have hw_sh : w ∈ tubShell3 r_hor := unitSphere3_sub_tubShell3 hr_pos hw
    let g_R : ℝ → ℝ := fun R => Q₂ ((1 + R) • w)
    have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun R : ℝ => (1 + R) • w) :=
      (contDiff_const.add contDiff_id).smul contDiff_const
    have hγ0 : ((1 : ℝ) + 0) • w = w := by simp
    have hg_ca : ContDiffAt ℝ 2 g_R 0 := by
      have hQ₂_ca : ContDiffAt ℝ (⊤ : ℕ∞) Q₂ (((1 : ℝ) + 0) • w) := by
        rw [hγ0]; exact hQ₂_cd.contDiffAt ((isOpen_tubShell3 r_hor).mem_nhds hw_sh)
      exact (hQ₂_ca.comp 0 hγ_cd.contDiffAt).of_le (by simp)
    have hev : (fun R : ℝ => F ((1 + R) • w)) =ᶠ[nhds (0 : ℝ)] fun R : ℝ => R ^ 2 * g_R R := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with R hR
      have habs : |R| < r_hor := by simpa [Real.dist_eq] using hR
      have hc_pos : 0 < 1 + R := by
        have := (abs_lt.mp habs).1; linarith
      have hn : euclidNorm3 ((1 + R) • w) - 1 = R := by
        unfold euclidNorm3
        rw [euclidNormSq3_smul, hw1, mul_one, Real.sqrt_sq (le_of_lt hc_pos)]
        ring
      have hmem : (1 + R) • w ∈ tubShell3 r_hor := by
        change |euclidNorm3 ((1 + R) • w) - 1| < r_hor
        rwa [hn]
      rw [hF_fac1 _ hmem, hQ₁_fac _ hmem, hn]; ring
    have hd2 := second_deriv_sq_mul_zero hg_ca hev
    have hg0 : g_R 0 = Q₂ w := by dsimp [g_R]; simp
    rw [hg0] at hd2
    linarith

/-! ### 2. Local `C^∞` spatial pushforward of `crossQuotientForm4` at symmetry-axis points -/

/-- `0`-component of `crossQuotientForm4 g stationaryVec4 Z W_fn` vanishes identically because
`stationaryVec4 x = ![1, 0, 0, 0]` and `leviCivita4 0 ν α 0 = 0`. -/
lemma crossQuotientForm4_stationary_zero_comp
    (g : Sym2Field4) (Z : VecField4) (W_fn : Vec4 → ℝ) (x : Vec4) :
    crossQuotientForm4 g stationaryVec4 Z W_fn x 0 = 0 := by
  unfold crossQuotientForm4
  suffices h0 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
      leviCivita4 μ ν α 0 * stationaryVec4 x μ * Z x ν * (g x)⁻¹ α lam * pderiv4 lam W_fn x) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
    Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun lam _ => ?_
  fin_cases μ <;> fin_cases ν <;> fin_cases α <;> simp [stationaryVec4, leviCivita4]

/-- Ditto for `basisVec4 0` as constant vector field `fun _ => basisVec4 0`. -/
lemma crossQuotientForm4_basisVec0_zero_comp
    (h : Sym2Field4) (Z : VecField4) (W_fn : Vec4 → ℝ) (z : Vec4) :
    crossQuotientForm4 h (fun _ => basisVec4 0) Z W_fn z 0 = 0 :=
  crossQuotientForm4_stationary_zero_comp h Z W_fn z

/-- Given a `StationaryRot23BochnerChart4 S A E_col q₀` (`C.V_q ⊆ W₀`, `IsOpen W₀`,
`W₀ ⊆ E_col.W_ext`) and an `E_col.Φ_ext`-invariant `C^∞` spatial scalar `W₃ : Vec3 → ℝ` on `W₀`
vanishing at fixed points `{q ∈ W₀ | E_col.Z_ext (0, q) = 0}` whose pullback `W₄ ∘ C.Φ_chart` has
positive transverse Laplacian `(∂_2² + ∂_3²)(W₄ ∘ C.Φ_chart)(0) > 0`, constructs an open
neighborhood `V_loc ⊆ C.V_q ⊆ W₀` of `q₀` and a `C^∞` spatial vector field `q_push : Vec3 → Vec3`
on `V_loc` agreeing with `(i ↦ crossQuotientForm4 S₀.g stationaryVec4 E_col.Z_ext W₄ (0, q) i.succ)`
at every off-axis point `q ∈ V_loc` (`E_col.Z_ext (0, q) ≠ 0`, where `0 < W₃ q`), and satisfying
`∃ v_ax : Vec3, (∑ i : Fin 3, q_push q₀ i * v_ax i) ≠ 0`. -/
lemma exists_local_smooth_crossQuotient3_at_axis
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q₀ : Vec3} (C : StationaryRot23BochnerChart4 S A E_col q₀)
    {W₀ : Set Vec3} (_hW₀_open : IsOpen W₀) (hV_sub_W₀ : C.V_q ⊆ W₀)
    {W₃ : Vec3 → ℝ} (hW₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) W₃ W₀)
    (hW₄_flow : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W₀,
      W₃ (spatialProj4 (E_col.Φ_ext θ x)) = W₃ (spatialProj4 x))
    (hW₃_axis0 : ∀ q ∈ W₀, E_col.Z_ext (spacetimePoint4 0 q) = 0 → W₃ q = 0)
    (hW_lap_pos : 0 <
      pderiv4 2 (pderiv4 2 (fun z => W₃ (spatialProj4 (C.Φ_chart z)))) 0 +
      pderiv4 3 (pderiv4 3 (fun z => W₃ (spatialProj4 (C.Φ_chart z)))) 0) :
    ∃ (V_loc : Set Vec3) (q_push : Vec3 → Vec3),
      IsOpen V_loc ∧ q₀ ∈ V_loc ∧ V_loc ⊆ C.V_q ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q_push V_loc ∧
      (∀ q ∈ V_loc, E_col.Z_ext (spacetimePoint4 0 q) ≠ 0 → 0 < W₃ q) ∧
      (∀ q ∈ V_loc, E_col.Z_ext (spacetimePoint4 0 q) ≠ 0 → ∀ i : Fin 3,
        q_push q i =
          crossQuotientForm4 S.toExterior.g stationaryVec4 E_col.Z_ext
            (fun x => W₃ (spatialProj4 x)) (spacetimePoint4 0 q) i.succ) ∧
      (∃ v_ax : Vec3, (∑ i : Fin 3, q_push q₀ i * v_ax i) ≠ 0) := by
  let S₀ := S.toExterior
  -- Work on `U_Vq := stationaryCylinder4 C.V_q ⊆ stationaryCylinder4 W₀ ∩ stationaryCylinder4 E_col.W_ext`:
  let U_Vq : Set Vec4 := stationaryCylinder4 C.V_q
  have hUVq_open : IsOpen U_Vq := isOpen_stationaryCylinder4 C.V_q_open
  have hUVq_sub_Ω : U_Vq ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono (C.V_q_sub_W_ext.trans E_col.W_ext_sub_Ω₃)
  -- Shrink `δ` to `δ₀ ∈ (0, C.δ]` so `C.Φ_chart` maps `rot23Box4 δ₀` into `U_Vq`:
  have h0_box : (0 : Vec4) ∈ rot23Box4 C.δ := zero_mem_rot23Box4 C.δ_pos
  have hp₀_Vq : spacetimePoint4 0 q₀ ∈ U_Vq :=
    (mem_stationaryCylinder4_spacetimePoint4 C.V_q 0 q₀).mpr C.q₀_mem_V_q
  have hpre_open : IsOpen {z ∈ rot23Box4 C.δ | C.Φ_chart z ∈ U_Vq} :=
    C.Φ_chart_smooth.continuousOn.isOpen_inter_preimage (isOpen_rot23Box4 C.δ) hUVq_open
  have h0_pre : (0 : Vec4) ∈ {z ∈ rot23Box4 C.δ | C.Φ_chart z ∈ U_Vq} := by
    refine ⟨h0_box, ?_⟩; rw [C.Φ_chart_zero]; exact hp₀_Vq
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
  let δ₀ : ℝ := min C.δ (r₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min C.δ_pos (half_pos hr₀_pos)
  have hδ₀_le : δ₀ ≤ C.δ := min_le_left _ _
  have hB₀_sub : rot23Box4 δ₀ ⊆ rot23Box4 C.δ := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 hδ₀_le, lt_of_lt_of_le hz.2.1 hδ₀_le,
     lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδ₀_pos) hδ₀_le 2)⟩
  have hΦ_maps_Vq : MapsTo C.Φ_chart (rot23Box4 δ₀) U_Vq := by
    intro z hz
    have hdist : dist z 0 < r₀ := by
      rw [dist_pi_lt_iff hr₀_pos]
      intro μ; fin_cases μ
      · simpa using lt_of_lt_of_le hz.1 ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₀_pos)))
      · simpa using lt_of_lt_of_le hz.2.1 ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₀_pos)))
      · have hsq : |z 2| ^ 2 < δ₀ ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 3)]
        have hlt : |z 2| < δ₀ := lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₀_pos) hsq
        simpa using lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₀_pos)))
      · have hsq : |z 3| ^ 2 < δ₀ ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 2)]
        have hlt : |z 3| < δ₀ := lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₀_pos) hsq
        simpa using lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₀_pos)))
    exact (hr₀_sub hdist).2
  let h : Sym2Field4 := pullbackSym2_4 C.Φ_chart S₀.g
  have hg_Vq : IsSmoothLorentzianMetric4 S₀.g U_Vq :=
    ⟨hUVq_open, fun a b => (S₀.vacuum.smooth a b).mono hUVq_sub_Ω,
     fun x hx => S₀.vacuum.lorentzian x (hUVq_sub_Ω hx)⟩
  have hh_lor : IsSmoothLorentzianMetric4 h (rot23Box4 δ₀) :=
    isSmoothLorentzianMetric4_pullback_on (isOpen_rot23Box4 δ₀) hg_Vq
      (C.Φ_chart_smooth.mono hB₀_sub) hΦ_maps_Vq (fun z hz => C.jac_unit z (hB₀_sub hz))
  have hh_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₀, pullbackSym2_4 (rot23Map4 θ) h z = h z := by
    intro θ z hz
    have hz_C : z ∈ rot23Box4 C.δ := hB₀_sub hz
    have hrot_B₀ : rot23Map4 θ z ∈ rot23Box4 δ₀ := rot23Map4_mem_rot23Box4 θ hz
    have hrot_C : rot23Map4 θ z ∈ rot23Box4 C.δ := hB₀_sub hrot_B₀
    have hUext_open : IsOpen (stationaryCylinder4 E_col.W_ext) :=
      isOpen_stationaryCylinder4 E_col.W_ext_open
    have hpb_Φext : ∀ x ∈ stationaryCylinder4 E_col.W_ext,
        pullbackSym2_4 (E_col.Φ_ext θ) S₀.g x = S₀.g x :=
      (spatial_flow_pullbackMetric3_and_jac_bound S₀ E_col.W_ext_open E_col.W_ext_sub_Ω₃
        E_col.periodic_flow.toIsPeriodicKillingFlow4).2.2.2.2.1 θ
    have hd_rot : DifferentiableAt ℝ (rot23Map4 θ) z :=
      ((contDiff_rot23Map4 θ).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hd_Φ_rot : DifferentiableAt ℝ C.Φ_chart (rot23Map4 θ z) :=
      ((C.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds hrot_C)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_Φ_z : DifferentiableAt ℝ C.Φ_chart z :=
      ((C.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds hz_C)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ext : DifferentiableAt ℝ (E_col.Φ_ext θ) (C.Φ_chart z) := by
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (E_col.Φ_ext θ) (stationaryCylinder4 E_col.W_ext) :=
        (contDiffOn_pi.mpr fun μ => E_col.periodic_flow.flow_smooth μ).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨trivial, hx⟩
      exact ((hcd.contDiffAt (hUext_open.mem_nhds (C.Φ_chart_maps hz_C))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev_eq : (C.Φ_chart ∘ rot23Map4 θ) =ᶠ[nhds z] (E_col.Φ_ext θ ∘ C.Φ_chart) := by
      filter_upwards [((isOpen_rot23Box4 C.δ).mem_nhds hz_C)] with w hw
      exact C.equivariant_rot23 θ w hw
    have hJ_comp1 : jacobianMat4 (C.Φ_chart ∘ rot23Map4 θ) z =
        jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z :=
      jacobianMat4_comp hd_Φ_rot hd_rot
    have hJ_comp2 : jacobianMat4 (E_col.Φ_ext θ ∘ C.Φ_chart) z =
        jacobianMat4 (E_col.Φ_ext θ) (C.Φ_chart z) * jacobianMat4 C.Φ_chart z :=
      jacobianMat4_comp hd_ext hd_Φ_z
    have hJ_eq : jacobianMat4 (C.Φ_chart ∘ rot23Map4 θ) z =
        jacobianMat4 (E_col.Φ_ext θ ∘ C.Φ_chart) z := by
      ext μ b; unfold jacobianMat4; simp only [Matrix.of_apply]
      exact pderiv4_eq_of_eventuallyEq (hev_eq.fun_comp (fun x => x μ)) b
    have hJ_chain : jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z =
        jacobianMat4 (E_col.Φ_ext θ) (C.Φ_chart z) * jacobianMat4 C.Φ_chart z :=
      hJ_comp1.symm.trans (hJ_eq.trans hJ_comp2)
    change (jacobianMat4 (rot23Map4 θ) z).transpose *
        ((jacobianMat4 C.Φ_chart (rot23Map4 θ z)).transpose *
          S₀.g (C.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 C.Φ_chart (rot23Map4 θ z)) *
        jacobianMat4 (rot23Map4 θ) z =
      (jacobianMat4 C.Φ_chart z).transpose * S₀.g (C.Φ_chart z) * jacobianMat4 C.Φ_chart z
    calc (jacobianMat4 (rot23Map4 θ) z).transpose *
          ((jacobianMat4 C.Φ_chart (rot23Map4 θ z)).transpose *
            S₀.g (C.Φ_chart (rot23Map4 θ z)) *
            jacobianMat4 C.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 (rot23Map4 θ) z
        = (jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z).transpose *
            S₀.g (E_col.Φ_ext θ (C.Φ_chart z)) *
            (jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z) := by
          rw [C.equivariant_rot23 θ z hz_C, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (jacobianMat4 C.Φ_chart z).transpose *
            (pullbackSym2_4 (E_col.Φ_ext θ) S₀.g (C.Φ_chart z)) *
            jacobianMat4 C.Φ_chart z := by
          rw [hJ_chain, Matrix.transpose_mul]; simp only [pullbackSym2_4, Matrix.mul_assoc]
      _ = (jacobianMat4 C.Φ_chart z).transpose * S₀.g (C.Φ_chart z) * jacobianMat4 C.Φ_chart z := by
          rw [hpb_Φext _ (C.Φ_chart_maps hz_C)]
  let W₄ : Vec4 → ℝ := fun x => W₃ (spatialProj4 x)
  have hW₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) W₄ U_Vq :=
    (hW₃_cd.mono hV_sub_W₀).comp contDiff_spatialProj4.contDiffOn fun _ hx => hx
  let W_fn : Vec4 → ℝ := fun z => W₄ (C.Φ_chart z)
  have hWfn_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_fn (rot23Box4 δ₀) :=
    hW₄_cd.comp (C.Φ_chart_smooth.mono hB₀_sub) hΦ_maps_Vq
  have hWfn_p0 : ∀ z ∈ rot23Box4 δ₀, pderiv4 0 W_fn z = 0 := by
    intro z hz
    have hd_W₄ : DifferentiableAt ℝ W₄ (C.Φ_chart z) :=
      ((hW₄_cd.contDiffAt (hUVq_open.mem_nhds (hΦ_maps_Vq hz))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_Φ : DifferentiableAt ℝ C.Φ_chart z :=
      (((C.Φ_chart_smooth.mono hB₀_sub).contDiffAt
        ((isOpen_rot23Box4 δ₀).mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_comp_vec4 hd_W₄ hd_Φ 0]
    have hpush0 := C.push_stationary z (hB₀_sub hz)
    have hJ0 : ∀ lam : Fin 4, jacobianMat4 C.Φ_chart z lam 0 = stationaryVec4 (C.Φ_chart z) lam :=
      fun lam => by
        have := congr_fun hpush0 lam
        simpa [Matrix.mulVec, dotProduct, basisVec4_apply] using this
    simp_rw [hJ0]
    have hp0_W₄ : pderiv4 0 W₄ (C.Φ_chart z) = 0 := by
      unfold pderiv4
      have hproj_clm : HasFDerivAt spatialProj4
          (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (C.Φ_chart z) := by
        rw [hasFDerivAt_pi]; intro j; exact (coordCLM4 j.succ).hasFDerivAt
      have hd_W₃ : DifferentiableAt ℝ W₃ (spatialProj4 (C.Φ_chart z)) :=
        (((hW₃_cd.mono hV_sub_W₀).contDiffAt (C.V_q_open.mem_nhds (hΦ_maps_Vq hz))).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcomp := hd_W₃.hasFDerivAt.comp (C.Φ_chart z) hproj_clm
      change HasFDerivAt W₄ _ _ at hcomp
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have h0 : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 0) = 0 := by
        ext j; simp [basisVec4_apply]
      rw [h0, map_zero]
    simp [stationaryVec4, hp0_W₄]
  have hWfn_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₀, W_fn (rot23Map4 θ z) = W_fn z := by
    intro θ z hz
    dsimp only [W_fn, W₄]
    rw [C.equivariant_rot23 θ z (hB₀_sub hz)]
    exact hW₄_flow θ (C.Φ_chart z) (hV_sub_W₀ (hΦ_maps_Vq hz))
  have hWfn_zero : ∀ z ∈ rot23Box4 δ₀, z 2 = 0 → z 3 = 0 → W_fn z = 0 := by
    intro z hz hz2 hz3
    have hZ0 : E_col.Z_ext (C.Φ_chart z) = 0 := (C.axis_iff z (hB₀_sub hz)).mpr ⟨hz2, hz3⟩
    have hZ0_slice : E_col.Z_ext (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) = 0 := by
      have hq_ext : spatialProj4 (C.Φ_chart z) ∈ E_col.W_ext := C.V_q_sub_W_ext (hΦ_maps_Vq hz)
      have hstat : E_col.Z_ext (C.Φ_chart z) =
          E_col.Z_ext (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) := by
        ext μ
        have hx1 : C.Φ_chart z ∈ stationaryCylinder4 E_col.W_ext := hq_ext
        have hx2 : spacetimePoint4 0 (spatialProj4 (C.Φ_chart z)) ∈
            stationaryCylinder4 E_col.W_ext :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hq_ext
        rw [← E_col.periodic_flow.flow_generator _ hx1 μ,
            ← E_col.periodic_flow.flow_generator _ hx2 μ]
        have hfl : (fun θ : ℝ => E_col.Φ_ext θ (C.Φ_chart z) μ) =
            fun θ : ℝ =>
              E_col.Φ_ext θ (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) μ +
                ((C.Φ_chart z 0) • basisVec4 0 : Vec4) μ := by
          ext θ
          have hst : C.Φ_chart z =
              stationaryFlow4 (C.Φ_chart z 0)
                (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) := by
            ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
          conv_lhs => rw [hst]
          rw [E_col.periodic_flow.flow_stationary θ (C.Φ_chart z 0) _ hx2,
              stationaryFlow4_eq_add_smul]
          rfl
        rw [hfl, deriv_add_const]
      rwa [← hstat]
    exact hW₃_axis0 _ (hV_sub_W₀ (hΦ_maps_Vq hz)) hZ0_slice
  obtain ⟨δ₁, Q_ext, hδ₁_pos, hδ₁_le, hQ_cd, hW_pos_B₁, hQ_eq, hQ01⟩ :=
    smooth_quotient_cross_on_rot23_ball4 hδ₀_pos hh_lor hh_rot hWfn_cd hWfn_p0 hWfn_rot
      hWfn_zero hW_lap_pos
  have hB₁_sub_B₀ : rot23Box4 δ₁ ⊆ rot23Box4 δ₀ := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 hδ₁_le, lt_of_lt_of_le hz.2.1 hδ₁_le,
     lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδ₁_pos) hδ₁_le 2)⟩
  let V_loc : Set Vec3 :=
    {q ∈ C.V_q | C.Φ_chart_inv (spacetimePoint4 0 q) ∈ rot23Box4 δ₁}
  have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) := by
    rw [contDiff_pi]; intro μ; cases μ using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact coordCLM3 i |>.contDiff
  have hV_loc_open : IsOpen V_loc := by
    have hinv_slice_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 => C.Φ_chart_inv (spacetimePoint4 0 q)) C.V_q :=
      C.Φ_chart_inv_smooth.comp hsp0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
    exact hinv_slice_cd.continuousOn.isOpen_inter_preimage C.V_q_open (isOpen_rot23Box4 δ₁)
  have hq₀_Vloc : q₀ ∈ V_loc := by
    refine ⟨C.q₀_mem_V_q, ?_⟩
    rw [C.Φ_chart_inv_zero]; exact zero_mem_rot23Box4 hδ₁_pos
  let q_push4 : Vec3 → Vec4 := fun q σ =>
    C.ε_chart * ∑ a : Fin 4,
      jacobianMat4 C.Φ_chart_inv (spacetimePoint4 0 q) a σ *
        Q_ext (C.Φ_chart_inv (spacetimePoint4 0 q)) a
  let q_push : Vec3 → Vec3 := fun q i => q_push4 q i.succ
  have hq_push_cd : ContDiffOn ℝ (⊤ : ℕ∞) q_push V_loc := by
    rw [contDiffOn_pi]; intro i
    have hinv_slice_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 => C.Φ_chart_inv (spacetimePoint4 0 q)) V_loc :=
      (C.Φ_chart_inv_smooth.comp hsp0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq) |>.mono
        fun _ hq => hq.1
    refine contDiffOn_const.mul (ContDiffOn.sum fun a _ => ?_)
    have hJa_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => jacobianMat4 C.Φ_chart_inv x a i.succ) U_Vq :=
      contDiffOn_pderiv4_top i.succ hUVq_open
        ((coordCLM4 a).contDiff.comp_contDiffOn C.Φ_chart_inv_smooth)
    have hJ_slice : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 => jacobianMat4 C.Φ_chart_inv (spacetimePoint4 0 q) a i.succ) V_loc :=
      hJa_cd.comp hsp0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq.1
    have hQ_slice : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 => Q_ext (C.Φ_chart_inv (spacetimePoint4 0 q)) a) V_loc :=
      ((coordCLM4 a).contDiff.comp_contDiffOn hQ_cd).comp hinv_slice_cd fun _ hq => hq.2
    exact hJ_slice.mul hQ_slice
  -- Inverse Jacobian relation `jacobianMat4 C.Φ_chart_inv (C.Φ_chart z) * jacobianMat4 C.Φ_chart z = 1`:
  have hJ_inv_mul : ∀ z ∈ rot23Box4 δ₀,
      jacobianMat4 C.Φ_chart_inv (C.Φ_chart z) * jacobianMat4 C.Φ_chart z = 1 := by
    intro z hz
    have hz_C : z ∈ rot23Box4 C.δ := hB₀_sub hz
    have hd_fwd : DifferentiableAt ℝ C.Φ_chart z :=
      ((C.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds hz_C)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_inv : DifferentiableAt ℝ C.Φ_chart_inv (C.Φ_chart z) :=
      ((C.Φ_chart_inv_smooth.contDiffAt (hUVq_open.mem_nhds (hΦ_maps_Vq hz))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev : (C.Φ_chart_inv ∘ C.Φ_chart) =ᶠ[nhds z] id := by
      filter_upwards [(isOpen_rot23Box4 C.δ).mem_nhds hz_C] with w hw using C.Φ_chart_left_inv w hw
    have hJ1 := jacobianMat4_comp hd_inv hd_fwd
    have hJ2 : jacobianMat4 (C.Φ_chart_inv ∘ C.Φ_chart) z = 1 := by
      ext a b; unfold jacobianMat4; simp only [Matrix.of_apply, Matrix.one_apply]
      have hev_a : (fun w => C.Φ_chart_inv (C.Φ_chart w) a) =ᶠ[nhds z] fun w => w a :=
        hev.mono fun w hw => congr_fun hw a
      change pderiv4 b (fun w => C.Φ_chart_inv (C.Φ_chart w) a) z = _
      rw [pderiv4_eq_of_eventuallyEq hev_a b, pderiv4_coord]
    exact hJ1.symm.trans hJ2
  have hJ_mul_inv : ∀ z ∈ rot23Box4 δ₀,
      jacobianMat4 C.Φ_chart z * jacobianMat4 C.Φ_chart_inv (C.Φ_chart z) = 1 := by
    intro z hz
    have hJu := C.jac_unit z (hB₀_sub hz)
    have hleft := hJ_inv_mul z hz
    calc jacobianMat4 C.Φ_chart z * jacobianMat4 C.Φ_chart_inv (C.Φ_chart z)
        = (jacobianMat4 C.Φ_chart z * jacobianMat4 C.Φ_chart_inv (C.Φ_chart z)) *
            (jacobianMat4 C.Φ_chart z * (jacobianMat4 C.Φ_chart z)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hJu, Matrix.mul_one]
      _ = jacobianMat4 C.Φ_chart z *
            (jacobianMat4 C.Φ_chart_inv (C.Φ_chart z) * jacobianMat4 C.Φ_chart z) *
            (jacobianMat4 C.Φ_chart z)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hleft, Matrix.mul_one, Matrix.mul_nonsing_inv _ hJu]
  have hW_pos_Vloc : ∀ q ∈ V_loc, E_col.Z_ext (spacetimePoint4 0 q) ≠ 0 → 0 < W₃ q := by
    intro q hq hZ_ne
    let z := C.Φ_chart_inv (spacetimePoint4 0 q)
    have hz_B₁ : z ∈ rot23Box4 δ₁ := hq.2
    have hΦz : C.Φ_chart z = spacetimePoint4 0 q :=
      C.Φ_chart_right_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq.1)
    have h23_pos : 0 < (z 2) ^ 2 + (z 3) ^ 2 := by
      by_contra hle
      have hz2 : z 2 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      have hz3 : z 3 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      have h0 : E_col.Z_ext (C.Φ_chart z) = 0 :=
        (C.axis_iff z (hB₀_sub (hB₁_sub_B₀ hz_B₁))).mpr ⟨hz2, hz3⟩
      rw [hΦz] at h0; exact hZ_ne h0
    have hpos := hW_pos_B₁ z hz_B₁ h23_pos
    dsimp only [W_fn, W₄] at hpos
    rwa [hΦz, spatialProj4_spacetimePoint4] at hpos
  have hq_push_eq : ∀ q ∈ V_loc, E_col.Z_ext (spacetimePoint4 0 q) ≠ 0 → ∀ i : Fin 3,
      q_push q i =
        crossQuotientForm4 S₀.g stationaryVec4 E_col.Z_ext W₄ (spacetimePoint4 0 q) i.succ := by
    intro q hq hZ_ne i
    let z := C.Φ_chart_inv (spacetimePoint4 0 q)
    have hz_B₁ : z ∈ rot23Box4 δ₁ := hq.2
    have hz_B₀ : z ∈ rot23Box4 δ₀ := hB₁_sub_B₀ hz_B₁
    have hz_C : z ∈ rot23Box4 C.δ := hB₀_sub hz_B₀
    have hΦz : C.Φ_chart z = spacetimePoint4 0 q :=
      C.Φ_chart_right_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq.1)
    have h23_pos : 0 < (z 2) ^ 2 + (z 3) ^ 2 := by
      by_contra hle
      have hz2 : z 2 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      have hz3 : z 3 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      have h0 : E_col.Z_ext (C.Φ_chart z) = 0 := (C.axis_iff z hz_C).mpr ⟨hz2, hz3⟩
      rw [hΦz] at h0; exact hZ_ne h0
    have hpb : ∀ a : Fin 4,
        Q_ext z a =
          C.ε_chart * ∑ σ : Fin 4,
            jacobianMat4 C.Φ_chart z σ a *
              crossQuotientForm4 S₀.g stationaryVec4 E_col.Z_ext W₄ (spacetimePoint4 0 q) σ := by
      intro a
      have h1 := pullback_crossQuotientForm4_on_open (isOpen_rot23Box4 δ₀) hg_Vq hW₄_cd
        (C.Φ_chart_smooth.mono hB₀_sub) hΦ_maps_Vq (fun w hw => C.jac_unit w (hB₀_sub hw))
        (fun w hw => C.push_stationary w (hB₀_sub hw))
        (fun w hw => C.push_rot23 w (hB₀_sub hw)) hz_B₀ a
      dsimp only [] at h1
      rw [C.jac_sign z hz_C] at h1
      have hQ_za : Q_ext z a =
          crossQuotientForm4 h (fun _ => basisVec4 0) rot23Vec4 W_fn z a := hQ_eq z hz_B₁ h23_pos a
      rw [hQ_za, ← h1, hΦz]
    dsimp only [q_push, q_push4]
    change C.ε_chart * (∑ a : Fin 4,
        jacobianMat4 C.Φ_chart_inv (spacetimePoint4 0 q) a i.succ * Q_ext z a) = _
    simp_rw [hpb]
    have hε2 : C.ε_chart ^ 2 = 1 := by rcases C.ε_chart_cases with hε | hε <;> simp [hε]
    have hinv_id := hJ_mul_inv z hz_B₀
    rw [hΦz] at hinv_id
    have hJI : ∀ σ : Fin 4,
        (∑ a : Fin 4, jacobianMat4 C.Φ_chart z σ a *
          jacobianMat4 C.Φ_chart_inv (spacetimePoint4 0 q) a i.succ) =
        if σ = i.succ then 1 else 0 := fun σ => by
      have := congr_fun (congr_fun hinv_id σ) i.succ
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have halg :
        C.ε_chart * (∑ a : Fin 4,
          jacobianMat4 C.Φ_chart_inv (spacetimePoint4 0 q) a i.succ *
            (C.ε_chart * ∑ σ : Fin 4,
              jacobianMat4 C.Φ_chart z σ a *
                crossQuotientForm4 S₀.g stationaryVec4 E_col.Z_ext W₄
                  (spacetimePoint4 0 q) σ)) =
        C.ε_chart ^ 2 * ∑ σ : Fin 4,
          (∑ a : Fin 4, jacobianMat4 C.Φ_chart z σ a *
            jacobianMat4 C.Φ_chart_inv (spacetimePoint4 0 q) a i.succ) *
          crossQuotientForm4 S₀.g stationaryVec4 E_col.Z_ext W₄ (spacetimePoint4 0 q) σ := by
      simp only [Fin.sum_univ_four]; ring
    rw [halg, hε2, one_mul]
    simp_rw [hJI]
    simp
  -- Nonvanishing of `q_push q₀` along `v_ax := spatialProj4 ((jacobianMat4 C.Φ_chart 0).mulVec (basisVec4 1))`:
  have hex_vax : ∃ v_ax : Vec3, (∑ i : Fin 3, q_push q₀ i * v_ax i) ≠ 0 := by
    let J0 := jacobianMat4 C.Φ_chart 0
    let J0_inv := jacobianMat4 C.Φ_chart_inv (spacetimePoint4 0 q₀)
    have hmul0 : J0_inv * J0 = 1 := by
      have h1 := hJ_inv_mul 0 (zero_mem_rot23Box4 hδ₀_pos)
      rwa [C.Φ_chart_zero] at h1
    have hQ00 : Q_ext 0 0 = 0 := by
      let γ_t : ℝ → Vec4 := fun t => ![0, 0, t, 0]
      have hγ_cont : Continuous γ_t := by
        rw [continuous_pi_iff]; intro μ; fin_cases μ <;> simp [γ_t]
        · exact continuous_const
        · exact continuous_const
        · exact continuous_id
        · exact continuous_const
      have hγ0 : γ_t 0 = 0 := by ext μ; fin_cases μ <;> simp [γ_t]
      have hQ0_cont : ContinuousAt (fun t : ℝ => Q_ext (γ_t t) 0) 0 := by
        have h1 : ContinuousAt (fun z : Vec4 => Q_ext z 0) (γ_t 0) := by
          rw [hγ0]
          exact ((coordCLM4 0).contDiff.comp_contDiffOn hQ_cd).continuousOn.continuousAt
            ((isOpen_rot23Box4 δ₁).mem_nhds (zero_mem_rot23Box4 hδ₁_pos))
        exact ContinuousAt.comp h1 hγ_cont.continuousAt
      have hev0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), Q_ext (γ_t t) 0 = 0 := by
        filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
        have hmem : γ_t t ∈ rot23Box4 δ₁ := by
          refine ⟨by simp [γ_t, hδ₁_pos], by simp [γ_t, hδ₁_pos], ?_⟩
          simp [γ_t]; nlinarith [ht.1, ht.2]
        have hpos : 0 < (γ_t t 2) ^ 2 + (γ_t t 3) ^ 2 := by
          simp [γ_t]; exact pow_pos ht.1 2
        rw [hQ_eq (γ_t t) hmem hpos 0]
        exact crossQuotientForm4_basisVec0_zero_comp h rot23Vec4 W_fn (γ_t t)
      have ht1 : Tendsto (fun t : ℝ => Q_ext (γ_t t) 0)
          (nhdsWithin 0 (Ioi 0)) (nhds (Q_ext (γ_t 0) 0)) :=
        hQ0_cont.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun t : ℝ => Q_ext (γ_t t) 0) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        tendsto_const_nhds.congr' (hev0.mono fun _ ht => ht.symm)
      have heq := tendsto_nhds_unique ht1 ht2
      simpa [Function.comp_def, hγ0] using heq
    have hpush0_0 : J0.mulVec (basisVec4 0) = basisVec4 0 := by
      have h1 := C.push_stationary 0 h0_box
      rw [C.Φ_chart_zero] at h1
      exact h1
    have hinv0_0 : J0_inv.mulVec (basisVec4 0) = basisVec4 0 := by
      calc J0_inv.mulVec (basisVec4 0)
          = J0_inv.mulVec (J0.mulVec (basisVec4 0)) := by rw [hpush0_0]
        _ = (J0_inv * J0).mulVec (basisVec4 0) := by rw [Matrix.mulVec_mulVec]
        _ = basisVec4 0 := by rw [hmul0, Matrix.one_mulVec]
    have hq_push4_0 : q_push4 q₀ 0 = 0 := by
      dsimp only [q_push4]
      rw [C.Φ_chart_inv_zero]
      have ha0 : ∀ a : Fin 4, J0_inv a 0 * Q_ext 0 a = 0 := by
        intro a; fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [hQ00, mul_zero]
        · have h1 := congr_fun hinv0_0 1
          have hJ10 : J0_inv 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct, basisVec4_apply] using h1
          rw [hJ10, zero_mul]
        · have h2 := congr_fun hinv0_0 2
          have hJ20 : J0_inv 2 0 = 0 := by simpa [Matrix.mulVec, dotProduct, basisVec4_apply] using h2
          rw [hJ20, zero_mul]
        · have h3 := congr_fun hinv0_0 3
          have hJ30 : J0_inv 3 0 = 0 := by simpa [Matrix.mulVec, dotProduct, basisVec4_apply] using h3
          rw [hJ30, zero_mul]
      change C.ε_chart * ∑ a : Fin 4, J0_inv a 0 * Q_ext 0 a = 0
      simp_rw [ha0]; simp
    let v₁ : Vec4 := J0.mulVec (basisVec4 1)
    refine ⟨spatialProj4 v₁, ?_⟩
    have hsum_eq : (∑ i : Fin 3, q_push q₀ i * (spatialProj4 v₁) i) = C.ε_chart * Q_ext 0 1 := by
      have h4 : (∑ i : Fin 3, q_push q₀ i * (spatialProj4 v₁) i) =
          ∑ σ : Fin 4, q_push4 q₀ σ * v₁ σ := by
        rw [Fin.sum_univ_four, Fin.sum_univ_three, hq_push4_0, zero_mul, zero_add]
        rfl
      rw [h4]
      dsimp only [q_push4, v₁]
      rw [C.Φ_chart_inv_zero]
      have hJI1 : ∀ a : Fin 4,
          (∑ σ : Fin 4, J0_inv a σ * (J0.mulVec (basisVec4 1)) σ) =
            if a = 1 then 1 else 0 := fun a => by
        have h1 := congr_fun (congr_fun hmul0 a) 1
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, basisVec4_apply, Matrix.one_apply]
          using h1
      have hswap :
          (∑ σ : Fin 4,
            (C.ε_chart * ∑ a : Fin 4, J0_inv a σ * Q_ext 0 a) *
              (J0.mulVec (basisVec4 1)) σ) =
          C.ε_chart * ∑ a : Fin 4, Q_ext 0 a *
            (∑ σ : Fin 4, J0_inv a σ * (J0.mulVec (basisVec4 1)) σ) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hswap]
      simp_rw [hJI1]; simp
    rw [hsum_eq]
    -- Show `0 < Q_ext 0 1`:
    obtain ⟨h02, h03, h12, h13, _, _, _, _, h23, h32, h33_eq, h22_pos⟩ :=
      rot23_metric_at_zero_props4 hδ₀_pos hh_lor hh_rot
    have hh0_det_neg : (h 0).det < 0 := (hh_lor.lorentzian 0 (zero_mem_rot23Box4 hδ₀_pos)).det_neg
    have hh0_u : IsUnit (h 0).det := isUnit_iff_ne_zero.mpr (ne_of_lt hh0_det_neg)
    have hinv22 : (h 0)⁻¹ 2 2 = (h 0 2 2)⁻¹ := by
      have h1 := congr_fun (congr_fun (Matrix.nonsing_inv_mul (h 0) hh0_u) 2) 2
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Fin.isValue,
        ↓reduceIte, h02, h12, h32, mul_zero, add_zero, zero_add] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hinv33 : (h 0)⁻¹ 3 3 = (h 0 2 2)⁻¹ := by
      have h1 := congr_fun (congr_fun (Matrix.nonsing_inv_mul (h 0) hh0_u) 3) 3
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Fin.isValue,
        ↓reduceIte, h03, h13, h23, h33_eq, mul_zero, add_zero, zero_add] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hQ01_pos : 0 < Q_ext 0 1 := by
      rw [hQ01, hinv22, hinv33]
      have hsdet_pos : 0 < Real.sqrt (-(h 0).det) := Real.sqrt_pos.mpr (by linarith)
      have hinv_pos : 0 < (h 0 2 2)⁻¹ + (h 0 2 2)⁻¹ := by positivity
      positivity
    have hε_ne : C.ε_chart ≠ 0 := by rcases C.ε_chart_cases with hε | hε <;> simp [hε]
    exact mul_ne_zero hε_ne (ne_of_gt hQ01_pos)
  exact ⟨V_loc, q_push, hV_loc_open, hq₀_Vloc, fun _ hq => hq.1, hq_push_cd,
    hW_pos_Vloc, hq_push_eq, hex_vax⟩

/-- Transverse `(∂_2² + ∂_3²)` positivity of `orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g`
pulled back to any `StationaryRot23BochnerChart4` at an interior symmetry-axis point
`q₀ ∈ S₀.Q` (`E_col.Z_ext (0, q₀) = 0`). -/
lemma laplacian_orbitArea_pos_at_interior_axis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q₀ : Vec3} (hq₀_Q : q₀ ∈ S.toExterior.Q)
    (hZ0 : E_col.Z_ext (spacetimePoint4 0 q₀) = 0)
    (C : StationaryRot23BochnerChart4 S A E_col q₀) :
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q)
    0 <
      pderiv4 2 (pderiv4 2 (fun z => W₃ (spatialProj4 (C.Φ_chart z)))) 0 +
      pderiv4 3 (pderiv4 3 (fun z => W₃ (spatialProj4 (C.Φ_chart z)))) 0 := by
  intro W₃
  let S₀ := S.toExterior
  let Uext := stationaryCylinder4 E_col.W_ext
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUext_sub_Ω : Uext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hg_ext : IsSmoothLorentzianMetric4 S₀.g Uext :=
    ⟨hUext_open, fun a b => (S₀.vacuum.smooth a b).mono hUext_sub_Ω,
     fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx)⟩
  let h : Sym2Field4 := pullbackSym2_4 C.Φ_chart S₀.g
  have hh_lor : IsSmoothLorentzianMetric4 h (rot23Box4 C.δ) :=
    isSmoothLorentzianMetric4_pullback_on (isOpen_rot23Box4 C.δ) hg_ext
      C.Φ_chart_smooth C.Φ_chart_maps C.jac_unit
  have hh_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 C.δ, pullbackSym2_4 (rot23Map4 θ) h z = h z := by
    intro θ z hz
    have hrot_C : rot23Map4 θ z ∈ rot23Box4 C.δ := rot23Map4_mem_rot23Box4 θ hz
    have hpb_Φext : ∀ x ∈ Uext, pullbackSym2_4 (E_col.Φ_ext θ) S₀.g x = S₀.g x :=
      (spatial_flow_pullbackMetric3_and_jac_bound S₀ E_col.W_ext_open E_col.W_ext_sub_Ω₃
        E_col.periodic_flow.toIsPeriodicKillingFlow4).2.2.2.2.1 θ
    have hd_rot : DifferentiableAt ℝ (rot23Map4 θ) z :=
      ((contDiff_rot23Map4 θ).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hd_Φ_rot : DifferentiableAt ℝ C.Φ_chart (rot23Map4 θ z) :=
      ((C.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds hrot_C)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_Φ_z : DifferentiableAt ℝ C.Φ_chart z :=
      ((C.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ext : DifferentiableAt ℝ (E_col.Φ_ext θ) (C.Φ_chart z) := by
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (E_col.Φ_ext θ) Uext :=
        (contDiffOn_pi.mpr fun μ => E_col.periodic_flow.flow_smooth μ).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨trivial, hx⟩
      exact ((hcd.contDiffAt (hUext_open.mem_nhds (C.Φ_chart_maps hz))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev_eq : (C.Φ_chart ∘ rot23Map4 θ) =ᶠ[nhds z] (E_col.Φ_ext θ ∘ C.Φ_chart) := by
      filter_upwards [((isOpen_rot23Box4 C.δ).mem_nhds hz)] with w hw
      exact C.equivariant_rot23 θ w hw
    have hJ_chain : jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z =
        jacobianMat4 (E_col.Φ_ext θ) (C.Φ_chart z) * jacobianMat4 C.Φ_chart z := by
      rw [← jacobianMat4_comp hd_Φ_rot hd_rot, ← jacobianMat4_comp hd_ext hd_Φ_z]
      ext μ b; unfold jacobianMat4; simp only [Matrix.of_apply]
      exact pderiv4_eq_of_eventuallyEq (hev_eq.fun_comp (fun x => x μ)) b
    change (jacobianMat4 (rot23Map4 θ) z).transpose *
        ((jacobianMat4 C.Φ_chart (rot23Map4 θ z)).transpose *
          S₀.g (C.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 C.Φ_chart (rot23Map4 θ z)) *
        jacobianMat4 (rot23Map4 θ) z =
      (jacobianMat4 C.Φ_chart z).transpose * S₀.g (C.Φ_chart z) * jacobianMat4 C.Φ_chart z
    calc (jacobianMat4 (rot23Map4 θ) z).transpose *
          ((jacobianMat4 C.Φ_chart (rot23Map4 θ z)).transpose *
            S₀.g (C.Φ_chart (rot23Map4 θ z)) *
            jacobianMat4 C.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 (rot23Map4 θ) z
        = (jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z).transpose *
            S₀.g (E_col.Φ_ext θ (C.Φ_chart z)) *
            (jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z) := by
          rw [C.equivariant_rot23 θ z hz, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (jacobianMat4 C.Φ_chart z).transpose *
            (pullbackSym2_4 (E_col.Φ_ext θ) S₀.g (C.Φ_chart z)) *
            jacobianMat4 C.Φ_chart z := by
          rw [hJ_chain, Matrix.transpose_mul]; simp only [pullbackSym2_4, Matrix.mul_assoc]
      _ = (jacobianMat4 C.Φ_chart z).transpose * S₀.g (C.Φ_chart z) * jacobianMat4 C.Φ_chart z := by
          rw [hpb_Φext _ (C.Φ_chart_maps hz)]
  -- `W₃ (spatialProj4 x) = orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x` on `Uext`:
  have hZ_stat : ∀ x ∈ Uext, E_col.Z_ext x = E_col.Z_ext (spacetimePoint4 0 (spatialProj4 x)) := by
    intro x hx; ext μ
    have hx0 : spacetimePoint4 0 (spatialProj4 x) ∈ Uext :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hx
    rw [← E_col.periodic_flow.flow_generator _ hx μ,
        ← E_col.periodic_flow.flow_generator _ hx0 μ]
    have hfl : (fun θ : ℝ => E_col.Φ_ext θ x μ) =
        fun θ : ℝ => E_col.Φ_ext θ (spacetimePoint4 0 (spatialProj4 x)) μ +
          ((x 0) • basisVec4 0 : Vec4) μ := by
      ext θ
      have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
        ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      conv_lhs => rw [hst]
      rw [E_col.periodic_flow.flow_stationary θ (x 0) _ hx0, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hW_slice_eq : ∀ x ∈ Uext,
      W₃ (spatialProj4 x) = orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x := by
    intro x hx
    dsimp only [W₃]
    have hg_eq : S₀.g x = S₀.g (spacetimePoint4 0 (spatialProj4 x)) := by
      have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
        ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      conv_lhs => rw [hst]
      exact S₀.g_stationaryFlow4_eq (x 0) (E_col.W_ext_sub_Ω₃ hx)
    have hT_eq : stationaryVec4 x = stationaryVec4 (spacetimePoint4 0 (spatialProj4 x)) := rfl
    unfold orbitAreaInvariant4 killingNorm4 quadForm4
    rw [hg_eq, hZ_stat x hx, hT_eq]
  let W_fn : Vec4 → ℝ := fun z => W₃ (spatialProj4 (C.Φ_chart z))
  have hWfn_eq : ∀ z ∈ rot23Box4 C.δ,
      W_fn z = orbitAreaInvariant4 (fun _ => basisVec4 0) rot23Vec4 h z := by
    intro z hz
    dsimp only [W_fn]
    rw [hW_slice_eq (C.Φ_chart z) (C.Φ_chart_maps hz)]
    unfold orbitAreaInvariant4 killingNorm4 quadForm4
    have h1 := bilinForm4_pullbackSym2_4 C.Φ_chart S₀.g z (basisVec4 0) (rot23Vec4 z)
    have h2 := quadForm4_pullbackSym2_4 C.Φ_chart S₀.g z (basisVec4 0)
    have h3 := quadForm4_pullbackSym2_4 C.Φ_chart S₀.g z (rot23Vec4 z)
    have hm0 : (fun k => ∑ a : Fin 4, jacobianMat4 C.Φ_chart z k a * basisVec4 0 a) =
        stationaryVec4 (C.Φ_chart z) := C.push_stationary z hz
    have hmr : (fun k => ∑ a : Fin 4, jacobianMat4 C.Φ_chart z k a * rot23Vec4 z a) =
        E_col.Z_ext (C.Φ_chart z) := C.push_rot23 z hz
    rw [hm0, hmr] at h1
    rw [hm0] at h2
    rw [hmr] at h3
    dsimp only [h]
    unfold quadForm4 at h2 h3
    rw [h1, h2, h3]
  have hWfn_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_fn (rot23Box4 C.δ) := by
    have horb_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) Uext := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      exact ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul
          (E_col.periodic_flow.killing.smooth ν)).pow 2).sub
        ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul contDiffOn_const).mul
          (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
            ((E_col.periodic_flow.killing.smooth μ).mul (hg_ext.smooth μ ν)).mul
              (E_col.periodic_flow.killing.smooth ν)))
    exact (horb_cd.comp C.Φ_chart_smooth C.Φ_chart_maps).congr fun z hz =>
      hW_slice_eq (C.Φ_chart z) (C.Φ_chart_maps hz)
  have h0_box : (0 : Vec4) ∈ rot23Box4 C.δ := zero_mem_rot23Box4 C.δ_pos
  rw [pderiv4_self_eq_second_deriv_basisVec4 (isOpen_rot23Box4 C.δ) h0_box hWfn_cd 2,
      pderiv4_self_eq_second_deriv_basisVec4 (isOpen_rot23Box4 C.δ) h0_box hWfn_cd 3]
  -- Evaluate 1D second derivatives along `t • basisVec4 2` and `t • basisVec4 3`:
  let g₂ : ℝ → ℝ := fun t =>
    (h (t • basisVec4 2) 0 3) ^ 2 - h (t • basisVec4 2) 0 0 * h (t • basisVec4 2) 3 3
  let g₃ : ℝ → ℝ := fun t =>
    (h (t • basisVec4 3) 0 2) ^ 2 - h (t • basisVec4 3) 0 0 * h (t • basisVec4 3) 2 2
  have hlin_cd : ∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t • basisVec4 a) :=
    fun _ => contDiff_id.smul contDiff_const
  have hg₂_ca : ContDiffAt ℝ 2 g₂ 0 := by
    have h0_eq : (0 : ℝ) • basisVec4 2 = 0 := zero_smul ℝ _
    have hca : ∀ a b : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => h (t • basisVec4 2) a b) 0 :=
      fun a b => by
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => h z a b) ((0 : ℝ) • basisVec4 2) := by
          rw [h0_eq]; exact (hh_lor.smooth a b).contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds h0_box)
        exact h1.comp 0 (hlin_cd 2).contDiffAt
    exact (((hca 0 3).pow 2).sub ((hca 0 0).mul (hca 3 3))).of_le (by simp)
  have hg₃_ca : ContDiffAt ℝ 2 g₃ 0 := by
    have h0_eq : (0 : ℝ) • basisVec4 3 = 0 := zero_smul ℝ _
    have hca : ∀ a b : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => h (t • basisVec4 3) a b) 0 :=
      fun a b => by
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => h z a b) ((0 : ℝ) • basisVec4 3) := by
          rw [h0_eq]; exact (hh_lor.smooth a b).contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds h0_box)
        exact h1.comp 0 (hlin_cd 3).contDiffAt
    exact (((hca 0 2).pow 2).sub ((hca 0 0).mul (hca 2 2))).of_le (by simp)
  have hev₂ : (fun t : ℝ => W_fn (t • basisVec4 2)) =ᶠ[nhds (0 : ℝ)] fun t : ℝ => t ^ 2 * g₂ t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) C.δ_pos] with t ht
    have habs : |t| < C.δ := by simpa [Real.dist_eq] using ht
    have hmem : t • basisVec4 2 ∈ rot23Box4 C.δ := by
      refine ⟨by simp [basisVec4, C.δ_pos], by simp [basisVec4, C.δ_pos], ?_⟩
      simp [basisVec4]
      have h1 : |t| ^ 2 < C.δ ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg t) two_ne_zero
      rwa [sq_abs] at h1
    rw [hWfn_eq _ hmem]
    dsimp only [g₂]
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    simp only [Fin.sum_univ_four, basisVec4, rot23Vec4, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hev₃ : (fun t : ℝ => W_fn (t • basisVec4 3)) =ᶠ[nhds (0 : ℝ)] fun t : ℝ => t ^ 2 * g₃ t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) C.δ_pos] with t ht
    have habs : |t| < C.δ := by simpa [Real.dist_eq] using ht
    have hmem : t • basisVec4 3 ∈ rot23Box4 C.δ := by
      refine ⟨by simp [basisVec4, C.δ_pos], by simp [basisVec4, C.δ_pos], ?_⟩
      simp [basisVec4]
      have h1 : |t| ^ 2 < C.δ ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg t) two_ne_zero
      rwa [sq_abs] at h1
    rw [hWfn_eq _ hmem]
    dsimp only [g₃]
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    simp only [Fin.sum_univ_four, basisVec4, rot23Vec4, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [second_deriv_sq_mul_zero hg₂_ca hev₂, second_deriv_sq_mul_zero hg₃_ca hev₃]
  obtain ⟨h02, h03, _, _, _, _, _, _, _, _, h33_eq, h22_pos⟩ :=
    rot23_metric_at_zero_props4 C.δ_pos hh_lor hh_rot
  have hg₂0 : g₂ 0 = -h 0 0 0 * h 0 2 2 := by
    dsimp [g₂]; rw [zero_smul, h03, h33_eq]; ring
  have hg₃0 : g₃ 0 = -h 0 0 0 * h 0 2 2 := by
    dsimp [g₃]; rw [zero_smul, h02]; ring
  rw [hg₂0, hg₃0]
  -- `h 0 0 0 = killingNorm4 stationaryVec4 S₀.g (0, q₀) < 0`:
  have hh00_eq : h 0 0 0 = killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q₀) := by
    have hq := quadForm4_pullbackSym2_4 C.Φ_chart S₀.g 0 (basisVec4 0)
    have hm0 : (fun k => ∑ a : Fin 4, jacobianMat4 C.Φ_chart 0 k a * basisVec4 0 a) =
        stationaryVec4 (C.Φ_chart 0) := C.push_stationary 0 h0_box
    rw [hm0, C.Φ_chart_zero] at hq
    have hlhs : quadForm4 (h 0) (basisVec4 0) = h 0 0 0 := by
      unfold quadForm4 bilinForm4; simp [basisVec4]
    rw [← hlhs]; exact hq
  have hp₀_E : spacetimePoint4 0 q₀ ∈ S₀.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q₀).mpr hq₀_Q
  have hAZ0 : A.Z (spacetimePoint4 0 q₀) = 0 := by
    rwa [← E_col.agrees_Z_on_Q _ hp₀_E]
  have hh00_neg : h 0 0 0 < 0 := by
    rw [hh00_eq]; exact A.axis_subset_timelike_region hp₀_E hAZ0
  nlinarith

/-! ### 3. Covariant `σ_3²` horizon cancellation & pole-corner Laplacian positivity -/

/-- `E_col.Φ_ext α` preserves `orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g`
throughout `stationaryCylinder4 E_col.W_ext`. -/
lemma orbitAreaInvariant4_E_col_flow_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (α : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 E_col.W_ext) :
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (E_col.Φ_ext α x) =
      orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g x := by
  let S₀ := S.toExterior
  let Uext := stationaryCylinder4 E_col.W_ext
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hpb_g : pullbackSym2_4 (E_col.Φ_ext α) S₀.g x = S₀.g x :=
    (spatial_flow_pullbackMetric3_and_jac_bound S₀ E_col.W_ext_open E_col.W_ext_sub_Ω₃
      E_col.periodic_flow.toIsPeriodicKillingFlow4).2.2.2.2.1 α x hx
  have hd_Φ : DifferentiableAt ℝ (E_col.Φ_ext α) x := by
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (E_col.Φ_ext α) Uext :=
      (contDiffOn_pi.mpr fun μ => E_col.periodic_flow.flow_smooth μ).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨trivial, hy⟩
    exact ((hcd.contDiffAt (hUext_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hJ_T : (fun k => ∑ a : Fin 4, jacobianMat4 (E_col.Φ_ext α) x k a * stationaryVec4 x a) =
      stationaryVec4 (E_col.Φ_ext α x) := by
    have hmv : (fun k => ∑ a : Fin 4, jacobianMat4 (E_col.Φ_ext α) x k a * stationaryVec4 x a) =
        fderiv ℝ (E_col.Φ_ext α) x (basisVec4 0) := by
      ext k
      rw [← jacobianMat4_eq_fderiv_apply hd_Φ k 0]
      simp [stationaryVec4, basisVec4]
    rw [hmv]
    have hsh : HasDerivAt (fun t : ℝ => x + t • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x
    have hat : HasFDerivAt (E_col.Φ_ext α) (fderiv ℝ (E_col.Φ_ext α) x)
        (x + (0 : ℝ) • basisVec4 0) := by
      simp only [zero_smul, add_zero]; exact hd_Φ.hasFDerivAt
    have hlhs := hat.comp_hasDerivAt (0 : ℝ) hsh
    change HasDerivAt (fun t : ℝ => E_col.Φ_ext α (x + t • basisVec4 0)) _ 0 at hlhs
    have heq : (fun t : ℝ => E_col.Φ_ext α (x + t • basisVec4 0)) =
        fun t : ℝ => E_col.Φ_ext α x + t • basisVec4 0 := by
      ext t μ
      rw [← stationaryFlow4_eq_add_smul t x, E_col.periodic_flow.flow_stationary α t x hx,
          stationaryFlow4_eq_add_smul]
    rw [heq] at hlhs
    have hrhs : HasDerivAt (fun t : ℝ => E_col.Φ_ext α x + t • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add (E_col.Φ_ext α x)
    rw [hlhs.unique hrhs]
    ext k; simp [stationaryVec4, basisVec4]
  have hJ_Z : (fun k => ∑ a : Fin 4, jacobianMat4 (E_col.Φ_ext α) x k a * E_col.Z_ext x a) =
      E_col.Z_ext (E_col.Φ_ext α x) := by
    have hmv : (fun k => ∑ a : Fin 4, jacobianMat4 (E_col.Φ_ext α) x k a * E_col.Z_ext x a) =
        fderiv ℝ (E_col.Φ_ext α) x (E_col.Z_ext x) := by
      ext k
      have h1 : fderiv ℝ (E_col.Φ_ext α) x (E_col.Z_ext x) k =
          ∑ a : Fin 4, jacobianMat4 (E_col.Φ_ext α) x k a * E_col.Z_ext x a := by
        have hlin : E_col.Z_ext x = ∑ a : Fin 4, (E_col.Z_ext x a) • basisVec4 a := by
          ext b; simp [basisVec4_apply]
        conv_lhs => rw [hlin, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, ← jacobianMat4_eq_fderiv_apply hd_Φ k a]
        ring
      exact h1.symm
    rw [hmv]
    have hfl0 : HasDerivAt (fun t : ℝ => E_col.Φ_ext t x) (E_col.Z_ext x) 0 :=
      hasDerivAt_vec4_of_coords fun μ => by
        have hd0 := E_col.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow hUext_open hx 0 μ
        rwa [E_col.periodic_flow.flow_zero x hx] at hd0
    have hat : HasFDerivAt (E_col.Φ_ext α) (fderiv ℝ (E_col.Φ_ext α) x) (E_col.Φ_ext 0 x) := by
      rw [E_col.periodic_flow.flow_zero x hx]; exact hd_Φ.hasFDerivAt
    have hlhs := hat.comp_hasDerivAt (0 : ℝ) hfl0
    change HasDerivAt (fun t : ℝ => E_col.Φ_ext α (E_col.Φ_ext t x)) _ 0 at hlhs
    have heq : (fun t : ℝ => E_col.Φ_ext α (E_col.Φ_ext t x)) =
        fun t : ℝ => E_col.Φ_ext t (E_col.Φ_ext α x) := by
      ext t μ
      rw [← E_col.periodic_flow.flow_add α t x hx, add_comm α t,
          E_col.periodic_flow.flow_add t α x hx]
    rw [heq] at hlhs
    have hy : E_col.Φ_ext α x ∈ Uext := E_col.periodic_flow.flow_maps α x hx
    have hrhs : HasDerivAt (fun t : ℝ => E_col.Φ_ext t (E_col.Φ_ext α x))
        (E_col.Z_ext (E_col.Φ_ext α x)) 0 :=
      hasDerivAt_vec4_of_coords fun μ => by
        have hd0 := E_col.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow hUext_open hy 0 μ
        rwa [E_col.periodic_flow.flow_zero _ hy] at hd0
    exact hlhs.unique hrhs
  have h1 := bilinForm4_pullbackSym2_4 (E_col.Φ_ext α) S₀.g x (stationaryVec4 x) (E_col.Z_ext x)
  have h2 := quadForm4_pullbackSym2_4 (E_col.Φ_ext α) S₀.g x (stationaryVec4 x)
  have h3 := quadForm4_pullbackSym2_4 (E_col.Φ_ext α) S₀.g x (E_col.Z_ext x)
  rw [hpb_g, hJ_T, hJ_Z] at h1
  rw [hpb_g, hJ_T] at h2
  rw [hpb_g, hJ_Z] at h3
  unfold orbitAreaInvariant4 killingNorm4
  rw [← h1, ← h2, ← h3]

private lemma leviCivita4_grad_oriented_vanish
    (T Z : Vec4) (a b : ℝ) (γ : Fin 4) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
      leviCivita4 μ ν α γ * T μ * Z ν * (a * T α - b * Z α)) = 0 := by
  fin_cases γ <;> simp only [Fin.sum_univ_four, leviCivita4] <;> norm_num <;> ring

private lemma leviCivita4_self_contract_zero (Z : Vec4) (C_α : Fin 4 → ℝ) :
    (∑ σ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
      leviCivita4 0 ν α σ * Z ν * Z σ * C_α α) = 0 := by
  simp only [Fin.sum_univ_four, leviCivita4]
  norm_num
  ring

/-- Horizon-collar `σ_3²` factorization of `orbitAreaInvariant4` and covariant splitting of
`weylConjugateOneForm4` across `S₀.horizonSection3`. -/
lemma exists_horizon_weyl_collar_factorization4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col) :
    let S₀ := S.toExterior
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
    ∃ (W_hor : Set Vec3) (σ_3 W_til₃ c_hor H_til : Vec3 → ℝ) (N_B : Vec3 → Vec3),
      IsOpen W_hor ∧
      W_hor ⊆ E_col.W_inv ∧
      W_hor ⊆ E_col.W_ball ∧
      S₀.horizonSection3 ⊆ W_hor ∧
      (∀ α : ℝ, ∀ q ∈ W_hor, S₀.spatialFlow3 α q ∈ W_hor) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_hor ∧
      (∀ α : ℝ, ∀ q ∈ W_hor, σ_3 (S₀.spatialFlow3 α q) = σ_3 q) ∧
      (∀ q ∈ W_hor, q ∈ S₀.Q ↔ 0 < σ_3 q) ∧
      (∀ q ∈ W_hor, q ∈ S₀.horizonSection3 ↔ σ_3 q = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) W_til₃ W_hor ∧
      (∀ q ∈ W_hor, W₃ q = (σ_3 q) ^ 2 * W_til₃ q) ∧
      (∀ w ∈ unitSphere3, W_til₃ (S₀.Ψ₃ w) = 4 * (1 - (G_tw.y_S w) ^ 2)) ∧
      (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_hor,
        W_til₃ (spatialProj4 (E_col.Φ_ext θ x)) = W_til₃ (spatialProj4 x)) ∧
      (∀ q ∈ W_hor, E_col.Z_ext (spacetimePoint4 0 q) = 0 → W_til₃ q = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c_hor W_hor ∧
      ContDiffOn ℝ (⊤ : ℕ∞) H_til W_hor ∧
      (∀ q ∈ W_hor,
        W_til₃ q = c_hor q * killingNorm4 S₀.Z_col S₀.g (spacetimePoint4 0 q) + σ_3 q * H_til q) ∧
      (∀ w_pole ∈ unitSphere3, S₀.sphereGen3 w_pole = 0 →
        c_hor (S₀.Ψ₃ w_pole) = 2 / G_tw.M ^ 2 ∧ H_til (S₀.Ψ₃ w_pole) = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) N_B W_hor ∧
      (∀ q ∈ W_hor, 0 < W₃ q → ∀ i : Fin 3,
        weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext (spacetimePoint4 0 q) i.succ =
          N_B q i +
            crossQuotientForm4 S₀.g stationaryVec4 E_col.Z_ext
              (fun x => W_til₃ (spatialProj4 x)) (spacetimePoint4 0 q) i.succ) := by
  intro S₀ W₃
  obtain ⟨r_tub, W_tub, Ξ_inv, hrt_pos, hrt_le, hWtub_open, hWtub_sub, hH_sub_tub,
    hΞinv_cd, hΞ_maps, hΞinv_maps, hΞ_left, hΞ_right, hQ_iff_tub, hH_iff_tub⟩ :=
    exists_collar_tubular_diffeo S₀
  obtain ⟨W_inv_σ, σ_3, _, _, hWinvσ_open, hWinvσ_sub, hH_sub_invσ, hWinvσ_flow,
    hσ3_cd_inv, hσ3_flow_inv, hQ_iff_σ, hH_iff_σ, _, hσ3_rad_jet⟩ :=
    exists_averaged_collar_function S₀ hrt_pos hrt_le hWtub_open hWtub_sub hH_sub_tub
      hΞinv_cd hΞ_maps hΞinv_maps hΞ_left hΞ_right hQ_iff_tub hH_iff_tub
      G_tw.y_S_smooth G_tw.y_S_invariant
  -- 1. Shrink `r_tub` to `r_hor ∈ (0, r_tub]` so `Ξ '' tubShell3 r_hor ⊆ W_inv_σ ∩ E_col.W_inv ∩ E_col.W_ball`:
  let W_target : Set Vec3 := W_inv_σ ∩ (E_col.W_inv ∩ E_col.W_ball)
  have hWt_open : IsOpen W_target := hWinvσ_open.inter (E_col.W_inv_open.inter E_col.W_ball_open)
  have hH_sub_Wt : S₀.horizonSection3 ⊆ W_target :=
    fun q hq => ⟨hH_sub_invσ hq, E_col.horizon_sub_W_inv hq, E_col.horizon_sub_W_ball hq⟩
  have hex_rhor : ∃ r_hor : ℝ, 0 < r_hor ∧ r_hor ≤ r_tub ∧
      MapsTo S₀.collarTubularMap3 (tubShell3 r_hor) W_target := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ u : Vec3,
        |euclidNorm3 u - 1| ≤ min r_tub (1 / ((n : ℝ) + 4)) ∧
        S₀.collarTubularMap3 u ∉ W_target := by
      intro n
      let rn := min r_tub (1 / ((n : ℝ) + 4))
      have hrn_pos : 0 < rn := lt_min hrt_pos (by positivity)
      have hnot_maps := hno rn hrn_pos (min_le_left _ _)
      dsimp only [MapsTo] at hnot_maps
      push Not at hnot_maps
      obtain ⟨u', hu'_sh, hu_not⟩ := hnot_maps
      exact ⟨u', le_of_lt hu'_sh, hu_not⟩
    choose u_seq hu_le hu_not using hseq
    have hcomp : IsCompact {u : Vec3 | |euclidNorm3 u - 1| ≤ r_tub} :=
      isCompact_closedTubShell3 (hrt_le.trans (by norm_num))
    obtain ⟨u₀, _, φ, hφ_mono, hu_lim⟩ :=
      hcomp.tendsto_subseq fun n => (hu_le n).trans (min_le_left _ _)
    have hnorm_lim : Tendsto (fun k => |euclidNorm3 (u_seq (φ k)) - 1|) atTop
        (nhds |euclidNorm3 u₀ - 1|) :=
      (((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs.tendsto
        u₀).comp hu_lim
    have hzero_lim : Tendsto (fun k => min r_tub (1 / ((φ k : ℝ) + 4))) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 4)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := (tendsto_const_nhds (x := r_tub)).min (h1.comp hφ_mono.tendsto_atTop)
      simpa [min_eq_right (le_of_lt hrt_pos)] using h2
    have habs0 : |euclidNorm3 u₀ - 1| ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm_lim hzero_lim
        (Eventually.of_forall fun k => hu_le (φ k))
    have hu₀_sph : u₀ ∈ unitSphere3 := by
      have hn1 : euclidNorm3 u₀ = 1 := by
        linarith [abs_nonneg (euclidNorm3 u₀ - 1), abs_le.mp habs0]
      change euclidNormSq3 u₀ = 1
      rw [← sq_euclidNorm3 u₀, hn1, one_pow]
    have hΞu₀ : S₀.collarTubularMap3 u₀ ∈ W_target := by
      rw [S₀.collarTubularMap3_on_unitSphere3 hu₀_sph]
      exact hH_sub_Wt ⟨u₀, hu₀_sph, rfl⟩
    have hu₀_half : u₀ ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u₀
      have hw1 : euclidNormSq3 u₀ = 1 := hu₀_sph; rw [hw1]; norm_num
    have hΞ_ca : ContinuousAt S₀.collarTubularMap3 u₀ :=
      S₀.contDiffOn_collarTubularMap3.continuousOn.continuousAt
        ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hu₀_half)
    have hev_in := (hΞ_ca.tendsto.comp hu_lim).eventually (hWt_open.mem_nhds hΞu₀)
    obtain ⟨k, hk⟩ := hev_in.exists
    exact hu_not (φ k) hk
  obtain ⟨r_hor, hrhor_pos, hrhor_le_tub, hΞ_maps_Wt⟩ := hex_rhor
  have hrhor_le : r_hor ≤ 1 / 4 := hrhor_le_tub.trans hrt_le
  let Sh := tubShell3 r_hor
  have hSh_sub_tub : Sh ⊆ tubShell3 r_tub := fun u hu => lt_of_lt_of_le hu hrhor_le_tub
  have hSh_sub_half : Sh ⊆ exteriorBall3 (1 / 2 : ℝ) :=
    tubShell3_sub_exteriorBall3_half (hrhor_le.trans (by norm_num))
  let W_sh : Set Vec3 := W_tub ∩ (Ξ_inv ⁻¹' Sh)
  have hWsh_open : IsOpen W_sh :=
    hΞinv_cd.continuousOn.isOpen_inter_preimage hWtub_open (isOpen_tubShell3 r_hor)
  have hWsh_sub_Wt : W_sh ⊆ W_target := by
    intro q ⟨hq_tub, hq_sh⟩
    rw [← hΞ_right q hq_tub]
    exact hΞ_maps_Wt hq_sh
  have hH_sub_Wsh : S₀.horizonSection3 ⊆ W_sh := by
    intro q hq
    refine ⟨hH_sub_tub hq, ?_⟩
    change |euclidNorm3 (Ξ_inv q) - 1| < r_hor
    rw [(hH_iff_tub q (hH_sub_tub hq)).mp hq]; simp [hrhor_pos]
  have hΞ_maps_Wsh : MapsTo S₀.collarTubularMap3 Sh W_sh := by
    intro u hu
    refine ⟨hΞ_maps (hSh_sub_tub hu), ?_⟩
    change Ξ_inv (S₀.collarTubularMap3 u) ∈ Sh
    rwa [hΞ_left u (hSh_sub_tub hu)]
  have hΞ_cd_Sh : ContDiffOn ℝ (⊤ : ℕ∞) S₀.collarTubularMap3 Sh :=
    S₀.contDiffOn_collarTubularMap3.mono hSh_sub_half
  -- Stationary `x 0`-invariance of `S₀.g`, `S₀.Z_col`, `S₀.orientedGen4` on `stationaryCylinder4 S₀.W_col`:
  have hZcol_stat : ∀ x ∈ stationaryCylinder4 S₀.W_col,
      S₀.Z_col x = S₀.Z_col (spacetimePoint4 0 (spatialProj4 x)) := by
    intro x hx; ext μ
    have hx0 : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 S₀.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hx
    rw [← S₀.periodic_collar_flow.flow_generator _ hx μ,
        ← S₀.periodic_collar_flow.flow_generator _ hx0 μ]
    have hfl : (fun θ : ℝ => S₀.Φ_col θ x μ) =
        fun θ : ℝ => S₀.Φ_col θ (spacetimePoint4 0 (spatialProj4 x)) μ +
          ((x 0) • basisVec4 0 : Vec4) μ := by
      ext θ
      have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
        ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      conv_lhs => rw [hst]
      rw [S₀.periodic_collar_flow.flow_stationary θ (x 0) _ hx0, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have horient_stat : ∀ x ∈ stationaryCylinder4 S₀.W_col,
      S₀.orientedGen4 x = S₀.orientedGen4 (spacetimePoint4 0 (spatialProj4 x)) := by
    intro x hx; ext μ
    unfold orientedGen4 rawGen4
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hZcol_stat x hx]; rfl
  have hg_stat : ∀ x ∈ stationaryCylinder4 S₀.W_col,
      S₀.g x = S₀.g (spacetimePoint4 0 (spatialProj4 x)) := by
    intro x hx
    have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    conv_lhs => rw [hst]
    exact S₀.g_stationaryFlow4_eq (x 0) (S₀.W_col_sub hx)
  have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) := by
    rw [contDiff_pi]; intro μ; cases μ using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact (coordCLM3 i).contDiff
  -- 2. Factor `σ_3`, `f_KZ`, `f_KK` on `Sh` via `tubular_hadamard_one3` and `tubular_hadamard_two3`:
  let R_tub : Vec3 → ℝ := fun q => euclidNorm3 (Ξ_inv q) - 1
  have hR_tub_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_tub W_sh :=
    ((contDiffOn_euclidNorm3.mono hSh_sub_half).comp (hΞinv_cd.mono fun _ h => h.1)
      fun _ h => h.2).sub contDiffOn_const
  -- 2a. `σ_3`:
  have hσ_sh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (σ_3 ∘ S₀.collarTubularMap3) Sh :=
    (hσ3_cd_inv.mono fun _ h => (hWsh_sub_Wt h).1).comp hΞ_cd_Sh hΞ_maps_Wsh
  have hσ_sh_sph : ∀ w ∈ unitSphere3, (σ_3 ∘ S₀.collarTubularMap3) w = 0 := by
    intro w hw
    simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
    exact (hH_iff_σ _ (hH_sub_invσ ⟨w, hw, rfl⟩)).mp ⟨w, hw, rfl⟩
  obtain ⟨Q_σ_u, hQσu_cd, hQσu_fac, hQσu_sph⟩ :=
    tubular_hadamard_one3 hrhor_pos hrhor_le hσ_sh_cd hσ_sh_sph
  let κ_σ : Vec3 → ℝ := fun q => Q_σ_u (Ξ_inv q)
  have hκσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) κ_σ W_sh :=
    hQσu_cd.comp (hΞinv_cd.mono fun _ h => h.1) fun _ h => h.2
  have hσ3_fac : ∀ q ∈ W_sh, σ_3 q = R_tub q * κ_σ q := by
    intro q hq
    have h1 := hQσu_fac (Ξ_inv q) hq.2
    simp only [Function.comp_apply, hΞ_right q hq.1] at h1
    exact h1
  have hκσ_hor : ∀ w ∈ unitSphere3, κ_σ (S₀.Ψ₃ w) = 1 / (1 + (G_tw.y_S w) ^ 2) := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    dsimp only [κ_σ]
    rw [← S₀.collarTubularMap3_on_unitSphere3 hw, hΞ_left w (hSh_sub_tub hw_sh), hQσu_sph w hw]
    have hd_Ξ : DifferentiableAt ℝ S₀.collarTubularMap3 w :=
      ((hΞ_cd_Sh.contDiffAt ((isOpen_tubShell3 r_hor).mem_nhds hw_sh)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_σ : DifferentiableAt ℝ σ_3 (S₀.collarTubularMap3 w) :=
      ((hσ3_cd_inv.contDiffAt (hWinvσ_open.mem_nhds (hΞ_maps_Wt hw_sh).1)).of_le
        (by simp)).differentiableAt one_ne_zero
    rw [(hd_σ.hasFDerivAt.comp w hd_Ξ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
        S₀.collarTubularMap3_on_unitSphere3 hw, S₀.fderiv_collarTubularMap3_radial hw]
    exact hσ3_rad_jet w hw
  -- 2b. `f_KZ q := bilinForm4 (S₀.g (0, q)) (S₀.orientedGen4 (0, q)) (S₀.Z_col (0, q))`:
  let f_KZ : Vec3 → ℝ := fun q =>
    bilinForm4 (S₀.g (spacetimePoint4 0 q)) (S₀.orientedGen4 (spacetimePoint4 0 q))
      (S₀.Z_col (spacetimePoint4 0 q))
  have hfKZ_cd_col : ContDiffOn ℝ (⊤ : ℕ∞) f_KZ S₀.W_col := by
    unfold f_KZ bilinForm4
    have hU_sub : stationaryCylinder4 S₀.W_col ⊆ stationaryCylinder4 S₀.Ω₃ :=
      fun _ hx => S₀.W_col_sub hx
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((S₀.isKillingField_orientedGen4.smooth μ).comp hsp0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq).mul
        (((S₀.vacuum.smooth μ ν).mono hU_sub).comp hsp0_cd.contDiffOn
          fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)).mul
        ((S₀.periodic_collar_flow.killing.smooth ν).comp hsp0_cd.contDiffOn
          fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)
  have hfKZ_sh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (f_KZ ∘ S₀.collarTubularMap3) Sh :=
    (hfKZ_cd_col.mono (fun _ h => hWtub_sub h.1)).comp hΞ_cd_Sh hΞ_maps_Wsh
  have hfKZ_sh_sph : ∀ w ∈ unitSphere3, (f_KZ ∘ S₀.collarTubularMap3) w = 0 := by
    intro w hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hp_col : S₀.horizonEmbed4 w ∈ stationaryCylinder4 S₀.W_col :=
      S₀.horizonEmbed4_maps_collar hw_ssh
    simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
    dsimp only [f_KZ]
    rw [← S₀.spatialProj4_horizonEmbed4 w, ← hg_stat _ hp_col, ← horient_stat _ hp_col,
        ← hZcol_stat _ hp_col, S₀.Z_col_horizonEmbed4 hw_ssh]
    have hZ_tang : (∑ i : Fin 3, w i * S₀.sphereGen3 w i) = 0 :=
      S₀.sphereGen3_tangent_unitSphere3 hw
    have hte : fderiv ℝ S₀.horizonEmbed4 w (S₀.sphereGen3 w) =
        S₀.tangEmbedVec4 w (S₀.sphereGen3 w) := by
      unfold tangEmbedVec4; rw [tangProj3_eq_self_of_orth hZ_tang]
    rw [hte]
    exact S₀.orientedGen4_orth_tangEmbedVec4 hw _
  obtain ⟨Q_KZu, hQKZu_cd, hQKZu_fac, hQKZu_sph⟩ :=
    tubular_hadamard_one3 hrhor_pos hrhor_le hfKZ_sh_cd hfKZ_sh_sph
  let Q_KZ : Vec3 → ℝ := fun q => Q_KZu (Ξ_inv q)
  have hQKZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_KZ W_sh :=
    hQKZu_cd.comp (hΞinv_cd.mono fun _ h => h.1) fun _ h => h.2
  have hfKZ_fac : ∀ q ∈ W_sh, f_KZ q = R_tub q * Q_KZ q := by
    intro q hq
    have h1 := hQKZu_fac (Ξ_inv q) hq.2
    simp only [Function.comp_apply, hΞ_right q hq.1] at h1
    exact h1
  have hQKZ_hor : ∀ w ∈ unitSphere3, Q_KZ (S₀.Ψ₃ w) = S₀.horizonTwistAxial3 w := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    let p_w := S₀.horizonEmbed4 w
    have hp_col : p_w ∈ stationaryCylinder4 S₀.W_col := S₀.horizonEmbed4_maps_collar hw_ssh
    have hUcol_open : IsOpen (stationaryCylinder4 S₀.W_col) :=
      isOpen_stationaryCylinder4 S₀.W_col_open
    dsimp only [Q_KZ]
    rw [← S₀.collarTubularMap3_on_unitSphere3 hw, hΞ_left w (hSh_sub_tub hw_sh), hQKZu_sph w hw]
    have hd_comp : DifferentiableAt ℝ (f_KZ ∘ S₀.collarTubularMap3) w :=
      ((hfKZ_sh_cd.contDiffAt ((isOpen_tubShell3 r_hor).mem_nhds hw_sh)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hlin : HasDerivAt (fun s : ℝ => (1 + s) • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w
    have hlhs_hd : HasDerivAt (fun s : ℝ => (f_KZ ∘ S₀.collarTubularMap3) ((1 + s) • w))
        (fderiv ℝ (f_KZ ∘ S₀.collarTubularMap3) w w) 0 := by
      have hat : HasFDerivAt (f_KZ ∘ S₀.collarTubularMap3)
          (fderiv ℝ (f_KZ ∘ S₀.collarTubularMap3) w) (((1 : ℝ) + 0) • w) := by
        simpa using hd_comp.hasFDerivAt
      have hc := hat.comp_hasDerivAt (0 : ℝ) hlin
      exact hc
    have hjet_cont : Continuous (S₀.transverseJet4 w) := by
      rw [continuous_pi_iff]; intro μ
      exact continuous_iff_continuousAt.mpr fun s =>
        (S₀.hasDerivAt_transverseJet4_coord w s μ).continuousAt
    have hpre_jet : (S₀.transverseJet4 w) ⁻¹' (stationaryCylinder4 S₀.W_col) ∈ nhds (0 : ℝ) := by
      apply hjet_cont.continuousAt.preimage_mem_nhds
      rw [S₀.transverseJet4_zero]; exact hUcol_open.mem_nhds hp_col
    have hev_eq : (fun s : ℝ => (f_KZ ∘ S₀.collarTubularMap3) ((1 + s) • w)) =ᶠ[nhds (0 : ℝ)]
        fun s : ℝ => ∑ μ : Fin 4,
          covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w s) μ *
            S₀.Z_col (S₀.transverseJet4 w s) μ := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num), hpre_jet] with s hs hcol_s
      simp only [Function.comp_apply, S₀.collarTubularMap3_radial hw hs]
      dsimp only [f_KZ]
      rw [← hg_stat _ hcol_s, ← horient_stat _ hcol_s, ← hZcol_stat _ hcol_s]
      have hgs := (S₀.vacuum.lorentzian _ (S₀.W_col_sub hcol_s)).symm
      unfold bilinForm4 covectorLower4
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      have hsym : S₀.g (S₀.transverseJet4 w s) ν μ = S₀.g (S₀.transverseJet4 w s) μ ν := by
        have := congr_fun (congr_fun hgs μ) ν; simpa [Matrix.transpose_apply] using this
      rw [hsym]; ring
    have hZ_d : DifferentiableAt ℝ S₀.Z_col p_w :=
      (((contDiffOn_pi.mpr S₀.periodic_collar_flow.killing.smooth).contDiffAt
        (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero
    have hjet_hd : HasDerivAt (S₀.transverseJet4 w) (S₀.outwardNull4 w) 0 :=
      hasDerivAt_vec4_of_coords fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 ν
    have hZ_jet_hd : HasDerivAt (fun s : ℝ => S₀.Z_col (S₀.transverseJet4 w s))
        (fderiv ℝ S₀.outwardNull4 w (S₀.sphereGen3 w)) 0 := by
      have hat : HasFDerivAt S₀.Z_col (fderiv ℝ S₀.Z_col p_w) (S₀.transverseJet4 w 0) := by
        rw [S₀.transverseJet4_zero]; exact hZ_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hjet_hd
      rwa [S₀.fderiv_Z_col_outwardNull4 hw] at hc
    have hrhs_hd : HasDerivAt
        (fun s : ℝ => ∑ μ : Fin 4,
          covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w s) μ *
            S₀.Z_col (S₀.transverseJet4 w s) μ)
        (S₀.horizonTwistAxial3 w) 0 := by
      have hterm : ∀ μ : Fin 4,
          HasDerivAt
            (fun s : ℝ => covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w s) μ *
              S₀.Z_col (S₀.transverseJet4 w s) μ)
            ((∑ ν : Fin 4, S₀.outwardNull4 w ν *
                pderiv4 ν (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ) p_w) *
              fderiv ℝ S₀.horizonEmbed4 w (S₀.sphereGen3 w) μ +
             covectorLower4 S₀.g S₀.orientedGen4 p_w μ *
              fderiv ℝ S₀.outwardNull4 w (S₀.sphereGen3 w) μ) 0 := by
        intro μ
        have hcov_d : DifferentiableAt ℝ (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ)
            (S₀.transverseJet4 w 0) := by
          rw [S₀.transverseJet4_zero]
          exact (((S₀.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
            (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero
        have hc1 := hasDerivAt_comp_vec4_curve hcov_d
          (fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 ν)
        rw [S₀.transverseJet4_zero] at hc1
        have hc2 : HasDerivAt (fun s : ℝ => S₀.Z_col (S₀.transverseJet4 w s) μ)
            (fderiv ℝ S₀.outwardNull4 w (S₀.sphereGen3 w) μ) 0 :=
          (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hZ_jet_hd
        have hm := hc1.fun_mul hc2
        rw [S₀.transverseJet4_zero, S₀.Z_col_horizonEmbed4 hw_ssh] at hm
        exact hm
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
      rw [Finset.sum_add_distrib] at hs
      exact hs
    exact (hlhs_hd.congr_of_eventuallyEq hev_eq.symm).unique hrhs_hd
  -- 2c. `f_KK q := killingNorm4 S₀.orientedGen4 S₀.g (spacetimePoint4 0 q)`:
  let f_KK : Vec3 → ℝ := fun q =>
    killingNorm4 S₀.orientedGen4 S₀.g (spacetimePoint4 0 q)
  have hfKK_cd_col : ContDiffOn ℝ (⊤ : ℕ∞) f_KK S₀.W_col :=
    S₀.contDiffOn_killingNorm_orientedGen4.comp hsp0_cd.contDiffOn
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
  have hfKK_sh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (f_KK ∘ S₀.collarTubularMap3) Sh :=
    (hfKK_cd_col.mono (fun _ h => hWtub_sub h.1)).comp hΞ_cd_Sh hΞ_maps_Wsh
  have hfKK_sh_sph : ∀ w ∈ unitSphere3, (f_KK ∘ S₀.collarTubularMap3) w = 0 := by
    intro w hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hp_col : S₀.horizonEmbed4 w ∈ stationaryCylinder4 S₀.W_col :=
      S₀.horizonEmbed4_maps_collar hw_ssh
    simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
    dsimp only [f_KK]
    have hkn : killingNorm4 S₀.orientedGen4 S₀.g (spacetimePoint4 0 (S₀.Ψ₃ w)) =
        killingNorm4 S₀.orientedGen4 S₀.g (S₀.horizonEmbed4 w) := by
      unfold killingNorm4 quadForm4
      rw [← S₀.spatialProj4_horizonEmbed4 w, ← hg_stat _ hp_col, ← horient_stat _ hp_col]
    rw [hkn]
    exact S₀.orientedGen4_null_on_horizon (S₀.horizonEmbed4_maps_horizon hw)
  have hfKK_sh_d1 : ∀ w ∈ unitSphere3, fderiv ℝ (f_KK ∘ S₀.collarTubularMap3) w w = 0 := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    let p_w := S₀.horizonEmbed4 w
    have hp_col : p_w ∈ stationaryCylinder4 S₀.W_col := S₀.horizonEmbed4_maps_collar hw_ssh
    have hUcol_open : IsOpen (stationaryCylinder4 S₀.W_col) :=
      isOpen_stationaryCylinder4 S₀.W_col_open
    have hd_comp : DifferentiableAt ℝ (f_KK ∘ S₀.collarTubularMap3) w :=
      ((hfKK_sh_cd.contDiffAt ((isOpen_tubShell3 r_hor).mem_nhds hw_sh)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hlin : HasDerivAt (fun s : ℝ => (1 + s) • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w
    have hlhs_hd : HasDerivAt (fun s : ℝ => (f_KK ∘ S₀.collarTubularMap3) ((1 + s) • w))
        (fderiv ℝ (f_KK ∘ S₀.collarTubularMap3) w w) 0 := by
      have hat : HasFDerivAt (f_KK ∘ S₀.collarTubularMap3)
          (fderiv ℝ (f_KK ∘ S₀.collarTubularMap3) w) (((1 : ℝ) + 0) • w) := by
        simpa using hd_comp.hasFDerivAt
      have hc := hat.comp_hasDerivAt (0 : ℝ) hlin
      exact hc
    have hjet_cont : Continuous (S₀.transverseJet4 w) := by
      rw [continuous_pi_iff]; intro μ
      exact continuous_iff_continuousAt.mpr fun s =>
        (S₀.hasDerivAt_transverseJet4_coord w s μ).continuousAt
    have hpre_jet : (S₀.transverseJet4 w) ⁻¹' (stationaryCylinder4 S₀.W_col) ∈ nhds (0 : ℝ) := by
      apply hjet_cont.continuousAt.preimage_mem_nhds
      rw [S₀.transverseJet4_zero]; exact hUcol_open.mem_nhds hp_col
    have hev_eq : (fun s : ℝ => (f_KK ∘ S₀.collarTubularMap3) ((1 + s) • w)) =ᶠ[nhds (0 : ℝ)]
        fun s : ℝ => killingNorm4 S₀.orientedGen4 S₀.g (S₀.transverseJet4 w s) := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num), hpre_jet] with s hs hcol_s
      simp only [Function.comp_apply, S₀.collarTubularMap3_radial hw hs]
      dsimp only [f_KK]; unfold killingNorm4 quadForm4
      rw [← hg_stat _ hcol_s, ← horient_stat _ hcol_s]
    have hkn_d : DifferentiableAt ℝ (killingNorm4 S₀.orientedGen4 S₀.g) (S₀.transverseJet4 w 0) := by
      rw [S₀.transverseJet4_zero]
      exact ((S₀.contDiffOn_killingNorm_orientedGen4.contDiffAt
        (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero
    have hrhs_hd := hasDerivAt_comp_vec4_curve hkn_d
      (fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 ν)
    rw [S₀.transverseJet4_zero] at hrhs_hd
    have h0 : (∑ ν : Fin 4,
        S₀.outwardNull4 w ν *
          pderiv4 ν (killingNorm4 S₀.orientedGen4 S₀.g) (S₀.horizonEmbed4 w)) = 0 :=
      Finset.sum_eq_zero fun ν _ => by
        rw [S₀.pderiv4_killingNorm_orientedGen4_horizon hw ν, mul_zero]
    rw [h0] at hrhs_hd
    exact (hlhs_hd.congr_of_eventuallyEq hev_eq.symm).unique hrhs_hd
  obtain ⟨Q_KKu, hQKKu_cd, hQKKu_fac, hQKKu_sph⟩ :=
    tubular_hadamard_two3 hrhor_pos hrhor_le hfKK_sh_cd hfKK_sh_sph hfKK_sh_d1
  let Q_KK : Vec3 → ℝ := fun q => Q_KKu (Ξ_inv q)
  have hQKK_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_KK W_sh :=
    hQKKu_cd.comp (hΞinv_cd.mono fun _ h => h.1) fun _ h => h.2
  have hfKK_fac : ∀ q ∈ W_sh, f_KK q = (R_tub q) ^ 2 * Q_KK q := by
    intro q hq
    have h1 := hQKKu_fac (Ξ_inv q) hq.2
    simp only [Function.comp_apply, hΞ_right q hq.1] at h1
    exact h1
  have hQKK_hor : ∀ w ∈ unitSphere3, Q_KK (S₀.Ψ₃ w) = -S₀.horizonRedshiftCoeff3 w := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hp_col : S₀.horizonEmbed4 w ∈ stationaryCylinder4 S₀.W_col :=
      S₀.horizonEmbed4_maps_collar hw_ssh
    have hUcol_open : IsOpen (stationaryCylinder4 S₀.W_col) :=
      isOpen_stationaryCylinder4 S₀.W_col_open
    dsimp only [Q_KK]
    rw [← S₀.collarTubularMap3_on_unitSphere3 hw, hΞ_left w (hSh_sub_tub hw_sh), hQKKu_sph w hw]
    have hjet_cd : ContDiff ℝ (⊤ : ℕ∞) (S₀.transverseJet4 w) :=
      S₀.contDiffOn_transverseJet4.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun _ => ⟨S₀.unitSphere3_sub_outwardShell3 hw, trivial⟩
    have hpre_jet : (S₀.transverseJet4 w) ⁻¹' (stationaryCylinder4 S₀.W_col) ∈ nhds (0 : ℝ) := by
      apply hjet_cd.continuous.continuousAt.preimage_mem_nhds
      rw [S₀.transverseJet4_zero]; exact hUcol_open.mem_nhds hp_col
    have hev_eq : (fun R : ℝ => (f_KK ∘ S₀.collarTubularMap3) ((1 + R) • w)) =ᶠ[nhds (0 : ℝ)]
        fun R : ℝ => killingNorm4 S₀.orientedGen4 S₀.g (S₀.transverseJet4 w R) := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num), hpre_jet] with R hR hcol_R
      simp only [Function.comp_apply, S₀.collarTubularMap3_radial hw hR]
      dsimp only [f_KK]; unfold killingNorm4 quadForm4
      rw [← hg_stat _ hcol_R, ← horient_stat _ hcol_R]
    rw [hev_eq.deriv.deriv_eq]
    have hd2 := S₀.second_deriv_killingNorm_orientedGen4_along_curve hw one_pos
      (hjet_cd.contDiffOn.of_le (by simp)) (S₀.transverseJet4_zero w)
      (fun μ => by simpa using S₀.deriv_transverseJet4_coord w 0 μ)
    rw [hd2]; ring
  -- 3. `S¹`-invariant sub-collar `W_hor ⊆ {q ∈ W_sh | 0 < κ_σ q}`:
  let W_pos : Set Vec3 := {q ∈ W_sh | 0 < κ_σ q}
  have hWpos_open : IsOpen W_pos :=
    hκσ_cd.continuousOn.isOpen_inter_preimage hWsh_open isOpen_Ioi
  have hWpos_sub_col : W_pos ⊆ S₀.W_col := fun _ h => hWtub_sub h.1.1
  have hH_sub_Wpos : S₀.horizonSection3 ⊆ W_pos := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hH_sub_Wsh ⟨w, hw, rfl⟩, ?_⟩
    rw [hκσ_hor w hw]; positivity
  have ⟨hWhor_open, hWhor_sub_pos, hWhor_flow⟩ := S₀.isOpen_flowCore3 hWpos_open hWpos_sub_col
  let W_hor : Set Vec3 :=
    {q ∈ S₀.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S₀.spatialFlow3 α q ∈ W_pos}
  have hH_sub_Whor : S₀.horizonSection3 ⊆ W_hor :=
    fun q hq => ⟨S₀.horizon_sub_collar hq, fun α _ =>
      hH_sub_Wpos (S₀.spatialFlow3_preserves_horizon α hq)⟩
  have hWhor_sub_sh : W_hor ⊆ W_sh := fun _ hq => (hWhor_sub_pos hq).1
  have hWhor_sub_Wt : W_hor ⊆ W_target := hWhor_sub_sh.trans hWsh_sub_Wt
  have hWhor_sub_invσ : W_hor ⊆ W_inv_σ := fun _ hq => (hWhor_sub_Wt hq).1
  have hWhor_sub_Winv : W_hor ⊆ E_col.W_inv := fun _ hq => (hWhor_sub_Wt hq).2.1
  have hWhor_sub_Wball : W_hor ⊆ E_col.W_ball := fun _ hq => (hWhor_sub_Wt hq).2.2
  have hκσ_pos_hor : ∀ q ∈ W_hor, 0 < κ_σ q := fun _ hq => (hWhor_sub_pos hq).2
  have hR_eq_div : ∀ q ∈ W_hor, R_tub q = σ_3 q / κ_σ q := by
    intro q hq
    rw [hσ3_fac q (hWhor_sub_sh hq), mul_div_cancel_right₀ _ (ne_of_gt (hκσ_pos_hor q hq))]
  -- 4. Construct `W_til₃` on `W_hor`:
  let g_ZZ : Vec3 → ℝ := fun q =>
    killingNorm4 S₀.Z_col S₀.g (spacetimePoint4 0 q)
  have hgZZ_cd_col : ContDiffOn ℝ (⊤ : ℕ∞) g_ZZ S₀.W_col := by
    unfold g_ZZ killingNorm4 quadForm4 bilinForm4
    have hU_sub : stationaryCylinder4 S₀.W_col ⊆ stationaryCylinder4 S₀.Ω₃ :=
      fun _ hx => S₀.W_col_sub hx
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((S₀.periodic_collar_flow.killing.smooth μ).comp hsp0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq).mul
        (((S₀.vacuum.smooth μ ν).mono hU_sub).comp hsp0_cd.contDiffOn
          fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)).mul
        ((S₀.periodic_collar_flow.killing.smooth ν).comp hsp0_cd.contDiffOn
          fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)
  let W_til₃ : Vec3 → ℝ := fun q =>
    ((Q_KZ q) ^ 2 - Q_KK q * g_ZZ q) / (κ_σ q) ^ 2
  have hW_til₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_til₃ W_hor :=
    (((hQKZ_cd.mono hWhor_sub_sh).pow 2).sub
      ((hQKK_cd.mono hWhor_sub_sh).mul (hgZZ_cd_col.mono (hWhor_sub_pos.trans hWpos_sub_col)))).div
      ((hκσ_cd.mono hWhor_sub_sh).pow 2)
      fun q hq => pow_ne_zero 2 (ne_of_gt (hκσ_pos_hor q hq))
  have hT_decomp : ∀ x : Vec4,
      stationaryVec4 x = S₀.ε_K • S₀.orientedGen4 x + S₀.Ω_rot • S₀.Z_col x := by
    intro x; ext μ
    have hε2 : S₀.ε_K ^ 2 = 1 := S₀.ε_K_sq
    unfold orientedGen4 rawGen4
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (stationaryVec4 x μ - S₀.Ω_rot * S₀.Z_col x μ) * (-hε2)
  have hW₃_fac : ∀ q ∈ W_hor, W₃ q = (σ_3 q) ^ 2 * W_til₃ q := by
    intro q hq
    let x0 := spacetimePoint4 0 q
    have hx0_Winv : x0 ∈ stationaryCylinder4 E_col.W_inv :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hWhor_sub_Winv hq)
    have hx0_col : x0 ∈ stationaryCylinder4 S₀.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hWpos_sub_col (hWhor_sub_pos hq))
    have hgs : (S₀.g x0).IsSymm := (S₀.vacuum.lorentzian x0 (S₀.W_col_sub hx0_col)).symm
    have hZeq : E_col.Z_ext x0 = S₀.Z_col x0 := E_col.agrees_Z_on_W_inv x0 hx0_Winv
    have horb_eq : W₃ q = orbitAreaInvariant4 S₀.orientedGen4 S₀.Z_col S₀.g x0 := by
      dsimp only [W₃]
      have h1 : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x0 =
          orbitAreaInvariant4 (fun y => S₀.ε_K • S₀.orientedGen4 y + S₀.Ω_rot • S₀.Z_col y)
            S₀.Z_col S₀.g x0 := by
        unfold orbitAreaInvariant4 killingNorm4 quadForm4
        dsimp only []
        rw [hZeq, hT_decomp x0]
      rw [h1]
      exact orbitAreaInvariant4_add_smul_left S₀.orientedGen4 S₀.Z_col S₀.ε_K_sq S₀.Ω_rot hgs
    rw [horb_eq]
    change (f_KZ q) ^ 2 - f_KK q * g_ZZ q = (σ_3 q) ^ 2 * W_til₃ q
    rw [hfKZ_fac q (hWhor_sub_sh hq), hfKK_fac q (hWhor_sub_sh hq), hR_eq_div q hq]
    dsimp only [W_til₃]
    have hκ_ne : κ_σ q ≠ 0 := ne_of_gt (hκσ_pos_hor q hq)
    field_simp [hκ_ne]
  have hgZZ_hor : ∀ w ∈ unitSphere3, g_ZZ (S₀.Ψ₃ w) = S₀.horizonOrbitNormSq3 w := by
    intro w hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hp_col : S₀.horizonEmbed4 w ∈ stationaryCylinder4 S₀.W_col :=
      S₀.horizonEmbed4_maps_collar hw_ssh
    dsimp only [g_ZZ]
    have h1 : killingNorm4 S₀.Z_col S₀.g (spacetimePoint4 0 (S₀.Ψ₃ w)) =
        killingNorm4 S₀.Z_col S₀.g (S₀.horizonEmbed4 w) := by
      unfold killingNorm4 quadForm4
      rw [← S₀.spatialProj4_horizonEmbed4 w, ← hg_stat _ hp_col, ← hZcol_stat _ hp_col]
    rw [h1]
    unfold killingNorm4 quadForm4
    rw [S₀.Z_col_horizonEmbed4 hw_ssh]
    have hZ_tang : (∑ i : Fin 3, w i * S₀.sphereGen3 w i) = 0 :=
      S₀.sphereGen3_tangent_unitSphere3 hw
    have hte : fderiv ℝ S₀.horizonEmbed4 w (S₀.sphereGen3 w) =
        S₀.tangEmbedVec4 w (S₀.sphereGen3 w) := by
      unfold tangEmbedVec4; rw [tangProj3_eq_self_of_orth hZ_tang]
    rw [hte]
    have hb := S₀.bilinForm3_sphereMetric3 w (S₀.sphereGen3 w) (S₀.sphereGen3 w)
    rw [hZ_tang, zero_mul, zero_add] at hb
    exact hb.symm
  have hW_til₃_hor : ∀ w ∈ unitSphere3, W_til₃ (S₀.Ψ₃ w) = 4 * (1 - (G_tw.y_S w) ^ 2) := by
    intro w hw
    dsimp only [W_til₃]
    rw [hQKZ_hor w hw, hQKK_hor w hw, hgZZ_hor w hw, hκσ_hor w hw,
        G_tw.horizon_twist_axial_eq w hw, G_tw.horizon_redshift_eq w hw,
        G_tw.horizon_orbit_norm_eq w hw]
    have hU_ne : G_tw.U_tot ≠ 0 := ne_of_gt G_tw.U_tot_pos
    have hden_ne : 1 + (G_tw.y_S w) ^ 2 ≠ 0 := by positivity
    have hk2 : G_tw.k ^ 2 = 1 := by rcases G_tw.k_cases with hk | hk <;> simp [hk]
    field_simp [hU_ne, hden_ne]
    rw [hk2]; ring
  have hW₃_flow_hor : ∀ α : ℝ, ∀ q ∈ W_hor, W₃ (S₀.spatialFlow3 α q) = W₃ q := by
    intro α q hq
    let x0 := spacetimePoint4 0 q
    have hx0_ext : x0 ∈ stationaryCylinder4 E_col.W_ext :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr
        (E_col.W_ext_eq ▸ Or.inl (hWhor_sub_Winv hq))
    have hx0_Winv : x0 ∈ stationaryCylinder4 E_col.W_inv :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hWhor_sub_Winv hq)
    have hx0_col : x0 ∈ stationaryCylinder4 S₀.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hWpos_sub_col (hWhor_sub_pos hq))
    have hsp_fl : S₀.spatialFlow3 α q = spatialProj4 (E_col.Φ_ext α x0) := by
      rw [E_col.agrees_Φ_on_W_inv α x0 hx0_Winv, S₀.spatialProj4_Φ_col α hx0_col,
          spatialProj4_spacetimePoint4]
    have hW_orb := orbitAreaInvariant4_E_col_flow_eq S A E_col α hx0_ext
    have hslice_eq : ∀ y ∈ stationaryCylinder4 E_col.W_ext,
        orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g y = W₃ (spatialProj4 y) := by
      intro y hy
      dsimp only [W₃]
      have hy0 : spacetimePoint4 0 (spatialProj4 y) ∈ stationaryCylinder4 E_col.W_ext :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hy
      have hg_y : S₀.g y = S₀.g (spacetimePoint4 0 (spatialProj4 y)) := by
        have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
          ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
        conv_lhs => rw [hst]
        exact S₀.g_stationaryFlow4_eq (y 0) (E_col.W_ext_sub_Ω₃ hy0)
      have hZ_y : E_col.Z_ext y = E_col.Z_ext (spacetimePoint4 0 (spatialProj4 y)) := by
        ext μ
        rw [← E_col.periodic_flow.flow_generator _ hy μ,
            ← E_col.periodic_flow.flow_generator _ hy0 μ]
        have hfl : (fun θ : ℝ => E_col.Φ_ext θ y μ) =
            fun θ : ℝ => E_col.Φ_ext θ (spacetimePoint4 0 (spatialProj4 y)) μ +
              ((y 0) • basisVec4 0 : Vec4) μ := by
          ext θ
          have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
            ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
          conv_lhs => rw [hst]
          rw [E_col.periodic_flow.flow_stationary θ (y 0) _ hy0, stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      unfold orbitAreaInvariant4 killingNorm4 quadForm4
      rw [hg_y, hZ_y]; rfl
    rw [hslice_eq _ (E_col.periodic_flow.flow_maps α x0 hx0_ext), hslice_eq x0 hx0_ext,
        spatialProj4_spacetimePoint4, ← hsp_fl] at hW_orb
    exact hW_orb
  have hW_til₃_flow : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_hor,
      W_til₃ (spatialProj4 (E_col.Φ_ext θ x)) = W_til₃ (spatialProj4 x) := by
    intro θ x hx
    let q := spatialProj4 x
    have hq_hor : q ∈ W_hor := hx
    have hx_Winv : x ∈ stationaryCylinder4 E_col.W_inv := hWhor_sub_Winv hx
    have hx_col : x ∈ stationaryCylinder4 S₀.W_col := hWpos_sub_col (hWhor_sub_pos hx)
    have hsp_eq : spatialProj4 (E_col.Φ_ext θ x) = S₀.spatialFlow3 θ q := by
      rw [E_col.agrees_Φ_on_W_inv θ x hx_Winv, S₀.spatialProj4_Φ_col θ hx_col]
    rw [hsp_eq]
    change W_til₃ (S₀.spatialFlow3 θ q) = W_til₃ q
    by_cases hσ0 : σ_3 q = 0
    · obtain ⟨w, hw, hw_eq⟩ : q ∈ S₀.horizonSection3 :=
        (hH_iff_σ q (hWhor_sub_invσ hq_hor)).mpr hσ0
      rw [← hw_eq]
      have hfl_hor : S₀.spatialFlow3 θ (S₀.Ψ₃ w) = S₀.Ψ₃ (S₀.sphereFlow3 θ w) := by
        have hsh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
        have h1 := congr_arg spatialProj4 (S₀.Φ_col_horizonEmbed4 θ hsh)
        rw [S₀.spatialProj4_Φ_col θ (S₀.horizonEmbed4_maps_collar hsh),
            S₀.spatialProj4_horizonEmbed4, S₀.spatialProj4_horizonEmbed4] at h1
        exact h1
      rw [hfl_hor, hW_til₃_hor _ (S₀.sphereFlow3_preserves_unitSphere3 θ hw), hW_til₃_hor w hw,
          G_tw.y_S_invariant θ w hw]
    · have hσ_fl : σ_3 (S₀.spatialFlow3 θ q) = σ_3 q := hσ3_flow_inv θ q (hWhor_sub_invσ hq_hor)
      have h1 := hW₃_fac (S₀.spatialFlow3 θ q) (hWhor_flow θ q hq_hor)
      rw [hσ_fl, hW₃_flow_hor θ q hq_hor, hW₃_fac q hq_hor] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 hσ0) h1.symm
  have hW_til₃_axis0 : ∀ q ∈ W_hor, E_col.Z_ext (spacetimePoint4 0 q) = 0 → W_til₃ q = 0 := by
    intro q hq hZ0
    by_cases hσ0 : σ_3 q = 0
    · obtain ⟨w, hw, hw_eq⟩ : q ∈ S₀.horizonSection3 :=
        (hH_iff_σ q (hWhor_sub_invσ hq)).mpr hσ0
      have hZcol0 : S₀.Z_col (spacetimePoint4 0 q) = 0 := by
        rw [← E_col.agrees_Z_on_W_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr
          (hWhor_sub_Winv hq))]
        exact hZ0
      rw [← hw_eq] at hZcol0 ⊢
      have hg0 : S₀.horizonOrbitNormSq3 w = 0 := by
        rw [← hgZZ_hor w hw]; dsimp [g_ZZ]; unfold killingNorm4 quadForm4 bilinForm4; simp [hZcol0]
      rw [G_tw.horizon_orbit_norm_eq w hw] at hg0
      have hnum0 : G_tw.U_tot * (1 - (G_tw.y_S w) ^ 2) = 0 :=
        (div_eq_zero_iff.mp hg0).resolve_right (by positivity)
      have hy1 : 1 - (G_tw.y_S w) ^ 2 = 0 :=
        (mul_eq_zero.mp hnum0).resolve_left (ne_of_gt G_tw.U_tot_pos)
      rw [hW_til₃_hor w hw, hy1, mul_zero]
    · have hW0 : W₃ q = 0 := by
        dsimp [W₃]; unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4; simp [hZ0]
      have h1 := hW₃_fac q hq
      rw [hW0] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 2 hσ0)
  -- 5. Decomposition `W_til₃ q = c_hor q * g_ZZ q + σ_3 q * H_til q` for pole-corner Laplacian:
  let c_hor : Vec3 → ℝ := fun q =>
    4 * (1 + (G_tw.y_S (radialProj3 (Ξ_inv q))) ^ 2) / G_tw.U_tot
  have hc_hor_cd_sh : ContDiffOn ℝ (⊤ : ℕ∞) c_hor W_sh := by
    have hrad_maps : MapsTo (fun q => radialProj3 (Ξ_inv q)) W_sh (exteriorBall3 (1 / 2 : ℝ)) := by
      intro q hq
      have hw := radialProj3_mem_unitSphere3
        (euclidNormSq3_pos_of_mem_exteriorBall3 (hSh_sub_half hq.2))
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (radialProj3 (Ξ_inv q))
      have hw1 : euclidNormSq3 (radialProj3 (Ξ_inv q)) = 1 := hw
      rw [hw1]; norm_num
    have hy_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => G_tw.y_S (radialProj3 (Ξ_inv q))) W_sh :=
      G_tw.y_S_smooth.comp ((contDiffOn_radialProj3.mono hSh_sub_half).comp
        (hΞinv_cd.mono fun _ h => h.1) fun _ h => h.2) hrad_maps
    exact (contDiffOn_const.mul (contDiffOn_const.add (hy_c.pow 2))).div contDiffOn_const
      fun _ _ => ne_of_gt G_tw.U_tot_pos
  -- Shrink `r_hor` to `r_hor2 ∈ (0, r_hor]` mapped into `W_hor` so `tubular_hadamard_one3` applies to `W_til₃ - c_hor * g_ZZ`:
  have hex_rhor2 : ∃ r_hor2 : ℝ, 0 < r_hor2 ∧ r_hor2 ≤ r_hor ∧
      MapsTo S₀.collarTubularMap3 (tubShell3 r_hor2) W_hor := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ u : Vec3,
        |euclidNorm3 u - 1| ≤ min r_hor (1 / ((n : ℝ) + 4)) ∧
        S₀.collarTubularMap3 u ∉ W_hor := by
      intro n
      let rn := min r_hor (1 / ((n : ℝ) + 4))
      have hrn_pos : 0 < rn := lt_min hrhor_pos (by positivity)
      have hnot_maps := hno rn hrn_pos (min_le_left _ _)
      dsimp only [MapsTo] at hnot_maps
      push Not at hnot_maps
      obtain ⟨u', hu'_sh, hu_not⟩ := hnot_maps
      exact ⟨u', le_of_lt hu'_sh, hu_not⟩
    choose u_seq hu_le hu_not using hseq
    have hcomp : IsCompact {u : Vec3 | |euclidNorm3 u - 1| ≤ r_hor} :=
      isCompact_closedTubShell3 (hrhor_le.trans (by norm_num))
    obtain ⟨u₀, _, φ, hφ_mono, hu_lim⟩ :=
      hcomp.tendsto_subseq fun n => (hu_le n).trans (min_le_left _ _)
    have hnorm_lim : Tendsto (fun k => |euclidNorm3 (u_seq (φ k)) - 1|) atTop
        (nhds |euclidNorm3 u₀ - 1|) :=
      (((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs.tendsto
        u₀).comp hu_lim
    have hzero_lim : Tendsto (fun k => min r_hor (1 / ((φ k : ℝ) + 4))) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 4)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := (tendsto_const_nhds (x := r_hor)).min (h1.comp hφ_mono.tendsto_atTop)
      simpa [min_eq_right (le_of_lt hrhor_pos)] using h2
    have habs0 : |euclidNorm3 u₀ - 1| ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm_lim hzero_lim (Eventually.of_forall fun k => hu_le (φ k))
    have hu₀_sph : u₀ ∈ unitSphere3 := by
      have hn1 : euclidNorm3 u₀ = 1 := by
        linarith [abs_nonneg (euclidNorm3 u₀ - 1), abs_le.mp habs0]
      change euclidNormSq3 u₀ = 1; rw [← sq_euclidNorm3 u₀, hn1, one_pow]
    have hΞu₀ : S₀.collarTubularMap3 u₀ ∈ W_hor := by
      rw [S₀.collarTubularMap3_on_unitSphere3 hu₀_sph]
      exact hH_sub_Whor ⟨u₀, hu₀_sph, rfl⟩
    have hu₀_half : u₀ ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u₀
      have hw1 : euclidNormSq3 u₀ = 1 := hu₀_sph; rw [hw1]; norm_num
    have hΞ_ca : ContinuousAt S₀.collarTubularMap3 u₀ :=
      S₀.contDiffOn_collarTubularMap3.continuousOn.continuousAt
        ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hu₀_half)
    obtain ⟨k, hk⟩ := ((hΞ_ca.tendsto.comp hu_lim).eventually (hWhor_open.mem_nhds hΞu₀)).exists
    exact hu_not (φ k) hk
  obtain ⟨r_hor2, hr2_pos, hr2_le_hor, hΞ_maps_Whor⟩ := hex_rhor2
  have hr2_le : r_hor2 ≤ 1 / 4 := hr2_le_hor.trans hrhor_le
  let Sh2 := tubShell3 r_hor2
  have hSh2_sub_Sh : Sh2 ⊆ Sh := fun _ hu => lt_of_lt_of_le hu hr2_le_hor
  let W_sh2 : Set Vec3 := W_hor ∩ (Ξ_inv ⁻¹' Sh2)
  have hWsh2_open : IsOpen W_sh2 :=
    (hΞinv_cd.mono fun _ h => (hWhor_sub_sh h).1).continuousOn.isOpen_inter_preimage
      hWhor_open (isOpen_tubShell3 r_hor2)
  have hH_sub_Wsh2 : S₀.horizonSection3 ⊆ W_sh2 := by
    intro q hq
    refine ⟨hH_sub_Whor hq, ?_⟩
    change |euclidNorm3 (Ξ_inv q) - 1| < r_hor2
    rw [(hH_iff_tub q (hH_sub_tub hq)).mp hq]; simp [hr2_pos]
  have ⟨hWhor2_open, hWhor2_sub, hWhor2_flow⟩ :=
    S₀.isOpen_flowCore3 hWsh2_open (fun _ h => hWpos_sub_col (hWhor_sub_pos h.1))
  let W_hor2 : Set Vec3 :=
    {q ∈ S₀.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S₀.spatialFlow3 α q ∈ W_sh2}
  have hH_sub_Whor2 : S₀.horizonSection3 ⊆ W_hor2 :=
    fun q hq => ⟨S₀.horizon_sub_collar hq, fun α _ =>
      hH_sub_Wsh2 (S₀.spatialFlow3_preserves_horizon α hq)⟩
  have hWhor2_sub_hor : W_hor2 ⊆ W_hor := fun _ hq => (hWhor2_sub hq).1
  have hWhor2_maps_Sh2 : MapsTo Ξ_inv W_hor2 Sh2 := fun _ hq => (hWhor2_sub hq).2
  -- Factor `W_til₃ - c_hor * g_ZZ` on `Sh2`:
  let D_H : Vec3 → ℝ := fun q => W_til₃ q - c_hor q * g_ZZ q
  have hDH_sh2_cd : ContDiffOn ℝ (⊤ : ℕ∞) (D_H ∘ S₀.collarTubularMap3) Sh2 := by
    have hDH_hor : ContDiffOn ℝ (⊤ : ℕ∞) D_H W_hor :=
      hW_til₃_cd.sub ((hc_hor_cd_sh.mono hWhor_sub_sh).mul
        (hgZZ_cd_col.mono (hWhor_sub_pos.trans hWpos_sub_col)))
    exact hDH_hor.comp (hΞ_cd_Sh.mono hSh2_sub_Sh) hΞ_maps_Whor
  have hDH_sph : ∀ w ∈ unitSphere3, (D_H ∘ S₀.collarTubularMap3) w = 0 := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
    dsimp only [D_H, c_hor]
    rw [← S₀.collarTubularMap3_on_unitSphere3 hw, hΞ_left w (hSh_sub_tub hw_sh),
        radialProj3_eq_self hw, S₀.collarTubularMap3_on_unitSphere3 hw,
        hW_til₃_hor w hw, hgZZ_hor w hw, G_tw.horizon_orbit_norm_eq w hw]
    have hU_ne : G_tw.U_tot ≠ 0 := ne_of_gt G_tw.U_tot_pos
    have hden_ne : 1 + (G_tw.y_S w) ^ 2 ≠ 0 := by positivity
    field_simp [hU_ne, hden_ne]; ring
  obtain ⟨Q_Hu, hQHu_cd, hQHu_fac, _⟩ :=
    tubular_hadamard_one3 hr2_pos hr2_le hDH_sh2_cd hDH_sph
  let H_til : Vec3 → ℝ := fun q => Q_Hu (Ξ_inv q) / κ_σ q
  have hH_til_cd : ContDiffOn ℝ (⊤ : ℕ∞) H_til W_hor2 :=
    (hQHu_cd.comp (hΞinv_cd.mono fun _ h => (hWhor_sub_sh (hWhor2_sub_hor h)).1)
      hWhor2_maps_Sh2).div (hκσ_cd.mono (hWhor2_sub_hor.trans hWhor_sub_sh))
      fun q hq => ne_of_gt (hκσ_pos_hor q (hWhor2_sub_hor hq))
  have hW_til₃_decomp : ∀ q ∈ W_hor2, W_til₃ q = c_hor q * g_ZZ q + σ_3 q * H_til q := by
    intro q hq
    have hq_hor : q ∈ W_hor := hWhor2_sub_hor hq
    have hq_sh : q ∈ W_sh := hWhor_sub_sh hq_hor
    have h1 := hQHu_fac (Ξ_inv q) (hWhor2_maps_Sh2 hq)
    simp only [Function.comp_apply, hΞ_right q hq_sh.1] at h1
    dsimp only [D_H, H_til] at h1 ⊢
    have hR := hR_eq_div q hq_hor
    change euclidNorm3 (Ξ_inv q) - 1 = σ_3 q / κ_σ q at hR
    rw [hR] at h1
    have hκ_ne : κ_σ q ≠ 0 := ne_of_gt (hκσ_pos_hor q hq_hor)
    have hmul : (σ_3 q / κ_σ q) * Q_Hu (Ξ_inv q) = σ_3 q * (Q_Hu (Ξ_inv q) / κ_σ q) := by
      field_simp [hκ_ne]
    linarith
  have hpole_vals : ∀ w_pole ∈ unitSphere3, S₀.sphereGen3 w_pole = 0 →
      c_hor (S₀.Ψ₃ w_pole) = 2 / G_tw.M ^ 2 ∧ H_til (S₀.Ψ₃ w_pole) = 0 := by
    intro w_pole hw_pole hz_pole
    have hw_sh : w_pole ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw_pole
    have hc_val : c_hor (S₀.Ψ₃ w_pole) = 2 / G_tw.M ^ 2 := by
      dsimp only [c_hor]
      rw [← S₀.collarTubularMap3_on_unitSphere3 hw_pole, hΞ_left w_pole (hSh_sub_tub hw_sh),
          radialProj3_eq_self hw_pole, G_tw.U_tot_eq_four_M_sq]
      have hy_sq : (G_tw.y_S w_pole) ^ 2 = 1 := by
        rcases (G_tw.sphere_gen_zero_iff w_pole hw_pole).mp hz_pole with hy | hy <;> simp [hy]
      rw [hy_sq]
      have hM_ne : G_tw.M ≠ 0 := ne_of_gt G_tw.M_pos
      field_simp [hM_ne]; ring
    refine ⟨hc_val, ?_⟩
    obtain ⟨δ_ax, γ_ax, hδ_ax_pos, hγ_ax_cd, hγ_ax0, _, hγ_ax_ball, hγ_ax_Q⟩ :=
      S₀.exists_axis_curve_in_collar hw_pole hz_pole hWhor2_open
        (fun _ h => hWpos_sub_col (hWhor_sub_pos (hWhor2_sub_hor h)))
        (hH_sub_Whor2 ⟨w_pole, hw_pole, rfl⟩)
    have hH_til_cont0 : ContinuousAt (H_til ∘ γ_ax) 0 := by
      have hγ_ca : ContinuousAt γ_ax 0 :=
        hγ_ax_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_ax_pos))
      have hH_ca : ContinuousAt H_til (γ_ax 0) :=
        hH_til_cd.continuousOn.continuousAt (hWhor2_open.mem_nhds (hγ_ax_ball 0 (Metric.mem_ball_self hδ_ax_pos)).1)
      exact ContinuousAt.comp hH_ca hγ_ca
    have hev0 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), (H_til ∘ γ_ax) s = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_ax_pos] with s hs
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ_ax := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
      obtain ⟨hγ_hor2, hZcol0⟩ := hγ_ax_ball s hs_ball
      have hγ_hor : γ_ax s ∈ W_hor := hWhor2_sub_hor hγ_hor2
      have hσ_pos : 0 < σ_3 (γ_ax s) := (hQ_iff_σ _ (hWhor_sub_invσ hγ_hor)).mp (hγ_ax_Q s hs)
      have hZext0 : E_col.Z_ext (spacetimePoint4 0 (γ_ax s)) = 0 := by
        rw [E_col.agrees_Z_on_W_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (hWhor_sub_Winv hγ_hor)), hZcol0]
      have hW_til0 : W_til₃ (γ_ax s) = 0 := hW_til₃_axis0 (γ_ax s) hγ_hor hZext0
      have hg0 : g_ZZ (γ_ax s) = 0 := by
        dsimp [g_ZZ]; unfold killingNorm4 quadForm4 bilinForm4; simp [hZcol0]
      have hdec := hW_til₃_decomp (γ_ax s) hγ_hor2
      rw [hW_til0, hg0, mul_zero, zero_add] at hdec
      exact (mul_eq_zero.mp hdec.symm).resolve_left (ne_of_gt hσ_pos)
    have ht1 : Tendsto (H_til ∘ γ_ax) (nhdsWithin 0 (Ioi 0)) (nhds ((H_til ∘ γ_ax) 0)) :=
      hH_til_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (H_til ∘ γ_ax) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (hev0.mono fun _ hs => hs.symm)
    have heq := tendsto_nhds_unique ht1 ht2
    simpa [Function.comp_def, hγ_ax0] using heq
  -- 6. Factor `B_σ3` across `S₀.horizonSection3` to obtain `N_B`:
  let σ_4 : Vec4 → ℝ := fun x => σ_3 (spatialProj4 x)
  have hσ4_cd_hor : ContDiffOn ℝ (⊤ : ℕ∞) σ_4 (stationaryCylinder4 W_hor) :=
    (hσ3_cd_inv.mono hWhor_sub_invσ).comp contDiff_spatialProj4.contDiffOn fun _ hx => hx
  let B_σ4 : Vec4 → Vec4 := fun x γ =>
    -Real.sqrt (-(S₀.g x).det) *
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α γ * stationaryVec4 x μ * S₀.Z_col x ν *
          (S₀.g x)⁻¹ α lam * pderiv4 lam σ_4 x
  let B_σ3 : Vec3 → Vec3 := fun q i => B_σ4 (spacetimePoint4 0 q) i.succ
  have hg_Uhor : IsSmoothLorentzianMetric4 S₀.g (stationaryCylinder4 W_hor) :=
    ⟨isOpen_stationaryCylinder4 hWhor_open,
     fun a b => (S₀.vacuum.smooth a b).mono
       (stationaryCylinder4_mono ((hWhor_sub_pos.trans hWpos_sub_col).trans S₀.W_col_sub)),
     fun x hx => S₀.vacuum.lorentzian x
       (S₀.W_col_sub (hWpos_sub_col (hWhor_sub_pos hx)))⟩
  have hBσ4_cd : ∀ γ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B_σ4 x γ)
      (stationaryCylinder4 W_hor) := fun γ => by
    dsimp only [B_σ4]
    refine (contDiffOn_sqrt_neg_det4 hg_Uhor).neg.mul ?_
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ContDiffOn.sum fun α _ => ContDiffOn.sum fun lam _ =>
        ((((contDiffOn_const.mul contDiffOn_const).mul
          ((S₀.periodic_collar_flow.killing.smooth ν).mono
            (stationaryCylinder4_mono (hWhor_sub_pos.trans hWpos_sub_col)))).mul
          (contDiffOn_inv_metric_entry4 hg_Uhor α lam)).mul
          (contDiffOn_pderiv4_top lam (isOpen_stationaryCylinder4 hWhor_open) hσ4_cd_hor))
  have hBσ3_cd : ContDiffOn ℝ (⊤ : ℕ∞) B_σ3 W_hor := by
    rw [contDiffOn_pi]; intro i
    exact (hBσ4_cd i.succ).comp hsp0_cd.contDiffOn
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
  -- `pderiv4 lam σ_4` is `x 0`-independent on `stationaryCylinder4 W_hor`:
  have hp_σ4_stat : ∀ x ∈ stationaryCylinder4 W_hor, ∀ lam : Fin 4,
      pderiv4 lam σ_4 x = pderiv4 lam σ_4 (spacetimePoint4 0 (spatialProj4 x)) := by
    intro x hx lam
    have hev : (fun y : Vec4 => σ_4 (stationaryFlow4 (x 0) y)) =ᶠ[nhds (spacetimePoint4 0 (spatialProj4 x))]
        σ_4 := Eventually.of_forall fun _ => rfl
    have hd_sh : DifferentiableAt ℝ (stationaryFlow4 (x 0)) (spacetimePoint4 0 (spatialProj4 x)) := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow4 (x 0)) := by
        rw [contDiff_pi]; intro μ; cases μ using Fin.cases with
        | zero => exact (contDiff_coord4 0).add contDiff_const
        | succ j => exact contDiff_coord4 j.succ
      exact (hcd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hst : stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) = x := by
      ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    have hd_σ : DifferentiableAt ℝ σ_4 (stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x))) := by
      rw [hst]
      exact ((hσ4_cd_hor.contDiffAt ((isOpen_stationaryCylinder4 hWhor_open).mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hchain := pderiv4_comp_vec4 hd_σ hd_sh lam
    have hJ : ∀ ρ : Fin 4,
        jacobianMat4 (stationaryFlow4 (x 0)) (spacetimePoint4 0 (spatialProj4 x)) ρ lam =
          if ρ = lam then 1 else 0 := by
      intro ρ; unfold jacobianMat4; simp only [Matrix.of_apply]
      cases ρ using Fin.cases with
      | zero =>
          change pderiv4 lam (fun y : Vec4 => y 0 + x 0) _ = _
          rw [pderiv4_add (differentiableAt_coord4 0 _) (differentiableAt_const _) lam,
              pderiv4_const, add_zero, pderiv4_coord]
      | succ j =>
          change pderiv4 lam (fun y : Vec4 => y j.succ) _ = _
          rw [pderiv4_coord]
    rw [← pderiv4_eq_of_eventuallyEq hev lam, hchain, hst]
    simp_rw [hJ]; simp
  have hBσ3_sph : ∀ i : Fin 3, ∀ w ∈ unitSphere3, B_σ3 (S₀.Ψ₃ w) i = 0 := by
    intro i w hw
    let p := S₀.horizonEmbed4 w
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hp_hor : p ∈ stationaryCylinder4 W_hor := by
      change spatialProj4 p ∈ W_hor
      rw [S₀.spatialProj4_horizonEmbed4]; exact hH_sub_Whor ⟨w, hw, rfl⟩
    have hp_col : p ∈ stationaryCylinder4 S₀.W_col := S₀.horizonEmbed4_maps_collar hw_ssh
    have hBp_eq : B_σ3 (S₀.Ψ₃ w) i = B_σ4 p i.succ := by
      let p0 := spacetimePoint4 0 (spatialProj4 p)
      have hp0_eq : spacetimePoint4 0 (S₀.Ψ₃ w) = p0 :=
        congrArg (spacetimePoint4 0) (S₀.spatialProj4_horizonEmbed4 w).symm
      change B_σ4 (spacetimePoint4 0 (S₀.Ψ₃ w)) i.succ = B_σ4 p i.succ
      rw [hp0_eq]
      dsimp only [B_σ4]
      have hg0 : S₀.g p0 = S₀.g p := (hg_stat p hp_col).symm
      have hZ0 : S₀.Z_col p0 = S₀.Z_col p := (hZcol_stat p hp_col).symm
      have hd0 : (fun lam => pderiv4 lam σ_4 p0) = (fun lam => pderiv4 lam σ_4 p) :=
        funext fun lam => (hp_σ4_stat p hp_hor lam).symm
      exact congrArg₂ (· * ·)
        (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => -Real.sqrt (-M.det)) hg0)
        (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun lam _ => by
            let f_term := fun (M : Matrix (Fin 4) (Fin 4) ℝ) (Z : Vec4) (D : Fin 4 → ℝ) =>
              leviCivita4 μ ν α i.succ * stationaryVec4 p μ * Z ν * M⁻¹ α lam * D lam
            change f_term (S₀.g p0) (S₀.Z_col p0) (fun l => pderiv4 l σ_4 p0) =
              f_term (S₀.g p) (S₀.Z_col p) (fun l => pderiv4 l σ_4 p)
            rw [hg0, hZ0, hd0])
    rw [hBp_eq]
    by_cases hgen0 : S₀.sphereGen3 w = 0
    · have hZp0 : S₀.Z_col p = 0 := by rw [S₀.Z_col_horizonEmbed4 hw_ssh, hgen0, map_zero]
      dsimp only [B_σ4]
      have hsum0 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α i.succ * stationaryVec4 p μ * S₀.Z_col p ν *
            (S₀.g p)⁻¹ α lam * pderiv4 lam σ_4 p) = 0 :=
        Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
          Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun lam _ => by
            let a0 := leviCivita4 μ ν α i.succ * stationaryVec4 p μ
            let b0 := (S₀.g p)⁻¹ α lam
            let c0 := pderiv4 lam σ_4 p
            have hZ0_ν : S₀.Z_col p ν = 0 := by rw [hZp0]; rfl
            show a0 * S₀.Z_col p ν * b0 * c0 = 0
            rw [hZ0_ν, mul_zero, zero_mul, zero_mul]
      rw [hsum0, mul_zero]
    · have hw_reg : w ∈ S₀.regSphere3 := ⟨hw, hgen0⟩
      let F := corotHorizonFrameMat4 S₀ w
      have hF_det_ne : F.det ≠ 0 := (G_tw.corot_frame_sign w hw_reg).1
      have hFt_u : IsUnit F.transpose.det := by
        rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hF_det_ne
      have hgram := corotHorizonFrameMat4_gram_eq S₀ hw_reg
      let dσ : Vec4 := fun lam => pderiv4 lam σ_4 p
      have hd_σp : DifferentiableAt ℝ σ_4 p :=
        ((hσ4_cd_hor.contDiffAt ((isOpen_stationaryCylinder4 hWhor_open).mem_nhds hp_hor)).of_le
          (by simp)).differentiableAt one_ne_zero
      -- `Fᵀ.mulVec dσ` vanishes on `0, 2, 3`:
      have hFd0 : (F.transpose.mulVec dσ) 0 = 0 := by
        have hT0 : pderiv4 0 σ_4 p = 0 := by
          unfold pderiv4
          have hproj_clm : HasFDerivAt spatialProj4
              (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) p := by
            rw [hasFDerivAt_pi]; intro j; exact (coordCLM4 j.succ).hasFDerivAt
          have hd3 : DifferentiableAt ℝ σ_3 (spatialProj4 p) :=
            (((hσ3_cd_inv.mono hWhor_sub_invσ).contDiffAt (hWhor_open.mem_nhds hp_hor)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hcomp := hd3.hasFDerivAt.comp p hproj_clm
          change HasFDerivAt σ_4 _ _ at hcomp
          rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
          have h0 : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 0) = 0 := by
            ext j; simp [basisVec4_apply]
          rw [h0, map_zero]
        have hZ0 : (∑ lam : Fin 4, S₀.Z_col p lam * dσ lam) = 0 := by
          have hfl_hd : HasDerivAt (fun θ : ℝ => S₀.Φ_col θ p) (S₀.Z_col p) 0 :=
            S₀.hasDerivAt_Φ_col_zero hp_col
          have hat_fl : HasFDerivAt σ_4 (fderiv ℝ σ_4 p) (S₀.Φ_col 0 p) := by
            rw [S₀.periodic_collar_flow.flow_zero p hp_col]; exact hd_σp.hasFDerivAt
          have hc := hat_fl.comp_hasDerivAt (0 : ℝ) hfl_hd
          change HasDerivAt (fun θ : ℝ => σ_4 (S₀.Φ_col θ p)) _ 0 at hc
          have hconst : (fun θ : ℝ => σ_4 (S₀.Φ_col θ p)) = fun _ => 0 := by
            ext θ; dsimp [σ_4]
            rw [S₀.spatialProj4_Φ_col θ hp_col, S₀.spatialProj4_horizonEmbed4,
                hσ3_flow_inv θ _ (hH_sub_invσ ⟨w, hw, rfl⟩)]
            exact (hH_iff_σ _ (hH_sub_invσ ⟨w, hw, rfl⟩)).mp ⟨w, hw, rfl⟩
          rw [hconst] at hc
          have h0 := hc.unique (hasDerivAt_const 0 0)
          rw [fderiv_apply_eq_sum_pderiv4] at h0
          exact h0
        have hexp : (F.transpose.mulVec dσ) 0 =
            S₀.ε_K * dσ 0 - S₀.ε_K * S₀.Ω_rot * (∑ lam : Fin 4, S₀.Z_col p lam * dσ lam) := by
          dsimp [F, p, corotHorizonFrameMat4, Matrix.mulVec, dotProduct]
          unfold orientedGen4 rawGen4 stationaryVec4
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_four]
          simp [basisVec4]; ring
        rw [hexp, show dσ 0 = 0 from hT0, hZ0]; ring
      have hFd2 : (F.transpose.mulVec dσ) 2 = 0 := by
        obtain ⟨hV_tang, _, _, _⟩ := S₀.horizonMeridionalVec3_props hw_reg
        let γ_m : ℝ → Vec3 := unitSphere3Curve w (S₀.horizonMeridionalVec3 w)
        have hemb_d : DifferentiableAt ℝ S₀.horizonEmbed4 w :=
          ((S₀.contDiffOn_horizonEmbed4.contDiffAt (S₀.isOpen_sphereShell3.mem_nhds hw_ssh)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hemb_γ : HasDerivAt (fun t : ℝ => S₀.horizonEmbed4 (γ_m t))
            (fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w)) 0 := by
          have hat : HasFDerivAt S₀.horizonEmbed4 (fderiv ℝ S₀.horizonEmbed4 w) (γ_m 0) := by
            dsimp [γ_m]; rw [unitSphere3Curve_zero]; exact hemb_d.hasFDerivAt
          exact hat.comp_hasDerivAt 0 (hasDerivAt_unitSphere3Curve w _)
        have hc : HasDerivAt (fun t : ℝ => σ_4 (S₀.horizonEmbed4 (γ_m t)))
            (fderiv ℝ σ_4 p (fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w))) 0 := by
          have hat : HasFDerivAt σ_4 (fderiv ℝ σ_4 p) (S₀.horizonEmbed4 (γ_m 0)) := by
            dsimp [γ_m]; rw [unitSphere3Curve_zero]; exact hd_σp.hasFDerivAt
          exact hat.comp_hasDerivAt 0 hemb_γ
        have hconst : (fun t : ℝ => σ_4 (S₀.horizonEmbed4 (γ_m t))) = fun _ => 0 := by
          ext t; dsimp [σ_4]
          rw [S₀.spatialProj4_horizonEmbed4]
          have hm : γ_m t ∈ unitSphere3 := unitSphere3Curve_mem hw hV_tang t
          exact (hH_iff_σ _ (hH_sub_invσ ⟨γ_m t, hm, rfl⟩)).mp ⟨γ_m t, hm, rfl⟩
        rw [hconst] at hc
        have h0 := hc.unique (hasDerivAt_const 0 0)
        rw [fderiv_apply_eq_sum_pderiv4] at h0
        simpa [F, corotHorizonFrameMat4, Matrix.mulVec, dotProduct, Matrix.transpose_apply, dσ]
          using h0
      have hFd3 : (F.transpose.mulVec dσ) 3 = 0 := by
        have hfl_hd : HasDerivAt (fun θ : ℝ => S₀.Φ_col θ p) (S₀.Z_col p) 0 :=
          S₀.hasDerivAt_Φ_col_zero hp_col
        have hat_fl : HasFDerivAt σ_4 (fderiv ℝ σ_4 p) (S₀.Φ_col 0 p) := by
          rw [S₀.periodic_collar_flow.flow_zero p hp_col]; exact hd_σp.hasFDerivAt
        have hc := hat_fl.comp_hasDerivAt (0 : ℝ) hfl_hd
        change HasDerivAt (fun θ : ℝ => σ_4 (S₀.Φ_col θ p)) _ 0 at hc
        have hconst : (fun θ : ℝ => σ_4 (S₀.Φ_col θ p)) = fun _ => 0 := by
          ext θ; dsimp [σ_4]
          rw [S₀.spatialProj4_Φ_col θ hp_col, S₀.spatialProj4_horizonEmbed4,
              hσ3_flow_inv θ _ (hH_sub_invσ ⟨w, hw, rfl⟩)]
          exact (hH_iff_σ _ (hH_sub_invσ ⟨w, hw, rfl⟩)).mp ⟨w, hw, rfl⟩
        rw [hconst] at hc
        have h0 := hc.unique (hasDerivAt_const 0 0)
        rw [fderiv_apply_eq_sum_pderiv4] at h0
        simpa [F, p, corotHorizonFrameMat4, Matrix.mulVec, dotProduct, Matrix.transpose_apply, dσ]
          using h0
      let c₁ : ℝ := (F.transpose.mulVec dσ) 1
      have hFt_eq : F.transpose.mulVec dσ =
          F.transpose.mulVec ((S₀.g p).mulVec (c₁ • S₀.orientedGen4 p)) := by
        have hK_col0 : S₀.orientedGen4 p = F.mulVec (basisVec4 0) := by
          ext μ; simp [F, p, corotHorizonFrameMat4, Matrix.mulVec, dotProduct, basisVec4_apply]
        have hrhs : F.transpose.mulVec ((S₀.g p).mulVec (c₁ • S₀.orientedGen4 p)) =
            c₁ • ((F.transpose * S₀.g p * F).mulVec (basisVec4 0)) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hK_col0,
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        rw [hrhs, hgram]
        ext b; fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [hFd0]; simp [corotHorizonMat4, dotProduct, basisVec4_apply]
        · simp [c₁, corotHorizonMat4, Matrix.mulVec, dotProduct, basisVec4_apply]
        · rw [hFd2]; simp [corotHorizonMat4, dotProduct, basisVec4_apply]
        · rw [hFd3]; simp [corotHorizonMat4, dotProduct, basisVec4_apply]
      have hdσ_eq : dσ = (S₀.g p).mulVec (c₁ • S₀.orientedGen4 p) := by
        have h1 := congr_arg (F.transpose⁻¹).mulVec hFt_eq
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hFt_u,
            Matrix.one_mulVec, Matrix.one_mulVec] at h1
      have hgu : IsUnit (S₀.g p).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (hg_Uhor.lorentzian p hp_hor).det_neg)
      have hgrad_eq : (S₀.g p)⁻¹.mulVec dσ = c₁ • S₀.orientedGen4 p := by
        rw [hdσ_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hgu, Matrix.one_mulVec]
      have hgrad_comp : ∀ α : Fin 4,
          (∑ lam : Fin 4, (S₀.g p)⁻¹ α lam * pderiv4 lam σ_4 p) =
            (c₁ * S₀.ε_K) * stationaryVec4 p α -
              (c₁ * S₀.ε_K * S₀.Ω_rot) * S₀.Z_col p α := by
        intro α
        have h1 := congr_fun hgrad_eq α
        dsimp [Matrix.mulVec, dotProduct, dσ] at h1
        rw [h1]; unfold orientedGen4 rawGen4
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      dsimp only [B_σ4]
      suffices h0 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          leviCivita4 μ ν α i.succ * stationaryVec4 p μ * S₀.Z_col p ν *
            (∑ lam : Fin 4, (S₀.g p)⁻¹ α lam * pderiv4 lam σ_4 p)) = 0 by
        have hrew :
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
              leviCivita4 μ ν α i.succ * stationaryVec4 p μ * S₀.Z_col p ν *
                (S₀.g p)⁻¹ α lam * pderiv4 lam σ_4 p) =
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
              leviCivita4 μ ν α i.succ * stationaryVec4 p μ * S₀.Z_col p ν *
                (∑ lam : Fin 4, (S₀.g p)⁻¹ α lam * pderiv4 lam σ_4 p) := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew, h0, mul_zero]
      simp_rw [hgrad_comp]
      exact leviCivita4_grad_oriented_vanish (stationaryVec4 p) (S₀.Z_col p)
        (c₁ * S₀.ε_K) (c₁ * S₀.ε_K * S₀.Ω_rot) i.succ
  -- Apply `tubular_hadamard_one3` to each component `(fun q => B_σ3 q i) ∘ Ξ` on `Sh2`:
  have hex_NB : ∀ i : Fin 3, ∃ N_Bi : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) N_Bi W_hor2 ∧
      ∀ q ∈ W_hor2, B_σ3 q i = σ_3 q * N_Bi q := by
    intro i
    have hBi_cd : ContDiffOn ℝ (⊤ : ℕ∞) ((fun q => B_σ3 q i) ∘ S₀.collarTubularMap3) Sh2 :=
      ((coordCLM3 i).contDiff.comp_contDiffOn hBσ3_cd).comp
        (hΞ_cd_Sh.mono hSh2_sub_Sh) hΞ_maps_Whor
    have hBi_sph : ∀ w ∈ unitSphere3, ((fun q => B_σ3 q i) ∘ S₀.collarTubularMap3) w = 0 := by
      intro w hw
      simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
      exact hBσ3_sph i w hw
    obtain ⟨Q_Bi, hQBi_cd, hQBi_fac, _⟩ :=
      tubular_hadamard_one3 hr2_pos hr2_le hBi_cd hBi_sph
    refine ⟨fun q => Q_Bi (Ξ_inv q) / κ_σ q,
      (hQBi_cd.comp (hΞinv_cd.mono fun _ h => (hWhor_sub_sh (hWhor2_sub_hor h)).1)
        hWhor2_maps_Sh2).div (hκσ_cd.mono (hWhor2_sub_hor.trans hWhor_sub_sh))
        fun q hq => ne_of_gt (hκσ_pos_hor q (hWhor2_sub_hor hq)),
      fun q hq => ?_⟩
    have hq_hor : q ∈ W_hor := hWhor2_sub_hor hq
    have hq_sh : q ∈ W_sh := hWhor_sub_sh hq_hor
    have h1 := hQBi_fac (Ξ_inv q) (hWhor2_maps_Sh2 hq)
    simp only [Function.comp_apply, hΞ_right q hq_sh.1] at h1
    have hR := hR_eq_div q hq_hor
    change euclidNorm3 (Ξ_inv q) - 1 = σ_3 q / κ_σ q at hR
    rw [h1, hR]
    have hκ_ne : κ_σ q ≠ 0 := ne_of_gt (hκσ_pos_hor q hq_hor)
    field_simp [hκ_ne]
  choose N_B_comp hNB_cd hNB_fac using hex_NB
  let N_B : Vec3 → Vec3 := fun q i => N_B_comp i q
  have hNB_vec_cd : ContDiffOn ℝ (⊤ : ℕ∞) N_B W_hor2 :=
    contDiffOn_pi.mpr fun i => hNB_cd i
  -- Covariant splitting of `weylConjugateOneForm4` on `{q ∈ W_hor2 | 0 < W₃ q}`:
  have hweyl_split : ∀ q ∈ W_hor2, 0 < W₃ q → ∀ i : Fin 3,
      weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext (spacetimePoint4 0 q) i.succ =
        N_B q i +
          crossQuotientForm4 S₀.g stationaryVec4 E_col.Z_ext
            (fun x => W_til₃ (spatialProj4 x)) (spacetimePoint4 0 q) i.succ := by
    intro q hq hW_pos i
    have hq_hor : q ∈ W_hor := hWhor2_sub_hor hq
    let x0 := spacetimePoint4 0 q
    have hx0_hor : x0 ∈ stationaryCylinder4 W_hor :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_hor
    have hW_ne : W₃ q ≠ 0 := ne_of_gt hW_pos
    have hfac_q := hW₃_fac q hq_hor
    have hσ_ne : σ_3 q ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero, zero_mul] at hfac_q; exact hW_ne hfac_q
    have hW_til_ne : W_til₃ q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hfac_q; exact hW_ne hfac_q
    let W_til₄ : Vec4 → ℝ := fun x => W_til₃ (spatialProj4 x)
    have hW_til₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_til₄ (stationaryCylinder4 W_hor) :=
      hW_til₃_cd.comp contDiff_spatialProj4.contDiffOn fun _ hx => hx
    have hev_W4 : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g =ᶠ[nhds x0]
        fun x => (σ_4 x) ^ 2 * W_til₄ x := by
      filter_upwards [(isOpen_stationaryCylinder4 hWhor_open).mem_nhds hx0_hor] with x hx
      have hslice : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x = W₃ (spatialProj4 x) := by
        dsimp only [W₃]
        have hx0'_hor : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 W_hor :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hx
        have hg_x : S₀.g x = S₀.g (spacetimePoint4 0 (spatialProj4 x)) :=
          hg_stat x (hWpos_sub_col (hWhor_sub_pos hx))
        have hZ_x : E_col.Z_ext x = E_col.Z_ext (spacetimePoint4 0 (spatialProj4 x)) := by
          rw [E_col.agrees_Z_on_W_inv x (hWhor_sub_Winv hx),
              E_col.agrees_Z_on_W_inv _ (hWhor_sub_Winv hx0'_hor)]
          exact hZcol_stat x (hWpos_sub_col (hWhor_sub_pos hx))
        unfold orbitAreaInvariant4 killingNorm4 quadForm4
        rw [hg_x, hZ_x]; rfl
      rw [hslice]; exact hW₃_fac (spatialProj4 x) hx
    have hd_σ4 : DifferentiableAt ℝ σ_4 x0 :=
      ((hσ4_cd_hor.contDiffAt ((isOpen_stationaryCylinder4 hWhor_open).mem_nhds hx0_hor)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_W_til4 : DifferentiableAt ℝ W_til₄ x0 :=
      ((hW_til₄_cd.contDiffAt ((isOpen_stationaryCylinder4 hWhor_open).mem_nhds hx0_hor)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp_W4 : ∀ lam : Fin 4,
        pderiv4 lam (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) x0 =
          2 * σ_3 q * W_til₃ q * pderiv4 lam σ_4 x0 + (σ_3 q) ^ 2 * pderiv4 lam W_til₄ x0 := by
      intro lam
      rw [pderiv4_eq_of_eventuallyEq hev_W4 lam]
      have hsq_eq : (fun x : Vec4 => (σ_4 x) ^ 2 * W_til₄ x) =
          fun x : Vec4 => (σ_4 x * σ_4 x) * W_til₄ x := by ext x; ring
      rw [hsq_eq, pderiv4_mul (hd_σ4.fun_mul hd_σ4) hd_W_til4 lam, pderiv4_mul hd_σ4 hd_σ4 lam]
      dsimp only [σ_4, W_til₄, x0]
      rw [spatialProj4_spacetimePoint4]; ring
    have hZ_x0 : E_col.Z_ext x0 = S₀.Z_col x0 :=
      E_col.agrees_Z_on_W_inv x0 ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr
        (hWhor_sub_Winv hq_hor))
    unfold weylConjugateOneForm4 crossQuotientForm4
    change -(Real.sqrt (-(S₀.g x0).det) /
        (2 * orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x0)) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α i.succ * stationaryVec4 x0 μ * E_col.Z_ext x0 ν *
            (S₀.g x0)⁻¹ α lam *
            pderiv4 lam (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) x0) =
      N_B q i +
        -(Real.sqrt (-(S₀.g x0).det) / (2 * W_til₄ x0)) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
            leviCivita4 μ ν α i.succ * stationaryVec4 x0 μ * E_col.Z_ext x0 ν *
              (S₀.g x0)⁻¹ α lam * pderiv4 lam W_til₄ x0
    have horb_x0 : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x0 = (σ_3 q) ^ 2 * W_til₃ q :=
      hW₃_fac q hq_hor
    have hW_til_x0 : W_til₄ x0 = W_til₃ q := by dsimp [W_til₄, x0]; rw [spatialProj4_spacetimePoint4]
    rw [horb_x0, hW_til_x0]
    simp_rw [hp_W4]
    have hB_eq : B_σ3 q i = σ_3 q * N_B q i := hNB_fac i q hq
    dsimp only [B_σ3, B_σ4] at hB_eq
    change -Real.sqrt (-(S₀.g x0).det) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α i.succ * stationaryVec4 x0 μ * S₀.Z_col x0 ν *
            (S₀.g x0)⁻¹ α lam * pderiv4 lam σ_4 x0) =
      σ_3 q * N_B q i at hB_eq
    rw [← hZ_x0] at hB_eq
    let S₁ : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
      leviCivita4 μ ν α i.succ * stationaryVec4 x0 μ * E_col.Z_ext x0 ν *
        (S₀.g x0)⁻¹ α lam * pderiv4 lam σ_4 x0
    let S₂ : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
      leviCivita4 μ ν α i.succ * stationaryVec4 x0 μ * E_col.Z_ext x0 ν *
        (S₀.g x0)⁻¹ α lam * pderiv4 lam W_til₄ x0
    have hsum_lin :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α i.succ * stationaryVec4 x0 μ * E_col.Z_ext x0 ν *
            (S₀.g x0)⁻¹ α lam *
            (2 * σ_3 q * W_til₃ q * pderiv4 lam σ_4 x0 + (σ_3 q) ^ 2 * pderiv4 lam W_til₄ x0)) =
        (2 * σ_3 q * W_til₃ q) * S₁ + (σ_3 q) ^ 2 * S₂ := by
      dsimp only [S₁, S₂]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun lam _ => by ring
    rw [hsum_lin]
    change -Real.sqrt (-(S₀.g x0).det) * S₁ = σ_3 q * N_B q i at hB_eq
    have hNB_val : N_B q i = (-Real.sqrt (-(S₀.g x0).det) * S₁) / σ_3 q := by
      rw [hB_eq, mul_div_cancel_left₀ _ hσ_ne]
    rw [hNB_val]
    dsimp only [S₂] at *
    field_simp [hσ_ne, hW_til_ne]
    ring
  exact ⟨W_hor2, σ_3, W_til₃, c_hor, H_til, N_B,
    hWhor2_open,
    hWhor2_sub_hor.trans hWhor_sub_Winv,
    hWhor2_sub_hor.trans hWhor_sub_Wball,
    hH_sub_Whor2,
    hWhor2_flow,
    hσ3_cd_inv.mono (hWhor2_sub_hor.trans hWhor_sub_invσ),
    fun α q hq => hσ3_flow_inv α q (hWhor_sub_invσ (hWhor2_sub_hor hq)),
    fun q hq => hQ_iff_σ q (hWhor_sub_invσ (hWhor2_sub_hor hq)),
    fun q hq => hH_iff_σ q (hWhor_sub_invσ (hWhor2_sub_hor hq)),
    hW_til₃_cd.mono hWhor2_sub_hor,
    fun q hq => hW₃_fac q (hWhor2_sub_hor hq),
    hW_til₃_hor,
    fun θ x hx => hW_til₃_flow θ x (hWhor2_sub_hor hx),
    fun q hq => hW_til₃_axis0 q (hWhor2_sub_hor hq),
    hc_hor_cd_sh.mono (hWhor2_sub_hor.trans hWhor_sub_sh),
    hH_til_cd,
    hW_til₃_decomp,
    hpole_vals,
    hNB_vec_cd,
    hweyl_split⟩

/-- Transverse `(∂_2² + ∂_3²)` positivity of `W_til₃ ∘ spatialProj4 ∘ C.Φ_chart` at any `κ = 0`
horizon–axis pole corner `q₀ = S₀.Ψ₃ w_pole` (`w_pole ∈ unitSphere3`, `S₀.sphereGen3 w_pole = 0`). -/
lemma laplacian_tildeW_pos_at_horizon_pole4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {M : ℝ} (hM_pos : 0 < M)
    {W_hor : Set Vec3} (_hWhor_open : IsOpen W_hor) (hWhor_sub_Winv : W_hor ⊆ E_col.W_inv)
    {σ_3 W_til₃ c_hor H_til : Vec3 → ℝ}
    (hσ3_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_hor)
    (hσ3_flow : ∀ α : ℝ, ∀ q ∈ W_hor, σ_3 (S.toExterior.spatialFlow3 α q) = σ_3 q)
    (hH_iff : ∀ q ∈ W_hor, q ∈ S.toExterior.horizonSection3 ↔ σ_3 q = 0)
    (hW_til₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_til₃ W_hor)
    (hc_hor_cd : ContDiffOn ℝ (⊤ : ℕ∞) c_hor W_hor)
    (hH_til_cd : ContDiffOn ℝ (⊤ : ℕ∞) H_til W_hor)
    (hW_til₃_decomp : ∀ q ∈ W_hor,
      W_til₃ q = c_hor q * killingNorm4 S.toExterior.Z_col S.toExterior.g (spacetimePoint4 0 q) +
        σ_3 q * H_til q)
    {w_pole : Vec3} (hw_pole : w_pole ∈ unitSphere3)
    (hc_pole : c_hor (S.toExterior.Ψ₃ w_pole) = 2 / M ^ 2)
    (hH_til_pole : H_til (S.toExterior.Ψ₃ w_pole) = 0)
    (C : StationaryRot23BochnerChart4 S A E_col (S.toExterior.Ψ₃ w_pole))
    (hV_sub_Whor : C.V_q ⊆ W_hor) :
    0 <
      pderiv4 2 (pderiv4 2 (fun z => W_til₃ (spatialProj4 (C.Φ_chart z)))) 0 +
      pderiv4 3 (pderiv4 3 (fun z => W_til₃ (spatialProj4 (C.Φ_chart z)))) 0 := by
  let S₀ := S.toExterior
  let q₀ := S₀.Ψ₃ w_pole
  have hq₀_hor : q₀ ∈ W_hor := hV_sub_Whor C.q₀_mem_V_q
  let U_Vq := stationaryCylinder4 C.V_q
  have hUVq_open : IsOpen U_Vq := isOpen_stationaryCylinder4 C.V_q_open
  have hUVq_sub_Ω : U_Vq ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono (C.V_q_sub_W_ext.trans E_col.W_ext_sub_Ω₃)
  have hg_Vq : IsSmoothLorentzianMetric4 S₀.g U_Vq :=
    ⟨hUVq_open, fun a b => (S₀.vacuum.smooth a b).mono hUVq_sub_Ω,
     fun x hx => S₀.vacuum.lorentzian x (hUVq_sub_Ω hx)⟩
  -- Shrink `C.δ` to `δ₀ ∈ (0, C.δ]` mapped into `U_Vq`:
  have h0_box : (0 : Vec4) ∈ rot23Box4 C.δ := zero_mem_rot23Box4 C.δ_pos
  have hp₀_Vq : spacetimePoint4 0 q₀ ∈ U_Vq :=
    (mem_stationaryCylinder4_spacetimePoint4 C.V_q 0 q₀).mpr C.q₀_mem_V_q
  have hpre_open : IsOpen {z ∈ rot23Box4 C.δ | C.Φ_chart z ∈ U_Vq} :=
    C.Φ_chart_smooth.continuousOn.isOpen_inter_preimage (isOpen_rot23Box4 C.δ) hUVq_open
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre_open 0
    ⟨h0_box, by rw [C.Φ_chart_zero]; exact hp₀_Vq⟩
  let δ₀ : ℝ := min C.δ (r₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min C.δ_pos (half_pos hr₀_pos)
  have hδ₀_le : δ₀ ≤ C.δ := min_le_left _ _
  have hB₀_sub : rot23Box4 δ₀ ⊆ rot23Box4 C.δ := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 hδ₀_le, lt_of_lt_of_le hz.2.1 hδ₀_le,
     lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδ₀_pos) hδ₀_le 2)⟩
  have hΦ_maps_Vq : MapsTo C.Φ_chart (rot23Box4 δ₀) U_Vq := by
    intro z hz
    have hdist : dist z 0 < r₀ := by
      rw [dist_pi_lt_iff hr₀_pos]
      intro μ; fin_cases μ
      · simpa using lt_of_lt_of_le hz.1 ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₀_pos)))
      · simpa using lt_of_lt_of_le hz.2.1 ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₀_pos)))
      · have hsq : |z 2| ^ 2 < δ₀ ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 3)]
        have hlt : |z 2| < δ₀ := lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₀_pos) hsq
        simpa using lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₀_pos)))
      · have hsq : |z 3| ^ 2 < δ₀ ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 2)]
        have hlt : |z 3| < δ₀ := lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₀_pos) hsq
        simpa using lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₀_pos)))
    exact (hr₀_sub hdist).2
  let h : Sym2Field4 := pullbackSym2_4 C.Φ_chart S₀.g
  have hh_lor : IsSmoothLorentzianMetric4 h (rot23Box4 δ₀) :=
    isSmoothLorentzianMetric4_pullback_on (isOpen_rot23Box4 δ₀) hg_Vq
      (C.Φ_chart_smooth.mono hB₀_sub) hΦ_maps_Vq (fun z hz => C.jac_unit z (hB₀_sub hz))
  have hh_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₀, pullbackSym2_4 (rot23Map4 θ) h z = h z := by
    intro θ z hz
    have hz_C : z ∈ rot23Box4 C.δ := hB₀_sub hz
    have hrot_C : rot23Map4 θ z ∈ rot23Box4 C.δ := rot23Map4_mem_rot23Box4 θ hz_C
    have hUext_open : IsOpen (stationaryCylinder4 E_col.W_ext) :=
      isOpen_stationaryCylinder4 E_col.W_ext_open
    have hpb_Φext : ∀ x ∈ stationaryCylinder4 E_col.W_ext,
        pullbackSym2_4 (E_col.Φ_ext θ) S₀.g x = S₀.g x :=
      (spatial_flow_pullbackMetric3_and_jac_bound S₀ E_col.W_ext_open E_col.W_ext_sub_Ω₃
        E_col.periodic_flow.toIsPeriodicKillingFlow4).2.2.2.2.1 θ
    have hd_rot : DifferentiableAt ℝ (rot23Map4 θ) z :=
      ((contDiff_rot23Map4 θ).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hd_Φ_rot : DifferentiableAt ℝ C.Φ_chart (rot23Map4 θ z) :=
      ((C.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds hrot_C)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_Φ_z : DifferentiableAt ℝ C.Φ_chart z :=
      ((C.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds hz_C)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ext : DifferentiableAt ℝ (E_col.Φ_ext θ) (C.Φ_chart z) := by
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (E_col.Φ_ext θ) (stationaryCylinder4 E_col.W_ext) :=
        (contDiffOn_pi.mpr fun μ => E_col.periodic_flow.flow_smooth μ).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨trivial, hx⟩
      exact ((hcd.contDiffAt (hUext_open.mem_nhds (C.Φ_chart_maps hz_C))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev_eq : (C.Φ_chart ∘ rot23Map4 θ) =ᶠ[nhds z] (E_col.Φ_ext θ ∘ C.Φ_chart) := by
      filter_upwards [((isOpen_rot23Box4 C.δ).mem_nhds hz_C)] with w hw
      exact C.equivariant_rot23 θ w hw
    have hJ_chain : jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z =
        jacobianMat4 (E_col.Φ_ext θ) (C.Φ_chart z) * jacobianMat4 C.Φ_chart z := by
      rw [← jacobianMat4_comp hd_Φ_rot hd_rot, ← jacobianMat4_comp hd_ext hd_Φ_z]
      ext μ b; unfold jacobianMat4; simp only [Matrix.of_apply]
      exact pderiv4_eq_of_eventuallyEq (hev_eq.fun_comp (fun x => x μ)) b
    change (jacobianMat4 (rot23Map4 θ) z).transpose *
        ((jacobianMat4 C.Φ_chart (rot23Map4 θ z)).transpose *
          S₀.g (C.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 C.Φ_chart (rot23Map4 θ z)) *
        jacobianMat4 (rot23Map4 θ) z =
      (jacobianMat4 C.Φ_chart z).transpose * S₀.g (C.Φ_chart z) * jacobianMat4 C.Φ_chart z
    calc (jacobianMat4 (rot23Map4 θ) z).transpose *
          ((jacobianMat4 C.Φ_chart (rot23Map4 θ z)).transpose *
            S₀.g (C.Φ_chart (rot23Map4 θ z)) *
            jacobianMat4 C.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 (rot23Map4 θ) z
        = (jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z).transpose *
            S₀.g (E_col.Φ_ext θ (C.Φ_chart z)) *
            (jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z) := by
          rw [C.equivariant_rot23 θ z hz_C, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (jacobianMat4 C.Φ_chart z).transpose *
            (pullbackSym2_4 (E_col.Φ_ext θ) S₀.g (C.Φ_chart z)) *
            jacobianMat4 C.Φ_chart z := by
          rw [hJ_chain, Matrix.transpose_mul]; simp only [pullbackSym2_4, Matrix.mul_assoc]
      _ = (jacobianMat4 C.Φ_chart z).transpose * S₀.g (C.Φ_chart z) * jacobianMat4 C.Φ_chart z := by
          rw [hpb_Φext _ (C.Φ_chart_maps hz_C)]
  let W_fn : Vec4 → ℝ := fun z => W_til₃ (spatialProj4 (C.Φ_chart z))
  have hsp_Φ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => spatialProj4 (C.Φ_chart z)) (rot23Box4 δ₀) :=
    contDiff_spatialProj4.comp_contDiffOn (C.Φ_chart_smooth.mono hB₀_sub)
  have hsp_Φ_maps : MapsTo (fun z => spatialProj4 (C.Φ_chart z)) (rot23Box4 δ₀) W_hor :=
    fun z hz => hV_sub_Whor (hΦ_maps_Vq hz)
  have hWfn_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_fn (rot23Box4 δ₀) := hW_til₃_cd.comp hsp_Φ_cd hsp_Φ_maps
  have h0_B₀ : (0 : Vec4) ∈ rot23Box4 δ₀ := zero_mem_rot23Box4 hδ₀_pos
  rw [pderiv4_self_eq_second_deriv_basisVec4 (isOpen_rot23Box4 δ₀) h0_B₀ hWfn_cd 2,
      pderiv4_self_eq_second_deriv_basisVec4 (isOpen_rot23Box4 δ₀) h0_B₀ hWfn_cd 3]
  -- On `rot23Box4 δ₀`, `g_ZZ (spatialProj4 (C.Φ_chart z)) = quadForm4 (h z) (rot23Vec4 z)`:
  have hgZZ_pb : ∀ z ∈ rot23Box4 δ₀,
      killingNorm4 S₀.Z_col S₀.g (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) =
        quadForm4 (h z) (rot23Vec4 z) := by
    intro z hz
    let x := C.Φ_chart z
    have hx_Vq : x ∈ U_Vq := hΦ_maps_Vq hz
    have hx_Winv : x ∈ stationaryCylinder4 E_col.W_inv := hWhor_sub_Winv (hV_sub_Whor hx_Vq)
    have hx_col : x ∈ stationaryCylinder4 S₀.W_col := A.W_col'_sub (E_col.W_inv_sub hx_Winv)
    have hx0_col : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 S₀.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hx_col
    have hg_eq : S₀.g (spacetimePoint4 0 (spatialProj4 x)) = S₀.g x := by
      have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
        ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      conv_rhs => rw [hst]
      exact (S₀.g_stationaryFlow4_eq (x 0) (S₀.W_col_sub hx0_col)).symm
    have hZ_eq : S₀.Z_col (spacetimePoint4 0 (spatialProj4 x)) = E_col.Z_ext x := by
      rw [E_col.agrees_Z_on_W_inv x hx_Winv]
      ext μ
      rw [← S₀.periodic_collar_flow.flow_generator _ hx0_col μ,
          ← S₀.periodic_collar_flow.flow_generator _ hx_col μ]
      have hfl : (fun θ : ℝ => S₀.Φ_col θ x μ) =
          fun θ : ℝ => S₀.Φ_col θ (spacetimePoint4 0 (spatialProj4 x)) μ +
            ((x 0) • basisVec4 0 : Vec4) μ := by
        ext θ
        have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
          ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
        conv_lhs => rw [hst]
        rw [S₀.periodic_collar_flow.flow_stationary θ (x 0) _ hx0_col, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    unfold killingNorm4
    rw [hg_eq, hZ_eq]
    have hq := quadForm4_pullbackSym2_4 C.Φ_chart S₀.g z (rot23Vec4 z)
    have hmr : (fun k => ∑ a : Fin 4, jacobianMat4 C.Φ_chart z k a * rot23Vec4 z a) =
        E_col.Z_ext x := C.push_rot23 z (hB₀_sub hz)
    rw [hmr] at hq
    exact hq.symm
  -- Evenness of `σ_3 (spatialProj4 (C.Φ_chart (t • basisVec4 a)))` (`a ∈ {2, 3}`):
  let σ_pb : Vec4 → ℝ := fun z => σ_3 (spatialProj4 (C.Φ_chart z))
  have hσ_pb_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_pb (rot23Box4 δ₀) := hσ3_cd.comp hsp_Φ_cd hsp_Φ_maps
  have hσ_pb_0 : σ_pb 0 = 0 := by
    dsimp [σ_pb]; rw [C.Φ_chart_zero, spatialProj4_spacetimePoint4]
    exact (hH_iff q₀ hq₀_hor).mp ⟨w_pole, hw_pole, rfl⟩
  have hσ_pb_rot : ∀ z ∈ rot23Box4 δ₀, σ_pb (rot23Map4 Real.pi z) = σ_pb z := by
    intro z hz
    dsimp [σ_pb]
    rw [C.equivariant_rot23 Real.pi z (hB₀_sub hz)]
    have hx_Winv : C.Φ_chart z ∈ stationaryCylinder4 E_col.W_inv :=
      hWhor_sub_Winv (hV_sub_Whor (hΦ_maps_Vq hz))
    have hx_col : C.Φ_chart z ∈ stationaryCylinder4 S₀.W_col :=
      A.W_col'_sub (E_col.W_inv_sub hx_Winv)
    rw [E_col.agrees_Φ_on_W_inv Real.pi _ hx_Winv, S₀.spatialProj4_Φ_col Real.pi hx_col]
    exact hσ3_flow Real.pi _ (hsp_Φ_maps hz)
  have hderiv_even_zero : ∀ a : Fin 4,
      (∀ t : ℝ, rot23Map4 Real.pi (t • basisVec4 a) = (-t) • basisVec4 a) →
      deriv (fun t : ℝ => σ_pb (t • basisVec4 a)) 0 = 0 := by
    intro a hflip
    let a_fn : ℝ → ℝ := fun t => σ_pb (t • basisVec4 a)
    have ha_ca : ContDiffAt ℝ (⊤ : ℕ∞) a_fn 0 := by
      have h0_eq : (0 : ℝ) • basisVec4 a = 0 := zero_smul ℝ _
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) σ_pb ((0 : ℝ) • basisVec4 a) := by
        rw [h0_eq]; exact hσ_pb_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t • basisVec4 a) 0 :=
        (contDiff_id.smul contDiff_const).contDiffAt
      exact ContDiffAt.comp (g := σ_pb) (f := fun t : ℝ => t • basisVec4 a) 0 h1 h2
    have hd : HasDerivAt a_fn (deriv a_fn 0) 0 :=
      ((ha_ca.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hd_neg : HasDerivAt (fun t : ℝ => a_fn (-t)) (-deriv a_fn 0) 0 := by
      have hd_at : HasDerivAt a_fn (deriv a_fn 0) (-(0 : ℝ)) := by simpa using hd
      exact (hd_at.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
    have hev_even : (fun t : ℝ => a_fn (-t)) =ᶠ[nhds (0 : ℝ)] a_fn := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos] with t ht
      have habs : |t| < δ₀ := by simpa [Real.dist_eq] using ht
      have hmem : t • basisVec4 a ∈ rot23Box4 δ₀ := by
        fin_cases a <;>
          (refine ⟨?_, ?_, ?_⟩ <;> simp [basisVec4, hδ₀_pos, habs])
        · have h1 : |t| ^ 2 < δ₀ ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg t) two_ne_zero
          rwa [sq_abs] at h1
        · have h1 : |t| ^ 2 < δ₀ ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg t) two_ne_zero
          rwa [sq_abs] at h1
      dsimp [a_fn]; rw [← hflip t]; exact hσ_pb_rot _ hmem
    have heq_d := (hd.congr_of_eventuallyEq hev_even).unique hd_neg
    linarith
  have hd_σ2 : deriv (fun t : ℝ => σ_pb (t • basisVec4 2)) 0 = 0 :=
    hderiv_even_zero 2 fun t => by ext μ; fin_cases μ <;> simp [rot23Map4, basisVec4]
  have hd_σ3 : deriv (fun t : ℝ => σ_pb (t • basisVec4 3)) 0 = 0 :=
    hderiv_even_zero 3 fun t => by ext μ; fin_cases μ <;> simp [rot23Map4, basisVec4]
  -- Evaluate second derivatives along `basisVec4 2` and `basisVec4 3`:
  let c_pb : Vec4 → ℝ := fun z => c_hor (spatialProj4 (C.Φ_chart z))
  let H_pb : Vec4 → ℝ := fun z => H_til (spatialProj4 (C.Φ_chart z))
  have hc_pb_cd : ContDiffOn ℝ (⊤ : ℕ∞) c_pb (rot23Box4 δ₀) := hc_hor_cd.comp hsp_Φ_cd hsp_Φ_maps
  have hH_pb_cd : ContDiffOn ℝ (⊤ : ℕ∞) H_pb (rot23Box4 δ₀) := hH_til_cd.comp hsp_Φ_cd hsp_Φ_maps
  have hH_pb_0 : H_pb 0 = 0 := by
    dsimp [H_pb]; rw [C.Φ_chart_zero, spatialProj4_spacetimePoint4]; exact hH_til_pole
  have hc_pb_0 : c_pb 0 = 2 / M ^ 2 := by
    dsimp [c_pb]; rw [C.Φ_chart_zero, spatialProj4_spacetimePoint4]; exact hc_pole
  have hlin_ca : ∀ a : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t • basisVec4 a) 0 :=
    fun _ => (contDiff_id.smul contDiff_const).contDiffAt
  -- Direction `2`:
  have hd2_val : deriv (deriv (fun t : ℝ => W_fn (t • basisVec4 2))) 0 =
      2 * (2 / M ^ 2) * h 0 3 3 := by
    let f_main : ℝ → ℝ := fun t => t ^ 2 * (c_pb (t • basisVec4 2) * h (t • basisVec4 2) 3 3)
    let f_rem : ℝ → ℝ := fun t => σ_pb (t • basisVec4 2) * H_pb (t • basisVec4 2)
    have h0_eq : (0 : ℝ) • basisVec4 2 = 0 := zero_smul ℝ _
    have hg2_ca : ContDiffAt ℝ 2 (fun t : ℝ => c_pb (t • basisVec4 2) * h (t • basisVec4 2) 3 3) 0 := by
      have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) c_pb ((0 : ℝ) • basisVec4 2) := by
        rw [h0_eq]; exact hc_pb_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)
      have hh1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => h z 3 3) ((0 : ℝ) • basisVec4 2) := by
        rw [h0_eq]; exact (hh_lor.smooth 3 3).contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)
      have hcc := ContDiffAt.comp (g := c_pb) (f := fun t : ℝ => t • basisVec4 2) 0 hc1 (hlin_ca 2)
      have hhc := ContDiffAt.comp (g := fun z => h z 3 3) (f := fun t : ℝ => t • basisVec4 2) 0 hh1 (hlin_ca 2)
      exact (hcc.mul hhc).of_le (by simp)
    have hσ2_ca : ContDiffAt ℝ 2 (fun t : ℝ => σ_pb (t • basisVec4 2)) 0 := by
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) σ_pb ((0 : ℝ) • basisVec4 2) := by
        rw [h0_eq]; exact hσ_pb_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)
      exact (ContDiffAt.comp (g := σ_pb) (f := fun t : ℝ => t • basisVec4 2) 0 h1 (hlin_ca 2)).of_le (by simp)
    have hH2_ca : ContDiffAt ℝ 2 (fun t : ℝ => H_pb (t • basisVec4 2)) 0 := by
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) H_pb ((0 : ℝ) • basisVec4 2) := by
        rw [h0_eq]; exact hH_pb_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)
      exact (ContDiffAt.comp (g := H_pb) (f := fun t : ℝ => t • basisVec4 2) 0 h1 (hlin_ca 2)).of_le (by simp)
    have hev_sum : (fun t : ℝ => W_fn (t • basisVec4 2)) =ᶠ[nhds (0 : ℝ)]
        fun t : ℝ => f_main t + f_rem t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos] with t ht
      have habs : |t| < δ₀ := by simpa [Real.dist_eq] using ht
      have hmem : t • basisVec4 2 ∈ rot23Box4 δ₀ := by
        refine ⟨by simp [basisVec4, hδ₀_pos], by simp [basisVec4, hδ₀_pos], ?_⟩
        simp [basisVec4]
        have h1 : |t| ^ 2 < δ₀ ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg t) two_ne_zero
        rwa [sq_abs] at h1
      dsimp only [W_fn, f_main, f_rem, c_pb, σ_pb, H_pb]
      rw [hW_til₃_decomp _ (hsp_Φ_maps hmem), hgZZ_pb _ hmem]
      unfold quadForm4 bilinForm4
      simp only [Fin.sum_univ_four, basisVec4, rot23Vec4, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hfm_ca : ContDiffAt ℝ 2 f_main 0 :=
      (((contDiff_id (n := 2)).pow 2).contDiffAt.mul hg2_ca)
    have hfr_ca : ContDiffAt ℝ 2 f_rem 0 := hσ2_ca.mul hH2_ca
    obtain ⟨ra, hra_pos, hfm_on⟩ := exists_ball_contDiffOn_two_zero hfm_ca
    obtain ⟨rb, hrb_pos, hfr_on⟩ := exists_ball_contDiffOn_two_zero hfr_ca
    let r_ab := min ra rb
    have hrab_pos : 0 < r_ab := lt_min hra_pos hrb_pos
    have hd1_add : deriv (fun t : ℝ => f_main t + f_rem t) =ᶠ[nhds (0 : ℝ)]
        fun t : ℝ => deriv f_main t + deriv f_rem t := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrab_pos)] with t ht
      have hdm : DifferentiableAt ℝ f_main t :=
        (((hfm_on.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))))).of_le
          one_le_two).differentiableAt one_ne_zero)
      have hdr : DifferentiableAt ℝ f_rem t :=
        (((hfr_on.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))))).of_le
          one_le_two).differentiableAt one_ne_zero)
      exact (hdm.hasDerivAt.fun_add hdr.hasDerivAt).deriv
    have hdm'_diff0 : DifferentiableAt ℝ (deriv f_main) 0 := by
      have hca := hfm_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hra_pos))
      have heq_d : deriv f_main = fun s => fderiv ℝ f_main s 1 := by ext s; rfl
      rw [heq_d]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hdr'_diff0 : DifferentiableAt ℝ (deriv f_rem) 0 := by
      have hca := hfr_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrb_pos))
      have heq_d : deriv f_rem = fun s => fderiv ℝ f_rem s 1 := by ext s; rfl
      rw [heq_d]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    rw [(hev_sum.deriv.trans hd1_add).deriv_eq,
        (hdm'_diff0.hasDerivAt.fun_add hdr'_diff0.hasDerivAt).deriv]
    have h1 := second_deriv_sq_mul_zero hg2_ca (EventuallyEq.rfl : f_main =ᶠ[nhds 0] _)
    have h2 := second_deriv_mul_vanish_zero hσ2_ca hH2_ca
      (by simpa [h0_eq] using hσ_pb_0) hd_σ2 (by simpa [h0_eq] using hH_pb_0)
      (EventuallyEq.rfl : f_rem =ᶠ[nhds 0] _)
    rw [h1, h2, h0_eq, hc_pb_0, add_zero]; ring
  -- Direction `3`:
  have hd3_val : deriv (deriv (fun t : ℝ => W_fn (t • basisVec4 3))) 0 =
      2 * (2 / M ^ 2) * h 0 2 2 := by
    let f_main : ℝ → ℝ := fun t => t ^ 2 * (c_pb (t • basisVec4 3) * h (t • basisVec4 3) 2 2)
    let f_rem : ℝ → ℝ := fun t => σ_pb (t • basisVec4 3) * H_pb (t • basisVec4 3)
    have h0_eq : (0 : ℝ) • basisVec4 3 = 0 := zero_smul ℝ _
    have hg3_ca : ContDiffAt ℝ 2 (fun t : ℝ => c_pb (t • basisVec4 3) * h (t • basisVec4 3) 2 2) 0 := by
      have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) c_pb ((0 : ℝ) • basisVec4 3) := by
        rw [h0_eq]; exact hc_pb_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)
      have hh1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => h z 2 2) ((0 : ℝ) • basisVec4 3) := by
        rw [h0_eq]; exact (hh_lor.smooth 2 2).contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)
      have hcc := ContDiffAt.comp (g := c_pb) (f := fun t : ℝ => t • basisVec4 3) 0 hc1 (hlin_ca 3)
      have hhc := ContDiffAt.comp (g := fun z => h z 2 2) (f := fun t : ℝ => t • basisVec4 3) 0 hh1 (hlin_ca 3)
      exact (hcc.mul hhc).of_le (by simp)
    have hσ3_ca : ContDiffAt ℝ 2 (fun t : ℝ => σ_pb (t • basisVec4 3)) 0 := by
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) σ_pb ((0 : ℝ) • basisVec4 3) := by
        rw [h0_eq]; exact hσ_pb_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)
      exact (ContDiffAt.comp (g := σ_pb) (f := fun t : ℝ => t • basisVec4 3) 0 h1 (hlin_ca 3)).of_le (by simp)
    have hH3_ca : ContDiffAt ℝ 2 (fun t : ℝ => H_pb (t • basisVec4 3)) 0 := by
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) H_pb ((0 : ℝ) • basisVec4 3) := by
        rw [h0_eq]; exact hH_pb_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)
      exact (ContDiffAt.comp (g := H_pb) (f := fun t : ℝ => t • basisVec4 3) 0 h1 (hlin_ca 3)).of_le (by simp)
    have hev_sum : (fun t : ℝ => W_fn (t • basisVec4 3)) =ᶠ[nhds (0 : ℝ)]
        fun t : ℝ => f_main t + f_rem t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos] with t ht
      have habs : |t| < δ₀ := by simpa [Real.dist_eq] using ht
      have hmem : t • basisVec4 3 ∈ rot23Box4 δ₀ := by
        refine ⟨by simp [basisVec4, hδ₀_pos], by simp [basisVec4, hδ₀_pos], ?_⟩
        simp [basisVec4]
        have h1 : |t| ^ 2 < δ₀ ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg t) two_ne_zero
        rwa [sq_abs] at h1
      dsimp only [W_fn, f_main, f_rem, c_pb, σ_pb, H_pb]
      rw [hW_til₃_decomp _ (hsp_Φ_maps hmem), hgZZ_pb _ hmem]
      unfold quadForm4 bilinForm4
      simp only [Fin.sum_univ_four, basisVec4, rot23Vec4, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hfm_ca : ContDiffAt ℝ 2 f_main 0 :=
      (((contDiff_id (n := 2)).pow 2).contDiffAt.mul hg3_ca)
    have hfr_ca : ContDiffAt ℝ 2 f_rem 0 := hσ3_ca.mul hH3_ca
    obtain ⟨ra, hra_pos, hfm_on⟩ := exists_ball_contDiffOn_two_zero hfm_ca
    obtain ⟨rb, hrb_pos, hfr_on⟩ := exists_ball_contDiffOn_two_zero hfr_ca
    let r_ab := min ra rb
    have hrab_pos : 0 < r_ab := lt_min hra_pos hrb_pos
    have hd1_add : deriv (fun t : ℝ => f_main t + f_rem t) =ᶠ[nhds (0 : ℝ)]
        fun t : ℝ => deriv f_main t + deriv f_rem t := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrab_pos)] with t ht
      have hdm : DifferentiableAt ℝ f_main t :=
        (((hfm_on.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))))).of_le
          one_le_two).differentiableAt one_ne_zero)
      have hdr : DifferentiableAt ℝ f_rem t :=
        (((hfr_on.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))))).of_le
          one_le_two).differentiableAt one_ne_zero)
      exact (hdm.hasDerivAt.fun_add hdr.hasDerivAt).deriv
    have hdm'_diff0 : DifferentiableAt ℝ (deriv f_main) 0 := by
      have hca := hfm_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hra_pos))
      have heq_d : deriv f_main = fun s => fderiv ℝ f_main s 1 := by ext s; rfl
      rw [heq_d]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hdr'_diff0 : DifferentiableAt ℝ (deriv f_rem) 0 := by
      have hca := hfr_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrb_pos))
      have heq_d : deriv f_rem = fun s => fderiv ℝ f_rem s 1 := by ext s; rfl
      rw [heq_d]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    rw [(hev_sum.deriv.trans hd1_add).deriv_eq,
        (hdm'_diff0.hasDerivAt.fun_add hdr'_diff0.hasDerivAt).deriv]
    have h1 := second_deriv_sq_mul_zero hg3_ca (EventuallyEq.rfl : f_main =ᶠ[nhds 0] _)
    have h2 := second_deriv_mul_vanish_zero hσ3_ca hH3_ca
      (by simpa [h0_eq] using hσ_pb_0) hd_σ3 (by simpa [h0_eq] using hH_pb_0)
      (EventuallyEq.rfl : f_rem =ᶠ[nhds 0] _)
    rw [h1, h2, h0_eq, hc_pb_0, add_zero]; ring
  rw [hd2_val, hd3_val]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h33_eq, h22_pos⟩ :=
    rot23_metric_at_zero_props4 hδ₀_pos hh_lor hh_rot
  rw [h33_eq]
  positivity

/-! ### 4. Open-dense `C^∞` gluing & global integration of raw Weyl potential `z_raw` on `W_ball'` -/

/-- Glues all local `C^∞` witnesses (off-axis points, regular horizon points, both `κ = 0`
horizon–axis pole corners, and interior symmetry-axis points) on a two-sided domain
`W_ball' = S₀.Ψ₃ '' exteriorBall3 r_ball'` (`max E_col.r_ball (3 / 4) < r_ball' < 1`) via
`exists_smooth_extension_from_open_dense3` and integrates via
`exists_smooth_potential_on_exteriorBall3` to produce `z_raw ∈ C^∞(W_ball')`. -/
theorem exists_weyl_conjugate_potential_raw4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A) :
    let S₀ := S.toExterior
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
    ∃ (r_ball' : ℝ) (W_ball' : Set Vec3) (β_Weyl : Vec3 → Vec3) (z_raw : Vec3 → ℝ),
      E_col.r_ball < r_ball' ∧ (3 / 4 : ℝ) < r_ball' ∧ r_ball' < 1 ∧
      W_ball' = S₀.Ψ₃ '' exteriorBall3 r_ball' ∧
      W_ball' = {q ∈ S₀.Ω₃ | r_ball' ^ 2 < euclidNormSq3 (S₀.Ψ₃_inv q)} ∧
      IsOpen W_ball' ∧ W_ball' ⊆ E_col.W_ball ∧
      S₀.Q ⊆ W_ball' ∧ S₀.horizonSection3 ⊆ W_ball' ∧
      ContDiffOn ℝ (⊤ : ℕ∞) β_Weyl W_ball' ∧
      (∀ q ∈ W_ball', 0 < W₃ q → ∀ i : Fin 3,
        β_Weyl q i =
          D_out.ε_z *
            weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext (spacetimePoint4 0 q) i.succ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) z_raw W_ball' ∧
      (∀ q ∈ W_ball', HasFDerivAt z_raw (vecOneFormCLM3 β_Weyl q) q) ∧
      (∀ q ∈ W_ball', ∀ i : Fin 3, pderiv3 i z_raw q = β_Weyl q i) ∧
      (∀ θ : ℝ, ∀ q ∈ S₀.Q, z_raw (exteriorSpatialFlow3 S A θ q) = z_raw q) ∧
      (∀ q₀ ∈ S₀.Q, A.Z (spacetimePoint4 0 q₀) = 0 → fderiv ℝ z_raw q₀ ≠ 0) := by
  intro S₀ W₃
  obtain ⟨W_hor, σ_3, W_til₃, c_hor, H_til, N_B,
    hWhor_open, hWhor_sub_Winv, hWhor_sub_Wball, hH_sub_Whor, _,
    hσ3_cd, hσ3_flow, _, hH_iff_σ, hW_til₃_cd, hW₃_fac, hW_til₃_hor, hW_til₃_flow, hW_til₃_axis0,
    hc_hor_cd, hH_til_cd, hW_til₃_decomp, hpole_vals, hNB_cd, hweyl_split⟩ :=
    exists_horizon_weyl_collar_factorization4 S A E_col G_tw
  have hWhor_sub_ext : W_hor ⊆ E_col.W_ext := fun _ hq => E_col.W_ext_eq ▸ Or.inl (hWhor_sub_Winv hq)
  have hWball_sub_ext : E_col.W_ball ⊆ E_col.W_ext :=
    E_col.W_ball_sub_union.trans fun _ h => E_col.W_ext_eq ▸ h
  let Uext := stationaryCylinder4 E_col.W_ext
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUext_sub_Ω : Uext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hg_ext : IsSmoothLorentzianMetric4 S₀.g Uext :=
    ⟨hUext_open, fun a b => (S₀.vacuum.smooth a b).mono hUext_sub_Ω,
     fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx)⟩
  have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) := by
    rw [contDiff_pi]; intro μ; cases μ using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact (coordCLM3 i).contDiff
  have hW₃_cd_ext : ContDiffOn ℝ (⊤ : ℕ∞) W₃ E_col.W_ext := by
    unfold W₃ orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    have hmap : MapsTo (fun q : Vec3 => spacetimePoint4 0 q) E_col.W_ext Uext :=
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
    exact (((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul
        (E_col.periodic_flow.killing.smooth ν)).pow 2).sub
      ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul contDiffOn_const).mul
        (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((E_col.periodic_flow.killing.smooth μ).mul (hg_ext.smooth μ ν)).mul
            (E_col.periodic_flow.killing.smooth ν)))).comp hsp0_cd.contDiffOn hmap
  -- 1. Around every horizon pole `w_pole ∈ unitSphere3` (`S₀.sphereGen3 w_pole = 0`), build a
  --    local `C^∞` witness `f_pole = D_out.ε_z • (N_B + q_push)` on `V_pole ⊆ W_hor`:
  let PoleSph : Set Vec3 := {w ∈ unitSphere3 | S₀.sphereGen3 w = 0}
  have hex_pole_loc : ∀ w_pole ∈ PoleSph,
      ∃ (V_p : Set Vec3) (f_p : Vec3 → Vec3),
        IsOpen V_p ∧ S₀.Ψ₃ w_pole ∈ V_p ∧ V_p ⊆ W_hor ∧
        ContDiffOn ℝ (⊤ : ℕ∞) f_p V_p ∧
        (∀ q ∈ V_p, E_col.Z_ext (spacetimePoint4 0 q) ≠ 0 → 0 < W_til₃ q) ∧
        (∀ q ∈ V_p, 0 < W₃ q → ∀ i : Fin 3,
          f_p q i =
            D_out.ε_z *
              weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext (spacetimePoint4 0 q) i.succ) := by
    rintro w_pole ⟨hw_sph, hz_pole⟩
    let q₀ := S₀.Ψ₃ w_pole
    have hq₀_hor : q₀ ∈ W_hor := hH_sub_Whor ⟨w_pole, hw_sph, rfl⟩
    have hZ0_q₀ : E_col.Z_ext (spacetimePoint4 0 q₀) = 0 := by
      have hw_ssh : w_pole ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw_sph
      have hp_col : S₀.horizonEmbed4 w_pole ∈ stationaryCylinder4 S₀.W_col :=
        S₀.horizonEmbed4_maps_collar hw_ssh
      rw [E_col.agrees_Z_on_W_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
        (hWhor_sub_Winv hq₀_hor))]
      have hZ_emb : S₀.Z_col (S₀.horizonEmbed4 w_pole) = 0 := by
        rw [S₀.Z_col_horizonEmbed4 hw_ssh, hz_pole, map_zero]
      have hZ_stat : S₀.Z_col (S₀.horizonEmbed4 w_pole) = S₀.Z_col (spacetimePoint4 0 q₀) := by
        ext μ
        have hx0 : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 S₀.W_col :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (A.W_col'_sub (E_col.W_inv_sub (hWhor_sub_Winv hq₀_hor)))
        rw [← S₀.periodic_collar_flow.flow_generator _ hp_col μ,
            ← S₀.periodic_collar_flow.flow_generator _ hx0 μ]
        have hfl : (fun θ : ℝ => S₀.Φ_col θ (S₀.horizonEmbed4 w_pole) μ) =
            fun θ : ℝ => S₀.Φ_col θ (spacetimePoint4 0 q₀) μ +
              ((S₀.horizonEmbed4 w_pole 0) • basisVec4 0 : Vec4) μ := by
          ext θ
          have hst : S₀.horizonEmbed4 w_pole =
              stationaryFlow4 (S₀.horizonEmbed4 w_pole 0) (spacetimePoint4 0 q₀) := by
            ext ν; cases ν using Fin.cases with
            | zero => simp [stationaryFlow4, spacetimePoint4]
            | succ j =>
                have hsp := congr_fun (S₀.spatialProj4_horizonEmbed4 w_pole) j
                simpa [stationaryFlow4, spacetimePoint4, spatialProj4, q₀] using hsp
          conv_lhs => rw [hst]
          rw [S₀.periodic_collar_flow.flow_stationary θ _ _ hx0, stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      rwa [← hZ_stat]
    obtain ⟨_, C_p, hCp_sub_Whor⟩ :=
      exists_stationary_rot23_bochner_chart4 S A E_col (hWhor_sub_ext hq₀_hor) hZ0_q₀
        hWhor_open hWhor_sub_ext hq₀_hor
    obtain ⟨hc_pole, hH_til_pole⟩ := hpole_vals w_pole hw_sph hz_pole
    have hlap_p := laplacian_tildeW_pos_at_horizon_pole4 S A E_col G_tw.M_pos hWhor_open
      hWhor_sub_Winv hσ3_cd hσ3_flow hH_iff_σ hW_til₃_cd hc_hor_cd hH_til_cd hW_til₃_decomp
      hw_sph hc_pole hH_til_pole C_p hCp_sub_Whor
    obtain ⟨V_p, q_push, hVp_open, hq₀_Vp, hVp_sub_Cp, hqp_cd, hW_til_pos_Vp, hqp_eq, _⟩ :=
      exists_local_smooth_crossQuotient3_at_axis S A E_col C_p hWhor_open hCp_sub_Whor
        hW_til₃_cd hW_til₃_flow hW_til₃_axis0 hlap_p
    have hVp_sub_Whor : V_p ⊆ W_hor := hVp_sub_Cp.trans hCp_sub_Whor
    let f_p : Vec3 → Vec3 := fun q i => D_out.ε_z * (N_B q i + q_push q i)
    have hfp_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_p V_p := by
      rw [contDiffOn_pi]; intro i
      exact contDiffOn_const.mul
        (((coordCLM3 i).contDiff.comp_contDiffOn (hNB_cd.mono hVp_sub_Whor)).add
          ((coordCLM3 i).contDiff.comp_contDiffOn hqp_cd))
    refine ⟨V_p, f_p, hVp_open, hq₀_Vp, hVp_sub_Whor, hfp_cd, hW_til_pos_Vp, fun q hq hW_pos i => ?_⟩
    have hZ_ne : E_col.Z_ext (spacetimePoint4 0 q) ≠ 0 := by
      intro h0
      have hW0 : W₃ q = 0 := by
        dsimp [W₃]; unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4; simp [h0]
      linarith
    dsimp only [f_p]
    rw [hqp_eq q hq hZ_ne i, ← hweyl_split q (hVp_sub_Whor hq) hW_pos i]
  let W_poles : Set Vec3 :=
    ⋃ (w_pole : Vec3) (hw : w_pole ∈ PoleSph), Classical.choose (hex_pole_loc w_pole hw)
  have hWpoles_open : IsOpen W_poles :=
    isOpen_iUnion fun w_pole => isOpen_iUnion fun hw =>
      (Classical.choose_spec (Classical.choose_spec (hex_pole_loc w_pole hw))).1
  have hWpoles_sub_hor : W_poles ⊆ W_hor := by
    rintro q hq
    rcases Set.mem_iUnion₂.mp hq with ⟨w_pole, hw, hq_Vp⟩
    exact (Classical.choose_spec (Classical.choose_spec (hex_pole_loc w_pole hw))).2.2.1 hq_Vp
  let W_reg_hor : Set Vec3 := {q ∈ W_hor | 0 < W_til₃ q}
  have hWreg_open : IsOpen W_reg_hor :=
    hW_til₃_cd.continuousOn.isOpen_inter_preimage hWhor_open isOpen_Ioi
  let W_near : Set Vec3 := W_poles ∪ W_reg_hor
  have hWnear_open : IsOpen W_near := hWpoles_open.union hWreg_open
  have hWnear_sub_hor : W_near ⊆ W_hor := Set.union_subset hWpoles_sub_hor fun _ h => h.1
  have hH_sub_Wnear : S₀.horizonSection3 ⊆ W_near := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hz : S₀.sphereGen3 w = 0
    · left
      exact Set.mem_iUnion₂.mpr ⟨w, ⟨hw, hz⟩,
        (Classical.choose_spec (Classical.choose_spec (hex_pole_loc w ⟨hw, hz⟩))).2.1⟩
    · right
      refine ⟨hH_sub_Whor ⟨w, hw, rfl⟩, ?_⟩
      rw [hW_til₃_hor w hw]
      obtain ⟨hlo, hhi⟩ := G_tw.y_S_bounds w hw
      have hne1 : G_tw.y_S w ≠ 1 ∧ G_tw.y_S w ≠ -1 := by
        constructor <;> intro hy
        · exact hz ((G_tw.sphere_gen_zero_iff w hw).mpr (Or.inl hy))
        · exact hz ((G_tw.sphere_gen_zero_iff w hw).mpr (Or.inr hy))
      have hlt1 : G_tw.y_S w < 1 := lt_of_le_of_ne hhi hne1.1
      have hgt_m1 : -1 < G_tw.y_S w := lt_of_le_of_ne hlo hne1.2.symm
      nlinarith
  -- 2. Choose `r_ball' ∈ (max E_col.r_ball (3 / 4), 1)` so `{r_ball' < ‖u‖ ≤ 1} ⊆ S₀.Ψ₃ ⁻¹' W_near`:
  let r_base : ℝ := max E_col.r_ball (3 / 4 : ℝ)
  have hr_base_lt_one : r_base < 1 := max_lt E_col.r_ball_lt_one (by norm_num)
  have hr_base_gt_rin : S₀.r_in < r_base := lt_of_lt_of_le E_col.r_ball_gt_r_in (le_max_left _ _)
  have hex_rball' : ∃ r_ball' : ℝ, r_base < r_ball' ∧ r_ball' < 1 ∧
      ∀ u : Vec3, r_ball' < euclidNorm3 u → euclidNorm3 u ≤ 1 → S₀.Ψ₃ u ∈ W_near := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ u : Vec3,
        max ((r_base + 1) / 2) (1 - 1 / ((n : ℝ) + 4)) < euclidNorm3 u ∧
        euclidNorm3 u ≤ 1 ∧ S₀.Ψ₃ u ∉ W_near := by
      intro n
      let rn := max ((r_base + 1) / 2) (1 - 1 / ((n : ℝ) + 4))
      have hrn_gt : r_base < rn := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hrn_lt : rn < 1 := max_lt (by linarith) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 4) by positivity])
      exact hno rn hrn_gt hrn_lt
    choose u_seq hu_gt hu_le hu_not using hseq
    let r_mid := (r_base + 1) / 2
    have hrmid_gt_rin : S₀.r_in < r_mid := by dsimp [r_mid]; linarith
    have hcomp : IsCompact {u : Vec3 | r_mid ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ 1 ^ 2} :=
      isCompact_closedShell3 r_mid 1
    have hin_shell : ∀ n : ℕ, u_seq n ∈
        {u : Vec3 | r_mid ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ 1 ^ 2} := by
      intro n
      have h1 : r_mid < euclidNorm3 (u_seq n) := lt_of_le_of_lt (le_max_left _ _) (hu_gt n)
      have h2 : euclidNorm3 (u_seq n) ≤ 1 := hu_le n
      have hrmid_pos : 0 < r_mid := lt_trans S₀.r_in_pos hrmid_gt_rin
      change r_mid ^ 2 ≤ euclidNormSq3 (u_seq n) ∧ euclidNormSq3 (u_seq n) ≤ 1 ^ 2
      rw [← sq_euclidNorm3 (u_seq n)]
      exact ⟨by nlinarith, by nlinarith [euclidNorm3_nonneg (u_seq n)]⟩
    obtain ⟨u₀, _, φ, hφ_mono, hu_lim⟩ := hcomp.tendsto_subseq hin_shell
    have hnorm_lim : Tendsto (fun k => euclidNorm3 (u_seq (φ k))) atTop (nhds (euclidNorm3 u₀)) :=
      ((Real.continuous_sqrt.comp continuous_euclidNormSq3).tendsto u₀).comp hu_lim
    have hlo_lim : Tendsto (fun k : ℕ => 1 - 1 / ((φ k : ℝ) + 4)) atTop (nhds 1) := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 4)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub (h1.comp hφ_mono.tendsto_atTop)
    have hn_ge : 1 ≤ euclidNorm3 u₀ :=
      le_of_tendsto_of_tendsto hlo_lim hnorm_lim
        (Eventually.of_forall fun k => le_of_lt (lt_of_le_of_lt (le_max_right _ _) (hu_gt (φ k))))
    have hn_le : euclidNorm3 u₀ ≤ 1 :=
      le_of_tendsto hnorm_lim (Eventually.of_forall fun k => hu_le (φ k))
    have hu₀_sph : u₀ ∈ unitSphere3 := by
      have hn1 : euclidNorm3 u₀ = 1 := le_antisymm hn_le hn_ge
      change euclidNormSq3 u₀ = 1; rw [← sq_euclidNorm3 u₀, hn1, one_pow]
    have hΨu₀ : S₀.Ψ₃ u₀ ∈ W_near := hH_sub_Wnear ⟨u₀, hu₀_sph, rfl⟩
    have hu₀_rin : u₀ ∈ exteriorBall3 S₀.r_in := S₀.unitSphere3_sub_exteriorBall3_r_in hu₀_sph
    have hΨ_ca : ContinuousAt S₀.Ψ₃ u₀ :=
      S₀.contDiffOn_Ψ₃.continuousOn.continuousAt ((isOpen_exteriorBall3 S₀.r_in).mem_nhds hu₀_rin)
    obtain ⟨k, hk⟩ := ((hΨ_ca.tendsto.comp hu_lim).eventually (hWnear_open.mem_nhds hΨu₀)).exists
    exact hu_not (φ k) hk
  obtain ⟨r_ball', hr_gt_base, hr_lt_one, hinner_Wnear⟩ := hex_rball'
  have hr_gt_E : E_col.r_ball < r_ball' := lt_of_le_of_lt (le_max_left _ _) hr_gt_base
  have hr_gt_34 : (3 / 4 : ℝ) < r_ball' := lt_of_le_of_lt (le_max_right _ _) hr_gt_base
  have hr_pos : 0 < r_ball' := lt_trans (by norm_num) hr_gt_34
  have hr_gt_rin : S₀.r_in < r_ball' := lt_trans E_col.r_ball_gt_r_in hr_gt_E
  let W_ball' : Set Vec3 := S₀.Ψ₃ '' exteriorBall3 r_ball'
  have hball'_sub_ball : exteriorBall3 r_ball' ⊆ exteriorBall3 E_col.r_ball := by
    intro u hu
    change E_col.r_ball ^ 2 < euclidNormSq3 u
    have h1 : r_ball' ^ 2 < euclidNormSq3 u := hu
    have hrE_pos : 0 < E_col.r_ball := lt_trans (by norm_num) E_col.r_ball_gt_half
    nlinarith
  have hball'_sub_rin : exteriorBall3 r_ball' ⊆ exteriorBall3 S₀.r_in := by
    intro u hu
    change S₀.r_in ^ 2 < euclidNormSq3 u
    have h1 : r_ball' ^ 2 < euclidNormSq3 u := hu
    nlinarith [S₀.r_in_pos]
  have hWball'_sub_Wball : W_ball' ⊆ E_col.W_ball := by
    rw [E_col.W_ball_eq_image]; exact Set.image_mono hball'_sub_ball
  have hWball'_pre : W_ball' = {q ∈ S₀.Ω₃ | r_ball' ^ 2 < euclidNormSq3 (S₀.Ψ₃_inv q)} := by
    ext q; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨S₀.Ψ₃_maps_ambient (hball'_sub_rin hu), ?_⟩
      rw [S₀.Ψ₃_left_inv u (hball'_sub_rin hu)]; exact hu
    · rintro ⟨hq_Ω, hq_gt⟩
      exact ⟨S₀.Ψ₃_inv q, hq_gt, S₀.Ψ₃_right_inv q hq_Ω⟩
  have hWball'_open : IsOpen W_ball' := by
    rw [hWball'_pre]
    exact (contDiff_euclidNormSq3.comp_contDiffOn S₀.contDiffOn_Ψ₃_inv).continuousOn.isOpen_inter_preimage
      S₀.isOpen_Ω₃ (isOpen_Ioi)
  have hQ_sub_Wball' : S₀.Q ⊆ W_ball' := by
    rw [S₀.Q_eq_image]; refine Set.image_mono fun u hu => ?_
    change r_ball' ^ 2 < euclidNormSq3 u
    have h1 : (1 : ℝ) ^ 2 < euclidNormSq3 u := hu
    nlinarith
  have hH_sub_Wball' : S₀.horizonSection3 ⊆ W_ball' := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w, ?_, rfl⟩
    change r_ball' ^ 2 < euclidNormSq3 w
    have hw1 : euclidNormSq3 w = 1 := hw
    rw [hw1]; nlinarith
  -- Every `q ∈ W_ball'` lies in `W_near ∪ S₀.Q`:
  have hWball'_cover : ∀ q ∈ W_ball', q ∈ W_near ∨ q ∈ S₀.Q := by
    rintro _ ⟨u, hu, rfl⟩
    have hn_gt : r_ball' < euclidNorm3 u := by
      have h1 : r_ball' ^ 2 < (euclidNorm3 u) ^ 2 := by rw [sq_euclidNorm3]; exact hu
      nlinarith [euclidNorm3_nonneg u]
    by_cases hle1 : euclidNorm3 u ≤ 1
    · exact Or.inl (hinner_Wnear u hn_gt hle1)
    · right
      rw [S₀.Q_eq_image]
      refine ⟨u, ?_, rfl⟩
      change (1 : ℝ) ^ 2 < euclidNormSq3 u
      rw [← sq_euclidNorm3]; nlinarith [not_le.mp hle1]
  -- 3. Off-axis positivity off `∂Q` and open-density of `U_dense = {q ∈ W_ball' | 0 < W₃ q}`:
  let U_dense : Set Vec3 := {q ∈ W_ball' | 0 < W₃ q}
  have hU_dense_open : IsOpen U_dense :=
    (hW₃_cd_ext.mono (hWball'_sub_Wball.trans hWball_sub_ext)).continuousOn.isOpen_inter_preimage
      hWball'_open isOpen_Ioi
  have hpos_off_hor_axis : ∀ q ∈ W_ball',
      q ∉ S₀.horizonSection3 → E_col.Z_ext (spacetimePoint4 0 q) ≠ 0 → 0 < W₃ q := by
    intro q hq hnotH hZ_ne
    rcases hWball'_cover q hq with hnear | hq_Q
    · have hq_hor : q ∈ W_hor := hWnear_sub_hor hnear
      have hσ_ne : σ_3 q ≠ 0 := mt (hH_iff_σ q hq_hor).mpr hnotH
      have hW_til_pos : 0 < W_til₃ q := by
        rcases hnear with hpole | hreg
        · rcases Set.mem_iUnion₂.mp hpole with ⟨w_pole, hw, hq_Vp⟩
          exact (Classical.choose_spec (Classical.choose_spec
            (hex_pole_loc w_pole hw))).2.2.2.2.1 q hq_Vp hZ_ne
        · exact hreg.2
      have hfq : W₃ q = (σ_3 q) ^ 2 * W_til₃ q := hW₃_fac q hq_hor
      rw [hfq]
      exact mul_pos (sq_pos_of_ne_zero hσ_ne) hW_til_pos
    · have hx0_E : spacetimePoint4 0 q ∈ S₀.exteriorDomain :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Q
      have hAZ_ne : A.Z (spacetimePoint4 0 q) ≠ 0 := by
        rwa [← E_col.agrees_Z_on_Q _ hx0_E]
      dsimp only [W₃]
      have heq_orb :
          orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q) =
            orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q) := by
        unfold orbitAreaInvariant4 killingNorm4 quadForm4
        rw [E_col.agrees_Z_on_Q _ hx0_E]
      rw [heq_orb]
      exact ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hAZ_ne).2
  have hH_closed_Wball' : IsOpen (W_ball' \ S₀.horizonSection3) := by
    have heq : W_ball' \ S₀.horizonSection3 =
        {q ∈ W_ball' | euclidNormSq3 (S₀.Ψ₃_inv q) ≠ 1} := by
      ext q; constructor
      · rintro ⟨hq, hnotH⟩
        refine ⟨hq, fun h1 => hnotH ?_⟩
        have hq_Ω : q ∈ S₀.Ω₃ := E_col.W_ball_sub_Ω₃ (hWball'_sub_Wball hq)
        exact ⟨S₀.Ψ₃_inv q, h1, S₀.Ψ₃_right_inv q hq_Ω⟩
      · rintro ⟨hq, hne1⟩
        refine ⟨hq, ?_⟩
        rintro ⟨w, hw, rfl⟩
        rw [S₀.Ψ₃_left_inv w (S₀.unitSphere3_sub_exteriorBall3_r_in hw)] at hne1
        exact hne1 hw
    rw [heq]
    exact ((contDiff_euclidNormSq3.comp_contDiffOn S₀.contDiffOn_Ψ₃_inv).mono
      (hWball'_sub_Wball.trans E_col.W_ball_sub_Ω₃)).continuousOn.isOpen_inter_preimage
      hWball'_open isOpen_ne
  have hoffH_sub_cl : W_ball' \ S₀.horizonSection3 ⊆ closure U_dense := by
    intro q₁ ⟨hq₁, hnotH⟩
    by_cases hZ_ne : E_col.Z_ext (spacetimePoint4 0 q₁) ≠ 0
    · exact subset_closure ⟨hq₁, hpos_off_hor_axis q₁ hq₁ hnotH hZ_ne⟩
    · push Not at hZ_ne
      obtain ⟨⟨C₁⟩, _⟩ := exists_stationary_rot23_bochner_chart4 S A E_col
        (hWball_sub_ext (hWball'_sub_Wball hq₁)) hZ_ne
        hH_closed_Wball' (Set.sdiff_subset.trans (hWball'_sub_Wball.trans hWball_sub_ext))
        ⟨hq₁, hnotH⟩
      rw [Metric.mem_closure_iff]
      intro ε hε_pos
      let γ_s : ℝ → Vec3 := fun s => spatialProj4 (C₁.Φ_chart ![0, 0, s, 0])
      have hγ0 : γ_s 0 = q₁ := by
        have h0_eq : (![0, 0, (0 : ℝ), 0] : Vec4) = 0 := by ext μ; fin_cases μ <;> rfl
        dsimp [γ_s]; rw [h0_eq, C₁.Φ_chart_zero, spatialProj4_spacetimePoint4]
      have hγ_ca : ContinuousAt γ_s 0 := by
        have h0_eq : (![0, 0, (0 : ℝ), 0] : Vec4) = 0 := by ext μ; fin_cases μ <;> rfl
        have hvec_c : Continuous (fun s : ℝ => (![0, 0, s, 0] : Vec4)) := by
          rw [continuous_pi_iff]; intro μ; fin_cases μ <;> simp
          · exact continuous_const
          · exact continuous_const
          · exact continuous_id
          · exact continuous_const
        have h1 : ContinuousAt (fun z => spatialProj4 (C₁.Φ_chart z)) (![0, 0, (0 : ℝ), 0]) := by
          rw [h0_eq]
          exact (contDiff_spatialProj4.comp_contDiffOn C₁.Φ_chart_smooth).continuousOn.continuousAt
            ((isOpen_rot23Box4 C₁.δ).mem_nhds (zero_mem_rot23Box4 C₁.δ_pos))
        exact ContinuousAt.comp
          (g := fun z => spatialProj4 (C₁.Φ_chart z))
          (f := fun s : ℝ => (![0, 0, s, 0] : Vec4)) h1 hvec_c.continuousAt
      have hev_ball : ∀ᶠ s in nhds (0 : ℝ),
          γ_s s ∈ W_ball' \ S₀.horizonSection3 ∧ dist q₁ (γ_s s) < ε := by
        have h1 : ∀ᶠ s in nhds (0 : ℝ), γ_s s ∈ W_ball' \ S₀.horizonSection3 := by
          apply hγ_ca.preimage_mem_nhds; rw [hγ0]; exact hH_closed_Wball'.mem_nhds ⟨hq₁, hnotH⟩
        have h2 : ∀ᶠ s in nhds (0 : ℝ), dist (γ_s s) q₁ < ε := by
          obtain ⟨δ_c, hδc_pos, hδc_ball⟩ := Metric.continuousAt_iff.mp hγ_ca ε hε_pos
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδc_pos] with s hs
          simpa [hγ0] using hδc_ball hs
        filter_upwards [h1, h2] with s hs1 hs2 using ⟨hs1, by rwa [dist_comm]⟩
      have hev_pos : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
          (γ_s s ∈ W_ball' \ S₀.horizonSection3 ∧ dist q₁ (γ_s s) < ε) ∧
          0 < s ∧ s < C₁.δ :=
        Filter.inter_mem (hev_ball.filter_mono nhdsWithin_le_nhds) (Ioo_mem_nhdsGT C₁.δ_pos)
      obtain ⟨s, ⟨⟨hγ_in, hdist_s⟩, hs_pos, hs_lt⟩⟩ := hev_pos.exists
      have hz_box : (![0, 0, s, 0] : Vec4) ∈ rot23Box4 C₁.δ := by
        refine ⟨by simp [C₁.δ_pos], by simp [C₁.δ_pos], ?_⟩
        simp; nlinarith
      have hZ_Φ_ne : E_col.Z_ext (C₁.Φ_chart ![0, 0, s, 0]) ≠ 0 := by
        intro h0
        have := (C₁.axis_iff _ hz_box).mp h0
        simp at this; linarith
      have hZ_slice_ne : E_col.Z_ext (spacetimePoint4 0 (γ_s s)) ≠ 0 := by
        have hx := C₁.Φ_chart_maps hz_box
        have hx0 : spacetimePoint4 0 (γ_s s) ∈ Uext :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hx
        have hstat : E_col.Z_ext (C₁.Φ_chart ![0, 0, s, 0]) =
            E_col.Z_ext (spacetimePoint4 0 (γ_s s)) := by
          ext μ
          rw [← E_col.periodic_flow.flow_generator _ hx μ,
              ← E_col.periodic_flow.flow_generator _ hx0 μ]
          have hfl : (fun θ : ℝ => E_col.Φ_ext θ (C₁.Φ_chart ![0, 0, s, 0]) μ) =
              fun θ : ℝ => E_col.Φ_ext θ (spacetimePoint4 0 (γ_s s)) μ +
                (((C₁.Φ_chart ![0, 0, s, 0]) 0) • basisVec4 0 : Vec4) μ := by
            ext θ
            have hst : C₁.Φ_chart ![0, 0, s, 0] =
                stationaryFlow4 ((C₁.Φ_chart ![0, 0, s, 0]) 0) (spacetimePoint4 0 (γ_s s)) := by
              ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4, γ_s]
            conv_lhs => rw [hst]
            rw [E_col.periodic_flow.flow_stationary θ _ _ hx0, stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        rwa [← hstat]
      exact ⟨γ_s s, ⟨hγ_in.1, hpos_off_hor_axis _ hγ_in.1 hγ_in.2 hZ_slice_ne⟩, hdist_s⟩
  have hU_dense_all : W_ball' ⊆ closure U_dense := by
    intro q₀ hq₀
    by_cases hH : q₀ ∈ S₀.horizonSection3
    · rcases hH with ⟨w₀, hw₀, rfl⟩
      have hw₀_rin : w₀ ∈ exteriorBall3 S₀.r_in := S₀.unitSphere3_sub_exteriorBall3_r_in hw₀
      let γ_r : ℝ → Vec3 := fun t => S₀.Ψ₃ ((1 + t) • w₀)
      have hγ_ca : ContinuousAt γ_r 0 := by
        have hlin_c : Continuous (fun t : ℝ => (1 + t) • w₀) :=
          (continuous_const.add continuous_id).smul continuous_const
        have h0_eq : ((1 : ℝ) + 0) • w₀ = w₀ := by simp
        have hΨ_ca : ContinuousAt S₀.Ψ₃ (((1 : ℝ) + 0) • w₀) := by
          rw [h0_eq]
          exact S₀.contDiffOn_Ψ₃.continuousOn.continuousAt
            ((isOpen_exteriorBall3 S₀.r_in).mem_nhds hw₀_rin)
        exact ContinuousAt.comp (g := S₀.Ψ₃) (f := fun t : ℝ => (1 + t) • w₀)
          hΨ_ca hlin_c.continuousAt
      have hev_in : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), γ_r t ∈ closure U_dense := by
        filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
        have hw1 : euclidNormSq3 w₀ = 1 := hw₀
        have hu_Q : (1 + t) • w₀ ∈ exteriorBall3 1 := by
          change (1 : ℝ) ^ 2 < euclidNormSq3 ((1 + t) • w₀)
          rw [euclidNormSq3_smul, hw1, mul_one]; nlinarith [ht.1]
        have hq_Q : γ_r t ∈ S₀.Q := by rw [S₀.Q_eq_image]; exact ⟨_, hu_Q, rfl⟩
        have hnotH : γ_r t ∉ S₀.horizonSection3 := by
          rintro ⟨w', hw', heq'⟩
          have hu_rin : (1 + t) • w₀ ∈ exteriorBall3 S₀.r_in :=
            hball'_sub_rin (by
              change r_ball' ^ 2 < euclidNormSq3 ((1 + t) • w₀)
              have h1 : (1 : ℝ) ^ 2 < euclidNormSq3 ((1 + t) • w₀) := hu_Q
              nlinarith)
          have hinv := congr_arg S₀.Ψ₃_inv heq'
          dsimp only [γ_r] at hinv
          rw [S₀.Ψ₃_left_inv _ (S₀.unitSphere3_sub_exteriorBall3_r_in hw'),
              S₀.Ψ₃_left_inv _ hu_rin] at hinv
          have h1 : (1 : ℝ) ^ 2 < euclidNormSq3 ((1 + t) • w₀) := hu_Q
          have h2 : euclidNormSq3 w' = 1 := hw'
          rw [← hinv, h2] at h1; norm_num at h1
        exact hoffH_sub_cl ⟨hQ_sub_Wball' hq_Q, hnotH⟩
      have hlim : Tendsto γ_r (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (S₀.Ψ₃ w₀)) := by
        have h0 : γ_r 0 = S₀.Ψ₃ w₀ := by dsimp [γ_r]; simp
        rw [← h0]; exact hγ_ca.tendsto.mono_left nhdsWithin_le_nhds
      exact isClosed_closure.mem_of_tendsto hlim hev_in
    · exact hoffH_sub_cl ⟨hq₀, hH⟩
  -- 4. Local `C^∞` witnesses around every `q₀ ∈ W_ball'` (plus interior-axis nonvanishing witness):
  let β_raw : Vec3 → Vec3 := fun q i =>
    D_out.ε_z *
      weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext (spacetimePoint4 0 q) i.succ
  have hex_int_axis : ∀ q₀ ∈ S₀.Q, A.Z (spacetimePoint4 0 q₀) = 0 →
      ∃ (V₀ : Set Vec3) (f₀ : Vec3 → Vec3),
        IsOpen V₀ ∧ q₀ ∈ V₀ ∧ V₀ ⊆ W_ball' ∧
        ContDiffOn ℝ (⊤ : ℕ∞) f₀ V₀ ∧
        EqOn f₀ β_raw (V₀ ∩ U_dense) ∧
        (∃ v_ax : Vec3, (∑ i : Fin 3, f₀ q₀ i * v_ax i) ≠ 0) := by
    intro q₀ hq₀_Q hAZ0
    have hZ0 : E_col.Z_ext (spacetimePoint4 0 q₀) = 0 := by
      rwa [E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr hq₀_Q)]
    have hQ_sub_Wext : S₀.Q ⊆ E_col.W_ext := fun _ h => by
      rw [E_col.W_ext_eq]; exact Or.inr h
    obtain ⟨_, C_q, hCq_sub_Q⟩ :=
      exists_stationary_rot23_bochner_chart4 S A E_col
        (hQ_sub_Wext hq₀_Q) hZ0 S₀.isOpen_Q hQ_sub_Wext hq₀_Q
    have hlap_q := laplacian_orbitArea_pos_at_interior_axis4 S A E_col hq₀_Q hZ0 C_q
    have hW₃_flow_Q : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 S₀.Q,
        W₃ (spatialProj4 (E_col.Φ_ext θ x)) = W₃ (spatialProj4 x) := by
      intro θ x hx
      have hx_ext : x ∈ Uext := hQ_sub_Wext hx
      have h1 := orbitAreaInvariant4_E_col_flow_eq S A E_col θ hx_ext
      have hsl : ∀ y ∈ Uext,
          orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g y = W₃ (spatialProj4 y) := by
        intro y hy
        dsimp only [W₃]
        have hy0 : spacetimePoint4 0 (spatialProj4 y) ∈ Uext :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hy
        have hgy : S₀.g y = S₀.g (spacetimePoint4 0 (spatialProj4 y)) := by
          have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
            ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
          conv_lhs => rw [hst]; exact S₀.g_stationaryFlow4_eq (y 0) (E_col.W_ext_sub_Ω₃ hy0)
        have hZy : E_col.Z_ext y = E_col.Z_ext (spacetimePoint4 0 (spatialProj4 y)) := by
          ext μ
          rw [← E_col.periodic_flow.flow_generator _ hy μ,
              ← E_col.periodic_flow.flow_generator _ hy0 μ]
          have hfl : (fun α : ℝ => E_col.Φ_ext α y μ) =
              fun α : ℝ => E_col.Φ_ext α (spacetimePoint4 0 (spatialProj4 y)) μ +
                ((y 0) • basisVec4 0 : Vec4) μ := by
            ext α
            have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
              ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
            conv_lhs => rw [hst]
            rw [E_col.periodic_flow.flow_stationary α (y 0) _ hy0, stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        unfold orbitAreaInvariant4 killingNorm4 quadForm4; rw [hgy, hZy]; rfl
      rwa [hsl _ (E_col.periodic_flow.flow_maps θ x hx_ext), hsl x hx_ext] at h1
    have hW₃_ax0_Q : ∀ q ∈ S₀.Q, E_col.Z_ext (spacetimePoint4 0 q) = 0 → W₃ q = 0 := by
      intro q _ h0; dsimp [W₃]; unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4; simp [h0]
    obtain ⟨V_q, q_push, hVq_open, hq₀_Vq, hVq_sub_Cq, hqp_cd, _, hqp_eq, ⟨v_ax, hv_ne⟩⟩ :=
      exists_local_smooth_crossQuotient3_at_axis S A E_col C_q S₀.isOpen_Q hCq_sub_Q
        (hW₃_cd_ext.mono fun _ h => E_col.W_ext_eq ▸ Or.inr h) hW₃_flow_Q hW₃_ax0_Q hlap_q
    let f₀ : Vec3 → Vec3 := fun q i => D_out.ε_z * q_push q i
    have hf₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₀ V_q := by
      rw [contDiffOn_pi]; intro i
      exact contDiffOn_const.mul ((coordCLM3 i).contDiff.comp_contDiffOn hqp_cd)
    have hε_ne : D_out.ε_z ≠ 0 := by rcases D_out.ε_z_cases with h | h <;> simp [h]
    refine ⟨V_q, f₀, hVq_open, hq₀_Vq, (hVq_sub_Cq.trans hCq_sub_Q).trans hQ_sub_Wball',
      hf₀_cd, ?_, ⟨v_ax, ?_⟩⟩
    · intro q ⟨hq_Vq, _, hW_pos⟩
      have hZ_ne : E_col.Z_ext (spacetimePoint4 0 q) ≠ 0 := by
        intro h0
        have hW0 : W₃ q = 0 := hW₃_ax0_Q q (hCq_sub_Q (hVq_sub_Cq hq_Vq)) h0
        linarith
      ext i
      dsimp only [f₀, β_raw]
      rw [hqp_eq q hq_Vq hZ_ne i]
      congr 1
      have hevW : (fun x : Vec4 => W₃ (spatialProj4 x)) =ᶠ[nhds (spacetimePoint4 0 q)]
          orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g := by
        filter_upwards [hUext_open.mem_nhds
          ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr
            (E_col.W_ext_eq ▸ Or.inr (hCq_sub_Q (hVq_sub_Cq hq_Vq))))] with y hy
        dsimp only [W₃]
        have hy0 : spacetimePoint4 0 (spatialProj4 y) ∈ Uext :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hy
        have hgy : S₀.g y = S₀.g (spacetimePoint4 0 (spatialProj4 y)) := by
          have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
            ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
          conv_lhs => rw [hst]; exact S₀.g_stationaryFlow4_eq (y 0) (E_col.W_ext_sub_Ω₃ hy)
        have hZy : E_col.Z_ext y = E_col.Z_ext (spacetimePoint4 0 (spatialProj4 y)) := by
          ext μ
          rw [← E_col.periodic_flow.flow_generator _ hy μ,
              ← E_col.periodic_flow.flow_generator _ hy0 μ]
          have hfl : (fun α : ℝ => E_col.Φ_ext α y μ) =
              fun α : ℝ => E_col.Φ_ext α (spacetimePoint4 0 (spatialProj4 y)) μ +
                ((y 0) • basisVec4 0 : Vec4) μ := by
            ext α
            have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
              ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
            conv_lhs => rw [hst]
            rw [E_col.periodic_flow.flow_stationary α (y 0) _ hy0, stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        unfold orbitAreaInvariant4 killingNorm4 quadForm4; rw [hgy, hZy]; rfl
      unfold crossQuotientForm4 weylConjugateOneForm4
      rw [hevW.self_of_nhds]
      simp_rw [fun lam => pderiv4_eq_of_eventuallyEq hevW lam]
      rfl
    · have hmul : (∑ i : Fin 3, f₀ q₀ i * v_ax i) =
          D_out.ε_z * (∑ i : Fin 3, q_push q₀ i * v_ax i) := by
        dsimp [f₀]; simp only [Fin.sum_univ_three]; ring
      rw [hmul]; exact mul_ne_zero hε_ne hv_ne
  have hβ_raw_cd_U : ContDiffOn ℝ (⊤ : ℕ∞) β_raw U_dense := by
    rw [contDiffOn_pi]; intro i
    refine contDiffOn_const.mul ?_
    let U4_pos : Set Vec4 := {x ∈ Uext | 0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x}
    have horb4_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) Uext := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      exact ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul
          (E_col.periodic_flow.killing.smooth ν)).pow 2).sub
        ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul contDiffOn_const).mul
          (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
            ((E_col.periodic_flow.killing.smooth μ).mul (hg_ext.smooth μ ν)).mul
              (E_col.periodic_flow.killing.smooth ν)))
    have hU4_open : IsOpen U4_pos :=
      horb4_cd.continuousOn.isOpen_inter_preimage hUext_open isOpen_Ioi
    have hw4_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext x i.succ) U4_pos := by
      unfold weylConjugateOneForm4
      refine (((contDiffOn_sqrt_neg_det4 hg_ext).mono fun _ h => h.1).div
        (contDiffOn_const.mul (horb4_cd.mono fun _ h => h.1))
        fun x hx => ne_of_gt (by linarith [hx.2])).neg.mul ?_
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ContDiffOn.sum fun α _ => ContDiffOn.sum fun lam _ =>
          ((((contDiffOn_const.mul contDiffOn_const).mul
            ((E_col.periodic_flow.killing.smooth ν).mono fun _ h => h.1)).mul
            ((contDiffOn_inv_metric_entry4 hg_ext α lam).mono fun _ h => h.1)).mul
            ((contDiffOn_pderiv4_top lam hUext_open horb4_cd).mono fun _ h => h.1))
    exact hw4_cd.comp hsp0_cd.contDiffOn fun q hq =>
      ⟨(mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr
        (hWball_sub_ext (hWball'_sub_Wball hq.1)), hq.2⟩
  have hloc_all : ∀ q₀ ∈ W_ball', ∃ (V₀ : Set Vec3) (f₀ : Vec3 → Vec3),
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ V₀ ⊆ W_ball' ∧ ContDiffOn ℝ (⊤ : ℕ∞) f₀ V₀ ∧
      EqOn f₀ β_raw (V₀ ∩ U_dense) := by
    intro q₀ hq₀
    rcases hWball'_cover q₀ hq₀ with hnear | hq₀_Q
    · rcases hnear with hpole | hreg
      · rcases Set.mem_iUnion₂.mp hpole with ⟨w_pole, hw, hq₀_Vp⟩
        let V_p := Classical.choose (hex_pole_loc w_pole hw)
        let f_p := Classical.choose (Classical.choose_spec (hex_pole_loc w_pole hw))
        obtain ⟨hVp_open, _, _, hfp_cd, _, hfp_eq⟩ :=
          Classical.choose_spec (Classical.choose_spec (hex_pole_loc w_pole hw))
        refine ⟨V_p ∩ W_ball', f_p, hVp_open.inter hWball'_open, ⟨hq₀_Vp, hq₀⟩,
          Set.inter_subset_right, hfp_cd.mono Set.inter_subset_left, ?_⟩
        intro q ⟨⟨hq_Vp, _⟩, _, hW_pos⟩
        ext i; exact hfp_eq q hq_Vp hW_pos i
      · let V₀ := W_reg_hor ∩ W_ball'
        have hV₀_open : IsOpen V₀ := hWreg_open.inter hWball'_open
        let W_til₄ : Vec4 → ℝ := fun x => W_til₃ (spatialProj4 x)
        have hW_til₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_til₄ (stationaryCylinder4 W_hor) :=
          hW_til₃_cd.comp contDiff_spatialProj4.contDiffOn fun _ hx => hx
        let U4_reg : Set Vec4 := {x ∈ stationaryCylinder4 W_hor | 0 < W_til₄ x}
        have hg_Uhor : IsSmoothLorentzianMetric4 S₀.g (stationaryCylinder4 W_hor) :=
          ⟨isOpen_stationaryCylinder4 hWhor_open,
           fun a b => (hg_ext.smooth a b).mono (stationaryCylinder4_mono hWhor_sub_ext),
           fun x hx => hg_ext.lorentzian x (hWhor_sub_ext hx)⟩
        let f₀ : Vec3 → Vec3 := fun q i =>
          D_out.ε_z * (N_B q i +
            crossQuotientForm4 S₀.g stationaryVec4 E_col.Z_ext W_til₄ (spacetimePoint4 0 q) i.succ)
        have hf₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₀ V₀ := by
          rw [contDiffOn_pi]; intro i
          refine contDiffOn_const.mul
            (((coordCLM3 i).contDiff.comp_contDiffOn (hNB_cd.mono fun _ h => h.1.1)).add ?_)
          have hcq_cd : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun x => crossQuotientForm4 S₀.g stationaryVec4 E_col.Z_ext W_til₄ x i.succ) U4_reg := by
            unfold crossQuotientForm4
            refine (((contDiffOn_sqrt_neg_det4 hg_Uhor).mono fun _ h => h.1).div
              (contDiffOn_const.mul (hW_til₄_cd.mono fun _ h => h.1))
              fun x hx => ne_of_gt (by linarith [hx.2])).neg.mul ?_
            exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
              ContDiffOn.sum fun α _ => ContDiffOn.sum fun lam _ =>
                ((((contDiffOn_const.mul contDiffOn_const).mul
                  ((E_col.periodic_flow.killing.smooth ν).mono fun _ h => hWhor_sub_ext h.1)).mul
                  ((contDiffOn_inv_metric_entry4 hg_Uhor α lam).mono fun _ h => h.1)).mul
                  ((contDiffOn_pderiv4_top lam (isOpen_stationaryCylinder4 hWhor_open)
                    hW_til₄_cd).mono fun _ h => h.1))
          exact hcq_cd.comp hsp0_cd.contDiffOn fun q hq =>
            ⟨(mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq.1.1, by
              dsimp [W_til₄]; rw [spatialProj4_spacetimePoint4]; exact hq.1.2⟩
        refine ⟨V₀, f₀, hV₀_open, ⟨hreg, hq₀⟩, Set.inter_subset_right, hf₀_cd, ?_⟩
        intro q ⟨⟨hq_reg, _⟩, _, hW_pos⟩
        ext i; dsimp only [f₀, β_raw]
        rw [← hweyl_split q hq_reg.1 hW_pos i]
    · by_cases hAZ0 : A.Z (spacetimePoint4 0 q₀) = 0
      · obtain ⟨V₀, f₀, hV₀_open, hq₀_V₀, hV₀_sub, hf₀_cd, hf₀_eq, _⟩ :=
          hex_int_axis q₀ hq₀_Q hAZ0
        exact ⟨V₀, f₀, hV₀_open, hq₀_V₀, hV₀_sub, hf₀_cd, hf₀_eq⟩
      · have hx0_E : spacetimePoint4 0 q₀ ∈ S₀.exteriorDomain :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr hq₀_Q
        have hW_pos : 0 < W₃ q₀ := by
          dsimp only [W₃]
          have heq_orb :
              orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q₀) =
                orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q₀) := by
            unfold orbitAreaInvariant4 killingNorm4 quadForm4
            rw [E_col.agrees_Z_on_Q _ hx0_E]
          rw [heq_orb]
          exact ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hAZ0).2
        exact ⟨U_dense, β_raw, hU_dense_open, ⟨hq₀, hW_pos⟩, fun _ h => h.1, hβ_raw_cd_U,
          fun _ _ => rfl⟩
  -- 5. Closedness of `β_raw` on `U_dense` and global `C^∞` gluing + integration on `W_ball'`:
  have hclosed_U : ∀ q ∈ U_dense, ∀ i j : Fin 3,
      pderiv3 i (fun y => β_raw y j) q = pderiv3 j (fun y => β_raw y i) q := by
    intro q ⟨hq_W, hW_pos⟩ i j
    have hvacU : SatisfiesEinsteinVacuum4 S₀.g Uext :=
      ⟨hg_ext, fun x hx a b => S₀.vacuum.ricci_zero x (hUext_sub_Ω hx) a b⟩
    have hT_killU : IsKillingField4 stationaryVec4 S₀.g Uext :=
      ⟨fun μ => (S₀.stationary_killing.smooth μ).mono hUext_sub_Ω,
       fun x hx μ ν => S₀.stationary_killing.killing x (hUext_sub_Ω hx) μ ν⟩
    let x0 := spacetimePoint4 0 q
    have hx0 : x0 ∈ Uext :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr
        (hWball_sub_ext (hWball'_sub_Wball hq_W))
    have hcomm4 := pderiv4_weylConjugateOneForm4_comm_of_vacuum hvacU hT_killU
      E_col.periodic_flow E_col.circularity hx0 hW_pos i.succ j.succ
    -- Relate `pderiv3 i (fun y => β_raw y j) q` to `D_out.ε_z * pderiv4 i.succ ... x0`:
    have hp3_eq : ∀ (a b : Fin 3),
        pderiv3 a (fun y => β_raw y b) q =
          D_out.ε_z *
            pderiv4 a.succ (fun x => weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext x b.succ)
              x0 := by
      intro a b
      let U4_pos : Set Vec4 := {x ∈ Uext | 0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x}
      have horb4_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) Uext := by
        unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
        exact ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul
            (E_col.periodic_flow.killing.smooth ν)).pow 2).sub
          ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
            (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul contDiffOn_const).mul
            (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
              ((E_col.periodic_flow.killing.smooth μ).mul (hg_ext.smooth μ ν)).mul
                (E_col.periodic_flow.killing.smooth ν)))
      have hU4_open : IsOpen U4_pos :=
        horb4_cd.continuousOn.isOpen_inter_preimage hUext_open isOpen_Ioi
      have hw4_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext x b.succ) U4_pos := by
        unfold weylConjugateOneForm4
        refine (((contDiffOn_sqrt_neg_det4 hg_ext).mono fun _ h => h.1).div
          (contDiffOn_const.mul (horb4_cd.mono fun _ h => h.1))
          fun x hx => ne_of_gt (by linarith [hx.2])).neg.mul ?_
        exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ContDiffOn.sum fun α _ => ContDiffOn.sum fun lam _ =>
            ((((contDiffOn_const.mul contDiffOn_const).mul
              ((E_col.periodic_flow.killing.smooth ν).mono fun _ h => h.1)).mul
              ((contDiffOn_inv_metric_entry4 hg_ext α lam).mono fun _ h => h.1)).mul
              ((contDiffOn_pderiv4_top lam hUext_open horb4_cd).mono fun _ h => h.1))
      have hd4 : DifferentiableAt ℝ
          (fun x => weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext x b.succ) x0 :=
        ((hw4_cd.contDiffAt (hU4_open.mem_nhds ⟨hx0, hW_pos⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hsp_hd : HasDerivAt (fun t : ℝ => spacetimePoint4 0 (q + t • basisVec3 a))
          (basisVec4 a.succ) 0 := by
        refine hasDerivAt_vec4_of_coords fun μ => ?_
        cases μ using Fin.cases with
        | zero =>
            have h0 : basisVec4 a.succ 0 = 0 := by simp [basisVec4, (Fin.succ_ne_zero a).symm]
            rw [h0]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
        | succ k =>
            have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec3 a k)).const_add (q k)
            simpa [spacetimePoint4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
              basisVec3_apply, basisVec4_apply] using h1
      have hsp0_eq : spacetimePoint4 0 (q + (0 : ℝ) • basisVec3 a) = x0 := by simp [x0]
      have hd4_at : HasFDerivAt
          (fun x => weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext x b.succ)
          (fderiv ℝ (fun x => weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext x b.succ) x0)
          (spacetimePoint4 0 (q + (0 : ℝ) • basisVec3 a)) := by
        rw [hsp0_eq]; exact hd4.hasFDerivAt
      have hc1 := (hd4_at.comp_hasDerivAt 0 hsp_hd).const_mul D_out.ε_z
      have hd3 : DifferentiableAt ℝ (fun y => β_raw y b) q :=
        ((((coordCLM3 b).contDiff.comp_contDiffOn hβ_raw_cd_U).contDiffAt
          (hU_dense_open.mem_nhds ⟨hq_W, hW_pos⟩)).of_le (by simp)).differentiableAt one_ne_zero
      have h3_sh : HasDerivAt (fun t : ℝ => q + t • basisVec3 a) (basisVec3 a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 a)).const_add q
      have hd3_at : HasFDerivAt (fun y => β_raw y b)
          (fderiv ℝ (fun y => β_raw y b) q) (q + (0 : ℝ) • basisVec3 a) := by
        simp only [zero_smul, add_zero]; exact hd3.hasFDerivAt
      have hc2 := hd3_at.comp_hasDerivAt 0 h3_sh
      exact hc2.unique hc1
    rw [hp3_eq i j, hp3_eq j i, hcomm4]
  obtain ⟨β_Weyl, hβ_cd, hβ_eq_U, hβ_closed⟩ :=
    exists_smooth_extension_from_open_dense3 hWball'_open hU_dense_open
      (fun _ h => h.1) hU_dense_all β_raw hloc_all hclosed_U
  -- Integrate `β_Weyl` on `W_ball' = S₀.Ψ₃ '' exteriorBall3 r_ball'`:
  let om3 : Vec3 → Vec3 →L[ℝ] ℝ := vecOneFormCLM3 β_Weyl
  have hβ_comp_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => β_Weyl q i) W_ball' :=
    contDiffOn_pi.mp hβ_cd
  have hω₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) om3 W_ball' := contDiffOn_vecOneFormCLM3 hβ_comp_cd
  have hω₃_symm : ∀ q ∈ W_ball', ∀ u v : Vec3, fderiv ℝ om3 q u v = fderiv ℝ om3 q v u :=
    fun _ hq u v => fderiv_vecOneFormCLM3_symm hWball'_open hβ_comp_cd hβ_closed hq u v
  have hΨ_cd_ball' : ContDiffOn ℝ (⊤ : ℕ∞) S₀.Ψ₃ (exteriorBall3 r_ball') :=
    S₀.contDiffOn_Ψ₃.mono hball'_sub_rin
  have hΨ_maps_ball' : MapsTo S₀.Ψ₃ (exteriorBall3 r_ball') W_ball' := Set.mapsTo_image _ _
  have hΨ_inv_cd_ball' : ContDiffOn ℝ (⊤ : ℕ∞) S₀.Ψ₃_inv W_ball' :=
    S₀.contDiffOn_Ψ₃_inv.mono (hWball'_sub_Wball.trans E_col.W_ball_sub_Ω₃)
  have hΨ_inv_maps_ball' : MapsTo S₀.Ψ₃_inv W_ball' (exteriorBall3 r_ball') := by
    intro q hq; rw [hWball'_pre] at hq; exact hq.2
  have hΨ_right_ball' : ∀ q ∈ W_ball', S₀.Ψ₃ (S₀.Ψ₃_inv q) = q :=
    fun q hq => S₀.Ψ₃_right_inv q (E_col.W_ball_sub_Ω₃ (hWball'_sub_Wball hq))
  let β_pull : Vec3 → Vec3 →L[ℝ] ℝ := pullbackOneForm3 S₀.Ψ₃ om3
  have hβ_pull_cd : ContDiffOn ℝ (⊤ : ℕ∞) β_pull (exteriorBall3 r_ball') :=
    contDiffOn_pullbackOneForm3 (isOpen_exteriorBall3 r_ball') hWball'_open
      hΨ_maps_ball' hΨ_cd_ball' hω₃_cd
  have hβ_pull_symm : ∀ u ∈ exteriorBall3 r_ball', ∀ x y : Vec3,
      fderiv ℝ β_pull u x y = fderiv ℝ β_pull u y x :=
    fun _ hu x y =>
      fderiv_pullbackOneForm3_symm (isOpen_exteriorBall3 r_ball') hWball'_open
        hΨ_maps_ball' hΨ_cd_ball' hω₃_cd hω₃_symm hu x y
  obtain ⟨Φ_pot, -, hΦ_pot_hd⟩ :=
    exists_smooth_potential_on_exteriorBall3 hr_pos hβ_pull_cd hβ_pull_symm
  obtain ⟨hz_raw_cd, hz_raw_hd⟩ :=
    pushforward_primitive_of_pullbackOneForm3 (isOpen_exteriorBall3 r_ball') hWball'_open
      hΨ_cd_ball' hΨ_inv_cd_ball' hΨ_inv_maps_ball' hΨ_right_ball' hω₃_cd hΦ_pot_hd
  let z_raw : Vec3 → ℝ := fun q => Φ_pot (S₀.Ψ₃_inv q)
  have hz_raw_p3 : ∀ q ∈ W_ball', ∀ i : Fin 3, pderiv3 i z_raw q = β_Weyl q i := by
    intro q hq i
    unfold pderiv3
    rw [(hz_raw_hd q hq).fderiv]
    exact vecOneFormCLM3_basisVec3 β_Weyl q i
  -- `S¹`-invariance of `z_raw` along `exteriorSpatialFlow3 S A` on `S₀.Q`:
  have hz_raw_inv_Q : ∀ θ : ℝ, ∀ q ∈ S₀.Q, z_raw (exteriorSpatialFlow3 S A θ q) = z_raw q := by
    intro θ q hq
    let z₄ : Vec4 → ℝ := fun x => z_raw (spatialProj4 x)
    have hz₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) z₄ S₀.exteriorDomain :=
      (hz_raw_cd.mono hQ_sub_Wball').comp contDiff_spatialProj4.contDiffOn fun _ hx => hx
    let x0 := spacetimePoint4 0 q
    have hx0_E : x0 ∈ S₀.exteriorDomain := (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
    let φ_orb : ℝ → ℝ := fun β => z₄ (A.Φ β x0)
    have hφ_hd : ∀ β : ℝ, HasDerivAt φ_orb 0 β := by
      intro β
      let y_β := A.Φ β x0
      have hy_E : y_β ∈ S₀.exteriorDomain := A.periodic_flow.flow_maps β x0 hx0_E
      have hy_W : spatialProj4 y_β ∈ W_ball' := hQ_sub_Wball' hy_E
      have hfl_hd : HasDerivAt (fun τ : ℝ => A.Φ τ x0) (A.Z y_β) β :=
        hasDerivAt_vec4_of_coords fun μ =>
          A.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
            (isOpen_stationaryCylinder4 S₀.isOpen_Q) hx0_E β μ
      have hz₄_d : DifferentiableAt ℝ z₄ y_β :=
        ((hz₄_cd.contDiffAt ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds hy_E)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hc := hz₄_d.hasFDerivAt.comp_hasDerivAt β hfl_hd
      refine hc.congr_deriv ?_
      by_cases hAZ0 : A.Z y_β = 0
      · rw [hAZ0, map_zero]
      · have hZ_ext_eq : E_col.Z_ext y_β = A.Z y_β := E_col.agrees_Z_on_Q y_β hy_E
        have hZ_slice : E_col.Z_ext (spacetimePoint4 0 (spatialProj4 y_β)) = A.Z y_β := by
          rw [← hZ_ext_eq]
          have hy_ext : y_β ∈ Uext := by
            show spatialProj4 y_β ∈ E_col.W_ext
            rw [E_col.W_ext_eq]; exact Or.inr hy_E
          have hy0_ext : spacetimePoint4 0 (spatialProj4 y_β) ∈ Uext :=
            (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hy_ext
          ext μ
          rw [← E_col.periodic_flow.flow_generator _ hy_ext μ,
              ← E_col.periodic_flow.flow_generator _ hy0_ext μ]
          have hfl : (fun α : ℝ => E_col.Φ_ext α y_β μ) =
              fun α : ℝ => E_col.Φ_ext α (spacetimePoint4 0 (spatialProj4 y_β)) μ +
                ((y_β 0) • basisVec4 0 : Vec4) μ := by
            ext α
            have hst : y_β = stationaryFlow4 (y_β 0) (spacetimePoint4 0 (spatialProj4 y_β)) := by
              ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
            conv_lhs => rw [hst]
            rw [E_col.periodic_flow.flow_stationary α (y_β 0) _ hy0_ext,
                stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        have hW_pos : 0 < W₃ (spatialProj4 y_β) := by
          dsimp only [W₃]
          have hy0_E : spacetimePoint4 0 (spatialProj4 y_β) ∈ S₀.exteriorDomain :=
            (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hy_E
          have heq_orb :
              orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g
                (spacetimePoint4 0 (spatialProj4 y_β)) =
              orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
                (spacetimePoint4 0 (spatialProj4 y_β)) := by
            unfold orbitAreaInvariant4 killingNorm4 quadForm4
            rw [E_col.agrees_Z_on_Q _ hy0_E]
          rw [heq_orb]
          have hAZ_slice : A.Z (spacetimePoint4 0 (spatialProj4 y_β)) ≠ 0 := by
            rw [← E_col.agrees_Z_on_Q _ hy0_E, hZ_slice]; exact hAZ0
          exact ((A.spacelike_and_orbit_area_pos_off_axis _ hy0_E).2.2 hAZ_slice).2
        have hproj_clm : HasFDerivAt spatialProj4
            (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) y_β := by
          rw [hasFDerivAt_pi]; intro j; exact (coordCLM4 j.succ).hasFDerivAt
        have hcomp := (hz_raw_hd (spatialProj4 y_β) hy_W).comp y_β hproj_clm
        change HasFDerivAt z₄ _ _ at hcomp
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
        have hv_eq : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (A.Z y_β) =
            fun j : Fin 3 => A.Z y_β j.succ := rfl
        rw [hv_eq]
        dsimp only [om3]
        rw [vecOneFormCLM3_apply]
        have hβ_eq : β_Weyl (spatialProj4 y_β) = β_raw (spatialProj4 y_β) :=
          hβ_eq_U ⟨hy_W, hW_pos⟩
        rw [hβ_eq]
        dsimp only [β_raw]
        rw [← hZ_slice]
        -- `∑_σ Z^σ * weylConjugateOneForm4 g T Z · σ = 0` by `leviCivita4` antisymmetry in `(ν, σ)`:
        let q_β := spatialProj4 y_β
        let p_β := spacetimePoint4 0 q_β
        have h0_comp : weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext p_β 0 = 0 :=
          crossQuotientForm4_stationary_zero_comp S₀.g E_col.Z_ext _ p_β
        have hsum4 :
            (∑ i : Fin 3, E_col.Z_ext p_β i.succ *
              (D_out.ε_z *
                weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext p_β i.succ)) =
            D_out.ε_z * ∑ σ : Fin 4,
              E_col.Z_ext p_β σ *
                weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext p_β σ := by
          rw [Fin.sum_univ_four, Fin.sum_univ_three, h0_comp, mul_zero, zero_add]
          have h1 : (0 : Fin 3).succ = 1 := rfl
          have h2 : (1 : Fin 3).succ = 2 := rfl
          have h3 : (2 : Fin 3).succ = 3 := rfl
          rw [h1, h2, h3]; ring
        rw [hsum4]
        suffices hself0 :
            (∑ σ : Fin 4,
              E_col.Z_ext p_β σ *
                weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext p_β σ) = 0 by
          rw [hself0, mul_zero]
        unfold weylConjugateOneForm4
        let pref := -(Real.sqrt (-(S₀.g p_β).det) /
          (2 * orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g p_β))
        let C_α : Fin 4 → ℝ := fun α =>
          ∑ lam : Fin 4, (S₀.g p_β)⁻¹ α lam *
            pderiv4 lam (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) p_β
        have hrew_C :
            (∑ σ : Fin 4, E_col.Z_ext p_β σ *
              (pref * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
                leviCivita4 μ ν α σ * stationaryVec4 p_β μ * E_col.Z_ext p_β ν *
                  (S₀.g p_β)⁻¹ α lam *
                  pderiv4 lam (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) p_β)) =
            pref * ∑ σ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
              leviCivita4 0 ν α σ * E_col.Z_ext p_β ν * E_col.Z_ext p_β σ * C_α α := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hμ0 :
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
                leviCivita4 μ ν α σ * stationaryVec4 p_β μ * E_col.Z_ext p_β ν *
                  (S₀.g p_β)⁻¹ α lam *
                  pderiv4 lam (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) p_β) =
              ∑ ν : Fin 4, ∑ α : Fin 4,
                leviCivita4 0 ν α σ * E_col.Z_ext p_β ν * C_α α := by
            rw [Fin.sum_univ_four]
            simp only [stationaryVec4, basisVec4, Fin.isValue, Fin.reduceEq, ↓reduceIte,
              mul_one, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => ?_
            dsimp only [C_α]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hμ0]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew_C, leviCivita4_self_contract_zero (E_col.Z_ext p_β) C_α, mul_zero]
    have hconst := is_const_of_deriv_eq_zero
      (fun β => (hφ_hd β).differentiableAt) (fun β => (hφ_hd β).deriv) θ 0
    dsimp only [φ_orb, z₄] at hconst
    rw [A.periodic_flow.flow_zero x0 hx0_E, spatialProj4_spacetimePoint4] at hconst
    exact hconst
  -- Interior symmetry-axis nonvanishing `fderiv ℝ z_raw q₀ ≠ 0`:
  have hz_raw_axis_ne : ∀ q₀ ∈ S₀.Q, A.Z (spacetimePoint4 0 q₀) = 0 → fderiv ℝ z_raw q₀ ≠ 0 := by
    intro q₀ hq₀_Q hAZ0
    obtain ⟨V₀, f₀, hV₀_open, hq₀_V₀, hV₀_sub, hf₀_cd, hf₀_eq, ⟨v_ax, hv_ne⟩⟩ :=
      hex_int_axis q₀ hq₀_Q hAZ0
    have hβ_eq_f₀ : β_Weyl q₀ = f₀ q₀ := by
      by_contra hne
      have hpos : 0 < dist (β_Weyl q₀) (f₀ q₀) := dist_pos.mpr hne
      have hcont_d : ContinuousOn (fun y => dist (β_Weyl y) (f₀ y)) V₀ :=
        continuous_dist.comp_continuousOn ((hβ_cd.continuousOn.mono hV₀_sub).prodMk hf₀_cd.continuousOn)
      obtain ⟨ε, hε_pos, hε_ball⟩ :=
        Metric.continuousWithinAt_iff.mp (hcont_d q₀ hq₀_V₀) _ hpos
      have hq₀_cl : q₀ ∈ closure (V₀ ∩ U_dense) :=
        hV₀_open.inter_closure ⟨hq₀_V₀, hU_dense_all (hV₀_sub hq₀_V₀)⟩
      obtain ⟨y, ⟨hy_V₀, hy_U⟩, hy_dist⟩ := Metric.mem_closure_iff.mp hq₀_cl ε hε_pos
      have heq_y : β_Weyl y = f₀ y := (hβ_eq_U hy_U).trans (hf₀_eq ⟨hy_V₀, hy_U⟩).symm
      have hlt := hε_ball hy_V₀ (by rwa [dist_comm])
      rw [Real.dist_eq, heq_y, dist_self, zero_sub, abs_neg, abs_of_pos hpos] at hlt
      exact lt_irrefl _ hlt
    intro hfd0
    have happ : fderiv ℝ z_raw q₀ v_ax = 0 := by rw [hfd0]; simp
    rw [(hz_raw_hd q₀ (hQ_sub_Wball' hq₀_Q)).fderiv] at happ
    dsimp only [om3] at happ
    rw [vecOneFormCLM3_apply, hβ_eq_f₀] at happ
    have hcomm : (∑ i : Fin 3, f₀ q₀ i * v_ax i) = ∑ i : Fin 3, v_ax i * f₀ q₀ i :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hcomm] at happ
    exact hv_ne happ
  exact ⟨r_ball', W_ball', β_Weyl, z_raw,
    hr_gt_E, hr_gt_34, hr_lt_one, rfl, hWball'_pre, hWball'_open, hWball'_sub_Wball,
    hQ_sub_Wball', hH_sub_Wball', hβ_cd,
    fun q hq hW i => congr_fun (hβ_eq_U ⟨hq, hW⟩) i,
    hz_raw_cd, hz_raw_hd, hz_raw_p3, hz_raw_inv_Q, hz_raw_axis_ne⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
