module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylConjugateHorizonAxis4

/-!
# Weyl Conjugate Horizon Calibration, Outward Null Jet, & Two-Component Axis Split

Completes Milestone 3 (Stage IIa calibration) of `SmoothExtremalKerrUniqueness`:

1. **1D `s → 0⁺` Jet Division & Inverse-Matrix Differentiation Helpers**:
   Establishes `tendsto_div_nhdsGT_zero`, `tendsto_div_sq_nhdsGT_zero`,
   `second_deriv_sq_vanish_zero`, and `deriv_inv_matrix4_entry_zero` for clean 1D jet extraction
   along corotating transverse horizon rays `s ↦ ![0, s, u₀, 0]`.
2. **Corotating Gaussian Horizon Jets (`corot_horizon_weyl_jets4`)**:
   Pulls back `weylConjugateOneForm4` into the corotating Gaussian chart `Φ_corot` around any
   regular horizon point `w ∈ S₀.regSphere3` and proves:
   - Meridional tangential vanishing `HasDerivAt (fun u => z_raw (S₀.Ψ₃ (σ_u u))) 0 u₀` (`O(s³)/s² → 0`),
   - Exact outward null radial derivative
     `fderiv ℝ z_raw (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w)) = 2 * y_W w / (1 + y_W w ^ 2)`
     with `σ_pole := D_out.ε_z * G_tw.σ_J * S₀.ε_K` and `y_W w := σ_pole * G_tw.y_S w`.
3. **Global Horizon Normalization (`z_Weyl|_{∂Q} ≡ 0`) & Two-Component Axis Calibration**:
   Shifts `z_Weyl q := z_raw q - c_H` so `z_Weyl|_{∂Q} ≡ 0`, extends the outward null radial jet to
   all `w ∈ unitSphere3` (including both `κ = 0` poles), proves `fderiv ℝ z_Weyl q ≠ 0` at every
   axis/pole point in `S₀.Q ∪ ∂Q`, and decomposes `{q ∈ S₀.Q | A.Z (0, q) = 0} = Γ_+ ⊔ Γ_-` with
   `0 < z_Weyl` and `G_tw.u₃ ≡ +4 M a_W` on `Γ_+`, `z_Weyl < 0` and `G_tw.u₃ ≡ -4 M a_W` on `Γ_-`,
   and global bijectivity `BijOn z_Weyl Γ_+ (Ioi 0)` and `BijOn z_Weyl Γ_- (Iio 0)`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4

/-! ### 1. 1D `s → 0⁺` division limits, second-derivative helpers, & matrix inverse derivative -/

/-- First-order `s → 0⁺` ratio limit: if `ψ 0 = 0` and `HasDerivAt ψ L 0`, then
`ψ s / s → L` along `nhdsWithin 0 (Ioi 0)`. -/
lemma tendsto_div_nhdsGT_zero
    {ψ : ℝ → ℝ} {L : ℝ} (hψ0 : ψ 0 = 0) (hd : HasDerivAt ψ L 0) :
    Tendsto (fun s : ℝ => ψ s / s) (nhdsWithin 0 (Ioi 0)) (nhds L) := by
  have hsl : Tendsto (slope ψ 0) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hmono : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
    nhdsWithin_mono 0 fun s hs => ne_of_gt hs
  refine (hsl.mono_left hmono).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [slope_def_field, hψ0, div_eq_inv_mul, mul_comm]

/-- Local `C²` neighborhood extraction at `0` from `ContDiffAt ℝ 2 f 0`. -/
private lemma exists_ball_contDiffOn_two_at
    {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 2 f x₀) :
    ∃ δ > 0, ContDiffOn ℝ 2 f (Metric.ball x₀ δ) := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
  exact ⟨δ, hδ_pos, hU_cd.mono hball⟩

/-- Second-order `s → 0⁺` ratio limit via Cauchy's Mean Value Theorem: if `φ` is `C²` at `0`
with `φ 0 = 0` and `deriv φ 0 = 0`, then `φ s / s ^ 2 → (1 / 2) * deriv (deriv φ) 0` along
`nhdsWithin 0 (Ioi 0)`. -/
lemma tendsto_div_sq_nhdsGT_zero
    {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = 0) (hdφ0 : deriv φ 0 = 0) :
    Tendsto (fun s : ℝ => φ s / s ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / 2 : ℝ) * deriv (deriv φ) 0)) := by
  obtain ⟨δ, hδ_pos, hφ_cd⟩ := exists_ball_contDiffOn_two_at hφ
  have hball_open : IsOpen (Metric.ball (0 : ℝ) δ) := Metric.isOpen_ball
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ_pos
  have hd_φ : ∀ t ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ φ t := fun t ht =>
    ((hφ_cd.contDiffAt (hball_open.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
  have hd2_φ : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 := by
    have hca := hφ_cd.contDiffAt (hball_open.mem_nhds h0_ball)
    have heq_d : deriv φ = fun s => fderiv ℝ φ s 1 := by ext s; rfl
    have hd_d : DifferentiableAt ℝ (deriv φ) 0 := by
      rw [heq_d]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    exact hd_d.hasDerivAt
  have hsl1 := tendsto_div_nhdsGT_zero hdφ0 hd2_φ
  rw [Metric.tendsto_nhds] at hsl1 ⊢
  intro ε hε
  have hε2 : 0 < 2 * ε := by positivity
  have hev1 := hsl1 (2 * ε) hε2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1 ⊢
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev1
  refine ⟨min δ r₁, lt_min hδ_pos hr₁_pos, fun s hs_lt hs_pos => ?_⟩
  have hs_pos' : 0 < s := hs_pos
  have hs_δ : s < δ := by
    have h1 : |s| < min δ r₁ := by simpa [Real.dist_eq] using hs_lt
    exact lt_of_lt_of_le ((abs_of_pos hs_pos') ▸ h1) (min_le_left _ _)
  have hs_r₁ : s < r₁ := by
    have h1 : |s| < min δ r₁ := by simpa [Real.dist_eq] using hs_lt
    exact lt_of_lt_of_le ((abs_of_pos hs_pos') ▸ h1) (min_le_right _ _)
  have hsub_ball : Icc (0 : ℝ) s ⊆ Metric.ball (0 : ℝ) δ := by
    intro t ⟨ht0, hts⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    exact lt_of_le_of_lt hts hs_δ
  have hsq_hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := fun t => by
    simpa [sq] using ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).congr_deriv (by dsimp; ring)
  obtain ⟨c, ⟨hc_pos, hc_lt_s⟩, hcmvt⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope φ (fun t => deriv φ t) hs_pos'
      (fun t ht => (hd_φ t (hsub_ball ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd_φ t (hsub_ball ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).hasDerivAt)
      (fun r : ℝ => r ^ 2) (fun t => 2 * t)
      (continuous_pow 2).continuousOn
      (fun t _ => hsq_hd t)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos'
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hratio : φ s / s ^ 2 = (1 / 2 : ℝ) * (deriv φ c / c) := by
    have h1 : φ s * (2 * c) = s ^ 2 * deriv φ c := by
      simpa [hφ0] using hcmvt.symm
    field_simp [hs_ne, hc_ne]
    linarith
  have hc_dist : dist c 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]
    exact lt_trans hc_lt_s hs_r₁
  have hc_est : |deriv φ c / c - deriv (deriv φ) 0| < 2 * ε := by
    simpa [Real.dist_eq] using hr₁ hc_dist hc_pos
  rw [hratio, Real.dist_eq]
  have hrew : |(1 / 2 : ℝ) * (deriv φ c / c) - (1 / 2 : ℝ) * deriv (deriv φ) 0| =
      (1 / 2 : ℝ) * |deriv φ c / c - deriv (deriv φ) 0| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [hrew]; linarith

/-- Second derivative at `0` of `s ↦ (g s) ^ 2` when `g` is `C²` at `0` and `g 0 = 0`:
`deriv (deriv (fun s => (g s) ^ 2)) 0 = 2 * (deriv g 0) ^ 2`. -/
lemma second_deriv_sq_vanish_zero
    {f g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0)
    (hev : f =ᶠ[nhds (0 : ℝ)] fun s : ℝ => (g s) ^ 2) :
    deriv (deriv f) 0 = 2 * (deriv g 0) ^ 2 := by
  obtain ⟨r, hr_pos, hr_eq⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨rg, hrg_pos, hg_on⟩ := exists_ball_contDiffOn_two_at hg
  let δ := min r rg
  have hδ_pos : 0 < δ := lt_min hr_pos hrg_pos
  have hball_open : IsOpen (Metric.ball (0 : ℝ) δ) := Metric.isOpen_ball
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ_pos
  have hg_cd : ContDiffOn ℝ 2 g (Metric.ball 0 δ) :=
    hg_on.mono fun t ht => Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
  have hdg : ∀ t ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ g t := fun t ht =>
    ((hg_cd.contDiffAt (hball_open.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
  have hev_ball : f =ᶠ[nhds (0 : ℝ)] fun s : ℝ => (g s) ^ 2 := by
    filter_upwards [hball_open.mem_nhds h0_ball] with t ht
    exact hr_eq (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
  have hev_d1 : deriv f =ᶠ[nhds (0 : ℝ)] fun t : ℝ => 2 * g t * deriv g t := by
    refine hev_ball.deriv.trans ?_
    filter_upwards [hball_open.mem_nhds h0_ball] with t ht
    have h1 : HasDerivAt (fun s : ℝ => (g s) ^ 2) (2 * g t * deriv g t) t := by
      simpa [sq] using ((hdg t ht).hasDerivAt.fun_mul (hdg t ht).hasDerivAt).congr_deriv (by ring)
    exact h1.deriv
  rw [hev_d1.deriv_eq]
  have hdg'_0 : DifferentiableAt ℝ (deriv g) 0 := by
    have hca := hg_cd.contDiffAt (hball_open.mem_nhds h0_ball)
    have heq_d : deriv g = fun s => fderiv ℝ g s 1 := by ext s; rfl
    rw [heq_d]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hd_prod := (((hdg 0 h0_ball).hasDerivAt.const_mul 2).fun_mul hdg'_0.hasDerivAt)
  rw [hd_prod.deriv, hg0]; ring

/-- Second derivative at `0` of `s ↦ a s * b s` when `a 0 = 0` and `deriv a 0 = 0`:
`deriv (deriv f) 0 = deriv (deriv a) 0 * b 0`. -/
lemma second_deriv_mul_double_zero_left
    {f a b : ℝ → ℝ} (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0)
    (ha0 : a 0 = 0) (hda0 : deriv a 0 = 0)
    (hev : f =ᶠ[nhds (0 : ℝ)] fun s : ℝ => a s * b s) :
    deriv (deriv f) 0 = deriv (deriv a) 0 * b 0 := by
  let f₁ : ℝ → ℝ := fun s => a s * b 0
  let f₂ : ℝ → ℝ := fun s => a s * (b s - b 0)
  have hev_sum : f =ᶠ[nhds (0 : ℝ)] fun s : ℝ => f₁ s + f₂ s :=
    hev.trans (Eventually.of_forall fun s => by dsimp [f₁, f₂]; ring)
  have hd2_f₂ : deriv (deriv f₂) 0 = 0 :=
    second_deriv_mul_vanish_zero ha (hb.sub contDiffAt_const) ha0 hda0 (sub_self _)
      EventuallyEq.rfl
  have hd2_f₁ : deriv (deriv f₁) 0 = deriv (deriv a) 0 * b 0 := by
    have heq1 : deriv (fun s => a s * b 0) = fun s => deriv a s * b 0 := by
      ext s; exact deriv_mul_const_field (b 0)
    dsimp only [f₁]
    rw [heq1, deriv_mul_const_field (b 0)]
  obtain ⟨ra, hra_pos, ha_on⟩ := exists_ball_contDiffOn_two_at ha
  obtain ⟨rb, hrb_pos, hb_on⟩ := exists_ball_contDiffOn_two_at hb
  let δ := min ra rb
  have hδ_pos : 0 < δ := lt_min hra_pos hrb_pos
  have hball_open : IsOpen (Metric.ball (0 : ℝ) δ) := Metric.isOpen_ball
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ_pos
  have hf₁_cd : ContDiffOn ℝ 2 f₁ (Metric.ball 0 δ) :=
    (ha_on.mono fun t ht => Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))).mul contDiffOn_const
  have hf₂_cd : ContDiffOn ℝ 2 f₂ (Metric.ball 0 δ) :=
    (ha_on.mono fun t ht => Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))).mul
      ((hb_on.mono fun t ht => Metric.mem_ball.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))).sub contDiffOn_const)
  have hev_d1 : deriv f =ᶠ[nhds (0 : ℝ)] fun t : ℝ => deriv f₁ t + deriv f₂ t := by
    refine hev_sum.deriv.trans ?_
    filter_upwards [hball_open.mem_nhds h0_ball] with t ht
    have hd1 : DifferentiableAt ℝ f₁ t :=
      ((hf₁_cd.contDiffAt (hball_open.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ f₂ t :=
      ((hf₂_cd.contDiffAt (hball_open.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
    exact (hd1.hasDerivAt.fun_add hd2.hasDerivAt).deriv
  have hdf₁_0 : DifferentiableAt ℝ (deriv f₁) 0 := by
    have hca := hf₁_cd.contDiffAt (hball_open.mem_nhds h0_ball)
    have heq_d : deriv f₁ = fun s => fderiv ℝ f₁ s 1 := by ext s; rfl
    rw [heq_d]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hdf₂_0 : DifferentiableAt ℝ (deriv f₂) 0 := by
    have hca := hf₂_cd.contDiffAt (hball_open.mem_nhds h0_ball)
    have heq_d : deriv f₂ = fun s => fderiv ℝ f₂ s 1 := by ext s; rfl
    rw [heq_d]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  rw [hev_d1.deriv_eq, (hdf₁_0.hasDerivAt.fun_add hdf₂_0.hasDerivAt).deriv, hd2_f₁, hd2_f₂,
      add_zero]

/-- First derivative at `s = 0` of a `4 × 4` inverse matrix entry `(M s)⁻¹ a b` along a smooth
matrix curve `M : ℝ → Matrix (Fin 4) (Fin 4) ℝ` invertible at `0`:
`HasDerivAt (fun s => (M s)⁻¹ a b) (-((M 0)⁻¹ * M' * (M 0)⁻¹) a b) 0`. -/
lemma hasDerivAt_inv_matrix4_entry_zero
    {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {M' : Matrix (Fin 4) (Fin 4) ℝ}
    (hM_cd : ∀ p q : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun s => M s p q) 0)
    (hM_hd : ∀ p q : Fin 4, HasDerivAt (fun s => M s p q) (M' p q) 0)
    (hdet0 : IsUnit (M 0).det)
    (a b : Fin 4) :
    HasDerivAt (fun s : ℝ => (M s)⁻¹ a b)
      (- ∑ p : Fin 4, ∑ q : Fin 4, (M 0)⁻¹ a p * M' p q * (M 0)⁻¹ q b) 0 := by
  -- Extract an open ball around `0` where `M` is `C²` and `IsUnit (M s).det`:
  have hex_ball : ∀ p q : Fin 4, ∃ r > 0, ContDiffOn ℝ 2 (fun s => M s p q) (Metric.ball 0 r) :=
    fun p q => exists_ball_contDiffOn_two_at ((hM_cd p q).of_le (by simp))
  choose r_pq hr_pq_pos hM_pq_cd using hex_ball
  let r₀ : ℝ := Finset.inf' (Finset.univ ×ˢ Finset.univ : Finset (Fin 4 × Fin 4))
    ⟨(0, 0), by simp⟩ (fun pq => r_pq pq.1 pq.2)
  have hr₀_pos : 0 < r₀ :=
    (Finset.lt_inf'_iff _).mpr fun pq _ => hr_pq_pos pq.1 pq.2
  have hM_cd_r₀ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun s => M s p q) (Metric.ball 0 r₀) :=
    fun p q => (hM_pq_cd p q).mono fun s hs => Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp hs)
        (Finset.inf'_le (f := fun pq : Fin 4 × Fin 4 => r_pq pq.1 pq.2)
          (by simp : (p, q) ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 4 × Fin 4)))))
  have hdet_cd : ContDiffOn ℝ 2 (fun s : ℝ => (M s).det) (Metric.ball 0 r₀) := by
    have hfn : (fun s : ℝ => (M s).det) = fun s =>
        ∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (((M s (σ 0) 0 * M s (σ 1) 1) * M s (σ 2) 2) * M s (σ 3) 3) := by
      ext s; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
        simp [hσ, Fin.prod_univ_four, mul_assoc]
    rw [hfn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul
        ((((hM_cd_r₀ (σ 0) 0).mul (hM_cd_r₀ (σ 1) 1)).mul (hM_cd_r₀ (σ 2) 2)).mul
          (hM_cd_r₀ (σ 3) 3))
  let U_inv : Set ℝ := Metric.ball (0 : ℝ) r₀ ∩ (fun s => (M s).det) ⁻¹' {(0 : ℝ)}ᶜ
  have hU_inv_open : IsOpen U_inv :=
    hdet_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have h0_Uinv : (0 : ℝ) ∈ U_inv := ⟨Metric.mem_ball_self hr₀_pos, hdet0.ne_zero⟩
  have hinv_d0 : ∀ k j : Fin 4, DifferentiableAt ℝ (fun s : ℝ => (M s)⁻¹ k j) 0 := by
    intro k j
    have hfn : ∀ s ∈ U_inv, (M s)⁻¹ k j = ((M s).det)⁻¹ * (M s).adjugate k j := fun s hs => by
      rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']
    have hadj_cd : ContDiffOn ℝ 2 (fun s : ℝ => (M s).adjugate k j) (Metric.ball 0 r₀) := by
      have hadj_eq : (fun s : ℝ => (M s).adjugate k j) = fun s =>
          ∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (((Matrix.updateRow (M s) j (Pi.single k 1) (σ 0) 0 *
                 Matrix.updateRow (M s) j (Pi.single k 1) (σ 1) 1) *
                 Matrix.updateRow (M s) j (Pi.single k 1) (σ 2) 2) *
                 Matrix.updateRow (M s) j (Pi.single k 1) (σ 3) 3) := by
        ext s; rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
          simp [hσ, Fin.prod_univ_four, mul_assoc]
      have hupd_cd : ∀ p q : Fin 4,
          ContDiffOn ℝ 2
            (fun s : ℝ => Matrix.updateRow (M s) j (Pi.single k 1) p q) (Metric.ball 0 r₀) := by
        intro p q; by_cases hpj : p = j
        · subst hpj; simp only [Matrix.updateRow_self]; exact contDiffOn_const
        · simp only [Matrix.updateRow_ne hpj]; exact hM_cd_r₀ p q
      rw [hadj_eq]
      exact ContDiffOn.sum fun σ _ =>
        contDiffOn_const.mul
          ((((hupd_cd (σ 0) 0).mul (hupd_cd (σ 1) 1)).mul (hupd_cd (σ 2) 2)).mul
            (hupd_cd (σ 3) 3))
    have hinv_cd : ContDiffOn ℝ 2 (fun s : ℝ => (M s)⁻¹ k j) U_inv :=
      (((hdet_cd.mono Set.inter_subset_left).inv fun _ hs => hs.2).mul
        (hadj_cd.mono Set.inter_subset_left)).congr fun s hs => hfn s hs
    exact ((hinv_cd.contDiffAt (hU_inv_open.mem_nhds h0_Uinv)).of_le
      one_le_two).differentiableAt one_ne_zero
  -- Differentiate `(M s * (M s)⁻¹) q b = δ_{qb}` at `s = 0` and left-multiply by `(M 0)⁻¹ a q`:
  have hprod_deriv : ∀ q : Fin 4,
      (∑ r : Fin 4, M' q r * (M 0)⁻¹ r b +
       ∑ r : Fin 4, M 0 q r * deriv (fun s => (M s)⁻¹ r b) 0) = 0 := by
    intro q
    have hev : (fun s : ℝ => ∑ r : Fin 4, M s q r * (M s)⁻¹ r b) =ᶠ[nhds 0]
        fun _ : ℝ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) q b) := by
      filter_upwards [hU_inv_open.mem_nhds h0_Uinv] with s hs
      have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (M s)
        (isUnit_iff_ne_zero.mpr hs.2)) q) b
      simpa [Matrix.mul_apply] using hm
    have hd_sum : HasDerivAt (fun s : ℝ => ∑ r : Fin 4, M s q r * (M s)⁻¹ r b)
        (∑ r : Fin 4, (M' q r * (M 0)⁻¹ r b + M 0 q r * deriv (fun s => (M s)⁻¹ r b) 0)) 0 :=
      HasDerivAt.fun_sum fun r _ => (hM_hd q r).fun_mul (hinv_d0 r b).hasDerivAt
    have h0 := (hd_sum.congr_of_eventuallyEq hev.symm).unique
      (hasDerivAt_const 0 ((1 : Matrix (Fin 4) (Fin 4) ℝ) q b))
    rw [← Finset.sum_add_distrib]; exact h0
  have hsolve :
      deriv (fun s => (M s)⁻¹ a b) 0 =
        - ∑ p : Fin 4, ∑ q : Fin 4, (M 0)⁻¹ a p * M' p q * (M 0)⁻¹ q b := by
    have h1 : (∑ p : Fin 4, (M 0)⁻¹ a p *
        (∑ r : Fin 4, M' p r * (M 0)⁻¹ r b +
         ∑ r : Fin 4, M 0 p r * deriv (fun s => (M s)⁻¹ r b) 0)) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [hprod_deriv p, mul_zero]
    have h2 : (∑ p : Fin 4, (M 0)⁻¹ a p * ∑ r : Fin 4, M 0 p r * deriv (fun s => (M s)⁻¹ r b) 0) =
        deriv (fun s => (M s)⁻¹ a b) 0 := by
      have hswap :
          (∑ p : Fin 4, (M 0)⁻¹ a p * ∑ r : Fin 4, M 0 p r * deriv (fun s => (M s)⁻¹ r b) 0) =
          ∑ r : Fin 4, (∑ p : Fin 4, (M 0)⁻¹ a p * M 0 p r) * deriv (fun s => (M s)⁻¹ r b) 0 := by
        simp only [Fin.sum_univ_four]; ring
      have hinvM : ∀ r : Fin 4, (∑ p : Fin 4, (M 0)⁻¹ a p * M 0 p r) = if a = r then 1 else 0 :=
        fun r => by
          have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (M 0) hdet0) a) r
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      rw [hswap]; simp_rw [hinvM]; simp
    have h3 : (∑ p : Fin 4, (M 0)⁻¹ a p *
        (∑ r : Fin 4, M' p r * (M 0)⁻¹ r b +
         ∑ r : Fin 4, M 0 p r * deriv (fun s => (M s)⁻¹ r b) 0)) =
        (∑ p : Fin 4, ∑ q : Fin 4, (M 0)⁻¹ a p * M' p q * (M 0)⁻¹ q b) +
        (∑ p : Fin 4, (M 0)⁻¹ a p * ∑ r : Fin 4, M 0 p r * deriv (fun s => (M s)⁻¹ r b) 0) := by
      simp only [Fin.sum_univ_four]; ring
    rw [h3, h2] at h1; linarith
  rw [← hsolve]
  exact (hinv_d0 a b).hasDerivAt

/-! ### 2. Corotating Gaussian horizon jets of `z_raw` (`corot_horizon_weyl_jets4`) -/

private lemma corotHorizonMat4_det_neg_one {p : ℝ} (hp : p ≠ 0) :
    (corotHorizonMat4 p).det = -1 := by
  have h := sum_leviCivita4_mul_four_eq_det (corotHorizonMat4 p) 0 1 2 3
  have h0123 : leviCivita4 0 1 2 3 = 1 := by unfold leviCivita4; norm_num
  rw [h0123, one_mul] at h
  rw [← h]
  rw [Finset.sum_eq_single 1
    (fun α _ hα => by fin_cases α <;> simp_all [corotHorizonMat4])
    (fun h1 => absurd (Finset.mem_univ _) h1)]
  rw [Finset.sum_eq_single 0
    (fun μ _ hμ => by fin_cases μ <;> simp_all [corotHorizonMat4])
    (fun h1 => absurd (Finset.mem_univ _) h1)]
  rw [Finset.sum_eq_single 2
    (fun c _ hc => by fin_cases c <;> simp_all [corotHorizonMat4])
    (fun h1 => absurd (Finset.mem_univ _) h1)]
  rw [Finset.sum_eq_single 3
    (fun δ _ hδ => by fin_cases δ <;> simp_all [corotHorizonMat4])
    (fun h1 => absurd (Finset.mem_univ _) h1)]
  have h1023 : leviCivita4 1 0 2 3 = -1 := by unfold leviCivita4; norm_num
  rw [h1023]
  simp [corotHorizonMat4, inv_mul_cancel₀ hp]

private lemma corotHorizonInvMat4_quad_11_21 (P : ℝ) (M' : Matrix (Fin 4) (Fin 4) ℝ) :
    (- ∑ p : Fin 4, ∑ q : Fin 4,
      corotHorizonInvMat4 P 1 p * M' p q * corotHorizonInvMat4 P q 1) = -M' 0 0 ∧
    (- ∑ p : Fin 4, ∑ q : Fin 4,
      corotHorizonInvMat4 P 2 p * M' p q * corotHorizonInvMat4 P q 1) = -P * M' 2 0 := by
  constructor <;> simp [Fin.sum_univ_four, corotHorizonInvMat4]

private lemma leviCivita4_e0_e3_sum4
    (A : Fin 4 → Fin 4 → ℝ) (D : Fin 4 → ℝ)
    (hD0 : D 0 = 0) (hD3 : D 3 = 0) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
      leviCivita4 μ ν α 2 * basisVec4 0 μ * basisVec4 3 ν * A α lam * D lam) =
      A 1 1 * D 1 + A 1 2 * D 2 ∧
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
      leviCivita4 μ ν α 1 * basisVec4 0 μ * basisVec4 3 ν * A α lam * D lam) =
      -(A 2 1 * D 1 + A 2 2 * D 2) := by
  constructor
  · rw [Finset.sum_eq_single 0
      (fun μ _ hμ => by simp [basisVec4, hμ])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single 3
      (fun ν _ hν => by simp [basisVec4, hν])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Fin.sum_univ_four, basisVec4, leviCivita4, hD0, hD3]
    norm_num
  · rw [Finset.sum_eq_single 0
      (fun μ _ hμ => by simp [basisVec4, hμ])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single 3
      (fun ν _ hν => by simp [basisVec4, hν])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Fin.sum_univ_four, basisVec4, leviCivita4, hD0, hD3]
    norm_num; ring

private lemma div_two_W_scale_sq {sdet W s a11 p1 a12 p2 : ℝ} (hs : s ≠ 0) :
    -(sdet / (2 * W)) * (a11 * p1 + a12 * p2) =
      -(sdet / (2 * (W / s ^ 2))) * ((a11 / s) * (p1 / s) + a12 * (p2 / s ^ 2)) ∧
    -(sdet / (2 * W)) * -(a11 * p1 + a12 * p2) =
      (sdet / (2 * (W / s ^ 2))) * ((a11 / s) * (p1 / s) + a12 * (p2 / s ^ 2)) := by
  by_cases hW : W = 0
  · simp [hW]
  · constructor <;> field_simp [hs, hW]

/-- Any `4D` `C^∞` scalar `F` on an open `U` has
`pderiv4 1 (pderiv4 1 F) ![0, 0, u, 0] = deriv (deriv (fun s => F ![0, s, u, 0])) 0`. -/
private lemma pderiv4_one_one_eq_second_deriv
    {U : Set Vec4} (hU : IsOpen U) {u : ℝ} (hqu : (![0, 0, u, 0] : Vec4) ∈ U)
    {F : Vec4 → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    pderiv4 1 (pderiv4 1 F) ![0, 0, u, 0] =
      deriv (deriv (fun s : ℝ => F ![0, s, u, 0])) 0 := by
  have hrc : Continuous (fun s : ℝ => (![0, s, u, 0] : Vec4)) := by
    apply continuous_pi; intro k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hp1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 F) U := contDiffOn_pderiv4_top 1 hU hF
  have hp1_d : DifferentiableAt ℝ (pderiv4 1 F) ![0, 0, u, 0] :=
    ((hp1_cd.contDiffAt (hU.mem_nhds hqu)).of_le (by simp)).differentiableAt one_ne_zero
  rw [pderiv4_one_eq_deriv hp1_d]
  have hev : (fun s : ℝ => pderiv4 1 F ![0, s, u, 0]) =ᶠ[nhds (0 : ℝ)]
      deriv (fun r : ℝ => F ![0, r, u, 0]) := by
    filter_upwards [hrc.continuousAt.preimage_mem_nhds (hU.mem_nhds hqu)] with s hs
    have hd_s : DifferentiableAt ℝ F ![0, s, u, 0] :=
      ((hF.contDiffAt (hU.mem_nhds hs)).of_le (by simp)).differentiableAt one_ne_zero
    exact pderiv4_one_eq_deriv hd_s
  exact hev.deriv_eq

/-- Abstract `s → 0⁺` ray limits of `weylConjugateOneForm4 h e₀ e₃ ![0, s, u₀, 0]` (`a = 1, 2`)
for any `(x 0, x 3)`-independent smooth Lorentzian metric `h` having the NHEK corotating horizon
boundary values and transverse `s = 0` jets on `I_u`. -/
private lemma corot_weyl_form_ray_limits4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    {I_u : Set ℝ} (hI_u : IsOpen I_u)
    {σ_u : ℝ → Vec3}
    (hσ_reg : ∀ u ∈ I_u, σ_u u ∈ S.toExterior.regSphere3)
    (hσ_hd : ∀ u ∈ I_u, HasDerivAt σ_u (S.toExterior.horizonMeridionalVec3 (σ_u u)) u)
    {u₀ : ℝ} (hu₀ : u₀ ∈ I_u)
    (h : Sym2Field4)
    {U_corot U_src : Set Vec4}
    (hU_corot_open : IsOpen U_corot)
    (hU_src_open : IsOpen U_src)
    (hq_mem_corot : ∀ u ∈ I_u, (![0, 0, u, 0] : Vec4) ∈ U_corot)
    (hqu₀_src : (![0, 0, u₀, 0] : Vec4) ∈ U_src)
    (hh_lor : IsSmoothLorentzianMetric4 h U_src)
    (hh_cd_corot : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => h x a b) U_corot)
    (hh_symm : ∀ x ∈ U_corot, (h x).IsSymm)
    (hh_indep : ∀ x ∈ U_corot, h x = h ![0, x 1, x 2, 0])
    (hh_0 : ∀ u ∈ I_u, h ![0, 0, u, 0] =
      corotHorizonMat4 (S.toExterior.horizonOrbitNormSq3 (σ_u u)))
    (hd1_h00 : ∀ u ∈ I_u, deriv (fun s : ℝ => h ![0, s, u, 0] 0 0) 0 = 0)
    (hd2_h00 : ∀ u ∈ I_u,
      deriv (deriv (fun s : ℝ => h ![0, s, u, 0] 0 0)) 0 =
        -2 * S.toExterior.horizonRedshiftCoeff3 (σ_u u))
    (hd1_h02 : ∀ u ∈ I_u,
      deriv (fun s : ℝ => h ![0, s, u, 0] 0 2) 0 =
        S.toExterior.horizonTwistMeridional3 (σ_u u))
    (hd1_h03 : ∀ u ∈ I_u,
      deriv (fun s : ℝ => h ![0, s, u, 0] 0 3) 0 =
        S.toExterior.horizonTwistAxial3 (σ_u u)) :
    let K_src : VecField4 := fun _ => basisVec4 0
    let X_src : VecField4 := fun _ => basisVec4 3
    let w := σ_u u₀
    (∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < orbitAreaInvariant4 K_src X_src h ![0, s, u₀, 0]) ∧
    Tendsto (fun s : ℝ => weylConjugateOneForm4 h K_src X_src ![0, s, u₀, 0] 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    Tendsto (fun s : ℝ => weylConjugateOneForm4 h K_src X_src ![0, s, u₀, 0] 1)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 * G_tw.y_S w / (1 + (G_tw.y_S w) ^ 2))) := by
  intro K_src X_src w
  let S₀ := S.toExterior
  have hw_reg : w ∈ S₀.regSphere3 := hσ_reg u₀ hu₀
  have hw_sph : w ∈ unitSphere3 := hw_reg.1
  let q_u₀ : Vec4 := ![0, 0, u₀, 0]
  have hqu₀_corot : q_u₀ ∈ U_corot := hq_mem_corot u₀ hu₀
  let W_h : Vec4 → ℝ := orbitAreaInvariant4 K_src X_src h
  have hWh_eq : ∀ x : Vec4, W_h x = (h x 0 3) ^ 2 - h x 0 0 * h x 3 3 := by
    intro x
    unfold W_h orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    simp [K_src, X_src, basisVec4_apply]
  have hWh_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_h U_corot := by
    have hfn : W_h = fun x => (h x 0 3) ^ 2 - h x 0 0 * h x 3 3 := funext hWh_eq
    rw [hfn]
    exact ((hh_cd_corot 0 3).pow 2).sub ((hh_cd_corot 0 0).mul (hh_cd_corot 3 3))
  have hWh_indep : ∀ x ∈ U_corot, W_h x = W_h ![0, x 1, x 2, 0] := by
    intro x hx; rw [hWh_eq, hWh_eq, hh_indep x hx]
  have hp0_Wh : ∀ x ∈ U_corot, pderiv4 0 W_h x = 0 := by
    intro x hx
    unfold pderiv4
    have hd : DifferentiableAt ℝ W_h x :=
      ((hWh_cd.contDiffAt (hU_corot_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hat : HasFDerivAt W_h (fderiv ℝ W_h x) (x + (0 : ℝ) • basisVec4 0) := by
      simp only [zero_smul, add_zero]; exact hd.hasFDerivAt
    have hlhs := hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x 0 0)
    have hev : (fun t : ℝ => W_h (x + t • basisVec4 0)) =ᶠ[nhds 0] fun _ => W_h x := by
      have hrc : Continuous (fun t : ℝ => x + t • basisVec4 0) :=
        continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [hrc.continuousAt.preimage_mem_nhds
        (hU_corot_open.mem_nhds (by simpa using hx))] with t ht
      rw [hWh_indep _ ht, hWh_indep x hx]
      simp [basisVec4]
    exact (hlhs.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 (W_h x))
  have hp3_Wh : ∀ x ∈ U_corot, pderiv4 3 W_h x = 0 := by
    intro x hx
    unfold pderiv4
    have hd : DifferentiableAt ℝ W_h x :=
      ((hWh_cd.contDiffAt (hU_corot_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hat : HasFDerivAt W_h (fderiv ℝ W_h x) (x + (0 : ℝ) • basisVec4 3) := by
      simp only [zero_smul, add_zero]; exact hd.hasFDerivAt
    have hlhs := hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x 3 0)
    have hev : (fun t : ℝ => W_h (x + t • basisVec4 3)) =ᶠ[nhds 0] fun _ => W_h x := by
      have hrc : Continuous (fun t : ℝ => x + t • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [hrc.continuousAt.preimage_mem_nhds
        (hU_corot_open.mem_nhds (by simpa using hx))] with t ht
      rw [hWh_indep _ ht, hWh_indep x hx]
      simp [basisVec4]
    exact (hlhs.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 (W_h x))
  have hray_pre_corot : ∀ {u : ℝ}, u ∈ I_u →
      (fun s : ℝ => (![0, s, u, 0] : Vec4)) ⁻¹' U_corot ∈ nhds (0 : ℝ) := by
    intro u hu
    have hrc : Continuous (fun s : ℝ => (![0, s, u, 0] : Vec4)) := by
      apply continuous_pi; intro k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      · exact continuous_const
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    exact hrc.continuousAt.preimage_mem_nhds (hU_corot_open.mem_nhds (hq_mem_corot u hu))
  have hWh_0 : ∀ u ∈ I_u, W_h ![0, 0, u, 0] = 0 := by
    intro u hu; rw [hWh_eq, hh_0 u hu]; simp [corotHorizonMat4]
  have hp1_Wh_0 : ∀ u ∈ I_u, pderiv4 1 W_h ![0, 0, u, 0] = 0 := by
    intro u hu
    have hqu := hq_mem_corot u hu
    have hd_W : DifferentiableAt ℝ W_h ![0, 0, u, 0] :=
      ((hWh_cd.contDiffAt (hU_corot_open.mem_nhds hqu)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_one_eq_deriv hd_W]
    have hrc_u : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (![0, s, u, 0] : Vec4)) := by
      rw [contDiff_pi]; intro k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      · exact contDiff_const
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
    have hd_ij : ∀ a b : Fin 4, DifferentiableAt ℝ (fun s : ℝ => h ![0, s, u, 0] a b) 0 :=
      fun a b => by
        change DifferentiableAt ℝ ((fun x => h x a b) ∘ fun s => (![0, s, u, 0] : Vec4)) 0
        exact ((((hh_cd_corot a b).contDiffAt (hU_corot_open.mem_nhds hqu)).comp 0
          hrc_u.contDiffAt).of_le (by simp)).differentiableAt one_ne_zero
    have hfn : (fun s : ℝ => W_h ![0, s, u, 0]) =
        fun s : ℝ => (h ![0, s, u, 0] 0 3) ^ 2 - h ![0, s, u, 0] 0 0 * h ![0, s, u, 0] 3 3 :=
      funext fun s => hWh_eq _
    rw [hfn]
    have h03_0 : h ![0, 0, u, 0] 0 3 = 0 := by rw [hh_0 u hu]; simp [corotHorizonMat4]
    have h00_0 : h ![0, 0, u, 0] 0 0 = 0 := by rw [hh_0 u hu]; simp [corotHorizonMat4]
    have hd_sq : HasDerivAt (fun s : ℝ => (h ![0, s, u, 0] 0 3) ^ 2) 0 0 := by
      have h1 := ((hd_ij 0 3).hasDerivAt.fun_mul (hd_ij 0 3).hasDerivAt)
      simpa [sq, h03_0] using h1
    have hd_pr : HasDerivAt (fun s : ℝ => h ![0, s, u, 0] 0 0 * h ![0, s, u, 0] 3 3) 0 0 := by
      have h1 := (hd_ij 0 0).hasDerivAt.fun_mul (hd_ij 3 3).hasDerivAt
      rw [h00_0, hd1_h00 u hu, zero_mul, zero_mul, add_zero] at h1
      exact h1
    simpa using (hd_sq.fun_sub hd_pr).deriv
  have hp11_Wh_0 : ∀ u ∈ I_u,
      pderiv4 1 (pderiv4 1 W_h) ![0, 0, u, 0] =
        8 * (1 - (G_tw.y_S (σ_u u)) ^ 2) / (1 + (G_tw.y_S (σ_u u)) ^ 2) ^ 2 := by
    intro u hu
    have hqu := hq_mem_corot u hu
    have hw_u : σ_u u ∈ unitSphere3 := (hσ_reg u hu).1
    rw [pderiv4_one_one_eq_second_deriv hU_corot_open hqu hWh_cd]
    have hrc_u : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (![0, s, u, 0] : Vec4)) := by
      rw [contDiff_pi]; intro k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      · exact contDiff_const
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
    have hca_ij : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun s : ℝ => h ![0, s, u, 0] a b) 0 :=
      fun a b =>
        (((hh_cd_corot a b).contDiffAt (hU_corot_open.mem_nhds hqu)).comp 0
          hrc_u.contDiffAt).of_le (by simp)
    let g₁ : ℝ → ℝ := fun s => (h ![0, s, u, 0] 0 3) ^ 2
    let g₂ : ℝ → ℝ := fun s => h ![0, s, u, 0] 0 0 * h ![0, s, u, 0] 3 3
    have h03_0 : h ![0, 0, u, 0] 0 3 = 0 := by rw [hh_0 u hu]; simp [corotHorizonMat4]
    have h00_0 : h ![0, 0, u, 0] 0 0 = 0 := by rw [hh_0 u hu]; simp [corotHorizonMat4]
    have h33_0 : h ![0, 0, u, 0] 3 3 = S₀.horizonOrbitNormSq3 (σ_u u) := by
      rw [hh_0 u hu]; simp [corotHorizonMat4]; rfl
    have hd2_g₁ : deriv (deriv g₁) 0 = 2 * (S₀.horizonTwistAxial3 (σ_u u)) ^ 2 := by
      rw [second_deriv_sq_vanish_zero (hca_ij 0 3) h03_0 EventuallyEq.rfl, hd1_h03 u hu]
    have hd2_g₂ : deriv (deriv g₂) 0 =
        (-2 * S₀.horizonRedshiftCoeff3 (σ_u u)) * S₀.horizonOrbitNormSq3 (σ_u u) := by
      rw [second_deriv_mul_double_zero_left (hca_ij 0 0) (hca_ij 3 3) h00_0 (hd1_h00 u hu)
        EventuallyEq.rfl, hd2_h00 u hu, h33_0]
    obtain ⟨r₁, hr₁_pos, hg₁_on⟩ := exists_ball_contDiffOn_two_at ((hca_ij 0 3).pow 2)
    obtain ⟨r₂, hr₂_pos, hg₂_on⟩ := exists_ball_contDiffOn_two_at ((hca_ij 0 0).mul (hca_ij 3 3))
    let δ := min r₁ r₂
    have hδ_pos : 0 < δ := lt_min hr₁_pos hr₂_pos
    have hball_open : IsOpen (Metric.ball (0 : ℝ) δ) := Metric.isOpen_ball
    have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ_pos
    have hg₁_cd : ContDiffOn ℝ 2 g₁ (Metric.ball 0 δ) :=
      hg₁_on.mono fun t ht => Metric.mem_ball.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
    have hg₂_cd : ContDiffOn ℝ 2 g₂ (Metric.ball 0 δ) :=
      hg₂_on.mono fun t ht => Metric.mem_ball.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
    have hev_d1 : deriv (fun s : ℝ => W_h ![0, s, u, 0]) =ᶠ[nhds 0]
        fun t : ℝ => deriv g₁ t - deriv g₂ t := by
      have hev0 : (fun s : ℝ => W_h ![0, s, u, 0]) =ᶠ[nhds 0] fun s => g₁ s - g₂ s :=
        Eventually.of_forall fun s => hWh_eq _
      refine hev0.deriv.trans ?_
      filter_upwards [hball_open.mem_nhds h0_ball] with t ht
      have hd₁ : DifferentiableAt ℝ g₁ t :=
        ((hg₁_cd.contDiffAt (hball_open.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
      have hd₂ : DifferentiableAt ℝ g₂ t :=
        ((hg₂_cd.contDiffAt (hball_open.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
      exact (hd₁.hasDerivAt.fun_sub hd₂.hasDerivAt).deriv
    have hdg₁_0 : DifferentiableAt ℝ (deriv g₁) 0 := by
      have hca := hg₁_cd.contDiffAt (hball_open.mem_nhds h0_ball)
      have heq_d : deriv g₁ = fun s => fderiv ℝ g₁ s 1 := by ext s; rfl
      rw [heq_d]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hdg₂_0 : DifferentiableAt ℝ (deriv g₂) 0 := by
      have hca := hg₂_cd.contDiffAt (hball_open.mem_nhds h0_ball)
      have heq_d : deriv g₂ = fun s => fderiv ℝ g₂ s 1 := by ext s; rfl
      rw [heq_d]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hca.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    rw [hev_d1.deriv_eq, (hdg₁_0.hasDerivAt.fun_sub hdg₂_0.hasDerivAt).deriv, hd2_g₁, hd2_g₂,
        G_tw.horizon_twist_axial_eq _ hw_u, G_tw.horizon_redshift_eq _ hw_u,
        G_tw.horizon_orbit_norm_eq _ hw_u]
    have hU_ne : G_tw.U_tot ≠ 0 := ne_of_gt G_tw.U_tot_pos
    have hden_ne : 1 + (G_tw.y_S (σ_u u)) ^ 2 ≠ 0 := by positivity
    have hk_sq : G_tw.k ^ 2 = 1 := by rcases G_tw.k_cases with hk | hk <;> simp [hk]
    have hax_sq :
        (4 * G_tw.k * (1 - (G_tw.y_S (σ_u u)) ^ 2) / (1 + (G_tw.y_S (σ_u u)) ^ 2) ^ 2) ^ 2 =
          16 * (1 - (G_tw.y_S (σ_u u)) ^ 2) ^ 2 / (1 + (G_tw.y_S (σ_u u)) ^ 2) ^ 4 := by
      field_simp [hden_ne]
      linear_combination 16 * (1 - G_tw.y_S (σ_u u) ^ 2) ^ 2 * hk_sq
    rw [hax_sq]
    field_simp [hU_ne, hden_ne]; ring
  let γ : ℝ → Vec4 := fun s => ![0, s, u₀, 0]
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := by
    rw [contDiff_pi]; intro k; fin_cases k <;>
      simp only [γ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
    · exact contDiff_const
  let y := G_tw.y_S w
  have hy_sq_lt : y ^ 2 < 1 := by
    have hb := G_tw.y_S_bounds w hw_sph
    have hne1 : y ≠ 1 := fun h1 =>
      hw_reg.2 ((G_tw.sphere_gen_zero_iff w hw_sph).mpr (Or.inl h1))
    have hnem1 : y ≠ -1 := fun hm1 =>
      hw_reg.2 ((G_tw.sphere_gen_zero_iff w hw_sph).mpr (Or.inr hm1))
    have hlt1 : y < 1 := lt_of_le_of_ne hb.2 hne1
    have hgtm1 : -1 < y := lt_of_le_of_ne hb.1 hnem1.symm
    nlinarith
  have hW_lim_pos : 0 < 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 :=
    div_pos (by linarith) (by positivity)
  have hfW_ca2 : ContDiffAt ℝ 2 (W_h ∘ γ) 0 :=
    (((hWh_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).comp 0 hγ_cd.contDiffAt).of_le
      (by simp))
  have hdfW_0 : deriv (W_h ∘ γ) 0 = 0 := by
    have hd_W : DifferentiableAt ℝ W_h q_u₀ :=
      ((hWh_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).of_le (by simp)).differentiableAt
        one_ne_zero
    have h1 := pderiv4_one_eq_deriv hd_W
    rw [hp1_Wh_0 u₀ hu₀] at h1
    exact h1.symm
  have hdd_fW_0 : deriv (deriv (W_h ∘ γ)) 0 = 8 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 := by
    have h1 := pderiv4_one_one_eq_second_deriv hU_corot_open hqu₀_corot hWh_cd
    rw [hp11_Wh_0 u₀ hu₀] at h1
    exact h1.symm
  have hlim_Wh : Tendsto (fun s : ℝ => W_h (γ s) / s ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) := by
    have h1 := tendsto_div_sq_nhdsGT_zero hfW_ca2 (hWh_0 u₀ hu₀) hdfW_0
    rw [hdd_fW_0] at h1
    have hrw : (1 / 2 : ℝ) * (8 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) =
        4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 := by ring
    simpa only [Function.comp_apply, hrw] using h1
  have hWh_pos_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < W_h (γ s) := by
    filter_upwards [hlim_Wh.eventually (lt_mem_nhds hW_lim_pos), self_mem_nhdsWithin]
      with s hs_rat hs_pos
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    have := mul_pos hs_rat hs2_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hs2_pos)] at this
  have hp1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 W_h) U_corot :=
    contDiffOn_pderiv4_top 1 hU_corot_open hWh_cd
  have hp1_γ_hd : HasDerivAt (fun s : ℝ => pderiv4 1 W_h (γ s))
      (8 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) 0 := by
    have hd1 : DifferentiableAt ℝ (pderiv4 1 W_h) q_u₀ :=
      ((hp1_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).of_le (by simp)).differentiableAt
        one_ne_zero
    have h1 : deriv (fun s : ℝ => pderiv4 1 W_h (γ s)) 0 =
        pderiv4 1 (pderiv4 1 W_h) q_u₀ := (pderiv4_one_eq_deriv hd1).symm
    have hd_comp : DifferentiableAt ℝ (fun s : ℝ => pderiv4 1 W_h (γ s)) 0 := by
      change DifferentiableAt ℝ ((pderiv4 1 W_h) ∘ γ) 0
      exact (((hp1_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).comp 0
        hγ_cd.contDiffAt).of_le (by simp)).differentiableAt one_ne_zero
    have h2 := hd_comp.hasDerivAt
    rwa [h1, hp11_Wh_0 u₀ hu₀] at h2
  have hlim_p1 : Tendsto (fun s : ℝ => pderiv4 1 W_h (γ s) / s)
      (nhdsWithin 0 (Ioi 0)) (nhds (8 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) :=
    tendsto_div_nhdsGT_zero (hp1_Wh_0 u₀ hu₀) hp1_γ_hd
  have hp2_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 2 W_h) U_corot :=
    contDiffOn_pderiv4_top 2 hU_corot_open hWh_cd
  have hp2_ca2 : ContDiffAt ℝ 2 ((pderiv4 2 W_h) ∘ γ) 0 :=
    (((hp2_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).comp 0 hγ_cd.contDiffAt).of_le
      (by simp))
  have hp2_0 : pderiv4 2 W_h q_u₀ = 0 := by
    have hd_W : DifferentiableAt ℝ W_h q_u₀ :=
      ((hWh_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).of_le (by simp)).differentiableAt
        one_ne_zero
    rw [pderiv4_two_eq_deriv hd_W]
    have hev : (fun u : ℝ => W_h ![0, 0, u, 0]) =ᶠ[nhds u₀] fun _ => 0 := by
      filter_upwards [hI_u.mem_nhds hu₀] with u hu using hWh_0 u hu
    rw [hev.deriv_eq, deriv_const]
  have hdp2_0 : deriv ((pderiv4 2 W_h) ∘ γ) 0 = 0 := by
    have hd2 : DifferentiableAt ℝ (pderiv4 2 W_h) q_u₀ :=
      ((hp2_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).of_le (by simp)).differentiableAt
        one_ne_zero
    have h1 : deriv ((pderiv4 2 W_h) ∘ γ) 0 = pderiv4 1 (pderiv4 2 W_h) q_u₀ :=
      (pderiv4_one_eq_deriv hd2).symm
    rw [h1, pderiv4_comm 1 2 ((hWh_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).of_le
      (by simp))]
    have hd1 : DifferentiableAt ℝ (pderiv4 1 W_h) q_u₀ :=
      ((hp1_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).of_le (by simp)).differentiableAt
        one_ne_zero
    rw [pderiv4_two_eq_deriv hd1]
    have hev : (fun u : ℝ => pderiv4 1 W_h ![0, 0, u, 0]) =ᶠ[nhds u₀] fun _ => 0 := by
      filter_upwards [hI_u.mem_nhds hu₀] with u hu using hp1_Wh_0 u hu
    rw [hev.deriv_eq, deriv_const]
  have hdd_p2_0 :
      deriv (deriv ((pderiv4 2 W_h) ∘ γ)) 0 =
        32 * y * (3 - y ^ 2) / (G_tw.U_tot * (1 + y ^ 2) ^ 3) := by
    have h1 : deriv (deriv ((pderiv4 2 W_h) ∘ γ)) 0 =
        pderiv4 1 (pderiv4 1 (pderiv4 2 W_h)) q_u₀ :=
      (pderiv4_one_one_eq_second_deriv hU_corot_open hqu₀_corot hp2_cd).symm
    have hp11_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (pderiv4 1 W_h)) U_corot :=
      contDiffOn_pderiv4_top 1 hU_corot_open hp1_cd
    have hcomm1 : pderiv4 1 (pderiv4 1 (pderiv4 2 W_h)) q_u₀ =
        pderiv4 2 (pderiv4 1 (pderiv4 1 W_h)) q_u₀ := by
      have hev_c : pderiv4 1 (pderiv4 2 W_h) =ᶠ[nhds q_u₀] pderiv4 2 (pderiv4 1 W_h) := by
        filter_upwards [hU_corot_open.mem_nhds hqu₀_corot] with z hz
        exact pderiv4_comm 1 2 ((hWh_cd.contDiffAt (hU_corot_open.mem_nhds hz)).of_le (by simp))
      rw [pderiv4_eq_of_eventuallyEq hev_c 1]
      exact pderiv4_comm 1 2 ((hp1_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).of_le
        (by simp))
    have hd_p11 : DifferentiableAt ℝ (pderiv4 1 (pderiv4 1 W_h)) q_u₀ :=
      ((hp11_cd.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).of_le (by simp)).differentiableAt
        one_ne_zero
    rw [h1, hcomm1, pderiv4_two_eq_deriv hd_p11]
    let η : ℝ → ℝ := fun u => G_tw.y_S (σ_u u)
    have hη_u₀ : η u₀ = y := rfl
    have hev_u : (fun u : ℝ => pderiv4 1 (pderiv4 1 W_h) ![0, 0, u, 0]) =ᶠ[nhds u₀]
        fun u : ℝ => 8 * (1 - (η u) ^ 2) / (1 + (η u) ^ 2) ^ 2 := by
      filter_upwards [hI_u.mem_nhds hu₀] with u hu using hp11_Wh_0 u hu
    rw [hev_u.deriv_eq]
    have hw_half : w ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
      have h1 : euclidNormSq3 w = 1 := hw_sph; rw [h1]; norm_num
    have hU_σ_hd : HasDerivAt (fun u : ℝ => G_tw.U_H (σ_u u)) 1 u₀ := by
      have hc := (G_tw.U_H_fderiv w hw_half).comp_hasDerivAt u₀ (hσ_hd u₀ hu₀)
      change HasDerivAt (fun u : ℝ => G_tw.U_H (σ_u u))
        (S₀.horizonMomentOneForm3 w (S₀.horizonMeridionalVec3 w)) u₀ at hc
      rwa [(S₀.horizonMeridionalVec3_props hw_reg).2.2.1] at hc
    have hη_hd : HasDerivAt η (-2 / G_tw.U_tot) u₀ := by
      have hfn_η : η = fun u => 1 - (2 / G_tw.U_tot) * G_tw.U_H (σ_u u) := by
        ext u; dsimp only [η]; rw [G_tw.y_S_def]; ring
      rw [hfn_η]
      have h1 := (hasDerivAt_const u₀ (1 : ℝ)).fun_sub (hU_σ_hd.const_mul (2 / G_tw.U_tot))
      convert h1 using 1; ring
    have hη2_hd : HasDerivAt (fun u : ℝ => (η u) ^ 2) (2 * y * (-2 / G_tw.U_tot)) u₀ := by
      have h1 := (hη_hd.fun_mul hη_hd)
      simpa [sq, hη_u₀, two_mul, add_mul] using h1.congr_deriv (by rw [hη_u₀]; ring)
    have hnum_hd : HasDerivAt (fun u : ℝ => 8 * (1 - (η u) ^ 2))
        (-8 * (2 * y * (-2 / G_tw.U_tot))) u₀ := by
      have h1 := ((hasDerivAt_const u₀ (1 : ℝ)).fun_sub hη2_hd).const_mul 8
      convert h1 using 1; ring
    have h1p_hd : HasDerivAt (fun u : ℝ => 1 + (η u) ^ 2) (2 * y * (-2 / G_tw.U_tot)) u₀ := by
      simpa using (hasDerivAt_const u₀ (1 : ℝ)).fun_add hη2_hd
    have hden_hd : HasDerivAt (fun u : ℝ => (1 + (η u) ^ 2) ^ 2)
        (2 * (1 + y ^ 2) * (2 * y * (-2 / G_tw.U_tot))) u₀ := by
      have h1 := h1p_hd.fun_mul h1p_hd
      simpa [sq, hη_u₀] using h1.congr_deriv (by rw [hη_u₀]; ring)
    have hden_ne0 : (1 + (η u₀) ^ 2) ^ 2 ≠ 0 := by rw [hη_u₀]; positivity
    have hq_hd := hnum_hd.div hden_hd hden_ne0
    change HasDerivAt (fun u : ℝ => 8 * (1 - (η u) ^ 2) / (1 + (η u) ^ 2) ^ 2) _ u₀ at hq_hd
    rw [hq_hd.deriv, hη_u₀]
    have hU_ne : G_tw.U_tot ≠ 0 := ne_of_gt G_tw.U_tot_pos
    have h1p_ne : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [hU_ne, h1p_ne]; ring
  have hlim_p2 : Tendsto (fun s : ℝ => pderiv4 2 W_h (γ s) / s ^ 2)
      (nhdsWithin 0 (Ioi 0))
      (nhds (16 * y * (3 - y ^ 2) / (G_tw.U_tot * (1 + y ^ 2) ^ 3))) := by
    have h1 := tendsto_div_sq_nhdsGT_zero hp2_ca2 hp2_0 hdp2_0
    rw [hdd_p2_0] at h1
    have hrw : (1 / 2 : ℝ) * (32 * y * (3 - y ^ 2) / (G_tw.U_tot * (1 + y ^ 2) ^ 3)) =
        16 * y * (3 - y ^ 2) / (G_tw.U_tot * (1 + y ^ 2) ^ 3) := by ring
    simpa only [Function.comp_apply, hrw] using h1
  let P_w : ℝ := S₀.horizonOrbitNormSq3 w
  have hPw_pos : 0 < P_w := S₀.horizonOrbitNormSq3_pos_on_regSphere3 hw_reg
  have hPw_ne : P_w ≠ 0 := ne_of_gt hPw_pos
  have hh_qu₀ : h q_u₀ = corotHorizonMat4 P_w := hh_0 u₀ hu₀
  let M : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s => h (γ s)
  have hM0 : M 0 = corotHorizonMat4 P_w := hh_qu₀
  have hM0_inv : (M 0)⁻¹ = corotHorizonInvMat4 P_w := by
    rw [hM0]; exact corotHorizonMat4_inv hPw_ne
  have hM0_det_u : IsUnit (M 0).det := by
    rw [hM0]; exact corotHorizonMat4_isUnit_det hPw_ne
  have hM_cd0 : ∀ p q : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun s => M s p q) 0 := fun p q => by
    change ContDiffAt ℝ (⊤ : ℕ∞) ((fun x => h x p q) ∘ γ) 0
    exact ((hh_cd_corot p q).contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).comp 0
      hγ_cd.contDiffAt
  let M' : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun p q => deriv (fun s => M s p q) 0
  have hM_hd0 : ∀ p q : Fin 4, HasDerivAt (fun s => M s p q) (M' p q) 0 := fun p q =>
    (((hM_cd0 p q).of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hM'_00 : M' 0 0 = 0 := hd1_h00 u₀ hu₀
  have hM'_20 : M' 2 0 = S₀.horizonTwistMeridional3 w := by
    have hev_sym : (fun s : ℝ => M s 2 0) =ᶠ[nhds 0] fun s : ℝ => M s 0 2 := by
      filter_upwards [hray_pre_corot hu₀] with s hs
      have hsym := hh_symm (γ s) hs
      have := congr_fun (congr_fun hsym 0) 2
      simpa [M, Matrix.transpose_apply] using this
    change deriv (fun s => M s 2 0) 0 = _
    rw [hev_sym.deriv_eq]; exact hd1_h02 u₀ hu₀
  have hinv11_0 : (M 0)⁻¹ 1 1 = 0 := by rw [hM0_inv]; simp [corotHorizonInvMat4]
  have hinv12_0 : (M 0)⁻¹ 1 2 = 0 := by rw [hM0_inv]; simp [corotHorizonInvMat4]
  have hinv21_0 : (M 0)⁻¹ 2 1 = 0 := by rw [hM0_inv]; simp [corotHorizonInvMat4]
  have hinv22_0 : (M 0)⁻¹ 2 2 = P_w := by rw [hM0_inv]; simp [corotHorizonInvMat4]
  have hinv11_hd : HasDerivAt (fun s : ℝ => (M s)⁻¹ 1 1) 0 0 := by
    have h1 := hasDerivAt_inv_matrix4_entry_zero hM_cd0 hM_hd0 hM0_det_u 1 1
    have hval : (- ∑ p : Fin 4, ∑ q : Fin 4, (M 0)⁻¹ 1 p * M' p q * (M 0)⁻¹ q 1) = 0 := by
      rw [hM0_inv, (corotHorizonInvMat4_quad_11_21 P_w M').1, hM'_00, neg_zero]
    rwa [hval] at h1
  have hinv21_hd : HasDerivAt (fun s : ℝ => (M s)⁻¹ 2 1)
      (-4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) 0 := by
    have h1 := hasDerivAt_inv_matrix4_entry_zero hM_cd0 hM_hd0 hM0_det_u 2 1
    have hval : (- ∑ p : Fin 4, ∑ q : Fin 4, (M 0)⁻¹ 2 p * M' p q * (M 0)⁻¹ q 1) =
        -4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 := by
      rw [hM0_inv, (corotHorizonInvMat4_quad_11_21 P_w M').2, hM'_20]
      dsimp only [P_w, y]
      rw [G_tw.horizon_orbit_norm_eq w hw_sph, G_tw.horizon_twist_meridional_eq w hw_reg]
      have hU_ne : G_tw.U_tot ≠ 0 := ne_of_gt G_tw.U_tot_pos
      have h1p_ne : 1 + (G_tw.y_S w) ^ 2 ≠ 0 := by positivity
      field_simp [hU_ne, h1p_ne]
    rwa [hval] at h1
  have hlim_inv11 : Tendsto (fun s : ℝ => (M s)⁻¹ 1 1 / s) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_div_nhdsGT_zero hinv11_0 hinv11_hd
  have hlim_inv21 : Tendsto (fun s : ℝ => (M s)⁻¹ 2 1 / s) (nhdsWithin 0 (Ioi 0))
      (nhds (-4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) :=
    tendsto_div_nhdsGT_zero hinv21_0 hinv21_hd
  have hinv_ca : ∀ a b : Fin 4, ContinuousAt (fun s : ℝ => (M s)⁻¹ a b) 0 := fun a b =>
    (hasDerivAt_inv_matrix4_entry_zero hM_cd0 hM_hd0 hM0_det_u a b).continuousAt
  have hlim_inv12 : Tendsto (fun s : ℝ => (M s)⁻¹ 1 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have ht := (hinv_ca 1 2).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hinv12_0] at ht
  have hlim_inv22 : Tendsto (fun s : ℝ => (M s)⁻¹ 2 2) (nhdsWithin 0 (Ioi 0)) (nhds P_w) := by
    have ht := (hinv_ca 2 2).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hinv22_0] at ht
  have hsdet_ca : ContinuousAt (fun s : ℝ => Real.sqrt (-(M s).det)) 0 := by
    have h1 : ContinuousAt (fun x : Vec4 => Real.sqrt (-(h x).det)) (γ 0) :=
      (contDiffOn_sqrt_neg_det4 hh_lor).continuousOn.continuousAt
        (hU_src_open.mem_nhds hqu₀_src)
    exact ContinuousAt.comp (g := fun x : Vec4 => Real.sqrt (-(h x).det)) (f := γ)
      h1 hγ_cd.continuous.continuousAt
  have hsdet_0 : Real.sqrt (-(M 0).det) = 1 := by
    rw [hM0, corotHorizonMat4_det_neg_one hPw_ne]; norm_num
  have hlim_sdet : Tendsto (fun s : ℝ => Real.sqrt (-(M s).det))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have ht := hsdet_ca.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hsdet_0] at ht
  have hweyl_h_a2 : ∀ s : ℝ, γ s ∈ U_corot → s ≠ 0 →
      weylConjugateOneForm4 h K_src X_src (γ s) 2 =
        -(Real.sqrt (-(M s).det) / (2 * (W_h (γ s) / s ^ 2))) *
          (((M s)⁻¹ 1 1 / s) * (pderiv4 1 W_h (γ s) / s) +
            (M s)⁻¹ 1 2 * (pderiv4 2 W_h (γ s) / s ^ 2)) := by
    intro s hs_c hs_ne
    unfold weylConjugateOneForm4
    change -(Real.sqrt (-(M s).det) / (2 * W_h (γ s))) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α 2 * K_src (γ s) μ * X_src (γ s) ν *
            (M s)⁻¹ α lam * pderiv4 lam W_h (γ s)) = _
    have hsum := (leviCivita4_e0_e3_sum4 (fun α lam => (M s)⁻¹ α lam)
      (fun lam => pderiv4 lam W_h (γ s)) (hp0_Wh (γ s) hs_c) (hp3_Wh (γ s) hs_c)).1
    dsimp only [K_src, X_src]
    rw [hsum]
    exact (div_two_W_scale_sq hs_ne).1
  have hweyl_h_a1 : ∀ s : ℝ, γ s ∈ U_corot → s ≠ 0 →
      weylConjugateOneForm4 h K_src X_src (γ s) 1 =
        (Real.sqrt (-(M s).det) / (2 * (W_h (γ s) / s ^ 2))) *
          (((M s)⁻¹ 2 1 / s) * (pderiv4 1 W_h (γ s) / s) +
            (M s)⁻¹ 2 2 * (pderiv4 2 W_h (γ s) / s ^ 2)) := by
    intro s hs_c hs_ne
    unfold weylConjugateOneForm4
    change -(Real.sqrt (-(M s).det) / (2 * W_h (γ s))) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α 1 * K_src (γ s) μ * X_src (γ s) ν *
            (M s)⁻¹ α lam * pderiv4 lam W_h (γ s)) = _
    have hsum := (leviCivita4_e0_e3_sum4 (fun α lam => (M s)⁻¹ α lam)
      (fun lam => pderiv4 lam W_h (γ s)) (hp0_Wh (γ s) hs_c) (hp3_Wh (γ s) hs_c)).2
    dsimp only [K_src, X_src]
    rw [hsum]
    exact (div_two_W_scale_sq hs_ne).2
  have hden_lim_ne : 2 * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) ≠ 0 := ne_of_gt (by positivity)
  have hlim_weyl_a2 :
      Tendsto (fun s : ℝ => weylConjugateOneForm4 h K_src X_src (γ s) 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hpre_c : γ ⁻¹' U_corot ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      nhdsWithin_le_nhds (hray_pre_corot hu₀)
    have ht :=
      ((hlim_sdet.div (tendsto_const_nhds.mul hlim_Wh) hden_lim_ne).neg).mul
        ((hlim_inv11.mul hlim_p1).add (hlim_inv12.mul hlim_p2))
    have hval :
        -(1 / (2 * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2))) *
          (0 * (8 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) +
            0 * (16 * y * (3 - y ^ 2) / (G_tw.U_tot * (1 + y ^ 2) ^ 3))) = 0 := by ring
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [hpre_c, self_mem_nhdsWithin] with s hs_c hs_pos
    exact (hweyl_h_a2 s hs_c (ne_of_gt hs_pos)).symm
  have hlim_weyl_a1 :
      Tendsto (fun s : ℝ => weylConjugateOneForm4 h K_src X_src (γ s) 1)
        (nhdsWithin 0 (Ioi 0)) (nhds (2 * y / (1 + y ^ 2))) := by
    have hpre_c : γ ⁻¹' U_corot ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      nhdsWithin_le_nhds (hray_pre_corot hu₀)
    have ht :=
      (hlim_sdet.div (tendsto_const_nhds.mul hlim_Wh) hden_lim_ne).mul
        ((hlim_inv21.mul hlim_p1).add (hlim_inv22.mul hlim_p2))
    have hval :
        (1 / (2 * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2))) *
          ((-4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) * (8 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) +
            P_w * (16 * y * (3 - y ^ 2) / (G_tw.U_tot * (1 + y ^ 2) ^ 3))) =
        2 * y / (1 + y ^ 2) := by
      dsimp only [P_w, y]
      rw [G_tw.horizon_orbit_norm_eq w hw_sph]
      have hU_ne : G_tw.U_tot ≠ 0 := ne_of_gt G_tw.U_tot_pos
      have h1p_ne : 1 + (G_tw.y_S w) ^ 2 ≠ 0 := by positivity
      have h1my_ne : 1 - (G_tw.y_S w) ^ 2 ≠ 0 := ne_of_gt (by linarith [hy_sq_lt])
      field_simp [hU_ne, h1p_ne, h1my_ne]; ring
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [hpre_c, self_mem_nhdsWithin] with s hs_c hs_pos
    exact (hweyl_h_a1 s hs_c (ne_of_gt hs_pos)).symm
  exact ⟨hWh_pos_ev, hlim_weyl_a2, hlim_weyl_a1⟩

/-- `4D` stationary lift `z_4 y := z_raw (spatialProj4 y)` has gradient
`pderiv4 σ z_4 y = D_out.ε_z * weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext y σ`
wherever `0 < W₃ (spatialProj4 y)` on `stationaryCylinder4 W_ball'`. -/
private lemma pderiv4_z4_eq_weylConjugateOneForm4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (D_out : OuterAlignedBochnerData4 S A)
    {W_ball' : Set Vec3} {β_Weyl : Vec3 → Vec3} {z_raw : Vec3 → ℝ}
    (hWball'_open : IsOpen W_ball')
    (hWball'_sub_Wball : W_ball' ⊆ E_col.W_ball)
    (hβ_eq : ∀ q ∈ W_ball',
      0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q) →
      ∀ i : Fin 3,
        β_Weyl q i =
          D_out.ε_z *
            weylConjugateOneForm4 S.toExterior.g stationaryVec4 E_col.Z_ext
              (spacetimePoint4 0 q) i.succ)
    (hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_raw W_ball')
    (hz_p3 : ∀ q ∈ W_ball', ∀ i : Fin 3, pderiv3 i z_raw q = β_Weyl q i)
    {y : Vec4} (hy : y ∈ stationaryCylinder4 W_ball')
    (hW_pos : 0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g
      (spacetimePoint4 0 (spatialProj4 y)))
    (σ : Fin 4) :
    pderiv4 σ (fun z => z_raw (spatialProj4 z)) y =
      D_out.ε_z * weylConjugateOneForm4 S.toExterior.g stationaryVec4 E_col.Z_ext y σ := by
  let S₀ := S.toExterior
  let Uext : Set Vec4 := stationaryCylinder4 E_col.W_ext
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUext_sub_Ω : Uext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hgU : IsSmoothLorentzianMetric4 S₀.g Uext :=
    { open_domain := hUext_open
      smooth := fun μ ν => (S₀.vacuum.smooth μ ν).mono hUext_sub_Ω
      lorentzian := fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx) }
  have hq_ball' : spatialProj4 y ∈ W_ball' := hy
  have hq_ext : spatialProj4 y ∈ E_col.W_ext :=
    E_col.W_ext_eq ▸ (E_col.W_ball_sub_union (hWball'_sub_Wball hq_ball'))
  have hy_ext : y ∈ Uext := hq_ext
  have hy0_ext : spacetimePoint4 0 (spatialProj4 y) ∈ Uext :=
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hq_ext
  have hw4_stat : weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext y σ =
      weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext
        (spacetimePoint4 0 (spatialProj4 y)) σ := by
    let y0 := spacetimePoint4 0 (spatialProj4 y)
    have hst : y = stationaryFlow4 (y 0) y0 := by
      ext ν; cases ν using Fin.cases <;> simp [y0, stationaryFlow4, spacetimePoint4, spatialProj4]
    have hg_st : ∀ x ∈ Uext, S₀.g (stationaryFlow4 (y 0) x) = S₀.g x :=
      fun x hx => S₀.g_stationaryFlow4_eq (y 0) (hUext_sub_Ω hx)
    have hZ_st : ∀ x ∈ Uext, E_col.Z_ext (stationaryFlow4 (y 0) x) = E_col.Z_ext x := by
      intro x hx; ext μ
      have hxs : stationaryFlow4 (y 0) x ∈ Uext := by
        change spatialProj4 (stationaryFlow4 (y 0) x) ∈ E_col.W_ext
        have hsp : spatialProj4 (stationaryFlow4 (y 0) x) = spatialProj4 x := by
          ext i; simp [stationaryFlow4, spatialProj4]
        rw [hsp]; exact hx
      rw [← E_col.periodic_flow.flow_generator _ hxs μ,
          ← E_col.periodic_flow.flow_generator _ hx μ]
      have hfl : (fun θ : ℝ => E_col.Φ_ext θ (stationaryFlow4 (y 0) x) μ) =
          fun θ : ℝ => E_col.Φ_ext θ x μ + ((y 0) • basisVec4 0 : Vec4) μ := by
        ext θ
        rw [E_col.periodic_flow.flow_stationary θ (y 0) x hx, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    have hev_W : (fun x => orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g
        (stationaryFlow4 (y 0) x)) =ᶠ[nhds y0]
        orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g := by
      filter_upwards [hUext_open.mem_nhds hy0_ext] with x hx
      unfold orbitAreaInvariant4 killingNorm4 quadForm4
      rw [hg_st x hx, hZ_st x hx]; rfl
    have hsh_cd : ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow4 (y 0)) := by
      rw [contDiff_pi]; intro μ; cases μ using Fin.cases with
      | zero => exact (contDiff_coord4 0).add contDiff_const
      | succ j => exact contDiff_coord4 j.succ
    have horb_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) Uext := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      exact ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (contDiffOn_const.mul (hgU.smooth μ ν)).mul
          (E_col.periodic_flow.killing.smooth ν)).pow 2).sub
        ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          (contDiffOn_const.mul (hgU.smooth μ ν)).mul contDiffOn_const).mul
          (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
            ((E_col.periodic_flow.killing.smooth μ).mul (hgU.smooth μ ν)).mul
              (E_col.periodic_flow.killing.smooth ν)))
    have hd_W_y : DifferentiableAt ℝ (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g)
        (stationaryFlow4 (y 0) y0) := by
      rw [← hst]
      exact ((horb_cd.contDiffAt (hUext_open.mem_nhds hy_ext)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp_W_st : ∀ lam : Fin 4,
        pderiv4 lam (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) y =
          pderiv4 lam (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) y0 := by
      intro lam
      have hch := pderiv4_comp_vec4 hd_W_y
        ((hsh_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero) lam
      have hJ_sh : ∀ ρ : Fin 4, jacobianMat4 (stationaryFlow4 (y 0)) y0 ρ lam =
          if ρ = lam then 1 else 0 := by
        intro ρ; unfold jacobianMat4; simp only [Matrix.of_apply]
        cases ρ using Fin.cases with
        | zero =>
            change pderiv4 lam (fun x : Vec4 => x 0 + y 0) y0 = _
            rw [pderiv4_add (differentiableAt_coord4 0 _) (differentiableAt_const _) lam,
                pderiv4_const, add_zero, pderiv4_coord]
        | succ j =>
            change pderiv4 lam (fun x : Vec4 => x j.succ) y0 = _
            rw [pderiv4_coord]
      rw [← pderiv4_eq_of_eventuallyEq hev_W lam, hch, ← hst]
      simp_rw [hJ_sh]; simp
    have hg0 : S₀.g y = S₀.g y0 := by conv_lhs => rw [hst]; exact hg_st y0 hy0_ext
    have hZ0 : E_col.Z_ext y = E_col.Z_ext y0 := by conv_lhs => rw [hst]; exact hZ_st y0 hy0_ext
    have hW0 : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g y =
        orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g y0 := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4; rw [hg0, hZ0]; rfl
    have hd0 : (fun l => pderiv4 l (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) y) =
        (fun l => pderiv4 l (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) y0) :=
      funext hp_W_st
    unfold weylConjugateOneForm4
    exact congrArg₂ (· * ·)
      (congrArg₂ (fun (M_g : Matrix (Fin 4) (Fin 4) ℝ) (W_v : ℝ) =>
        -(Real.sqrt (-M_g.det) / (2 * W_v))) hg0 hW0)
      (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun lam _ => by
          let f_t := fun (M_g : Matrix (Fin 4) (Fin 4) ℝ) (Z_v : Vec4) (D_v : Fin 4 → ℝ) =>
            leviCivita4 μ ν α σ * stationaryVec4 y μ * Z_v ν * M_g⁻¹ α lam * D_v lam
          change f_t (S₀.g y) (E_col.Z_ext y)
              (fun l => pderiv4 l (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) y) =
            f_t (S₀.g y0) (E_col.Z_ext y0)
              (fun l => pderiv4 l (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) y0)
          rw [hg0, hZ0, hd0])
  rw [hw4_stat]
  have hproj_clm : HasFDerivAt spatialProj4
      (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) y := by
    rw [hasFDerivAt_pi]; intro j; exact (coordCLM4 j.succ).hasFDerivAt
  have hd_z3 : DifferentiableAt ℝ z_raw (spatialProj4 y) :=
    ((hz_cd.contDiffAt (hWball'_open.mem_nhds hq_ball')).of_le (by simp)).differentiableAt
      one_ne_zero
  have hcomp := hd_z3.hasFDerivAt.comp y hproj_clm
  change HasFDerivAt (fun z => z_raw (spatialProj4 z)) _ y at hcomp
  unfold pderiv4
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  cases σ using Fin.cases with
  | zero =>
      have h0 : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 0) = 0 := by
        ext j; simp [basisVec4_apply]
      rw [h0, map_zero, weylConjugateOneForm4_zero_comp, mul_zero]
  | succ i =>
      have hi : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ)
          (basisVec4 i.succ) = basisVec3 i := by
        ext j; simp [basisVec4_apply, basisVec3_apply]
      rw [hi]
      change pderiv3 i z_raw (spatialProj4 y) = _
      exact (hz_p3 (spatialProj4 y) hq_ball' i).trans (hβ_eq (spatialProj4 y) hq_ball' hW_pos i)

/-- Along any smooth meridional curve `σ_u : I_u → S₀.regSphere3` with
`σ_u'(u) = S₀.horizonMeridionalVec3 (σ_u u)`, any `C^∞` potential `z_raw` of `β_Weyl` on `W_ball'`
satisfies at `u₀ ∈ I_u` (`w := σ_u u₀`):
1. Meridional tangential vanishing: `HasDerivAt (fun u => z_raw (S₀.Ψ₃ (σ_u u))) 0 u₀`, and
2. Outward null radial jet:
   `fderiv ℝ z_raw (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w)) =
      2 * (D_out.ε_z * G_tw.σ_J * S₀.ε_K * G_tw.y_S w) / (1 + (G_tw.y_S w) ^ 2)`. -/
lemma corot_horizon_weyl_jets4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    {W_ball' : Set Vec3} {β_Weyl : Vec3 → Vec3} {z_raw : Vec3 → ℝ}
    (hWball'_open : IsOpen W_ball')
    (hWball'_sub_Wball : W_ball' ⊆ E_col.W_ball)
    (hH_sub_Wball' : S.toExterior.horizonSection3 ⊆ W_ball')
    (hβ_eq : ∀ q ∈ W_ball',
      0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q) →
      ∀ i : Fin 3,
        β_Weyl q i =
          D_out.ε_z *
            weylConjugateOneForm4 S.toExterior.g stationaryVec4 E_col.Z_ext
              (spacetimePoint4 0 q) i.succ)
    (hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_raw W_ball')
    (hz_p3 : ∀ q ∈ W_ball', ∀ i : Fin 3, pderiv3 i z_raw q = β_Weyl q i)
    {I_u : Set ℝ} (hI_u : IsOpen I_u)
    {σ_u : ℝ → Vec3}
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_u I_u)
    (hσ_reg : ∀ u ∈ I_u, σ_u u ∈ S.toExterior.regSphere3)
    (hσ_hd : ∀ u ∈ I_u, HasDerivAt σ_u (S.toExterior.horizonMeridionalVec3 (σ_u u)) u)
    {u₀ : ℝ} (hu₀ : u₀ ∈ I_u) :
    let S₀ := S.toExterior
    let w := σ_u u₀
    let σ_pole := D_out.ε_z * G_tw.σ_J * S₀.ε_K
    HasDerivAt (fun u : ℝ => z_raw (S₀.Ψ₃ (σ_u u))) 0 u₀ ∧
    fderiv ℝ z_raw (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w)) =
      2 * (σ_pole * G_tw.y_S w) / (1 + (G_tw.y_S w) ^ 2) := by
  intro S₀ w σ_pole
  have hw_reg : w ∈ S₀.regSphere3 := hσ_reg u₀ hu₀
  have hw_sph : w ∈ unitSphere3 := hw_reg.1
  have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw_sph
  have hσ_rsh : MapsTo σ_u I_u S₀.regShell3 :=
    fun s hs => S₀.regSphere3_sub_regShell3 (hσ_reg s hs)
  have hσ_osh : MapsTo σ_u I_u S₀.outwardShell3 := fun s hs => (hσ_rsh hs).1
  have hσ_ssh : MapsTo σ_u I_u S₀.sphereShell3 :=
    fun s hs => S₀.outwardShell3_sub_sphereShell3 (hσ_osh hs)
  let p_w : Vec4 := S₀.horizonEmbed4 w
  have hp_H : p_w ∈ stationaryCylinder4 S₀.horizonSection3 := S₀.horizonEmbed4_maps_horizon hw_sph
  let Uinv : Set Vec4 := stationaryCylinder4 E_col.W_inv
  let Ucol : Set Vec4 := stationaryCylinder4 S₀.W_col
  let Uext : Set Vec4 := stationaryCylinder4 E_col.W_ext
  let Uball' : Set Vec4 := stationaryCylinder4 W_ball'
  have hUinv_open : IsOpen Uinv := isOpen_stationaryCylinder4 E_col.W_inv_open
  have hUcol_open : IsOpen Ucol := isOpen_stationaryCylinder4 S₀.W_col_open
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUball'_open : IsOpen Uball' := isOpen_stationaryCylinder4 hWball'_open
  have hUinv_sub_col : Uinv ⊆ Ucol :=
    stationaryCylinder4_mono (E_col.W_inv_sub.trans A.W_col'_sub)
  have hUinv_sub_ext : Uinv ⊆ Uext := by
    dsimp only [Uinv, Uext]; rw [E_col.W_ext_eq]
    exact stationaryCylinder4_mono Set.subset_union_left
  have hUext_sub_Ω : Uext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hp_inv : p_w ∈ Uinv := E_col.horizon_sub_W_inv hp_H
  have hp_col : p_w ∈ Ucol := hUinv_sub_col hp_inv
  have hp_ball' : p_w ∈ Uball' := hH_sub_Wball' hp_H
  -- 1. Corotating geodesic-jet chart `Φ_corot` into `Uinv`:
  let z₀ : ℝ → ℝ → Vec4 := fun R s => S₀.transverseJet4 (σ_u s) R
  have hz₀_prod_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => z₀ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ I_u) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun q : Vec3 × ℝ => S₀.transverseJet4 q.1 q.2) ∘
        fun p : ℝ × ℝ => (σ_u p.2, p.1))
      ((Set.univ : Set ℝ) ×ˢ I_u)
    exact S₀.contDiffOn_transverseJet4.comp
      ((hσ_cd.comp contDiff_snd.contDiffOn fun _ hp => hp.2).prodMk contDiff_fst.contDiffOn)
      fun _ hp => ⟨hσ_osh hp.2, trivial⟩
  let W_ru : Set (ℝ × ℝ) :=
    ((Set.univ : Set ℝ) ×ˢ I_u) ∩ (fun p : ℝ × ℝ => z₀ p.1 p.2) ⁻¹' Uinv
  have hW_ru_open : IsOpen W_ru :=
    hz₀_prod_cd.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hI_u) hUinv_open
  let U_corot : Set Vec4 := (fun x : Vec4 => (x 1, x 2)) ⁻¹' W_ru
  have hU_corot_open : IsOpen U_corot :=
    hW_ru_open.preimage ((coordCLM4 1).continuous.prodMk (coordCLM4 2).continuous)
  have hU_cyl : ∀ x : Vec4, x ∈ U_corot ↔ (![0, x 1, x 2, 0] : Vec4) ∈ U_corot := fun _ => Iff.rfl
  have hq_mem_corot : ∀ u ∈ I_u, (![0, 0, u, 0] : Vec4) ∈ U_corot := by
    intro u hu
    refine ⟨⟨trivial, hu⟩, ?_⟩
    change z₀ 0 u ∈ Uinv; dsimp only [z₀]; rw [S₀.transverseJet4_zero]
    exact E_col.horizon_sub_W_inv (S₀.horizonEmbed4_maps_horizon (hσ_reg u hu).1)
  let q_u₀ : Vec4 := ![0, 0, u₀, 0]
  have hqu₀_corot : q_u₀ ∈ U_corot := hq_mem_corot u₀ hu₀
  let Φ_corot : Vec4 → Vec4 := fun x =>
    stationaryFlow4 (S₀.ε_K * x 0)
      (S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) (z₀ (x 1) (x 2)))
  have hΦ_eq_add : ∀ x : Vec4,
      Φ_corot x =
        S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) (z₀ (x 1) (x 2)) +
          (S₀.ε_K * x 0) • basisVec4 0 :=
    fun x => stationaryFlow4_eq_add_smul _ _
  have hΦ_maps_inv : MapsTo Φ_corot U_corot Uinv := by
    intro x hx
    have hz_inv : z₀ (x 1) (x 2) ∈ Uinv := hx.2
    have hz_col : z₀ (x 1) (x 2) ∈ Ucol := hUinv_sub_col hz_inv
    change spatialProj4 (Φ_corot x) ∈ E_col.W_inv
    have hsp : spatialProj4 (Φ_corot x) =
        spatialProj4 (S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) (z₀ (x 1) (x 2))) := by
      ext i; simp [Φ_corot, stationaryFlow4, spatialProj4]
    rw [hsp, S₀.spatialProj4_Φ_col _ hz_col]
    exact E_col.W_inv_flow_invariant _ _ hz_inv
  have hΦ_col_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Vec4 => S₀.Φ_col q.1 q.2) ((Set.univ : Set ℝ) ×ˢ Ucol) :=
    contDiffOn_pi.mpr fun μ => S₀.periodic_collar_flow.flow_smooth μ
  have hz₀_U_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => z₀ (x 1) (x 2)) U_corot := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × ℝ => z₀ p.1 p.2) ∘ fun x : Vec4 => (x 1, x 2)) U_corot
    exact hz₀_prod_cd.comp
      ((coordCLM4 1).contDiff.contDiffOn.prodMk (coordCLM4 2).contDiff.contDiffOn)
      fun _ hx => hx.1
  have hΦ_cd_corot : ContDiffOn ℝ (⊤ : ℕ∞) Φ_corot U_corot := by
    have hang_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => x 3 - S₀.ε_K * S₀.Ω_rot * x 0) U_corot :=
      (coordCLM4 3).contDiff.contDiffOn.sub
        (contDiffOn_const.mul (coordCLM4 0).contDiff.contDiffOn)
    have hfl_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) (z₀ (x 1) (x 2))) U_corot := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun q : ℝ × Vec4 => S₀.Φ_col q.1 q.2) ∘
          fun x : Vec4 => (x 3 - S₀.ε_K * S₀.Ω_rot * x 0, z₀ (x 1) (x 2))) U_corot
      exact hΦ_col_joint_cd.comp (hang_cd.prodMk hz₀_U_cd)
        fun _ hx => ⟨trivial, hUinv_sub_col hx.2⟩
    have hsh_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => (S₀.ε_K * x 0) • basisVec4 0) U_corot :=
      (contDiffOn_const.mul (coordCLM4 0).contDiff.contDiffOn).smul contDiffOn_const
    exact (hfl_cd.add hsh_cd).congr fun x _ => hΦ_eq_add x
  -- Local frame `E a R s` at `z₀ R s` pushed forward by `S₀.Φ_col`:
  let E : Fin 4 → ℝ → ℝ → Vec4
    | 0, R, s => S₀.orientedGen4 (z₀ R s)
    | 1, R, s => S₀.outwardNull4 (σ_u s) + R • S₀.transverseAccel2 (σ_u s)
    | 2, R, s =>
        fderiv ℝ S₀.horizonEmbed4 (σ_u s) (S₀.horizonMeridionalVec3 (σ_u s)) +
        R • fderiv ℝ S₀.outwardNull4 (σ_u s) (S₀.horizonMeridionalVec3 (σ_u s)) +
        ((1 / 2 : ℝ) * R ^ 2) •
          fderiv ℝ S₀.transverseAccel2 (σ_u s) (S₀.horizonMeridionalVec3 (σ_u s))
    | 3, R, s => S₀.Z_col (z₀ R s)
  have hΦ_col_d : ∀ (α : ℝ) {z : Vec4}, z ∈ Ucol → DifferentiableAt ℝ (S₀.Φ_col α) z := by
    intro α z hz
    have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => S₀.Φ_col q.1 q.2) (α, z) :=
      hΦ_col_joint_cd.contDiffAt ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hz⟩)
    exact ((hp_cd.comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hfd_basis : ∀ {x : Vec4}, x ∈ U_corot → ∀ a : Fin 4,
      fderiv ℝ Φ_corot x (basisVec4 a) =
        fderiv ℝ (S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0)) (z₀ (x 1) (x 2))
          (E a (x 1) (x 2)) := by
    intro x hx a
    let α := x 3 - S₀.ε_K * S₀.Ω_rot * x 0
    let z := z₀ (x 1) (x 2)
    have hz : z ∈ Ucol := hUinv_sub_col hx.2
    have hu : x 2 ∈ I_u := hx.1.2
    let y := S₀.Φ_col α z
    have hy : y ∈ Ucol := S₀.periodic_collar_flow.flow_maps α z hz
    have hΦ_d : DifferentiableAt ℝ Φ_corot x :=
      (((hΦ_cd_corot.contDiffAt (hU_corot_open.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hlhs : HasDerivAt (fun t : ℝ => Φ_corot (x + t • basisVec4 a))
        (fderiv ℝ Φ_corot x (basisVec4 a)) 0 := by
      have hat : HasFDerivAt Φ_corot (fderiv ℝ Φ_corot x) (x + (0 : ℝ) • basisVec4 a) := by
        simp only [zero_smul, add_zero]; exact hΦ_d.hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x a 0)
    fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlhs ⊢
    · have heq : (fun t : ℝ => Φ_corot (x + t • basisVec4 0)) =
          fun t : ℝ => S₀.Φ_col ((-S₀.ε_K * S₀.Ω_rot) * t) y +
            (S₀.ε_K * (x 0 + t)) • basisVec4 0 := by
        ext t μ; rw [hΦ_eq_add]
        have hc0 : (x + t • basisVec4 0) 0 = x 0 + t := by simp [basisVec4]
        have hc1 : (x + t • basisVec4 0) 1 = x 1 := by simp [basisVec4]
        have hc2 : (x + t • basisVec4 0) 2 = x 2 := by simp [basisVec4]
        have hc3 : (x + t • basisVec4 0) 3 = x 3 := by simp [basisVec4]
        rw [hc0, hc1, hc2, hc3]
        have hang : x 3 - S₀.ε_K * S₀.Ω_rot * (x 0 + t) = (-S₀.ε_K * S₀.Ω_rot) * t + α := by
          dsimp only [α]; ring
        rw [hang, S₀.periodic_collar_flow.flow_add _ _ z hz]
      have hd_fl : HasDerivAt (fun t : ℝ => S₀.Φ_col ((-S₀.ε_K * S₀.Ω_rot) * t) y)
          ((-S₀.ε_K * S₀.Ω_rot) • S₀.Z_col y) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => (-S₀.ε_K * S₀.Ω_rot) * t) (-S₀.ε_K * S₀.Ω_rot) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-S₀.ε_K * S₀.Ω_rot)
        have hat : HasDerivAt (fun s : ℝ => S₀.Φ_col s y) (S₀.Z_col y)
            ((-S₀.ε_K * S₀.Ω_rot) * 0) := by
          rw [mul_zero]; exact S₀.hasDerivAt_Φ_col_zero hy
        have hc := hat.hasFDerivAt.comp_hasDerivAt 0 hlin
        change HasDerivAt (fun t : ℝ => S₀.Φ_col ((-S₀.ε_K * S₀.Ω_rot) * t) y) _ 0 at hc
        simpa only [ContinuousLinearMap.toSpanSingleton_apply] using hc
      have hd_sh : HasDerivAt (fun t : ℝ => (S₀.ε_K * (x 0 + t)) • basisVec4 0)
          (S₀.ε_K • basisVec4 0) 0 := by
        have hl : HasDerivAt (fun t : ℝ => S₀.ε_K * (x 0 + t)) S₀.ε_K 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul S₀.ε_K
        simpa using hl.smul_const (basisVec4 0)
      rw [heq] at hlhs
      rw [hlhs.unique (hd_fl.add hd_sh)]
      dsimp only [E]
      rw [S₀.fderiv_Φ_col_orientedGen4 α hz]
      ext μ
      simp only [orientedGen4, rawGen4, stationaryVec4, y, z,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have heq : (fun t : ℝ => Φ_corot (x + t • basisVec4 1)) =
          fun t : ℝ => S₀.Φ_col α (z₀ (x 1 + t) (x 2)) + (S₀.ε_K * x 0) • basisVec4 0 := by
        ext t μ; rw [hΦ_eq_add]
        have hc0 : (x + t • basisVec4 1) 0 = x 0 := by simp [basisVec4]
        have hc1 : (x + t • basisVec4 1) 1 = x 1 + t := by simp [basisVec4]
        have hc2 : (x + t • basisVec4 1) 2 = x 2 := by simp [basisVec4]
        have hc3 : (x + t • basisVec4 1) 3 = x 3 := by simp [basisVec4]
        rw [hc0, hc1, hc2, hc3]
      have hz_hd : HasDerivAt (fun t : ℝ => z₀ (x 1 + t) (x 2)) (E 1 (x 1) (x 2)) 0 := by
        apply hasDerivAt_vec4_of_coords
        intro μ
        have hat : HasFDerivAt (fun s : ℝ => z₀ s (x 2) μ)
            (ContinuousLinearMap.toSpanSingleton ℝ
              (S₀.outwardNull4 (σ_u (x 2)) μ + x 1 * S₀.transverseAccel2 (σ_u (x 2)) μ))
            (x 1 + 0) := by
          rw [add_zero]
          exact (S₀.hasDerivAt_transverseJet4_coord (σ_u (x 2)) (x 1) μ).hasFDerivAt
        have hlin : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x 1)
        have hc := hat.comp_hasDerivAt 0 hlin
        change HasDerivAt (fun t : ℝ => z₀ (x 1 + t) (x 2) μ) _ 0 at hc
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_mul, E,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc
      have hat_Φ : HasFDerivAt (S₀.Φ_col α) (fderiv ℝ (S₀.Φ_col α) z) (z₀ (x 1 + 0) (x 2)) := by
        rw [add_zero]; exact (hΦ_col_d α hz).hasFDerivAt
      rw [heq] at hlhs
      exact hlhs.unique ((hat_Φ.comp_hasDerivAt 0 hz_hd).add_const ((S₀.ε_K * x 0) • basisVec4 0))
    · have heq : (fun t : ℝ => Φ_corot (x + t • basisVec4 2)) =
          fun t : ℝ => S₀.Φ_col α (z₀ (x 1) (x 2 + t)) + (S₀.ε_K * x 0) • basisVec4 0 := by
        ext t μ; rw [hΦ_eq_add]
        have hc0 : (x + t • basisVec4 2) 0 = x 0 := by simp [basisVec4]
        have hc1 : (x + t • basisVec4 2) 1 = x 1 := by simp [basisVec4]
        have hc2 : (x + t • basisVec4 2) 2 = x 2 + t := by simp [basisVec4]
        have hc3 : (x + t • basisVec4 2) 3 = x 3 := by simp [basisVec4]
        rw [hc0, hc1, hc2, hc3]
      have hσ_t_hd : HasDerivAt (fun t : ℝ => σ_u (x 2 + t))
          (S₀.horizonMeridionalVec3 (σ_u (x 2))) 0 := by
        have hat : HasFDerivAt σ_u
            (ContinuousLinearMap.toSpanSingleton ℝ (S₀.horizonMeridionalVec3 (σ_u (x 2))))
            (x 2 + 0) := by
          rw [add_zero]; exact (hσ_hd (x 2) hu).hasFDerivAt
        have hlin : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x 2)
        have hc := hat.comp_hasDerivAt 0 hlin
        change HasDerivAt (fun t : ℝ => σ_u (x 2 + t)) _ 0 at hc
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hc
      have hemb_d : DifferentiableAt ℝ S₀.horizonEmbed4 (σ_u (x 2)) :=
        (((S₀.contDiffOn_horizonEmbed4.contDiffAt
          (S₀.isOpen_sphereShell3.mem_nhds (hσ_ssh hu))).of_le
          (by simp)).differentiableAt one_ne_zero)
      have hL_d : DifferentiableAt ℝ S₀.outwardNull4 (σ_u (x 2)) :=
        (((S₀.contDiffOn_outwardNull4.contDiffAt
          (S₀.isOpen_outwardShell3.mem_nhds (hσ_osh hu))).of_le
          (by simp)).differentiableAt one_ne_zero)
      have ha2_d : DifferentiableAt ℝ S₀.transverseAccel2 (σ_u (x 2)) :=
        (((S₀.contDiffOn_transverseAccel2.contDiffAt
          (S₀.isOpen_outwardShell3.mem_nhds (hσ_osh hu))).of_le
          (by simp)).differentiableAt one_ne_zero)
      have hd_emb : HasDerivAt (fun t : ℝ => S₀.horizonEmbed4 (σ_u (x 2 + t)))
          (fderiv ℝ S₀.horizonEmbed4 (σ_u (x 2)) (S₀.horizonMeridionalVec3 (σ_u (x 2)))) 0 := by
        have hat : HasFDerivAt S₀.horizonEmbed4 (fderiv ℝ S₀.horizonEmbed4 (σ_u (x 2)))
            (σ_u (x 2 + 0)) := by rw [add_zero]; exact hemb_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S₀.horizonEmbed4)
          (f := fun t : ℝ => σ_u (x 2 + t)) hat hσ_t_hd
      have hd_L : HasDerivAt (fun t : ℝ => S₀.outwardNull4 (σ_u (x 2 + t)))
          (fderiv ℝ S₀.outwardNull4 (σ_u (x 2)) (S₀.horizonMeridionalVec3 (σ_u (x 2)))) 0 := by
        have hat : HasFDerivAt S₀.outwardNull4 (fderiv ℝ S₀.outwardNull4 (σ_u (x 2)))
            (σ_u (x 2 + 0)) := by rw [add_zero]; exact hL_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S₀.outwardNull4)
          (f := fun t : ℝ => σ_u (x 2 + t)) hat hσ_t_hd
      have hd_a2 : HasDerivAt (fun t : ℝ => S₀.transverseAccel2 (σ_u (x 2 + t)))
          (fderiv ℝ S₀.transverseAccel2 (σ_u (x 2)) (S₀.horizonMeridionalVec3 (σ_u (x 2)))) 0 := by
        have hat : HasFDerivAt S₀.transverseAccel2 (fderiv ℝ S₀.transverseAccel2 (σ_u (x 2)))
            (σ_u (x 2 + 0)) := by rw [add_zero]; exact ha2_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S₀.transverseAccel2)
          (f := fun t : ℝ => σ_u (x 2 + t)) hat hσ_t_hd
      have hz_hd : HasDerivAt (fun t : ℝ => z₀ (x 1) (x 2 + t)) (E 2 (x 1) (x 2)) 0 :=
        (hd_emb.add (hd_L.const_smul (x 1))).add (hd_a2.const_smul ((1 / 2 : ℝ) * x 1 ^ 2))
      have hat_Φ : HasFDerivAt (S₀.Φ_col α) (fderiv ℝ (S₀.Φ_col α) z) (z₀ (x 1) (x 2 + 0)) := by
        rw [add_zero]; exact (hΦ_col_d α hz).hasFDerivAt
      rw [heq] at hlhs
      exact hlhs.unique ((hat_Φ.comp_hasDerivAt 0 hz_hd).add_const ((S₀.ε_K * x 0) • basisVec4 0))
    · have heq : (fun t : ℝ => Φ_corot (x + t • basisVec4 3)) =
          fun t : ℝ => S₀.Φ_col t y + (S₀.ε_K * x 0) • basisVec4 0 := by
        ext t μ; rw [hΦ_eq_add]
        have hc0 : (x + t • basisVec4 3) 0 = x 0 := by simp [basisVec4]
        have hc1 : (x + t • basisVec4 3) 1 = x 1 := by simp [basisVec4]
        have hc2 : (x + t • basisVec4 3) 2 = x 2 := by simp [basisVec4]
        have hc3 : (x + t • basisVec4 3) 3 = x 3 + t := by simp [basisVec4]
        rw [hc0, hc1, hc2, hc3]
        have hang : x 3 + t - S₀.ε_K * S₀.Ω_rot * x 0 = t + α := by dsimp only [α]; ring
        rw [hang, S₀.periodic_collar_flow.flow_add t α z hz]
      rw [heq] at hlhs
      rw [hlhs.unique ((S₀.hasDerivAt_Φ_col_zero hy).add_const ((S₀.ε_K * x 0) • basisVec4 0))]
      dsimp only [E, y, z]
      exact (S₀.fderiv_Φ_col_Z_col α hz).symm
  -- 2. Pullback metric `h = pullbackSym2_4 Φ_corot S₀.g`, `(x 0, x 3)`-independence, & open `U_src`:
  have hΦ_qu₀ : Φ_corot q_u₀ = p_w := by
    rw [hΦ_eq_add]
    have hc0 : q_u₀ 0 = 0 := rfl
    have hc1 : q_u₀ 1 = 0 := rfl
    have hc2 : q_u₀ 2 = u₀ := rfl
    have hc3 : q_u₀ 3 = 0 := rfl
    rw [hc0, hc1, hc2, hc3]
    simp only [mul_zero, sub_zero, zero_smul, add_zero]
    dsimp only [z₀]; rw [S₀.transverseJet4_zero]
    exact S₀.periodic_collar_flow.flow_zero p_w hp_col
  have hJ_qu₀ : jacobianMat4 Φ_corot q_u₀ = corotHorizonFrameMat4 S₀ w := by
    have hΦ_d_qu : DifferentiableAt ℝ Φ_corot q_u₀ :=
      (((hΦ_cd_corot.contDiffAt (hU_corot_open.mem_nhds hqu₀_corot)).of_le
        (by simp)).differentiableAt one_ne_zero)
    ext μ b
    rw [jacobianMat4_eq_fderiv_apply hΦ_d_qu μ b, hfd_basis hqu₀_corot b]
    have hc0 : q_u₀ 0 = 0 := rfl
    have hc1 : q_u₀ 1 = 0 := rfl
    have hc2 : q_u₀ 2 = u₀ := rfl
    have hc3 : q_u₀ 3 = 0 := rfl
    rw [hc0, hc1, hc2, hc3]
    simp only [mul_zero, sub_zero]
    have hz00 : z₀ 0 u₀ = p_w := S₀.transverseJet4_zero w
    have hid_Φ : fderiv ℝ (S₀.Φ_col 0) p_w = ContinuousLinearMap.id ℝ Vec4 := by
      have hev_id : S₀.Φ_col 0 =ᶠ[nhds p_w] id := by
        filter_upwards [hUcol_open.mem_nhds hp_col] with z hz
        exact S₀.periodic_collar_flow.flow_zero z hz
      rw [hev_id.fderiv_eq, fderiv_id]
    rw [hz00, hid_Φ, ContinuousLinearMap.id_apply]
    fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, E, corotHorizonFrameMat4]
    · rw [hz00]; rfl
    · simp [w]
    · simp [w]
    · rw [hz00]; rfl
  have hJ_entry_cd : ∀ m d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => jacobianMat4 Φ_corot x m d) U_corot :=
    fun m d => contDiffOn_pderiv4_top d hU_corot_open
      ((coordCLM4 m).contDiff.comp_contDiffOn hΦ_cd_corot)
  have hJ_det_cont : ContinuousOn (fun x => (jacobianMat4 Φ_corot x).det) U_corot := by
    have hfn : (fun x => (jacobianMat4 Φ_corot x).det) = fun x =>
        ∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (((jacobianMat4 Φ_corot x (σ 0) 0 * jacobianMat4 Φ_corot x (σ 1) 1) *
              jacobianMat4 Φ_corot x (σ 2) 2) * jacobianMat4 Φ_corot x (σ 3) 3) := by
      ext x; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
        simp [hσ, Fin.prod_univ_four, mul_assoc]
    rw [hfn]
    exact (ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul
        ((((hJ_entry_cd (σ 0) 0).mul (hJ_entry_cd (σ 1) 1)).mul (hJ_entry_cd (σ 2) 2)).mul
          (hJ_entry_cd (σ 3) 3))).continuousOn
  let U_src : Set Vec4 :=
    (U_corot ∩ Φ_corot ⁻¹' Uball') ∩ (fun x => (jacobianMat4 Φ_corot x).det) ⁻¹' {(0 : ℝ)}ᶜ
  have hU_src_open : IsOpen U_src :=
    (hJ_det_cont.mono Set.inter_subset_left).isOpen_inter_preimage
      (hΦ_cd_corot.continuousOn.isOpen_inter_preimage hU_corot_open hUball'_open)
      isOpen_compl_singleton
  obtain ⟨hdet_qu₀_ne, hdet_qu₀_sgn⟩ := G_tw.corot_frame_sign w hw_reg
  have hqu₀_src : q_u₀ ∈ U_src :=
    ⟨⟨hqu₀_corot, by change Φ_corot q_u₀ ∈ Uball'; rwa [hΦ_qu₀]⟩,
     by change (jacobianMat4 Φ_corot q_u₀).det ≠ 0; rwa [hJ_qu₀]⟩
  have hU_src_sub_corot : U_src ⊆ U_corot := fun _ hx => hx.1.1
  have hJ_src_unit : ∀ x ∈ U_src, IsUnit (jacobianMat4 Φ_corot x).det :=
    fun _ hx => isUnit_iff_ne_zero.mpr hx.2
  have hΦ_src_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_corot U_src := hΦ_cd_corot.mono hU_src_sub_corot
  have hΦ_src_maps : MapsTo Φ_corot U_src Uext :=
    fun _ hx => hUinv_sub_ext (hΦ_maps_inv hx.1.1)
  have hΦ_src_ball' : MapsTo Φ_corot U_src Uball' := fun _ hx => hx.1.2
  have hgU : IsSmoothLorentzianMetric4 S₀.g Uext :=
    { open_domain := hUext_open
      smooth := fun μ ν => (S₀.vacuum.smooth μ ν).mono hUext_sub_Ω
      lorentzian := fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx) }
  let K_src : VecField4 := fun _ => basisVec4 0
  let X_src : VecField4 := fun _ => basisVec4 3
  -- Pushforwards `K_src ↦ S₀.orientedGen4` and `X_src ↦ E_col.Z_ext` on `U_src`:
  have hZ_stat_col : ∀ (s : ℝ) {z : Vec4}, z ∈ Ucol →
      S₀.Z_col (stationaryFlow4 s z) = S₀.Z_col z := by
    intro s z hz; ext μ
    have hzs : stationaryFlow4 s z ∈ Ucol := by
      change spatialProj4 (stationaryFlow4 s z) ∈ S₀.W_col
      have hsp : spatialProj4 (stationaryFlow4 s z) = spatialProj4 z := by
        ext i; simp [stationaryFlow4, spatialProj4]
      rw [hsp]; exact hz
    rw [← S₀.periodic_collar_flow.flow_generator _ hzs μ,
        ← S₀.periodic_collar_flow.flow_generator _ hz μ]
    have hfl : (fun θ : ℝ => S₀.Φ_col θ (stationaryFlow4 s z) μ) =
        fun θ : ℝ => S₀.Φ_col θ z μ + (s • basisVec4 0 : Vec4) μ := by
      ext θ; rw [S₀.periodic_collar_flow.flow_stationary θ s z hz, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hpush_K : ∀ x ∈ U_src,
      (jacobianMat4 Φ_corot x).mulVec (K_src x) = S₀.orientedGen4 (Φ_corot x) := by
    intro x hx
    have hΦ_d : DifferentiableAt ℝ Φ_corot x :=
      ((hΦ_src_cd.contDiffAt (hU_src_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hmv : (jacobianMat4 Φ_corot x).mulVec (K_src x) = fderiv ℝ Φ_corot x (basisVec4 0) := by
      ext μ; rw [← jacobianMat4_eq_fderiv_apply hΦ_d μ 0]
      simp [K_src, Matrix.mulVec, dotProduct]
    rw [hmv, hfd_basis hx.1.1 0]
    let α := x 3 - S₀.ε_K * S₀.Ω_rot * x 0
    have hz : z₀ (x 1) (x 2) ∈ Ucol := hUinv_sub_col hx.1.1.2
    have hy : S₀.Φ_col α (z₀ (x 1) (x 2)) ∈ Ucol := S₀.periodic_collar_flow.flow_maps α _ hz
    dsimp only [E]
    rw [S₀.fderiv_Φ_col_orientedGen4 α hz]
    unfold orientedGen4 rawGen4
    ext μ; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    dsimp only [Φ_corot, α]
    rw [hZ_stat_col (S₀.ε_K * x 0) hy]; rfl
  have hpush_X : ∀ x ∈ U_src,
      (jacobianMat4 Φ_corot x).mulVec (X_src x) = E_col.Z_ext (Φ_corot x) := by
    intro x hx
    have hΦ_d : DifferentiableAt ℝ Φ_corot x :=
      ((hΦ_src_cd.contDiffAt (hU_src_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hmv : (jacobianMat4 Φ_corot x).mulVec (X_src x) = fderiv ℝ Φ_corot x (basisVec4 3) := by
      ext μ; rw [← jacobianMat4_eq_fderiv_apply hΦ_d μ 3]
      simp [X_src, Matrix.mulVec, dotProduct]
    rw [hmv, hfd_basis hx.1.1 3]
    let α := x 3 - S₀.ε_K * S₀.Ω_rot * x 0
    have hz : z₀ (x 1) (x 2) ∈ Ucol := hUinv_sub_col hx.1.1.2
    have hy : S₀.Φ_col α (z₀ (x 1) (x 2)) ∈ Ucol := S₀.periodic_collar_flow.flow_maps α _ hz
    dsimp only [E]
    rw [S₀.fderiv_Φ_col_Z_col α hz, E_col.agrees_Z_on_W_inv (Φ_corot x) (hΦ_maps_inv hx.1.1)]
    dsimp only [Φ_corot, α]
    exact (hZ_stat_col (S₀.ε_K * x 0) hy).symm
  -- Smoothness of `S₀.orientedGen4` on `Uext`? Wait: restrict `U_dst := Uinv` so `orientedGen4` is `C^∞`!
  have hg_inv : IsSmoothLorentzianMetric4 S₀.g Uinv :=
    { open_domain := hUinv_open
      smooth := fun μ ν => (S₀.vacuum.smooth μ ν).mono (hUinv_sub_ext.trans hUext_sub_Ω)
      lorentzian := fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω (hUinv_sub_ext hx)) }
  have hK_dst_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S₀.orientedGen4 y μ) Uinv := by
    intro μ
    unfold orientedGen4 rawGen4
    exact contDiffOn_const.mul
      (contDiffOn_const.sub
        (contDiffOn_const.mul ((S₀.periodic_collar_flow.killing.smooth μ).mono hUinv_sub_col)))
  have hZ_dst_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => E_col.Z_ext y μ) Uinv :=
    fun μ => (E_col.periodic_flow.killing.smooth μ).mono hUinv_sub_ext
  have hΦ_src_inv : MapsTo Φ_corot U_src Uinv := fun _ hx => hΦ_maps_inv hx.1.1
  let h : Sym2Field4 := pullbackSym2_4 Φ_corot S₀.g
  have hh_lor : IsSmoothLorentzianMetric4 h U_src :=
    isSmoothLorentzianMetric4_pullback_on hU_src_open hg_inv hΦ_src_cd hΦ_src_inv hJ_src_unit
  have hh_cd_corot : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => h x a b) U_corot := by
    intro a b
    have hfn : (fun x => h x a b) = fun x =>
        ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 Φ_corot x m a * S₀.g (Φ_corot x) m n * jacobianMat4 Φ_corot x n b := by
      ext x; exact pullbackSym2_4_apply Φ_corot S₀.g x a b
    rw [hfn]
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ =>
      ((hJ_entry_cd m a).mul
        (((S₀.vacuum.smooth m n).mono (hUinv_sub_ext.trans hUext_sub_Ω)).comp
          hΦ_cd_corot hΦ_maps_inv)).mul (hJ_entry_cd n b)
  have hh_formula : ∀ {x : Vec4}, x ∈ U_corot → ∀ a b : Fin 4,
      h x a b = bilinForm4 (S₀.g (z₀ (x 1) (x 2))) (E a (x 1) (x 2)) (E b (x 1) (x 2)) := by
    intro x hx a b
    have hΦ_d : DifferentiableAt ℝ Φ_corot x :=
      ((hΦ_cd_corot.contDiffAt (hU_corot_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    let α := x 3 - S₀.ε_K * S₀.Ω_rot * x 0
    have hz : z₀ (x 1) (x 2) ∈ Ucol := hUinv_sub_col hx.2
    have hy_Ω : S₀.Φ_col α (z₀ (x 1) (x 2)) ∈ stationaryCylinder4 S₀.Ω₃ :=
      S₀.W_col_sub (S₀.periodic_collar_flow.flow_maps α _ hz)
    dsimp only [h]; rw [pullbackSym2_4_apply]
    have hrew :
        (∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 Φ_corot x m a * S₀.g (Φ_corot x) m n * jacobianMat4 Φ_corot x n b) =
        bilinForm4 (S₀.g (Φ_corot x))
          (fderiv ℝ Φ_corot x (basisVec4 a)) (fderiv ℝ Φ_corot x (basisVec4 b)) := by
      unfold bilinForm4
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [jacobianMat4_eq_fderiv_apply hΦ_d m a, jacobianMat4_eq_fderiv_apply hΦ_d n b]
    rw [hrew]
    have hg_eq : S₀.g (Φ_corot x) = S₀.g (S₀.Φ_col α (z₀ (x 1) (x 2))) :=
      S₀.g_stationaryFlow4_eq (S₀.ε_K * x 0) hy_Ω
    rw [hg_eq, hfd_basis hx a, hfd_basis hx b]
    exact S₀.Φ_col_isometry α hz (E a (x 1) (x 2)) (E b (x 1) (x 2))
  have hh_indep : ∀ x ∈ U_corot, h x = h ![0, x 1, x 2, 0] := by
    intro x hx; ext a b
    have hx0 : (![0, x 1, x 2, 0] : Vec4) ∈ U_corot := (hU_cyl x).mp hx
    rw [hh_formula hx a b, hh_formula hx0 a b]; rfl
  have hh_0 : ∀ u ∈ I_u, h ![0, 0, u, 0] = corotHorizonMat4 (S₀.horizonOrbitNormSq3 (σ_u u)) := by
    intro u hu
    let w_u := σ_u u
    have hwu_reg : w_u ∈ S₀.regSphere3 := hσ_reg u hu
    have hJ_u : jacobianMat4 Φ_corot ![0, 0, u, 0] = corotHorizonFrameMat4 S₀ w_u := by
      have hqu_c : (![0, 0, u, 0] : Vec4) ∈ U_corot := hq_mem_corot u hu
      have hΦ_d : DifferentiableAt ℝ Φ_corot ![0, 0, u, 0] :=
        ((hΦ_cd_corot.contDiffAt (hU_corot_open.mem_nhds hqu_c)).of_le
          (by simp)).differentiableAt one_ne_zero
      ext μ b
      rw [jacobianMat4_eq_fderiv_apply hΦ_d μ b, hfd_basis hqu_c b]
      have hz00 : z₀ 0 u = S₀.horizonEmbed4 w_u := S₀.transverseJet4_zero w_u
      have hp_col_u : S₀.horizonEmbed4 w_u ∈ Ucol := S₀.horizonEmbed4_maps_collar (hσ_ssh hu)
      have hid_Φ : fderiv ℝ (S₀.Φ_col 0) (S₀.horizonEmbed4 w_u) =
          ContinuousLinearMap.id ℝ Vec4 := by
        have hev_id : S₀.Φ_col 0 =ᶠ[nhds (S₀.horizonEmbed4 w_u)] id := by
          filter_upwards [hUcol_open.mem_nhds hp_col_u] with z hz
          exact S₀.periodic_collar_flow.flow_zero z hz
        rw [hev_id.fderiv_eq, fderiv_id]
      have hc0 : (![0, 0, u, 0] : Vec4) 0 = 0 := rfl
      have hc1 : (![0, 0, u, 0] : Vec4) 1 = 0 := rfl
      have hc2 : (![0, 0, u, 0] : Vec4) 2 = u := rfl
      have hc3 : (![0, 0, u, 0] : Vec4) 3 = 0 := rfl
      rw [hc0, hc1, hc2, hc3]; simp only [mul_zero, sub_zero]
      rw [hz00, hid_Φ, ContinuousLinearMap.id_apply]
      fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, E,
        corotHorizonFrameMat4, w_u]
      · rw [hz00]; rfl
      · simp
      · simp
      · rw [hz00]; rfl
    have hΦ_u : Φ_corot ![0, 0, u, 0] = S₀.horizonEmbed4 w_u := by
      rw [hΦ_eq_add]
      have hc0 : (![0, 0, u, 0] : Vec4) 0 = 0 := rfl
      have hc1 : (![0, 0, u, 0] : Vec4) 1 = 0 := rfl
      have hc2 : (![0, 0, u, 0] : Vec4) 2 = u := rfl
      have hc3 : (![0, 0, u, 0] : Vec4) 3 = 0 := rfl
      rw [hc0, hc1, hc2, hc3]; simp only [mul_zero, sub_zero, zero_smul, add_zero]
      dsimp only [z₀]; rw [S₀.transverseJet4_zero]
      exact S₀.periodic_collar_flow.flow_zero _ (S₀.horizonEmbed4_maps_collar (hσ_ssh hu))
    change (jacobianMat4 Φ_corot ![0, 0, u, 0]).transpose *
        S₀.g (Φ_corot ![0, 0, u, 0]) * jacobianMat4 Φ_corot ![0, 0, u, 0] = _
    rw [hJ_u, hΦ_u]
    exact corotHorizonFrameMat4_gram_eq S₀ hwu_reg
  -- 3. Transverse `s`-derivatives of `h_{00}`, `h_{02}`, `h_{03}` at `![0, 0, u, 0]`:
  have hray_pre_corot : ∀ {u : ℝ}, u ∈ I_u →
      (fun s : ℝ => (![0, s, u, 0] : Vec4)) ⁻¹' U_corot ∈ nhds (0 : ℝ) := by
    intro u hu
    have hrc : Continuous (fun s : ℝ => (![0, s, u, 0] : Vec4)) := by
      apply continuous_pi; intro k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      · exact continuous_const
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    exact hrc.continuousAt.preimage_mem_nhds (hU_corot_open.mem_nhds (hq_mem_corot u hu))
  -- First and second transverse `s`-derivatives of `h_{00}`, `h_{02}`, `h_{03}` at `![0, 0, u, 0]`:
  have hd1_h00 : ∀ u ∈ I_u, deriv (fun s : ℝ => h ![0, s, u, 0] 0 0) 0 = 0 := by
    intro u hu
    have hw_u : σ_u u ∈ unitSphere3 := (hσ_reg u hu).1
    have hp_col_u : S₀.horizonEmbed4 (σ_u u) ∈ Ucol := S₀.horizonEmbed4_maps_collar (hσ_ssh hu)
    have hev : (fun s : ℝ => h ![0, s, u, 0] 0 0) =ᶠ[nhds 0]
        fun s : ℝ => killingNorm4 S₀.orientedGen4 S₀.g (S₀.transverseJet4 (σ_u u) s) := by
      filter_upwards [hray_pre_corot hu] with s hs
      rw [hh_formula hs 0 0]; rfl
    rw [hev.deriv_eq]
    have hkn_d : DifferentiableAt ℝ (killingNorm4 S₀.orientedGen4 S₀.g)
        (S₀.transverseJet4 (σ_u u) 0) := by
      rw [S₀.transverseJet4_zero]
      exact ((S₀.contDiffOn_killingNorm_orientedGen4.contDiffAt
        (hUcol_open.mem_nhds hp_col_u)).of_le (by simp)).differentiableAt one_ne_zero
    have hc := hasDerivAt_comp_vec4_curve hkn_d
      (fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord (σ_u u) 0 ν)
    rw [S₀.transverseJet4_zero] at hc
    rw [hc.deriv]
    exact Finset.sum_eq_zero fun ν _ => by
      rw [S₀.pderiv4_killingNorm_orientedGen4_horizon hw_u ν, mul_zero]
  have hd2_h00 : ∀ u ∈ I_u,
      deriv (deriv (fun s : ℝ => h ![0, s, u, 0] 0 0)) 0 =
        -2 * S₀.horizonRedshiftCoeff3 (σ_u u) := by
    intro u hu
    have hw_u : σ_u u ∈ unitSphere3 := (hσ_reg u hu).1
    have hev : (fun s : ℝ => h ![0, s, u, 0] 0 0) =ᶠ[nhds 0]
        fun s : ℝ => killingNorm4 S₀.orientedGen4 S₀.g (S₀.transverseJet4 (σ_u u) s) := by
      filter_upwards [hray_pre_corot hu] with s hs
      rw [hh_formula hs 0 0]; rfl
    rw [hev.deriv.deriv_eq]
    have hjet_cd : ContDiff ℝ (⊤ : ℕ∞) (S₀.transverseJet4 (σ_u u)) :=
      S₀.contDiffOn_transverseJet4.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun _ => ⟨S₀.unitSphere3_sub_outwardShell3 hw_u, trivial⟩
    exact S₀.second_deriv_killingNorm_orientedGen4_along_curve hw_u one_pos
      (hjet_cd.contDiffOn.of_le (by simp)) (S₀.transverseJet4_zero (σ_u u))
      (fun μ => by simpa using S₀.deriv_transverseJet4_coord (σ_u u) 0 μ)
  have hd1_h02 : ∀ u ∈ I_u,
      deriv (fun s : ℝ => h ![0, s, u, 0] 0 2) 0 = S₀.horizonTwistMeridional3 (σ_u u) := by
    intro u hu
    let w_u := σ_u u
    let p_u := S₀.horizonEmbed4 w_u
    let L_u := S₀.outwardNull4 w_u
    let V_u := S₀.horizonMeridionalVec3 w_u
    have hp_col_u : p_u ∈ Ucol := S₀.horizonEmbed4_maps_collar (hσ_ssh hu)
    have hev : (fun s : ℝ => h ![0, s, u, 0] 0 2) =ᶠ[nhds 0]
        fun s : ℝ => ∑ μ : Fin 4,
          covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w_u s) μ * E 2 s u μ := by
      filter_upwards [hray_pre_corot hu] with s hs
      rw [hh_formula hs 0 2]
      unfold covectorLower4 bilinForm4
      have hgs := (S₀.vacuum.lorentzian _ (S₀.W_col_sub (hUinv_sub_col hs.2))).symm
      have hsym : ∀ a b : Fin 4, S₀.g (z₀ s u) a b = S₀.g (z₀ s u) b a := fun a b => by
        have := congr_fun (congr_fun hgs b) a
        simpa [Matrix.transpose_apply] using this
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      have hc1 : (![0, s, u, 0] : Vec4) 1 = s := rfl
      have hc2 : (![0, s, u, 0] : Vec4) 2 = u := rfl
      rw [hc1, hc2, hsym ν μ]; ring
    rw [hev.deriv_eq]
    have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun s : ℝ => covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w_u s) μ * E 2 s u μ)
          ((∑ ν : Fin 4, L_u ν *
              pderiv4 ν (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ) p_u) *
            fderiv ℝ S₀.horizonEmbed4 w_u V_u μ +
           covectorLower4 S₀.g S₀.orientedGen4 p_u μ *
            fderiv ℝ S₀.outwardNull4 w_u V_u μ) 0 := by
      intro μ
      have hcov_d : DifferentiableAt ℝ (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ)
          (S₀.transverseJet4 w_u 0) := by
        rw [S₀.transverseJet4_zero]
        exact (((S₀.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
          (hUcol_open.mem_nhds hp_col_u)).of_le (by simp)).differentiableAt one_ne_zero
      have hc1 := hasDerivAt_comp_vec4_curve hcov_d
        (fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w_u 0 ν)
      rw [S₀.transverseJet4_zero] at hc1
      have hsq0 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 *
          fderiv ℝ S₀.transverseAccel2 w_u V_u μ) 0 0 := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
          simpa [sq] using (hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))
        simpa using (hsq.const_mul (1 / 2 : ℝ)).mul_const (fderiv ℝ S₀.transverseAccel2 w_u V_u μ)
      have hc2 : HasDerivAt (fun s : ℝ => E 2 s u μ) (fderiv ℝ S₀.outwardNull4 w_u V_u μ) 0 := by
        dsimp only [E, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : HasDerivAt
            (fun s : ℝ => fderiv ℝ S₀.horizonEmbed4 w_u V_u μ +
              s * fderiv ℝ S₀.outwardNull4 w_u V_u μ)
            (fderiv ℝ S₀.outwardNull4 w_u V_u μ) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
            (fderiv ℝ S₀.outwardNull4 w_u V_u μ)).const_add (fderiv ℝ S₀.horizonEmbed4 w_u V_u μ)
        simpa only [add_zero] using h1.fun_add hsq0
      have hm := hc1.fun_mul hc2
      have hE20 : E 2 0 u μ = fderiv ℝ S₀.horizonEmbed4 w_u V_u μ := by
        dsimp only [E, w_u, V_u]; simp
      rw [S₀.transverseJet4_zero, hE20] at hm
      exact hm
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
    rw [hs.deriv, Finset.sum_add_distrib]; rfl
  have hd1_h03 : ∀ u ∈ I_u,
      deriv (fun s : ℝ => h ![0, s, u, 0] 0 3) 0 = S₀.horizonTwistAxial3 (σ_u u) := by
    intro u hu
    let w_u := σ_u u
    have hw_u : w_u ∈ unitSphere3 := (hσ_reg u hu).1
    have hw_ssh_u : w_u ∈ S₀.sphereShell3 := hσ_ssh hu
    let p_u := S₀.horizonEmbed4 w_u
    have hp_col_u : p_u ∈ Ucol := S₀.horizonEmbed4_maps_collar hw_ssh_u
    have hev : (fun s : ℝ => h ![0, s, u, 0] 0 3) =ᶠ[nhds 0]
        fun s : ℝ => ∑ μ : Fin 4,
          covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w_u s) μ *
            S₀.Z_col (S₀.transverseJet4 w_u s) μ := by
      filter_upwards [hray_pre_corot hu] with s hs
      rw [hh_formula hs 0 3]
      unfold covectorLower4 bilinForm4
      have hgs := (S₀.vacuum.lorentzian _ (S₀.W_col_sub (hUinv_sub_col hs.2))).symm
      have hsym : ∀ a b : Fin 4, S₀.g (z₀ s u) a b = S₀.g (z₀ s u) b a := fun a b => by
        have := congr_fun (congr_fun hgs b) a
        simpa [Matrix.transpose_apply] using this
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      have hc1 : (![0, s, u, 0] : Vec4) 1 = s := rfl
      have hc2 : (![0, s, u, 0] : Vec4) 2 = u := rfl
      rw [hc1, hc2, hsym ν μ]; ring
    rw [hev.deriv_eq]
    have hZ_d : DifferentiableAt ℝ S₀.Z_col p_u :=
      (((contDiffOn_pi.mpr S₀.periodic_collar_flow.killing.smooth).contDiffAt
        (hUcol_open.mem_nhds hp_col_u)).of_le (by simp)).differentiableAt one_ne_zero
    have hjet_hd : HasDerivAt (S₀.transverseJet4 w_u) (S₀.outwardNull4 w_u) 0 :=
      hasDerivAt_vec4_of_coords fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w_u 0 ν
    have hZ_jet_hd : HasDerivAt (fun s : ℝ => S₀.Z_col (S₀.transverseJet4 w_u s))
        (fderiv ℝ S₀.outwardNull4 w_u (S₀.sphereGen3 w_u)) 0 := by
      have hat : HasFDerivAt S₀.Z_col (fderiv ℝ S₀.Z_col p_u) (S₀.transverseJet4 w_u 0) := by
        rw [S₀.transverseJet4_zero]; exact hZ_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hjet_hd
      rwa [S₀.fderiv_Z_col_outwardNull4 hw_u] at hc
    have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun s : ℝ => covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w_u s) μ *
            S₀.Z_col (S₀.transverseJet4 w_u s) μ)
          ((∑ ν : Fin 4, S₀.outwardNull4 w_u ν *
              pderiv4 ν (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ) p_u) *
            fderiv ℝ S₀.horizonEmbed4 w_u (S₀.sphereGen3 w_u) μ +
           covectorLower4 S₀.g S₀.orientedGen4 p_u μ *
            fderiv ℝ S₀.outwardNull4 w_u (S₀.sphereGen3 w_u) μ) 0 := by
      intro μ
      have hcov_d : DifferentiableAt ℝ (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ)
          (S₀.transverseJet4 w_u 0) := by
        rw [S₀.transverseJet4_zero]
        exact (((S₀.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
          (hUcol_open.mem_nhds hp_col_u)).of_le (by simp)).differentiableAt one_ne_zero
      have hc1 := hasDerivAt_comp_vec4_curve hcov_d
        (fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w_u 0 ν)
      rw [S₀.transverseJet4_zero] at hc1
      have hc2 : HasDerivAt (fun s : ℝ => S₀.Z_col (S₀.transverseJet4 w_u s) μ)
          (fderiv ℝ S₀.outwardNull4 w_u (S₀.sphereGen3 w_u) μ) 0 :=
        (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hZ_jet_hd
      have hm := hc1.fun_mul hc2
      rw [S₀.transverseJet4_zero, S₀.Z_col_horizonEmbed4 hw_ssh_u] at hm
      exact hm
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
    rw [hs.deriv, Finset.sum_add_distrib]; rfl
  -- 4. Invoke `corot_weyl_form_ray_limits4` and `pderiv4_z4_eq_weylConjugateOneForm4`:
  have hh_symm : ∀ x ∈ U_corot, (h x).IsSymm := fun x hx =>
    isSymm_pullbackSym2_4 (hg_inv.lorentzian (Φ_corot x) (hΦ_maps_inv hx)).symm
  obtain ⟨hWh_pos_ev, hlim_weyl_a2, hlim_weyl_a1⟩ :=
    corot_weyl_form_ray_limits4 S A E_col G_tw hI_u hσ_reg hσ_hd hu₀ h
      hU_corot_open hU_src_open hq_mem_corot hqu₀_src hh_lor hh_cd_corot hh_symm hh_indep hh_0
      hd1_h00 hd2_h00 hd1_h02 hd1_h03
  let W_h : Vec4 → ℝ := orbitAreaInvariant4 K_src X_src h
  let γ : ℝ → Vec4 := fun s => ![0, s, u₀, 0]
  let y := G_tw.y_S w
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := by
    rw [contDiff_pi]; intro k; fin_cases k <;>
      simp only [γ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
    · exact contDiff_const
  have hγ0 : γ 0 = q_u₀ := rfl
  let z_4 : Vec4 → ℝ := fun y_v => z_raw (spatialProj4 y_v)
  have hz_4_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_4 Uball' :=
    hz_cd.comp contDiff_spatialProj4.contDiffOn fun _ hy => hy
  have hz_4_pderiv4 : ∀ y_v ∈ Uball',
      0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g
            (spacetimePoint4 0 (spatialProj4 y_v)) →
      ∀ σ : Fin 4,
        pderiv4 σ z_4 y_v =
          D_out.ε_z * weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext y_v σ :=
    fun _ hy hW σ =>
      pderiv4_z4_eq_weylConjugateOneForm4 S A E_col D_out hWball'_open hWball'_sub_Wball
        hβ_eq hz_cd hz_p3 hy hW σ
  -- Sign constancy `(jacobianMat4 Φ_corot (γ s)).det / |...| = G_tw.σ_J` near `s = 0`:
  have hsgn_ev : ∀ᶠ s in nhds (0 : ℝ),
      (jacobianMat4 Φ_corot (γ s)).det / |(jacobianMat4 Φ_corot (γ s)).det| = G_tw.σ_J := by
    have hca_det : ContinuousAt (fun s : ℝ => (jacobianMat4 Φ_corot (γ s)).det) 0 := by
      have h1 : ContinuousAt (fun x : Vec4 => (jacobianMat4 Φ_corot x).det) (γ 0) :=
        hJ_det_cont.continuousAt (hU_corot_open.mem_nhds hqu₀_corot)
      exact ContinuousAt.comp (g := fun x : Vec4 => (jacobianMat4 Φ_corot x).det) (f := γ)
        h1 hγ_cd.continuous.continuousAt
    have h0_det : (jacobianMat4 Φ_corot (γ 0)).det = (corotHorizonFrameMat4 S₀ w).det := by
      rw [hγ0, hJ_qu₀]
    rcases lt_or_gt_of_ne hdet_qu₀_ne with hneg | hpos
    · have hneg0 : (jacobianMat4 Φ_corot (γ 0)).det < 0 := h0_det ▸ hneg
      filter_upwards [hca_det.eventually (gt_mem_nhds hneg0)] with s hs_neg
      rw [← hdet_qu₀_sgn, abs_of_neg hs_neg, abs_of_neg hneg, div_neg, div_neg,
          div_self (ne_of_lt hs_neg), div_self (ne_of_lt hneg)]
    · have hpos0 : 0 < (jacobianMat4 Φ_corot (γ 0)).det := h0_det ▸ hpos
      filter_upwards [hca_det.eventually (lt_mem_nhds hpos0)] with s hs_pos
      rw [← hdet_qu₀_sgn, abs_of_pos hs_pos, abs_of_pos hpos,
          div_self (ne_of_gt hs_pos), div_self (ne_of_gt hpos)]
  let z_pb : Vec4 → ℝ := z_4 ∘ Φ_corot
  have hz_pb_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_pb U_src :=
    hz_4_cd.comp hΦ_src_cd hΦ_src_ball'
  have hp_zpb_ev : ∀ a : Fin 4, ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
      pderiv4 a z_pb (γ s) = σ_pole * weylConjugateOneForm4 h K_src X_src (γ s) a := by
    intro a
    have hpre_src : γ ⁻¹' U_src ∈ nhds (0 : ℝ) :=
      hγ_cd.continuous.continuousAt.preimage_mem_nhds (hU_src_open.mem_nhds hqu₀_src)
    filter_upwards [nhdsWithin_le_nhds hpre_src, nhdsWithin_le_nhds hsgn_ev, hWh_pos_ev]
      with s hs_src hsgn_s hWh_pos
    let y_s := Φ_corot (γ s)
    have hy_inv : y_s ∈ Uinv := hΦ_src_inv hs_src
    have hy_col : y_s ∈ Ucol := hUinv_sub_col hy_inv
    have hy_ball' : y_s ∈ Uball' := hΦ_src_ball' hs_src
    have hT_decomp_inv : ∀ z ∈ Uinv,
        stationaryVec4 z = S₀.ε_K • S₀.orientedGen4 z + S₀.Ω_rot • E_col.Z_ext z := by
      intro z hz; ext μ
      have hε2 : S₀.ε_K ^ 2 = 1 := S₀.ε_K_sq
      rw [E_col.agrees_Z_on_W_inv z hz]
      unfold orientedGen4 rawGen4
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination (stationaryVec4 z μ - S₀.Ω_rot * S₀.Z_col z μ) * (-hε2)
    have hW_ys_eq :
        orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g
          (spacetimePoint4 0 (spatialProj4 y_s)) = W_h (γ s) := by
      have hg_st : S₀.g y_s = S₀.g (spacetimePoint4 0 (spatialProj4 y_s)) := by
        have hst : y_s = stationaryFlow4 (y_s 0) (spacetimePoint4 0 (spatialProj4 y_s)) := by
          ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
        conv_lhs => rw [hst]
        exact S₀.g_stationaryFlow4_eq (y_s 0)
          (S₀.W_col_sub ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hy_col))
      have hZ_st : E_col.Z_ext y_s = E_col.Z_ext (spacetimePoint4 0 (spatialProj4 y_s)) := by
        have hy0_inv : spacetimePoint4 0 (spatialProj4 y_s) ∈ Uinv :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hy_inv
        rw [E_col.agrees_Z_on_W_inv y_s hy_inv, E_col.agrees_Z_on_W_inv _ hy0_inv]
        have hst : y_s = stationaryFlow4 (y_s 0) (spacetimePoint4 0 (spatialProj4 y_s)) := by
          ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
        conv_lhs => rw [hst]
        exact hZ_stat_col (y_s 0) ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hy_col)
      have h1 : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g
          (spacetimePoint4 0 (spatialProj4 y_s)) =
          orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g y_s := by
        unfold orbitAreaInvariant4 killingNorm4 quadForm4; rw [hg_st, hZ_st]; rfl
      have h2 : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g y_s =
          orbitAreaInvariant4 S₀.orientedGen4 E_col.Z_ext S₀.g y_s := by
        have heq : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g y_s =
            orbitAreaInvariant4 (fun z => S₀.ε_K • S₀.orientedGen4 z + S₀.Ω_rot • E_col.Z_ext z)
              E_col.Z_ext S₀.g y_s := by
          unfold orbitAreaInvariant4 killingNorm4 quadForm4
          dsimp only []
          rw [hT_decomp_inv y_s hy_inv]
        rw [heq]
        exact orbitAreaInvariant4_add_smul_left S₀.orientedGen4 E_col.Z_ext S₀.ε_K_sq S₀.Ω_rot
          (hg_inv.lorentzian y_s hy_inv).symm
      have h3 : W_h (γ s) = orbitAreaInvariant4 S₀.orientedGen4 E_col.Z_ext S₀.g y_s := by
        unfold W_h orbitAreaInvariant4 killingNorm4 quadForm4
        rw [bilinForm4_pullback_mulVec_eq, bilinForm4_pullback_mulVec_eq,
            bilinForm4_pullback_mulVec_eq, hpush_K (γ s) hs_src, hpush_X (γ s) hs_src]
      rw [h1, h2, ← h3]
    have hW_pos_ys : 0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g
        (spacetimePoint4 0 (spatialProj4 y_s)) := by
      rw [hW_ys_eq]; exact hWh_pos
    have hd_z4 : DifferentiableAt ℝ z_4 y_s :=
      ((hz_4_cd.contDiffAt (hUball'_open.mem_nhds hy_ball')).of_le (by simp)).differentiableAt
        one_ne_zero
    have hd_Φ : DifferentiableAt ℝ Φ_corot (γ s) :=
      ((hΦ_src_cd.contDiffAt (hU_src_open.mem_nhds hs_src)).of_le (by simp)).differentiableAt
        one_ne_zero
    change pderiv4 a (fun x => z_4 (Φ_corot x)) (γ s) = _
    rw [pderiv4_comp_vec4 hd_z4 hd_Φ a]
    have hscale_T : ∀ σ : Fin 4,
        weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext y_s σ =
          S₀.ε_K * weylConjugateOneForm4 S₀.g S₀.orientedGen4 E_col.Z_ext y_s σ := by
      intro σ
      have hev_T : weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext y_s σ =
          weylConjugateOneForm4 S₀.g
            (fun z => S₀.ε_K • S₀.orientedGen4 z + S₀.Ω_rot • E_col.Z_ext z)
            E_col.Z_ext y_s σ := by
        have hev_W' : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g =ᶠ[nhds y_s]
            orbitAreaInvariant4 (fun z => S₀.ε_K • S₀.orientedGen4 z + S₀.Ω_rot • E_col.Z_ext z)
              E_col.Z_ext S₀.g := by
          filter_upwards [hUinv_open.mem_nhds hy_inv] with z hz
          unfold orbitAreaInvariant4 killingNorm4 quadForm4
          dsimp only []
          rw [hT_decomp_inv z hz]
        unfold weylConjugateOneForm4
        rw [hev_W'.self_of_nhds]
        refine congrArg (fun x : ℝ =>
            -(Real.sqrt (-(S₀.g y_s).det) /
              (2 * orbitAreaInvariant4
                (fun z => S₀.ε_K • S₀.orientedGen4 z + S₀.Ω_rot • E_col.Z_ext z)
                E_col.Z_ext S₀.g y_s)) * x)
          (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun lam _ => ?_)
        let M_inv_entry := (S₀.g y_s)⁻¹ α lam
        change leviCivita4 μ ν α σ * stationaryVec4 y_s μ * E_col.Z_ext y_s ν * M_inv_entry *
            pderiv4 lam (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) y_s =
          leviCivita4 μ ν α σ * (S₀.ε_K • S₀.orientedGen4 y_s + S₀.Ω_rot • E_col.Z_ext y_s) μ *
            E_col.Z_ext y_s ν * M_inv_entry *
            pderiv4 lam
              (orbitAreaInvariant4 (fun z => S₀.ε_K • S₀.orientedGen4 z + S₀.Ω_rot • E_col.Z_ext z)
                E_col.Z_ext S₀.g) y_s
        rw [pderiv4_eq_of_eventuallyEq hev_W' lam, hT_decomp_inv y_s hy_inv]
      rw [hev_T]
      exact weylConjugateOneForm4_add_smul_left hUinv_open
        (fun z hz => (hg_inv.lorentzian z hz).symm)
        S₀.orientedGen4 E_col.Z_ext S₀.ε_K_sq S₀.Ω_rot hy_inv σ
    have hsum_step :
        (∑ σ : Fin 4, pderiv4 σ z_4 y_s * jacobianMat4 Φ_corot (γ s) σ a) =
        ∑ σ : Fin 4,
          (D_out.ε_z * (S₀.ε_K * weylConjugateOneForm4 S₀.g S₀.orientedGen4 E_col.Z_ext y_s σ)) *
            jacobianMat4 Φ_corot (γ s) σ a :=
      Finset.sum_congr rfl fun σ _ => by
        let J_entry := jacobianMat4 Φ_corot (γ s) σ a
        change pderiv4 σ z_4 y_s * J_entry = _ * J_entry
        rw [hz_4_pderiv4 y_s hy_ball' hW_pos_ys σ, hscale_T σ]
    rw [hsum_step]
    have hpb := pullback_weylConjugateOneForm4_on_open hU_src_open hg_inv
      hK_dst_cd hZ_dst_cd hΦ_src_cd hΦ_src_inv hJ_src_unit hpush_K hpush_X hs_src a
    dsimp only [] at hpb
    rw [hsgn_s] at hpb
    have hσJ_sq : G_tw.σ_J ^ 2 = 1 := by rcases G_tw.σ_J_cases with h1 | h1 <;> simp [h1]
    have hpull_sum :
        (∑ σ : Fin 4, jacobianMat4 Φ_corot (γ s) σ a *
          weylConjugateOneForm4 S₀.g S₀.orientedGen4 E_col.Z_ext y_s σ) =
        G_tw.σ_J * weylConjugateOneForm4 h K_src X_src (γ s) a := by
      dsimp only [y_s, h] at hpb ⊢
      linear_combination G_tw.σ_J * hpb -
        (∑ σ : Fin 4, jacobianMat4 Φ_corot (γ s) σ a *
          weylConjugateOneForm4 S₀.g S₀.orientedGen4 E_col.Z_ext (Φ_corot (γ s)) σ) * hσJ_sq
    have hrew_sum :
        (∑ σ : Fin 4,
          (D_out.ε_z * (S₀.ε_K * weylConjugateOneForm4 S₀.g S₀.orientedGen4 E_col.Z_ext y_s σ)) *
            jacobianMat4 Φ_corot (γ s) σ a) =
        (D_out.ε_z * S₀.ε_K) *
          ∑ σ : Fin 4, jacobianMat4 Φ_corot (γ s) σ a *
            weylConjugateOneForm4 S₀.g S₀.orientedGen4 E_col.Z_ext y_s σ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew_sum, hpull_sum]; dsimp only [σ_pole]; ring
  -- Take `s → 0⁺` by continuity of `pderiv4 a z_pb` at `q_u₀ = γ 0`:
  have hp_zpb_0 : ∀ a : Fin 4,
      Tendsto (fun s : ℝ => pderiv4 a z_pb (γ s))
        (nhdsWithin 0 (Ioi 0)) (nhds (pderiv4 a z_pb q_u₀)) := by
    intro a
    have hca : ContinuousAt (pderiv4 a z_pb) q_u₀ :=
      (contDiffOn_pderiv4_top a hU_src_open hz_pb_cd).continuousOn.continuousAt
        (hU_src_open.mem_nhds hqu₀_src)
    exact (hca.comp hγ_cd.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hp2_zpb_val : pderiv4 2 z_pb q_u₀ = 0 := by
    have ht := (tendsto_const_nhds.mul hlim_weyl_a2).congr'
      ((hp_zpb_ev 2).mono fun _ hs => hs.symm)
    rw [mul_zero] at ht
    exact tendsto_nhds_unique (hp_zpb_0 2) ht
  have hp1_zpb_val :
      pderiv4 1 z_pb q_u₀ = 2 * (σ_pole * G_tw.y_S w) / (1 + (G_tw.y_S w) ^ 2) := by
    have ht := ((tendsto_const_nhds (x := σ_pole)).mul hlim_weyl_a1).congr'
      ((hp_zpb_ev 1).mono fun _ hs => hs.symm)
    have hrew : σ_pole * (2 * y / (1 + y ^ 2)) =
        2 * (σ_pole * G_tw.y_S w) / (1 + (G_tw.y_S w) ^ 2) := by dsimp [y]; ring
    rw [hrew] at ht
    exact tendsto_nhds_unique (hp_zpb_0 1) ht
  -- 7. Translate `pderiv4 2 z_pb q_u₀ = 0` and `pderiv4 1 z_pb q_u₀` into the two claims:
  constructor
  · -- Meridional tangential derivative `HasDerivAt (fun u => z_raw (S₀.Ψ₃ (σ_u u))) 0 u₀`:
    have hemb_d : DifferentiableAt ℝ S₀.horizonEmbed4 w :=
      ((S₀.contDiffOn_horizonEmbed4.contDiffAt (S₀.isOpen_sphereShell3.mem_nhds hw_ssh)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hemb_σ_hd : HasDerivAt (fun u : ℝ => S₀.horizonEmbed4 (σ_u u))
        (fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w)) u₀ :=
      HasFDerivAt.comp_hasDerivAt u₀ (l := S₀.horizonEmbed4) (f := σ_u)
        hemb_d.hasFDerivAt (hσ_hd u₀ hu₀)
    have hz4_d : DifferentiableAt ℝ z_4 p_w :=
      ((hz_4_cd.contDiffAt (hUball'_open.mem_nhds hp_ball')).of_le (by simp)).differentiableAt
        one_ne_zero
    have hc := HasFDerivAt.comp_hasDerivAt u₀ (l := z_4)
      (f := fun u : ℝ => S₀.horizonEmbed4 (σ_u u)) hz4_d.hasFDerivAt hemb_σ_hd
    change HasDerivAt (fun u : ℝ => z_4 (S₀.horizonEmbed4 (σ_u u))) _ u₀ at hc
    have hfn_eq : (fun u : ℝ => z_4 (S₀.horizonEmbed4 (σ_u u))) =
        fun u : ℝ => z_raw (S₀.Ψ₃ (σ_u u)) := by
      ext u; dsimp only [z_4]; rw [S₀.spatialProj4_horizonEmbed4]
    rw [hfn_eq] at hc
    have hfd_eq : fderiv ℝ z_4 p_w (fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w)) =
        pderiv4 2 z_pb q_u₀ := by
      have hd_Φ : DifferentiableAt ℝ Φ_corot q_u₀ :=
        ((hΦ_src_cd.contDiffAt (hU_src_open.mem_nhds hqu₀_src)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd_z4' : DifferentiableAt ℝ z_4 (Φ_corot q_u₀) := by rw [hΦ_qu₀]; exact hz4_d
      change _ = pderiv4 2 (fun x => z_4 (Φ_corot x)) q_u₀
      rw [pderiv4_comp_vec4 hd_z4' hd_Φ 2, hΦ_qu₀, hJ_qu₀, fderiv_apply_eq_sum_pderiv4]
      exact Finset.sum_congr rfl fun σ _ => by
        dsimp only [corotHorizonFrameMat4, Matrix.of_apply]; ring
    rwa [hfd_eq, hp2_zpb_val] at hc
  · -- Outward null radial jet `fderiv ℝ z_raw (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w))`:
    have hz4_d : DifferentiableAt ℝ z_4 p_w :=
      ((hz_4_cd.contDiffAt (hUball'_open.mem_nhds hp_ball')).of_le (by simp)).differentiableAt
        one_ne_zero
    have hproj_clm : HasFDerivAt spatialProj4
        (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) p_w := by
      rw [hasFDerivAt_pi]; intro j; exact (coordCLM4 j.succ).hasFDerivAt
    have hq_w_ball' : S₀.Ψ₃ w ∈ W_ball' := hH_sub_Wball' ⟨w, hw_sph, rfl⟩
    have hd_z3 : DifferentiableAt ℝ z_raw (spatialProj4 p_w) := by
      rw [S₀.spatialProj4_horizonEmbed4]
      exact ((hz_cd.contDiffAt (hWball'_open.mem_nhds hq_w_ball')).of_le
        (by simp)).differentiableAt one_ne_zero
    have hcomp := hd_z3.hasFDerivAt.comp p_w hproj_clm
    change HasFDerivAt z_4 _ p_w at hcomp
    have hlhs_eq :
        fderiv ℝ z_raw (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w)) =
          fderiv ℝ z_4 p_w (S₀.outwardNull4 w) := by
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, S₀.spatialProj4_horizonEmbed4]
      have hpr_apply : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ)
          (S₀.outwardNull4 w) = spatialProj4 (S₀.outwardNull4 w) := by
        ext j; rfl
      rw [hpr_apply]
    have hrhs_eq : fderiv ℝ z_4 p_w (S₀.outwardNull4 w) = pderiv4 1 z_pb q_u₀ := by
      have hd_Φ : DifferentiableAt ℝ Φ_corot q_u₀ :=
        ((hΦ_src_cd.contDiffAt (hU_src_open.mem_nhds hqu₀_src)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd_z4' : DifferentiableAt ℝ z_4 (Φ_corot q_u₀) := by rw [hΦ_qu₀]; exact hz4_d
      change _ = pderiv4 1 (fun x => z_4 (Φ_corot x)) q_u₀
      rw [pderiv4_comp_vec4 hd_z4' hd_Φ 1, hΦ_qu₀, hJ_qu₀, fderiv_apply_eq_sum_pderiv4]
      exact Finset.sum_congr rfl fun σ _ => by
        dsimp only [corotHorizonFrameMat4, Matrix.of_apply]; ring
    rw [hlhs_eq, hrhs_eq, hp1_zpb_val]


/-! ### 3. Horizon Constancy, All-`unitSphere3` Outward Null Jet, & Outer Asymptotic Ray Limits -/

/-- Horizon constancy `z_raw ∘ S₀.Ψ₃ ≡ c_H` across `unitSphere3` and global extension of the
outward null radial jet `fderiv ℝ z_raw (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w)) =
2 * (σ_pole * G_tw.y_S w) / (1 + (G_tw.y_S w) ^ 2)` to **all** `w ∈ unitSphere3` (including both
poles). -/
lemma raw_weyl_potential_horizon_calibration4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    {r_ball' : ℝ} {W_ball' : Set Vec3} {β_Weyl : Vec3 → Vec3} {z_raw : Vec3 → ℝ}
    (hr_gt_34 : (3 / 4 : ℝ) < r_ball')
    (hr_lt_one : r_ball' < 1)
    (hWball'_img : W_ball' = S.toExterior.Ψ₃ '' exteriorBall3 r_ball')
    (hWball'_open : IsOpen W_ball')
    (hWball'_sub_Wball : W_ball' ⊆ E_col.W_ball)
    (hH_sub_Wball' : S.toExterior.horizonSection3 ⊆ W_ball')
    (hβ_eq : ∀ q ∈ W_ball',
      0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q) →
      ∀ i : Fin 3,
        β_Weyl q i =
          D_out.ε_z *
            weylConjugateOneForm4 S.toExterior.g stationaryVec4 E_col.Z_ext
              (spacetimePoint4 0 q) i.succ)
    (hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_raw W_ball')
    (hz_p3 : ∀ q ∈ W_ball', ∀ i : Fin 3, pderiv3 i z_raw q = β_Weyl q i)
    (hz_inv_Q : ∀ θ : ℝ, ∀ q ∈ S.toExterior.Q, z_raw (exteriorSpatialFlow3 S A θ q) = z_raw q) :
    let S₀ := S.toExterior
    let σ_pole := D_out.ε_z * G_tw.σ_J * S₀.ε_K
    (∀ β : ℝ, ∀ w ∈ unitSphere3,
      z_raw (S₀.Ψ₃ (S₀.sphereFlow3 β w)) = z_raw (S₀.Ψ₃ w)) ∧
    (∃ c_H : ℝ, ∀ w ∈ unitSphere3, z_raw (S₀.Ψ₃ w) = c_H) ∧
    (∀ w ∈ unitSphere3,
      fderiv ℝ z_raw (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w)) =
        2 * (σ_pole * G_tw.y_S w) / (1 + (G_tw.y_S w) ^ 2)) := by
  intro S₀ σ_pole
  have hΨ_cd_in : ContDiffOn ℝ (⊤ : ℕ∞) S₀.Ψ₃ (exteriorBall3 S₀.r_in) :=
    contDiffOn_pi.mpr S₀.Ψ₃_smooth
  have hsph_in : unitSphere3 ⊆ exteriorBall3 S₀.r_in := by
    intro w hw
    change S₀.r_in ^ 2 < euclidNormSq3 w
    have h1 : euclidNormSq3 w = 1 := hw
    rw [h1]; nlinarith [S₀.r_in_pos, S₀.r_in_lt_one]
  have hsph_rb' : unitSphere3 ⊆ exteriorBall3 r_ball' := by
    intro w hw
    change r_ball' ^ 2 < euclidNormSq3 w
    have h1 : euclidNormSq3 w = 1 := hw
    rw [h1]; nlinarith [hr_gt_34, hr_lt_one]
  -- 1. `S¹`-invariance of `z_raw ∘ S₀.Ψ₃` on `unitSphere3` by radial continuity from `S₀.Q`:
  have hz_inv_hor : ∀ β : ℝ, ∀ w ∈ unitSphere3,
      z_raw (S₀.Ψ₃ (S₀.sphereFlow3 β w)) = z_raw (S₀.Ψ₃ w) := by
    intro β w hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    rw [S₀.Ψ₃_sphereFlow3 β hw_ssh]
    let q₀ := S₀.Ψ₃ w
    have hq₀_H : q₀ ∈ S₀.horizonSection3 := ⟨w, hw, rfl⟩
    have hq₀_inv : q₀ ∈ E_col.W_inv := E_col.horizon_sub_W_inv hq₀_H
    have hq₀_col : q₀ ∈ S₀.W_col := S₀.horizon_sub_collar hq₀_H
    have hq₀_wb' : q₀ ∈ W_ball' := hH_sub_Wball' hq₀_H
    have hφq₀_H : S₀.spatialFlow3 β q₀ ∈ S₀.horizonSection3 :=
      S₀.spatialFlow3_preserves_horizon β hq₀_H
    have hφq₀_wb' : S₀.spatialFlow3 β q₀ ∈ W_ball' := hH_sub_Wball' hφq₀_H
    let γ_u : ℝ → Vec3 := fun s => (1 + s) • w
    let γ_q : ℝ → Vec3 := fun s => S₀.Ψ₃ (γ_u s)
    have hγu_cont : Continuous γ_u := (continuous_const.add continuous_id).smul continuous_const
    have hγu0 : γ_u 0 = w := by dsimp [γ_u]; rw [add_zero, one_smul]
    have hγq0 : γ_q 0 = q₀ := by dsimp [γ_q]; rw [hγu0]
    have hγq_ca : ContinuousAt γ_q 0 := by
      have h1 : ContinuousAt S₀.Ψ₃ (γ_u 0) := by
        rw [hγu0]
        exact hΨ_cd_in.continuousOn.continuousAt
          ((isOpen_exteriorBall3 S₀.r_in).mem_nhds (hsph_in hw))
      exact ContinuousAt.comp h1 hγu_cont.continuousAt
    have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (S₀.spatialFlow3 β) S₀.W_col :=
      S₀.contDiffOn_spatialFlow3_vec.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun y hy => ⟨trivial, hy⟩
    have hφ_ca : ContinuousAt (S₀.spatialFlow3 β) q₀ :=
      hφ_cd.continuousOn.continuousAt (S₀.W_col_open.mem_nhds hq₀_col)
    have hlhs_ca : ContinuousAt (fun s : ℝ => z_raw (S₀.spatialFlow3 β (γ_q s))) 0 := by
      have hz_ca : ContinuousAt z_raw (S₀.spatialFlow3 β (γ_q 0)) := by
        rw [hγq0]; exact hz_cd.continuousOn.continuousAt (hWball'_open.mem_nhds hφq₀_wb')
      have hφγ_ca : ContinuousAt (fun s : ℝ => S₀.spatialFlow3 β (γ_q s)) 0 := by
        have h2 : ContinuousAt (S₀.spatialFlow3 β) (γ_q 0) := by rw [hγq0]; exact hφ_ca
        exact ContinuousAt.comp (g := S₀.spatialFlow3 β) (f := γ_q) h2 hγq_ca
      exact ContinuousAt.comp (g := z_raw) (f := fun s => S₀.spatialFlow3 β (γ_q s)) hz_ca hφγ_ca
    have hrhs_ca : ContinuousAt (fun s : ℝ => z_raw (γ_q s)) 0 := by
      have hz_ca : ContinuousAt z_raw (γ_q 0) := by
        rw [hγq0]; exact hz_cd.continuousOn.continuousAt (hWball'_open.mem_nhds hq₀_wb')
      exact ContinuousAt.comp hz_ca hγq_ca
    have hev_eq : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
        z_raw (S₀.spatialFlow3 β (γ_q s)) = z_raw (γ_q s) := by
      have hpre_inv : γ_q ⁻¹' E_col.W_inv ∈ nhds (0 : ℝ) := by
        apply hγq_ca.preimage_mem_nhds; rw [hγq0]; exact E_col.W_inv_open.mem_nhds hq₀_inv
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hpre_inv] with s (hs_pos : 0 < s) hs_inv
      have hu_ext1 : γ_u s ∈ exteriorBall3 1 := by
        change (1 : ℝ) ^ 2 < euclidNormSq3 ((1 + s) • w)
        have hnorm : euclidNormSq3 ((1 + s) • w) = (1 + s) ^ 2 * euclidNormSq3 w := by
          unfold euclidNormSq3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        have hw1 : euclidNormSq3 w = 1 := hw
        rw [hnorm, hw1]; nlinarith
      have hqs_Q : γ_q s ∈ S₀.Q := by
        rw [S₀.Q_eq_image]; exact ⟨γ_u s, hu_ext1, rfl⟩
      have hfl_eq : S₀.spatialFlow3 β (γ_q s) = exteriorSpatialFlow3 S A β (γ_q s) := by
        have hx0_E : spacetimePoint4 0 (γ_q s) ∈ S₀.exteriorDomain :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hqs_Q
        have hx0_inv : spacetimePoint4 0 (γ_q s) ∈ stationaryCylinder4 E_col.W_inv :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hs_inv
        have h1 := E_col.agrees_Φ_on_W_inv β _ hx0_inv
        have h2 := E_col.agrees_Φ_on_Q β _ hx0_E
        unfold exteriorSpatialFlow3 spatialFlow3
        rw [← h2, h1]
      rw [hfl_eq, hz_inv_Q β (γ_q s) hqs_Q]
    have ht1 : Tendsto (fun s => z_raw (S₀.spatialFlow3 β (γ_q s)))
        (nhdsWithin 0 (Ioi 0)) (nhds (z_raw (S₀.spatialFlow3 β q₀))) := by
      simpa [hγq0] using hlhs_ca.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun s => z_raw (S₀.spatialFlow3 β (γ_q s)))
        (nhdsWithin 0 (Ioi 0)) (nhds (z_raw q₀)) := by
      have ht_r : Tendsto (fun s => z_raw (γ_q s)) (nhdsWithin 0 (Ioi 0)) (nhds (z_raw q₀)) := by
        simpa [hγq0] using hrhs_ca.tendsto.mono_left nhdsWithin_le_nhds
      exact ht_r.congr' (hev_eq.mono fun _ h => h.symm)
    exact tendsto_nhds_unique ht1 ht2
  -- 2. Local constancy of `z_raw ∘ S₀.Ψ₃` on `S₀.regSphere3` and global constancy on `unitSphere3`:
  have hU_flow : ∀ α : ℝ, ∀ w ∈ unitSphere3, G_tw.U_H (S₀.sphereFlow3 α w) = G_tw.U_H w := by
    intro α w hw
    have hU_ne : G_tw.U_tot ≠ 0 := ne_of_gt G_tw.U_tot_pos
    have h1 := G_tw.y_S_invariant α w hw
    rw [G_tw.y_S_def, G_tw.y_S_def] at h1
    have h2 : 2 * G_tw.U_H (S₀.sphereFlow3 α w) / G_tw.U_tot = 2 * G_tw.U_H w / G_tw.U_tot := by
      linarith
    have h3 : 2 * G_tw.U_H (S₀.sphereFlow3 α w) = 2 * G_tw.U_H w := by
      have := congr_arg (· * G_tw.U_tot) h2
      simpa [div_mul_cancel₀ _ hU_ne] using this
    linarith
  let F_z : Vec3 → ℝ := fun w => z_raw (S₀.Ψ₃ w)
  have hFz_loc_const_and_jet : ∀ w₀ ∈ S₀.regSphere3,
      (∃ V_open : Set Vec3, IsOpen V_open ∧ w₀ ∈ V_open ∧
        ∀ w ∈ V_open ∩ unitSphere3, F_z w = F_z w₀) ∧
      fderiv ℝ z_raw (S₀.Ψ₃ w₀) (spatialProj4 (S₀.outwardNull4 w₀)) =
        2 * (σ_pole * G_tw.y_S w₀) / (1 + (G_tw.y_S w₀) ^ 2) := by
    intro w₀ hw₀
    obtain ⟨δ, σ_u, V_open, _, hV_open, hw₀_V, hσ_cd, hσ_u₀, hσ_props, hV_props⟩ :=
      S₀.exists_local_meridional_flowbox G_tw.U_H_smooth G_tw.U_H_fderiv hU_flow hw₀
    let I_δ : Set ℝ := Set.Ioo (G_tw.U_H w₀ - δ) (G_tw.U_H w₀ + δ)
    have hI_open : IsOpen I_δ := isOpen_Ioo
    have hu₀_I : G_tw.U_H w₀ ∈ I_δ := by
      have hδ_pos : 0 < δ := by
        -- Extract `0 < δ` from `hw₀_V` via `hV_props w₀ ⟨hw₀_V, hw₀.1⟩`:
        have h1 := (hV_props w₀ ⟨hw₀_V, hw₀.1⟩).2.1
        linarith
      exact ⟨by linarith, by linarith⟩
    have hjets : ∀ u ∈ I_δ,
        HasDerivAt (fun s : ℝ => F_z (σ_u s)) 0 u ∧
        fderiv ℝ z_raw (S₀.Ψ₃ (σ_u u)) (spatialProj4 (S₀.outwardNull4 (σ_u u))) =
          2 * (σ_pole * G_tw.y_S (σ_u u)) / (1 + (G_tw.y_S (σ_u u)) ^ 2) :=
      fun u hu =>
        corot_horizon_weyl_jets4 S A E_col G_tw D_out hWball'_open hWball'_sub_Wball hH_sub_Wball'
          hβ_eq hz_cd hz_p3 hI_open hσ_cd
          (fun s hs => (hσ_props s hs).1) (fun s hs => (hσ_props s hs).2.2) hu
    have hjet_w₀ :
        fderiv ℝ z_raw (S₀.Ψ₃ w₀) (spatialProj4 (S₀.outwardNull4 w₀)) =
          2 * (σ_pole * G_tw.y_S w₀) / (1 + (G_tw.y_S w₀) ^ 2) := by
      have h1 := (hjets (G_tw.U_H w₀) hu₀_I).2
      rwa [hσ_u₀] at h1
    have hFz_σ_const : ∀ u ∈ I_δ, F_z (σ_u u) = F_z w₀ := by
      intro u hu
      have hmvt : ∀ a b : ℝ, a ∈ I_δ → b ∈ I_δ → a < b → F_z (σ_u b) = F_z (σ_u a) := by
        intro a b ha hb hab
        have hsub : Set.Icc a b ⊆ I_δ := fun s hs =>
          ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 hb.2⟩
        have hcont_ab : ContinuousOn (fun s => F_z (σ_u s)) (Set.Icc a b) :=
          fun s hs => ((hjets s (hsub hs)).1).continuousAt.continuousWithinAt
        obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s => F_z (σ_u s))
          (fun _ => (0 : ℝ)) hab hcont_ab
          (fun s hs => (hjets s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).1)
        have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
        have hnum0 : F_z (σ_u b) - F_z (σ_u a) = 0 :=
          (div_eq_zero_iff.mp hc_eq.symm).resolve_right hba_ne
        linarith
      have heq_u0 : F_z (σ_u u) = F_z (σ_u (G_tw.U_H w₀)) := by
        rcases lt_trichotomy u (G_tw.U_H w₀) with hlt | rfl | hgt
        · exact (hmvt u (G_tw.U_H w₀) hu hu₀_I hlt).symm
        · rfl
        · exact hmvt (G_tw.U_H w₀) u hu₀_I hu hgt
      rwa [hσ_u₀] at heq_u0
    refine ⟨⟨V_open, hV_open, hw₀_V, fun w hw => ?_⟩, hjet_w₀⟩
    obtain ⟨_, hw_U_half, β, hw_eq⟩ := hV_props w hw
    have hw_U_I : G_tw.U_H w ∈ I_δ := ⟨by linarith [hw_U_half.1], by linarith [hw_U_half.2]⟩
    have hσw_sph : σ_u (G_tw.U_H w) ∈ unitSphere3 := (hσ_props (G_tw.U_H w) hw_U_I).1.1
    rw [hw_eq]
    dsimp only [F_z]
    rw [hz_inv_hor β _ hσw_sph]
    exact hFz_σ_const (G_tw.U_H w) hw_U_I
  have hpc := S₀.isPathConnected_regSphere3
  obtain ⟨w_base, hw_base⟩ := hpc.nonempty
  let c_H : ℝ := F_z w_base
  have hFz_reg : ∀ w ∈ S₀.regSphere3, F_z w = c_H := by
    intro w hw
    obtain ⟨γ, hγ_in⟩ := hpc.joinedIn w_base hw_base w hw
    let A_eq : Set unitInterval := {t | F_z (γ t) = c_H}
    let B_ne : Set unitInterval := {t | F_z (γ t) ≠ c_H}
    have hA_open : IsOpen A_eq := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨V_t, hVt_open, hγt_V, hVt_const⟩ := (hFz_loc_const_and_jet (γ t) (hγ_in t)).1
      filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (hVt_open.mem_nhds hγt_V)]
        with s hs
      exact (hVt_const (γ s) ⟨hs, (hγ_in s).1⟩).trans ht
    have hB_open : IsOpen B_ne := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨V_t, hVt_open, hγt_V, hVt_const⟩ := (hFz_loc_const_and_jet (γ t) (hγ_in t)).1
      filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (hVt_open.mem_nhds hγt_V)]
        with s hs
      change F_z (γ s) ≠ c_H
      rw [hVt_const (γ s) ⟨hs, (hγ_in s).1⟩]; exact ht
    have hcov : (Set.univ : Set unitInterval) ⊆ A_eq ∪ B_ne := fun t _ => em (F_z (γ t) = c_H)
    have h0_A : (0 : unitInterval) ∈ A_eq := by
      change F_z (γ 0) = F_z w_base; rw [γ.source]
    by_contra hne
    have h1_B : (1 : unitInterval) ∈ B_ne := by
      change F_z (γ 1) ≠ c_H; rwa [γ.target]
    obtain ⟨t, _, htA, htB⟩ := isPreconnected_univ A_eq B_ne hA_open hB_open hcov
      ⟨0, Set.mem_univ _, h0_A⟩ ⟨1, Set.mem_univ _, h1_B⟩
    exact htB htA
  have hΨ_maps_rb' : MapsTo S₀.Ψ₃ (exteriorBall3 r_ball') W_ball' := by
    rw [hWball'_img]; exact mapsTo_image _ _
  have hΨ_cont_sph : ContinuousOn S₀.Ψ₃ unitSphere3 :=
    hΨ_cd_in.continuousOn.mono hsph_in
  have hFz_cont_sph : ContinuousOn F_z unitSphere3 :=
    hz_cd.continuousOn.comp hΨ_cont_sph fun w hw => hΨ_maps_rb' (hsph_rb' hw)
  have hFz_sph : ∀ w ∈ unitSphere3, F_z w = c_H :=
    S₀.eq_on_unitSphere3_of_eq_on_regSphere3 hFz_cont_sph continuousOn_const hFz_reg
  -- 3. Extend outward null radial jet from `S₀.regSphere3` to all `w ∈ unitSphere3`:
  have hsph_half : unitSphere3 ⊆ exteriorBall3 (1 / 2 : ℝ) := by
    intro w hw; change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
    have h1 : euclidNormSq3 w = 1 := hw; rw [h1]; norm_num
  have hsph_osh : unitSphere3 ⊆ S₀.outwardShell3 := S₀.unitSphere3_sub_outwardShell3
  have hfd_z_cont : ContinuousOn (fderiv ℝ z_raw) W_ball' :=
    (hz_cd.fderiv_of_isOpen hWball'_open (m := 1) (by simp)).continuousOn
  have hlhs_jet_cont : ContinuousOn
      (fun w => fderiv ℝ z_raw (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w))) unitSphere3 := by
    have hclm_cont : ContinuousOn (fun w => fderiv ℝ z_raw (S₀.Ψ₃ w)) unitSphere3 :=
      hfd_z_cont.comp hΨ_cont_sph fun w hw => hΨ_maps_rb' (hsph_rb' hw)
    have hvec_cont : ContinuousOn (fun w => spatialProj4 (S₀.outwardNull4 w)) unitSphere3 :=
      contDiff_spatialProj4.continuous.comp_continuousOn
        (S₀.contDiffOn_outwardNull4.continuousOn.mono hsph_osh)
    exact ContinuousOn.clm_apply hclm_cont hvec_cont
  have hy_cont_sph : ContinuousOn G_tw.y_S unitSphere3 := G_tw.y_S_smooth.continuousOn.mono hsph_half
  have hrhs_jet_cont : ContinuousOn
      (fun w => 2 * (σ_pole * G_tw.y_S w) / (1 + (G_tw.y_S w) ^ 2)) unitSphere3 :=
    (continuousOn_const.mul (continuousOn_const.mul hy_cont_sph)).div
      (continuousOn_const.add (hy_cont_sph.pow 2))
      fun w _ => ne_of_gt (by nlinarith [sq_nonneg (G_tw.y_S w)])
  have hjet_sph : ∀ w ∈ unitSphere3,
      fderiv ℝ z_raw (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w)) =
        2 * (σ_pole * G_tw.y_S w) / (1 + (G_tw.y_S w) ^ 2) :=
    S₀.eq_on_unitSphere3_of_eq_on_regSphere3 hlhs_jet_cont hrhs_jet_cont
      fun w hw => (hFz_loc_const_and_jet w hw).2
  exact ⟨hz_inv_hor, ⟨c_H, hFz_sph⟩, hjet_sph⟩

/-- Outer asymptotic gradient bound for `z_Weyl ∘ D_out.Φ_align` across **all** of
`exteriorBall3 D_out.R_out` (including the outer symmetry axis `cylRadius3 w = 0`), together with
strict monotonicity and `±∞` limits along the two outer axis rays `![0, 0, ±t]`. -/
lemma weyl_potential_outer_asymptotics4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (D_out : OuterAlignedBochnerData4 S A)
    {W_ball' : Set Vec3} {β_Weyl : Vec3 → Vec3} {z_Weyl : Vec3 → ℝ}
    (_hWball'_open : IsOpen W_ball')
    (hQ_sub_Wball' : S.toExterior.Q ⊆ W_ball')
    (hβ_eq : ∀ q ∈ W_ball',
      0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q) →
      ∀ i : Fin 3,
        β_Weyl q i =
          D_out.ε_z *
            weylConjugateOneForm4 S.toExterior.g stationaryVec4 E_col.Z_ext
              (spacetimePoint4 0 q) i.succ)
    (hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_Weyl W_ball')
    (hz_hd : ∀ q ∈ W_ball', HasFDerivAt z_Weyl (vecOneFormCLM3 β_Weyl q) q) :
    let z_align : Vec3 → ℝ := z_Weyl ∘ D_out.Φ_align
    let R_mono : ℝ := max D_out.R_out (2 * D_out.C_out)
    (∀ w ∈ exteriorBall3 D_out.R_out, ∀ a : Fin 3,
      |fderiv ℝ z_align w (basisVec3 a) - (if a = 2 then 1 else 0)| ≤
        D_out.C_out / euclidNorm3 w) ∧
    StrictMonoOn (fun t : ℝ => z_align ![0, 0, t]) (Ioi R_mono) ∧
    StrictAntiOn (fun t : ℝ => z_align ![0, 0, -t]) (Ioi R_mono) ∧
    Tendsto (fun t : ℝ => z_align ![0, 0, t]) atTop atTop ∧
    Tendsto (fun t : ℝ => z_align ![0, 0, -t]) atTop atBot := by
  intro z_align R_mono
  let S₀ := S.toExterior
  have hR_out_pos : 0 < D_out.R_out := lt_of_lt_of_le zero_lt_one D_out.R_out_ge_one
  have hQout_sub_Q : D_out.Q_out ⊆ S₀.Q := D_out.Q_out_sub_Q_end.trans S.Q_end_sub_Q
  have hΦ_maps_wb' : MapsTo D_out.Φ_align (exteriorBall3 D_out.R_out) W_ball' :=
    fun _ hw => hQ_sub_Wball' (hQout_sub_Q (D_out.Φ_align_maps hw))
  have hz_align_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_align (exteriorBall3 D_out.R_out) :=
    hz_cd.comp D_out.Φ_align_smooth hΦ_maps_wb'
  -- 1a. Bound off the outer axis (`0 < cylRadius3 w`):
  have hbound_off : ∀ w ∈ exteriorBall3 D_out.R_out, 0 < cylRadius3 w → ∀ a : Fin 3,
      |fderiv ℝ z_align w (basisVec3 a) - (if a = 2 then 1 else 0)| ≤
        D_out.C_out / euclidNorm3 w := by
    intro w hw hρ_pos a
    let q := D_out.Φ_align w
    have hq_Q : q ∈ S₀.Q := hQout_sub_Q (D_out.Φ_align_maps hw)
    have hq_wb' : q ∈ W_ball' := hQ_sub_Wball' hq_Q
    have hx0_E : spacetimePoint4 0 q ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Q
    have hAZ_ne : A.Z (spacetimePoint4 0 q) ≠ 0 := by
      intro h0
      obtain ⟨hw0, hw1⟩ := (D_out.axis_iff w hw).mp h0
      have : cylRadius3 w = 0 := by
        unfold cylRadius3; rw [hw0, hw1]; simp
      linarith
    have hW_A_pos : 0 < orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q) :=
      ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hAZ_ne).2
    have hZ_eq_nhds : E_col.Z_ext =ᶠ[nhds (spacetimePoint4 0 q)] A.Z := by
      filter_upwards [(isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds hx0_E] with x hx
      exact E_col.agrees_Z_on_Q x hx
    have hW_eq_nhds :
        orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g =ᶠ[nhds (spacetimePoint4 0 q)]
          orbitAreaInvariant4 stationaryVec4 A.Z S₀.g := by
      filter_upwards [hZ_eq_nhds] with x hx
      unfold orbitAreaInvariant4 killingNorm4 quadForm4; rw [hx]
    have hW_pos : 0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q) := by
      rwa [hW_eq_nhds.self_of_nhds]
    have hweyl_eq : ∀ i : Fin 3,
        weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext (spacetimePoint4 0 q) i.succ =
          weylConjugateOneForm4 S₀.g stationaryVec4 A.Z (spacetimePoint4 0 q) i.succ := by
      intro i
      unfold weylConjugateOneForm4
      rw [hW_eq_nhds.self_of_nhds, hZ_eq_nhds.self_of_nhds]
      refine congrArg (fun x : ℝ =>
          -(Real.sqrt (-(S₀.g (spacetimePoint4 0 q)).det) /
            (2 * orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q))) * x)
        (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun lam _ => ?_)
      let M_inv_entry := (S₀.g (spacetimePoint4 0 q))⁻¹ α lam
      change leviCivita4 μ ν α i.succ * stationaryVec4 (spacetimePoint4 0 q) μ *
          A.Z (spacetimePoint4 0 q) ν * M_inv_entry *
          pderiv4 lam (orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g) (spacetimePoint4 0 q) =
        leviCivita4 μ ν α i.succ * stationaryVec4 (spacetimePoint4 0 q) μ *
          A.Z (spacetimePoint4 0 q) ν * M_inv_entry *
          pderiv4 lam (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g) (spacetimePoint4 0 q)
      rw [pderiv4_eq_of_eventuallyEq hW_eq_nhds lam]
    have hd_Φ : DifferentiableAt ℝ D_out.Φ_align w :=
      ((D_out.Φ_align_smooth.contDiffAt ((isOpen_exteriorBall3 D_out.R_out).mem_nhds hw)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hcomp := (hz_hd q hq_wb').comp w hd_Φ.hasFDerivAt
    have hfd_eq :
        fderiv ℝ z_align w (basisVec3 a) =
          D_out.ε_z * ∑ i : Fin 3,
            (fderiv ℝ D_out.Φ_align w (basisVec3 a)) i *
              weylConjugateOneForm4 S₀.g stationaryVec4 A.Z (spacetimePoint4 0 q) i.succ := by
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, vecOneFormCLM3_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hβ_eq q hq_wb' hW_pos i, hweyl_eq i]; ring
    rw [hfd_eq]
    exact D_out.weyl_conjugate_pullback_bound w hw hρ_pos a
  -- 1b. Extend to all `w ∈ exteriorBall3 D_out.R_out` by continuity along `w + (1/(n+1)) • e₀`:
  have hbound_all : ∀ w ∈ exteriorBall3 D_out.R_out, ∀ a : Fin 3,
      |fderiv ℝ z_align w (basisVec3 a) - (if a = 2 then 1 else 0)| ≤
        D_out.C_out / euclidNorm3 w := by
    intro w hw a
    by_cases hρ : 0 < cylRadius3 w
    · exact hbound_off w hw hρ a
    · have hw01 : w 0 = 0 ∧ w 1 = 0 := by
        have hsq : (w 0) ^ 2 + (w 1) ^ 2 ≤ 0 := by
          have hnn : 0 ≤ cylRadius3 w := by unfold cylRadius3; exact Real.sqrt_nonneg _
          have hz : cylRadius3 w = 0 := le_antisymm (not_lt.mp hρ) hnn
          have h0 : Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2) = 0 := hz
          nlinarith [sq_nonneg (w 0), sq_nonneg (w 1),
            Real.sq_sqrt (add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 1)))]
        exact ⟨by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)],
               by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]⟩
      let w_seq : ℕ → Vec3 := fun n => ![1 / ((n : ℝ) + 1), 0, w 2]
      have hw_seq_mem : ∀ n : ℕ, w_seq n ∈ exteriorBall3 D_out.R_out := by
        intro n
        change D_out.R_out ^ 2 < euclidNormSq3 (w_seq n)
        have hhw : D_out.R_out ^ 2 < euclidNormSq3 w := hw
        have hle : euclidNormSq3 w ≤ euclidNormSq3 (w_seq n) := by
          unfold euclidNormSq3
          simp only [w_seq, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            hw01.1, hw01.2]
          nlinarith [sq_nonneg (1 / ((n : ℝ) + 1))]
        exact lt_of_lt_of_le hhw hle
      have hw_seq_ρ : ∀ n : ℕ, 0 < cylRadius3 (w_seq n) := by
        intro n; unfold cylRadius3; apply Real.sqrt_pos.mpr
        simp only [w_seq, Matrix.cons_val_zero, Matrix.cons_val_one]
        positivity
      have hw_seq_lim : Tendsto w_seq atTop (nhds w) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · simp only [w_seq, Fin.zero_eta, Matrix.cons_val_zero, hw01.1]
          exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        · simp only [w_seq, Fin.mk_one, Matrix.cons_val_one, hw01.2]
          exact tendsto_const_nhds
        · simp only [w_seq, Fin.reduceFinMk, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          exact tendsto_const_nhds
      have hfd_cont : ContinuousOn (fun u => fderiv ℝ z_align u (basisVec3 a))
          (exteriorBall3 D_out.R_out) :=
        ((hz_align_cd.fderiv_of_isOpen (isOpen_exteriorBall3 D_out.R_out) (m := 1)
          (by simp)).continuousOn).clm_apply continuousOn_const
      have hlhs_lim : Tendsto
          (fun n => |fderiv ℝ z_align (w_seq n) (basisVec3 a) - (if a = 2 then 1 else 0)|)
          atTop (nhds |fderiv ℝ z_align w (basisVec3 a) - (if a = 2 then 1 else 0)|) := by
        have h1 : ContinuousAt (fun u => fderiv ℝ z_align u (basisVec3 a)) w :=
          hfd_cont.continuousAt ((isOpen_exteriorBall3 D_out.R_out).mem_nhds hw)
        exact (((h1.sub continuousAt_const).abs).tendsto).comp hw_seq_lim
      have hw_norm_pos : 0 < euclidNorm3 w := by
        have hhw : D_out.R_out ^ 2 < euclidNormSq3 w := hw
        unfold euclidNorm3; apply Real.sqrt_pos.mpr; nlinarith [hR_out_pos]
      have hrhs_lim : Tendsto (fun n => D_out.C_out / euclidNorm3 (w_seq n))
          atTop (nhds (D_out.C_out / euclidNorm3 w)) := by
        have hnorm_ca : ContinuousAt euclidNorm3 w :=
          (Real.continuous_sqrt.comp continuous_euclidNormSq3).continuousAt
        exact (tendsto_const_nhds.div (hnorm_ca.tendsto.comp hw_seq_lim) (ne_of_gt hw_norm_pos))
      exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
        (Eventually.of_forall fun n => hbound_off (w_seq n) (hw_seq_mem n) (hw_seq_ρ n) a)
  -- 2. Strict monotonicity & `±∞` limits along the outer rays `t ↦ ![0, 0, ±t]` (`t > R_mono`):
  have hR_mono_pos : 0 < R_mono := lt_of_lt_of_le hR_out_pos (le_max_left _ _)
  let f_plus : ℝ → ℝ := fun t => z_align ![0, 0, t]
  let f_minus : ℝ → ℝ := fun t => z_align ![0, 0, -t]
  have hray_plus_hd : ∀ t > R_mono,
      ∃ d : ℝ, HasDerivAt f_plus d t ∧ (1 / 2 : ℝ) < d := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hR_mono_pos ht
    have ht_R : D_out.R_out < t := lt_of_le_of_lt (le_max_left _ _) ht
    have ht_2C : 2 * D_out.C_out < t := lt_of_le_of_lt (le_max_right _ _) ht
    let w_t : Vec3 := ![0, 0, t]
    have hnorm_wt : euclidNorm3 w_t = t := by
      unfold euclidNorm3 euclidNormSq3
      simp only [w_t, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : (0 : ℝ) ^ 2 + 0 ^ 2 + t ^ 2 = t ^ 2 := by ring
      rw [this, Real.sqrt_sq ht_pos.le]
    have hwt_mem : w_t ∈ exteriorBall3 D_out.R_out := by
      change D_out.R_out ^ 2 < euclidNormSq3 w_t
      unfold euclidNormSq3
      simp only [w_t, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [hR_out_pos]
    have hd_z : DifferentiableAt ℝ z_align w_t :=
      ((hz_align_cd.contDiffAt ((isOpen_exteriorBall3 D_out.R_out).mem_nhds hwt_mem)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hcurve_hd : HasDerivAt (fun s : ℝ => (![0, 0, s] : Vec3)) (basisVec3 2) t := by
      have heq : (fun s : ℝ => (![0, 0, s] : Vec3)) = fun s : ℝ => s • basisVec3 2 := by
        ext s i; fin_cases i <;> simp [basisVec3]
      rw [heq]
      simpa [one_smul] using (hasDerivAt_id' t).smul_const (basisVec3 2)
    have hc := HasFDerivAt.comp_hasDerivAt t (l := z_align)
      (f := fun s : ℝ => (![0, 0, s] : Vec3)) hd_z.hasFDerivAt hcurve_hd
    change HasDerivAt f_plus (fderiv ℝ z_align w_t (basisVec3 2)) t at hc
    have hb := hbound_all w_t hwt_mem 2
    simp only [↓reduceIte, hnorm_wt] at hb
    have hdiv_lt : D_out.C_out / t < 1 / 2 := by
      rw [div_lt_div_iff₀ ht_pos two_pos]; linarith
    exact ⟨fderiv ℝ z_align w_t (basisVec3 2), hc, by linarith [(abs_le.mp hb).1]⟩
  have hray_minus_hd : ∀ t > R_mono,
      ∃ d : ℝ, HasDerivAt f_minus d t ∧ d < -(1 / 2 : ℝ) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hR_mono_pos ht
    have ht_R : D_out.R_out < t := lt_of_le_of_lt (le_max_left _ _) ht
    have ht_2C : 2 * D_out.C_out < t := lt_of_le_of_lt (le_max_right _ _) ht
    let w_t : Vec3 := ![0, 0, -t]
    have hnorm_wt : euclidNorm3 w_t = t := by
      unfold euclidNorm3 euclidNormSq3
      simp only [w_t, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : (0 : ℝ) ^ 2 + 0 ^ 2 + (-t) ^ 2 = t ^ 2 := by ring
      rw [this, Real.sqrt_sq ht_pos.le]
    have hwt_mem : w_t ∈ exteriorBall3 D_out.R_out := by
      change D_out.R_out ^ 2 < euclidNormSq3 w_t
      unfold euclidNormSq3
      simp only [w_t, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [hR_out_pos]
    have hd_z : DifferentiableAt ℝ z_align w_t :=
      ((hz_align_cd.contDiffAt ((isOpen_exteriorBall3 D_out.R_out).mem_nhds hwt_mem)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hcurve_hd : HasDerivAt (fun s : ℝ => (![0, 0, -s] : Vec3)) (-(basisVec3 2)) t := by
      have heq : (fun s : ℝ => (![0, 0, -s] : Vec3)) = fun s : ℝ => (-s) • basisVec3 2 := by
        ext s i; fin_cases i <;> simp [basisVec3]
      rw [heq]
      simpa [neg_one_smul] using (hasDerivAt_id' t).neg.smul_const (basisVec3 2)
    have hc := HasFDerivAt.comp_hasDerivAt t (l := z_align)
      (f := fun s : ℝ => (![0, 0, -s] : Vec3)) hd_z.hasFDerivAt hcurve_hd
    change HasDerivAt f_minus (fderiv ℝ z_align w_t (-(basisVec3 2))) t at hc
    rw [map_neg] at hc
    have hb := hbound_all w_t hwt_mem 2
    simp only [↓reduceIte, hnorm_wt] at hb
    have hdiv_lt : D_out.C_out / t < 1 / 2 := by
      rw [div_lt_div_iff₀ ht_pos two_pos]; linarith
    exact ⟨-(fderiv ℝ z_align w_t (basisVec3 2)), hc, by linarith [(abs_le.mp hb).1]⟩
  have hplus_slope : ∀ a b : ℝ, R_mono < a → a < b →
      (1 / 2 : ℝ) * (b - a) < f_plus b - f_plus a := by
    intro a b ha hab
    choose d_fn hd_fn hd_gt using hray_plus_hd
    have hmem : ∀ s ∈ Icc a b, R_mono < s := fun s hs => lt_of_lt_of_le ha hs.1
    have hcont : ContinuousOn f_plus (Icc a b) :=
      fun s hs => (hd_fn s (hmem s hs)).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f_plus
      (fun s => if h : R_mono < s then d_fn s h else 0) hab hcont
      (fun s hs => by
        have hms : R_mono < s := lt_trans ha hs.1
        simp only [hms, ↓reduceDIte]; exact hd_fn s hms)
    have hmc : R_mono < c := lt_trans ha hc_mem.1
    simp only [hmc, ↓reduceDIte] at hc_eq
    have hgt : (1 / 2 : ℝ) < (f_plus b - f_plus a) / (b - a) := hc_eq ▸ hd_gt c hmc
    have hba : 0 < b - a := sub_pos.mpr hab
    exact (lt_div_iff₀ hba).mp hgt
  have hminus_slope : ∀ a b : ℝ, R_mono < a → a < b →
      f_minus b - f_minus a < -((1 / 2 : ℝ) * (b - a)) := by
    intro a b ha hab
    choose d_fn hd_fn hd_lt using hray_minus_hd
    have hmem : ∀ s ∈ Icc a b, R_mono < s := fun s hs => lt_of_lt_of_le ha hs.1
    have hcont : ContinuousOn f_minus (Icc a b) :=
      fun s hs => (hd_fn s (hmem s hs)).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f_minus
      (fun s => if h : R_mono < s then d_fn s h else 0) hab hcont
      (fun s hs => by
        have hms : R_mono < s := lt_trans ha hs.1
        simp only [hms, ↓reduceDIte]; exact hd_fn s hms)
    have hmc : R_mono < c := lt_trans ha hc_mem.1
    simp only [hmc, ↓reduceDIte] at hc_eq
    have hlt : (f_minus b - f_minus a) / (b - a) < -(1 / 2 : ℝ) := hc_eq ▸ hd_lt c hmc
    have hba : 0 < b - a := sub_pos.mpr hab
    have h1 := (div_lt_iff₀ hba).mp hlt
    linarith
  have hmono_plus : StrictMonoOn f_plus (Ioi R_mono) := by
    intro a ha b _ hab
    have h1 := hplus_slope a b ha hab
    have hba : 0 < b - a := sub_pos.mpr hab
    linarith
  have hanti_minus : StrictAntiOn f_minus (Ioi R_mono) := by
    intro a ha b _ hab
    have h1 := hminus_slope a b ha hab
    have hba : 0 < b - a := sub_pos.mpr hab
    linarith
  let t₀ := R_mono + 1
  have ht₀_gt : R_mono < t₀ := by dsimp [t₀]; linarith
  have hlim_plus : Tendsto f_plus atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max (t₀ + 1) (t₀ + 2 * (b - f_plus t₀)), fun t ht => ?_⟩
    have ht_gt : t₀ < t := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans ht)
    have ht_b : t₀ + 2 * (b - f_plus t₀) ≤ t := (le_max_right _ _).trans ht
    have hsl := hplus_slope t₀ t ht₀_gt ht_gt
    linarith
  have hlim_minus : Tendsto f_minus atTop atBot := by
    rw [tendsto_atTop_atBot]
    intro b
    refine ⟨max (t₀ + 1) (t₀ + 2 * (f_minus t₀ - b)), fun t ht => ?_⟩
    have ht_gt : t₀ < t := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans ht)
    have ht_b : t₀ + 2 * (f_minus t₀ - b) ≤ t := (le_max_right _ _).trans ht
    have hsl := hminus_slope t₀ t ht₀_gt ht_gt
    linarith
  exact ⟨hbound_all, hmono_plus, hanti_minus, hlim_plus, hlim_minus⟩


/-! ### 4. Local `1D` Axis Slice Parametrization, Two-Component Axis Split `Γ_+ ⊔ Γ_-`, & Global Axis Bijectivity -/

/-- Around every interior symmetry-axis point `q₀ ∈ S₀.Q` (`A.Z (0, q₀) = 0`) and inside any given
open neighborhood `U_nbhd` of `q₀`, the stationary `rot23` Bochner chart slices the symmetry axis
as a single smooth `1D` curve on which `z_Weyl` is strictly monotone (injective and covering an
open interval `(z_Weyl q₀ - η, z_Weyl q₀ + η)`) and `G_tw.u₃` is constant. -/
lemma exists_local_axis_slice_curve4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    {W_ball' : Set Vec3} {z_Weyl : Vec3 → ℝ}
    (hWball'_open : IsOpen W_ball')
    (hQ_sub_Wball' : S.toExterior.Q ⊆ W_ball')
    (hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_Weyl W_ball')
    (hz_inv_Q : ∀ θ : ℝ, ∀ q ∈ S.toExterior.Q, z_Weyl (exteriorSpatialFlow3 S A θ q) = z_Weyl q)
    (hz_axis_ne : ∀ q ∈ S.toExterior.Q, A.Z (spacetimePoint4 0 q) = 0 → fderiv ℝ z_Weyl q ≠ 0)
    {q₀ : Vec3} (hq₀_Q : q₀ ∈ S.toExterior.Q)
    (hAZ0 : A.Z (spacetimePoint4 0 q₀) = 0)
    {U_nbhd : Set Vec3} (hU_open : IsOpen U_nbhd) (hq₀_U : q₀ ∈ U_nbhd) :
    let Axis_Q : Set Vec3 := {q ∈ S.toExterior.Q | A.Z (spacetimePoint4 0 q) = 0}
    ∃ (V_ax : Set Vec3) (η : ℝ),
      IsOpen V_ax ∧ q₀ ∈ V_ax ∧ V_ax ⊆ S.toExterior.Q ∧ V_ax ⊆ U_nbhd ∧
      0 < η ∧
      InjOn z_Weyl (V_ax ∩ Axis_Q) ∧
      Ioo (z_Weyl q₀ - η) (z_Weyl q₀ + η) ⊆ z_Weyl '' (V_ax ∩ Axis_Q) ∧
      (∀ q ∈ V_ax ∩ Axis_Q, G_tw.u₃ q = G_tw.u₃ q₀) := by
  intro Axis_Q
  let S₀ := S.toExterior
  have hq₀_ext : q₀ ∈ E_col.W_ext := E_col.W_ext_eq ▸ Or.inr hq₀_Q
  have hx0_E : spacetimePoint4 0 q₀ ∈ S₀.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr hq₀_Q
  have hZext0 : E_col.Z_ext (spacetimePoint4 0 q₀) = 0 := by
    rw [E_col.agrees_Z_on_Q _ hx0_E]; exact hAZ0
  let W₀ : Set Vec3 := S₀.Q ∩ U_nbhd
  have hW₀_open : IsOpen W₀ := S₀.isOpen_Q.inter hU_open
  have hW₀_sub_ext : W₀ ⊆ E_col.W_ext := fun _ h => E_col.W_ext_eq ▸ Or.inr h.1
  obtain ⟨_, C, hVq_sub_W₀⟩ := exists_stationary_rot23_bochner_chart4 S A E_col hq₀_ext hZext0
    hW₀_open hW₀_sub_ext ⟨hq₀_Q, hq₀_U⟩
  have hVq_sub_Q : C.V_q ⊆ S₀.Q := fun _ h => (hVq_sub_W₀ h).1
  have hVq_sub_U : C.V_q ⊆ U_nbhd := fun _ h => (hVq_sub_W₀ h).2
  -- 1. Stationarity of `C.Φ_chart` along coordinate `0` on `rot23Box4 C.δ`:
  have hbox_open : IsOpen (rot23Box4 C.δ) := isOpen_rot23Box4 C.δ
  have hΦ_shift0 : ∀ z ∈ rot23Box4 C.δ,
      C.Φ_chart z = C.Φ_chart ![0, z 1, z 2, z 3] + (z 0) • basisVec4 0 := by
    intro z hz
    have hseg_mem : ∀ s ∈ Ioo (-C.δ) C.δ, (![s, z 1, z 2, z 3] : Vec4) ∈ rot23Box4 C.δ := by
      intro s hs
      refine ⟨?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero]; exact abs_lt.mpr hs
      · simp only [Matrix.cons_val_one]; exact hz.2.1
      · simp only [Fin.isValue, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]; exact hz.2.2
    ext μ
    let φ_μ : ℝ → ℝ := fun s => C.Φ_chart ![s, z 1, z 2, z 3] μ - s * basisVec4 0 μ
    have hφ_hd : ∀ s ∈ Ioo (-C.δ) C.δ, HasDerivAt φ_μ 0 s := by
      intro s hs
      let z_s : Vec4 := ![s, z 1, z 2, z 3]
      have hzs_mem : z_s ∈ rot23Box4 C.δ := hseg_mem s hs
      have hd_Φ : DifferentiableAt ℝ C.Φ_chart z_s :=
        ((C.Φ_chart_smooth.contDiffAt (hbox_open.mem_nhds hzs_mem)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcurve_hd : HasDerivAt (fun τ : ℝ => (![τ, z 1, z 2, z 3] : Vec4)) (basisVec4 0) s := by
        have heq : (fun τ : ℝ => (![τ, z 1, z 2, z 3] : Vec4)) =
            fun τ : ℝ => ![0, z 1, z 2, z 3] + τ • basisVec4 0 := by
          ext τ ν; fin_cases ν <;> simp [basisVec4]
        rw [heq]
        simpa [one_smul] using ((hasDerivAt_id' s).smul_const (basisVec4 0)).const_add
          (![0, z 1, z 2, z 3] : Vec4)
      have hc := ((coordCLM4 μ).hasFDerivAt.comp z_s hd_Φ.hasFDerivAt).comp_hasDerivAt s hcurve_hd
      change HasDerivAt (fun τ : ℝ => C.Φ_chart ![τ, z 1, z 2, z 3] μ)
        (fderiv ℝ C.Φ_chart z_s (basisVec4 0) μ) s at hc
      have hJ0 : fderiv ℝ C.Φ_chart z_s (basisVec4 0) μ = basisVec4 0 μ := by
        have hmv : ((jacobianMat4 C.Φ_chart z_s).mulVec (basisVec4 0)) μ =
            fderiv ℝ C.Φ_chart z_s (basisVec4 0) μ := by
          rw [← jacobianMat4_eq_fderiv_apply hd_Φ μ 0]
          simp [Matrix.mulVec, dotProduct, basisVec4_apply]
        rw [← hmv, C.push_stationary z_s hzs_mem]; rfl
      rw [hJ0] at hc
      have hlin : HasDerivAt (fun τ : ℝ => τ * basisVec4 0 μ) (basisVec4 0 μ) s := by
        simpa using (hasDerivAt_id' s).mul_const (basisVec4 0 μ)
      have hsub := hc.fun_sub hlin
      rwa [sub_self] at hsub
    have hmvt : ∀ a b : ℝ, a ∈ Ioo (-C.δ) C.δ → b ∈ Ioo (-C.δ) C.δ → a < b → φ_μ b = φ_μ a := by
      intro a b ha hb hab
      have hsub : Icc a b ⊆ Ioo (-C.δ) C.δ := fun s hs =>
        ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 hb.2⟩
      have hcont : ContinuousOn φ_μ (Icc a b) :=
        fun s hs => (hφ_hd s (hsub hs)).continuousAt.continuousWithinAt
      obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope φ_μ (fun _ => (0 : ℝ)) hab hcont
        (fun s hs => hφ_hd s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩))
      have hnum0 : φ_μ b - φ_μ a = 0 :=
        (div_eq_zero_iff.mp hc_eq.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hab))
      linarith
    have hz0_I : z 0 ∈ Ioo (-C.δ) C.δ := abs_lt.mp hz.1
    have h0_I : (0 : ℝ) ∈ Ioo (-C.δ) C.δ := ⟨by linarith [C.δ_pos], C.δ_pos⟩
    have heq0 : φ_μ (z 0) = φ_μ 0 := by
      rcases lt_trichotomy (z 0) 0 with hlt | h0 | hgt
      · exact (hmvt (z 0) 0 hz0_I h0_I hlt).symm
      · rw [h0]
      · exact hmvt 0 (z 0) h0_I hz0_I hgt
    have hz_eta : (![z 0, z 1, z 2, z 3] : Vec4) = z := by
      ext ν; fin_cases ν <;> rfl
    dsimp only [φ_μ] at heq0
    rw [hz_eta, zero_mul, sub_zero] at heq0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hΦ_sp_indep0 : ∀ z ∈ rot23Box4 C.δ,
      spatialProj4 (C.Φ_chart z) = spatialProj4 (C.Φ_chart ![0, z 1, z 2, z 3]) := by
    intro z hz; ext i
    have h1 := congr_fun (hΦ_shift0 z hz) i.succ
    simpa [spatialProj4, basisVec4] using h1
  -- 2. Choose ball `B_0 = Metric.ball 0 r₀ ⊆ rot23Box4 C.δ` mapping into `stationaryCylinder4 C.V_q`
  --    with `|(C.Φ_chart z) 0| < C.δ`:
  let U_good : Set Vec4 :=
    {z ∈ rot23Box4 C.δ | C.Φ_chart z ∈ stationaryCylinder4 C.V_q ∧ |(C.Φ_chart z) 0| < C.δ}
  have hU_good_open : IsOpen U_good := by
    have h1 : IsOpen {z ∈ rot23Box4 C.δ | C.Φ_chart z ∈ stationaryCylinder4 C.V_q} :=
      C.Φ_chart_smooth.continuousOn.isOpen_inter_preimage hbox_open
        (isOpen_stationaryCylinder4 C.V_q_open)
    have h2 : IsOpen {z ∈ rot23Box4 C.δ | |(C.Φ_chart z) 0| < C.δ} :=
      (((coordCLM4 0).continuous.comp_continuousOn
        C.Φ_chart_smooth.continuousOn).abs).isOpen_inter_preimage hbox_open (isOpen_Iio)
    convert h1.inter h2 using 1
    ext z; dsimp only [U_good]; exact ⟨fun ⟨hz, hV, hδ⟩ => ⟨⟨hz, hV⟩, hz, hδ⟩,
      fun ⟨⟨hz, hV⟩, _, hδ⟩ => ⟨hz, hV, hδ⟩⟩
  have h0_good : (0 : Vec4) ∈ U_good := by
    refine ⟨zero_mem_rot23Box4 C.δ_pos, ?_, ?_⟩
    · rw [C.Φ_chart_zero]; exact (mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr C.q₀_mem_V_q
    · rw [C.Φ_chart_zero]; simp [spacetimePoint4, C.δ_pos]
  obtain ⟨r₀, hr₀_pos, hB0_sub⟩ := Metric.isOpen_iff.mp hU_good_open 0 h0_good
  let B_0 : Set Vec4 := Metric.ball (0 : Vec4) r₀
  let z_4 : Vec4 → ℝ := fun x => z_Weyl (spatialProj4 x)
  have hz_4_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_4 (stationaryCylinder4 W_ball') :=
    hz_cd.comp contDiff_spatialProj4.contDiffOn fun _ hx => hx
  let F : Vec4 → ℝ := z_4 ∘ C.Φ_chart
  have hB0_maps_wb' : MapsTo C.Φ_chart B_0 (stationaryCylinder4 W_ball') :=
    fun _ hz => hQ_sub_Wball' (hVq_sub_Q (hB0_sub hz).2.1)
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F B_0 :=
    hz_4_cd.comp (C.Φ_chart_smooth.mono fun _ hz => (hB0_sub hz).1) hB0_maps_wb'
  have h0_B0 : (0 : Vec4) ∈ B_0 := Metric.mem_ball_self hr₀_pos
  have hnorm_basisVec4_le1 : ∀ a : Fin 4, ‖basisVec4 a‖ ≤ 1 := by
    intro a; rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro μ; by_cases h : μ = a <;> simp [basisVec4, h]
  have hsmul_mem_B0 : ∀ (a : Fin 4) {s : ℝ}, |s| < r₀ → s • basisVec4 a ∈ B_0 := by
    intro a s hs
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg s) (hnorm_basisVec4_le1 a)) hs
  -- 3. `pderiv4 0 F 0 = 0`, `pderiv4 2 F 0 = 0`, `pderiv4 3 F 0 = 0`, hence `pderiv4 1 F 0 ≠ 0`:
  have hF_d0 : DifferentiableAt ℝ F 0 :=
    ((hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_B0)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hp_line_eq : ∀ a : Fin 4,
      HasDerivAt (fun s : ℝ => F (s • basisVec4 a)) (pderiv4 a F 0) 0 := by
    intro a
    have hlin : HasDerivAt (fun s : ℝ => s • basisVec4 a) (basisVec4 a) 0 := by
      simpa [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec4 a)
    have hat : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • basisVec4 a) := by
      rw [zero_smul]; exact hF_d0.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := F) (f := fun s : ℝ => s • basisVec4 a) hat hlin
  have hp0_F : pderiv4 0 F 0 = 0 := by
    have hev : (fun s : ℝ => F (s • basisVec4 0)) =ᶠ[nhds (0 : ℝ)] fun _ => z_Weyl q₀ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with s hs
      have hs_lt : |s| < r₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hmem : s • basisVec4 0 ∈ rot23Box4 C.δ := (hB0_sub (hsmul_mem_B0 0 hs_lt)).1
      dsimp only [F, Function.comp_apply, z_4]
      rw [hΦ_sp_indep0 _ hmem]
      have h0_eq : (![0, (s • basisVec4 0) 1, (s • basisVec4 0) 2, (s • basisVec4 0) 3] : Vec4) =
          0 := by ext ν; fin_cases ν <;> simp [basisVec4]
      rw [h0_eq, C.Φ_chart_zero, spatialProj4_spacetimePoint4]
    exact (hp_line_eq 0).unique ((hasDerivAt_const (0 : ℝ) (z_Weyl q₀)).congr_of_eventuallyEq hev)
  have hF_even_23 : ∀ a : Fin 4, (a = 2 ∨ a = 3) →
      ∀ s : ℝ, |s| < r₀ → F ((-s) • basisVec4 a) = F (s • basisVec4 a) := by
    intro a ha s hs
    have hmem_s : s • basisVec4 a ∈ B_0 := hsmul_mem_B0 a hs
    have hbox_s : s • basisVec4 a ∈ rot23Box4 C.δ := (hB0_sub hmem_s).1
    have hrot_pi : rot23Map4 Real.pi (s • basisVec4 a) = (-s) • basisVec4 a := by
      rcases ha with rfl | rfl <;> (ext ν; fin_cases ν <;> simp [rot23Map4, basisVec4])
    dsimp only [F, Function.comp_apply, z_4]
    rw [← hrot_pi, C.equivariant_rot23 Real.pi _ hbox_s]
    let x_s := C.Φ_chart (s • basisVec4 a)
    have hxs_Q : x_s ∈ stationaryCylinder4 S₀.Q := hVq_sub_Q (hB0_sub hmem_s).2.1
    rw [E_col.agrees_Φ_on_Q Real.pi x_s hxs_Q]
    have hx0_s : spacetimePoint4 0 (spatialProj4 x_s) ∈ stationaryCylinder4 S₀.Q :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hxs_Q
    have hst : x_s = stationaryFlow4 (x_s 0) (spacetimePoint4 0 (spatialProj4 x_s)) := by
      ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    have hsp_eq : spatialProj4 (A.Φ Real.pi x_s) =
        exteriorSpatialFlow3 S A Real.pi (spatialProj4 x_s) := by
      conv_lhs => rw [hst]
      rw [A.periodic_flow.flow_stationary Real.pi (x_s 0) _ hx0_s]
      ext i; simp [stationaryFlow4, spatialProj4, exteriorSpatialFlow3]
    rw [hsp_eq, hz_inv_Q Real.pi (spatialProj4 x_s) hxs_Q]
  have hp2_F : pderiv4 2 F 0 = 0 := by
    have hd_pos := hp_line_eq 2
    have hneg_hd : HasDerivAt (fun s : ℝ => F ((-s) • basisVec4 2)) (-(pderiv4 2 F 0)) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (h₂ := fun s : ℝ => F (s • basisVec4 2))
        (h := fun s : ℝ => -s) (by simpa using hd_pos) (hasDerivAt_id' (0 : ℝ)).neg
      change HasDerivAt (fun s : ℝ => F ((-s) • basisVec4 2)) _ 0 at hc
      simpa using hc
    have hev : (fun s : ℝ => F ((-s) • basisVec4 2)) =ᶠ[nhds (0 : ℝ)]
        fun s : ℝ => F (s • basisVec4 2) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with s hs
      exact hF_even_23 2 (Or.inl rfl) s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have heq := (hneg_hd.congr_of_eventuallyEq hev.symm).unique hd_pos
    linarith
  have hp3_F : pderiv4 3 F 0 = 0 := by
    have hd_pos := hp_line_eq 3
    have hneg_hd : HasDerivAt (fun s : ℝ => F ((-s) • basisVec4 3)) (-(pderiv4 3 F 0)) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (h₂ := fun s : ℝ => F (s • basisVec4 3))
        (h := fun s : ℝ => -s) (by simpa using hd_pos) (hasDerivAt_id' (0 : ℝ)).neg
      change HasDerivAt (fun s : ℝ => F ((-s) • basisVec4 3)) _ 0 at hc
      simpa using hc
    have hev : (fun s : ℝ => F ((-s) • basisVec4 3)) =ᶠ[nhds (0 : ℝ)]
        fun s : ℝ => F (s • basisVec4 3) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with s hs
      exact hF_even_23 3 (Or.inr rfl) s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have heq := (hneg_hd.congr_of_eventuallyEq hev.symm).unique hd_pos
    linarith
  let d₀ : ℝ := pderiv4 1 F 0
  have hd₀_ne : d₀ ≠ 0 := by
    intro hd1_0
    have hd1_0' : pderiv4 1 F 0 = 0 := hd1_0
    have hfdF0 : ∀ u : Vec4, fderiv ℝ F 0 u = 0 := by
      intro u
      rw [fderiv_apply_eq_sum_pderiv4, Fin.sum_univ_four, hp0_F, hd1_0', hp2_F, hp3_F]
      ring
    apply hz_axis_ne q₀ hq₀_Q hAZ0
    ext v
    simp only [_root_.zero_apply]
    let u_4 : Vec4 := (jacobianMat4 C.Φ_chart 0)⁻¹.mulVec (spacetimePoint4 0 v)
    have hJu : IsUnit (jacobianMat4 C.Φ_chart 0).det := C.jac_unit 0 (zero_mem_rot23Box4 C.δ_pos)
    have hd_Φ0 : DifferentiableAt ℝ C.Φ_chart 0 :=
      ((C.Φ_chart_smooth.contDiffAt (hbox_open.mem_nhds (zero_mem_rot23Box4 C.δ_pos))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΦ0_u4 : fderiv ℝ C.Φ_chart 0 u_4 = spacetimePoint4 0 v := by
      have hmv : (jacobianMat4 C.Φ_chart 0).mulVec u_4 = fderiv ℝ C.Φ_chart 0 u_4 := by
        ext μ
        have hf_μ : fderiv ℝ C.Φ_chart 0 u_4 μ = fderiv ℝ (fun w => C.Φ_chart w μ) 0 u_4 := by
          have h1 := ((coordCLM4 μ).hasFDerivAt.comp (0 : Vec4) hd_Φ0.hasFDerivAt).fderiv
          exact (congr_arg (fun L => L u_4) h1).symm
        rw [hf_μ, fderiv_apply_eq_sum_pderiv4]
        simp [jacobianMat4, Matrix.mulVec, dotProduct, mul_comm]
      rw [← hmv]
      dsimp only [u_4]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJu, Matrix.one_mulVec]
    have hd_z3 : DifferentiableAt ℝ z_Weyl q₀ :=
      ((hz_cd.contDiffAt (hWball'_open.mem_nhds (hQ_sub_Wball' hq₀_Q))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hproj_clm : HasFDerivAt spatialProj4
        (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (spacetimePoint4 0 q₀) := by
      rw [hasFDerivAt_pi]; intro j; exact (coordCLM4 j.succ).hasFDerivAt
    have hz4_hd : HasFDerivAt z_4
        ((fderiv ℝ z_Weyl q₀).comp (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ))
        (C.Φ_chart 0) := by
      rw [C.Φ_chart_zero]
      have hd_z3' : DifferentiableAt ℝ z_Weyl (spatialProj4 (spacetimePoint4 0 q₀)) := by
        rw [spatialProj4_spacetimePoint4]; exact hd_z3
      have hc := hd_z3'.hasFDerivAt.comp (spacetimePoint4 0 q₀) hproj_clm
      change HasFDerivAt z_4 _ (spacetimePoint4 0 q₀) at hc
      rwa [spatialProj4_spacetimePoint4] at hc
    have hF_u4 : fderiv ℝ F 0 u_4 = fderiv ℝ z_Weyl q₀ v := by
      rw [(hz4_hd.comp 0 hd_Φ0.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hΦ0_u4,
          ContinuousLinearMap.comp_apply]
      have hpr : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ)
          (spacetimePoint4 0 v) = v := by ext j; rfl
      rw [hpr]
    rw [← hF_u4, hfdF0 u_4]
  -- 4. Construct the 1D curve `γ_C t = spatialProj4 (C.Φ_chart ![0, t, 0, 0])` and shrink `δ₂`:
  let γ_C : ℝ → Vec3 := fun t => spatialProj4 (C.Φ_chart (t • basisVec4 1))
  have hγ_C0 : γ_C 0 = q₀ := by
    dsimp only [γ_C]; rw [zero_smul, C.Φ_chart_zero, spatialProj4_spacetimePoint4]
  let g_z : ℝ → ℝ := fun t => z_Weyl (γ_C t)
  have hg_z_eq : ∀ t : ℝ, g_z t = F (t • basisVec4 1) := fun _ => rfl
  have hline1_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t • basisVec4 1) :=
    contDiff_id.smul contDiff_const
  have hg_z_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_z (Metric.ball 0 r₀) := by
    have hm : MapsTo (fun t : ℝ => t • basisVec4 1) (Metric.ball 0 r₀) B_0 :=
      fun t ht => hsmul_mem_B0 1 (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    exact hF_cd.comp hline1_cd.contDiffOn hm
  have hderiv_gz_cont : ContinuousOn (deriv g_z) (Metric.ball 0 r₀) :=
    (hg_z_cd.deriv_of_isOpen Metric.isOpen_ball (m := 1) (by simp)).continuousOn
  have hderiv_gz0 : deriv g_z 0 = d₀ := (hp_line_eq 1).deriv
  have hca_dgz : ContinuousAt (deriv g_z) 0 :=
    hderiv_gz_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))
  have hhalf_pos : 0 < |d₀| / 2 := by positivity [abs_pos.mpr hd₀_ne]
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.continuousAt_iff.mp hca_dgz (|d₀| / 2) hhalf_pos
  let δ₁ : ℝ := min (min r₀ C.δ) r₁
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hr₀_pos C.δ_pos) hr₁_pos
  let δ₂ : ℝ := δ₁ / 2
  have hδ₂_pos : 0 < δ₂ := half_pos hδ₁_pos
  have hIcc_sub : Icc (-δ₂) δ₂ ⊆ Ioo (-δ₁) δ₁ :=
    fun t ht => ⟨by dsimp [δ₂] at ht; linarith [ht.1, hδ₁_pos],
                 by dsimp [δ₂] at ht; linarith [ht.2, hδ₁_pos]⟩
  have hgz_hd_on : ∀ t ∈ Ioo (-δ₁) δ₁,
      HasDerivAt g_z (deriv g_z t) t ∧ |deriv g_z t - d₀| < |d₀| / 2 := by
    intro t ht
    have ht_abs : |t| < δ₁ := abs_lt.mpr ht
    have ht_r0 : t ∈ Metric.ball (0 : ℝ) r₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le ht_abs ((min_le_left _ _).trans (min_le_left _ _))
    have ht_r1 : dist t 0 < r₁ := by
      rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le ht_abs (min_le_right _ _)
    have hd_t : DifferentiableAt ℝ g_z t :=
      ((hg_z_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ht_r0)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hlt := hr₁_ball ht_r1
    rw [Real.dist_eq, hderiv_gz0] at hlt
    exact ⟨hd_t.hasDerivAt, hlt⟩
  let η : ℝ := (|d₀| / 2) * δ₂
  have hη_pos : 0 < η := mul_pos hhalf_pos hδ₂_pos
  have hgz_inj_and_surj :
      InjOn g_z (Ioo (-δ₂) δ₂) ∧
      Ioo (z_Weyl q₀ - η) (z_Weyl q₀ + η) ⊆ g_z '' Ioo (-δ₂) δ₂ := by
    have hgz0 : g_z 0 = z_Weyl q₀ := by dsimp [g_z]; rw [hγ_C0]
    have hcont_Icc : ContinuousOn g_z (Icc (-δ₂) δ₂) :=
      fun t ht => (hgz_hd_on t (hIcc_sub ht)).1.continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hd₀_ne with hd_neg | hd_pos
    · -- `d₀ < 0`: `deriv g_z t < d₀ / 2 < 0` on `Ioo (-δ₁) δ₁`:
      have hd_upper : ∀ t ∈ Ioo (-δ₁) δ₁, deriv g_z t < -(|d₀| / 2) := by
        intro t ht
        have hb := (abs_lt.mp (hgz_hd_on t ht).2).2
        rw [abs_of_neg hd_neg] at hb ⊢; linarith
      have hsl : ∀ a b : ℝ, a ∈ Icc (-δ₂) δ₂ → b ∈ Icc (-δ₂) δ₂ → a < b →
          g_z b - g_z a < -((|d₀| / 2) * (b - a)) := by
        intro a b ha hb hab
        have hsub : Icc a b ⊆ Ioo (-δ₁) δ₁ := fun s hs =>
          hIcc_sub ⟨le_trans ha.1 hs.1, le_trans hs.2 hb.2⟩
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g_z (deriv g_z) hab
          (hcont_Icc.mono fun s hs => ⟨le_trans ha.1 hs.1, le_trans hs.2 hb.2⟩)
          (fun s hs => (hgz_hd_on s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).1)
        have hlt : (g_z b - g_z a) / (b - a) < -(|d₀| / 2) :=
          hc_eq ▸ hd_upper c (hsub ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩)
        have h1 := (div_lt_iff₀ (sub_pos.mpr hab)).mp hlt
        linarith
      have hanti : StrictAntiOn g_z (Icc (-δ₂) δ₂) := fun a ha b hb hab => by
        have h1 := hsl a b ha hb hab
        have h2 : 0 < (|d₀| / 2) * (b - a) := mul_pos hhalf_pos (sub_pos.mpr hab)
        linarith
      refine ⟨(hanti.mono Ioo_subset_Icc_self).injOn, fun c hc => ?_⟩
      have h0_mem : (0 : ℝ) ∈ Icc (-δ₂) δ₂ := ⟨by linarith, by linarith⟩
      have hleft_mem : -δ₂ ∈ Icc (-δ₂) δ₂ := ⟨le_rfl, by linarith⟩
      have hright_mem : δ₂ ∈ Icc (-δ₂) δ₂ := ⟨by linarith, le_rfl⟩
      have htop : z_Weyl q₀ + η < g_z (-δ₂) := by
        have h1 := hsl (-δ₂) 0 hleft_mem h0_mem (by linarith)
        rw [hgz0] at h1; dsimp [η]; linarith
      have hbot : g_z δ₂ < z_Weyl q₀ - η := by
        have h1 := hsl 0 δ₂ h0_mem hright_mem hδ₂_pos
        rw [hgz0] at h1; dsimp [η]; linarith
      have hc_in : c ∈ Icc (g_z δ₂) (g_z (-δ₂)) := ⟨le_of_lt (lt_trans hbot hc.1), le_of_lt (lt_trans hc.2 htop)⟩
      obtain ⟨t, ht_Icc, hgt_c⟩ :=
        intermediate_value_Icc' (by linarith : -δ₂ ≤ δ₂) hcont_Icc hc_in
      have ht_ne_l : t ≠ -δ₂ := by intro rfl; linarith [hc.2]
      have ht_ne_r : t ≠ δ₂ := by intro rfl; linarith [hc.1]
      exact ⟨t, ⟨lt_of_le_of_ne ht_Icc.1 ht_ne_l.symm, lt_of_le_of_ne ht_Icc.2 ht_ne_r⟩, hgt_c⟩
    · -- `0 < d₀`: `0 < d₀ / 2 < deriv g_z t` on `Ioo (-δ₁) δ₁`:
      have hd_lower : ∀ t ∈ Ioo (-δ₁) δ₁, |d₀| / 2 < deriv g_z t := by
        intro t ht
        have hb := (abs_lt.mp (hgz_hd_on t ht).2).1
        rw [abs_of_pos hd_pos] at hb ⊢; linarith
      have hsl : ∀ a b : ℝ, a ∈ Icc (-δ₂) δ₂ → b ∈ Icc (-δ₂) δ₂ → a < b →
          (|d₀| / 2) * (b - a) < g_z b - g_z a := by
        intro a b ha hb hab
        have hsub : Icc a b ⊆ Ioo (-δ₁) δ₁ := fun s hs =>
          hIcc_sub ⟨le_trans ha.1 hs.1, le_trans hs.2 hb.2⟩
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g_z (deriv g_z) hab
          (hcont_Icc.mono fun s hs => ⟨le_trans ha.1 hs.1, le_trans hs.2 hb.2⟩)
          (fun s hs => (hgz_hd_on s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).1)
        have hgt : |d₀| / 2 < (g_z b - g_z a) / (b - a) :=
          hc_eq ▸ hd_lower c (hsub ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩)
        exact (lt_div_iff₀ (sub_pos.mpr hab)).mp hgt
      have hmono : StrictMonoOn g_z (Icc (-δ₂) δ₂) := fun a ha b hb hab => by
        have h1 := hsl a b ha hb hab
        have h2 : 0 < (|d₀| / 2) * (b - a) := mul_pos hhalf_pos (sub_pos.mpr hab)
        linarith
      refine ⟨(hmono.mono Ioo_subset_Icc_self).injOn, fun c hc => ?_⟩
      have h0_mem : (0 : ℝ) ∈ Icc (-δ₂) δ₂ := ⟨by linarith, by linarith⟩
      have hleft_mem : -δ₂ ∈ Icc (-δ₂) δ₂ := ⟨le_rfl, by linarith⟩
      have hright_mem : δ₂ ∈ Icc (-δ₂) δ₂ := ⟨by linarith, le_rfl⟩
      have hbot : g_z (-δ₂) < z_Weyl q₀ - η := by
        have h1 := hsl (-δ₂) 0 hleft_mem h0_mem (by linarith)
        rw [hgz0] at h1; dsimp [η]; linarith
      have htop : z_Weyl q₀ + η < g_z δ₂ := by
        have h1 := hsl 0 δ₂ h0_mem hright_mem hδ₂_pos
        rw [hgz0] at h1; dsimp [η]; linarith
      have hc_in : c ∈ Icc (g_z (-δ₂)) (g_z δ₂) :=
        ⟨le_of_lt (lt_trans hbot hc.1), le_of_lt (lt_trans hc.2 htop)⟩
      obtain ⟨t, ht_Icc, hgt_c⟩ :=
        intermediate_value_Icc (by linarith : -δ₂ ≤ δ₂) hcont_Icc hc_in
      have ht_ne_l : t ≠ -δ₂ := by intro rfl; linarith [hc.1]
      have ht_ne_r : t ≠ δ₂ := by intro rfl; linarith [hc.2]
      exact ⟨t, ⟨lt_of_le_of_ne ht_Icc.1 ht_ne_l.symm, lt_of_le_of_ne ht_Icc.2 ht_ne_r⟩, hgt_c⟩
  -- 5. Open neighborhood `V_ax = {q ∈ C.V_q | |(C.Φ_chart_inv (0, q)) 1| < δ₂}` and exact slice:
  let V_ax : Set Vec3 := {q ∈ C.V_q | |(C.Φ_chart_inv (spacetimePoint4 0 q)) 1| < δ₂}
  have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) := by
    rw [contDiff_pi]; intro μ; cases μ using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact (coordCLM3 i).contDiff
  have hV_ax_open : IsOpen V_ax := by
    have hinv1_cont : ContinuousOn (fun q : Vec3 => |(C.Φ_chart_inv (spacetimePoint4 0 q)) 1|)
        C.V_q :=
      (((coordCLM4 1).continuous.comp_continuousOn
        (C.Φ_chart_inv_smooth.continuousOn.comp hsp0_cd.continuous.continuousOn
          fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)).abs)
    exact hinv1_cont.isOpen_inter_preimage C.V_q_open isOpen_Iio
  have hq₀_Vax : q₀ ∈ V_ax := by
    refine ⟨C.q₀_mem_V_q, ?_⟩
    rw [C.Φ_chart_inv_zero]; simp [hδ₂_pos]
  have hslice_eq : V_ax ∩ Axis_Q = γ_C '' Ioo (-δ₂) δ₂ := by
    ext q; constructor
    · rintro ⟨⟨hq_Vq, hq_inv1⟩, hq_Q, hAZ_q⟩
      let w_q := C.Φ_chart_inv (spacetimePoint4 0 q)
      have hw_box : w_q ∈ rot23Box4 C.δ := C.Φ_chart_inv_slice_maps q hq_Vq
      have hΦ_wq : C.Φ_chart w_q = spacetimePoint4 0 q :=
        C.Φ_chart_right_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Vq)
      have hZ_wq : E_col.Z_ext (C.Φ_chart w_q) = 0 := by
        rw [hΦ_wq, E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Q)]
        exact hAZ_q
      obtain ⟨hw2, hw3⟩ := (C.axis_iff w_q hw_box).mp hZ_wq
      refine ⟨w_q 1, abs_lt.mp hq_inv1, ?_⟩
      have hsp := hΦ_sp_indep0 w_q hw_box
      rw [hΦ_wq, spatialProj4_spacetimePoint4, hw2, hw3] at hsp
      have hvec : (![0, w_q 1, 0, 0] : Vec4) = (w_q 1) • basisVec4 1 := by
        ext ν; fin_cases ν <;> simp [basisVec4]
      rw [hvec] at hsp
      exact hsp.symm
    · rintro ⟨t, ht, rfl⟩
      have ht_abs_r0 : |t| < r₀ :=
        lt_of_lt_of_le (abs_lt.mpr (hIcc_sub ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
          ((min_le_left _ _).trans (min_le_left _ _))
      have ht_abs_δ : |t| < C.δ :=
        lt_of_lt_of_le (abs_lt.mpr (hIcc_sub ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
          ((min_le_left _ _).trans (min_le_right _ _))
      have hz_B0 : t • basisVec4 1 ∈ B_0 := hsmul_mem_B0 1 ht_abs_r0
      obtain ⟨_, hz_Vq, hs_t_lt⟩ := hB0_sub hz_B0
      have hq_Vq : γ_C t ∈ C.V_q := hz_Vq
      have hq_Q : γ_C t ∈ S₀.Q := hVq_sub_Q hq_Vq
      let s_t : ℝ := (C.Φ_chart (t • basisVec4 1)) 0
      let z'_t : Vec4 := ![-s_t, t, 0, 0]
      have hz'_box : z'_t ∈ rot23Box4 C.δ := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [z'_t, Matrix.cons_val_zero, abs_neg]; exact hs_t_lt
        · simp only [z'_t, Matrix.cons_val_one]; exact ht_abs_δ
        · change (z'_t 2) ^ 2 + (z'_t 3) ^ 2 < C.δ ^ 2
          simp only [z'_t, Fin.isValue, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          nlinarith [C.δ_pos]
      have hΦ_z' : C.Φ_chart z'_t = spacetimePoint4 0 (γ_C t) := by
        have hsh := hΦ_shift0 z'_t hz'_box
        have h01 : (![0, z'_t 1, z'_t 2, z'_t 3] : Vec4) = t • basisVec4 1 := by
          ext ν; fin_cases ν <;> simp [z'_t, basisVec4]
        rw [h01] at hsh
        ext ν; cases ν using Fin.cases with
        | zero =>
            have h0 := congr_fun hsh 0
            simp only [z'_t, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              basisVec4, ↓reduceIte, mul_one, spacetimePoint4, Fin.cases_zero] at h0 ⊢
            change C.Φ_chart ![-s_t, t, 0, 0] 0 = 0
            have h0' : C.Φ_chart ![-s_t, t, 0, 0] 0 = s_t + (-s_t) := h0
            linarith
        | succ i =>
            have hi := congr_fun hsh i.succ
            simpa [z'_t, basisVec4, spacetimePoint4, γ_C, spatialProj4] using hi
      have hinv_z' : C.Φ_chart_inv (spacetimePoint4 0 (γ_C t)) = z'_t := by
        rw [← hΦ_z']; exact C.Φ_chart_left_inv z'_t hz'_box
      have hZ_z' : E_col.Z_ext (spacetimePoint4 0 (γ_C t)) = 0 := by
        rw [← hΦ_z']; exact (C.axis_iff z'_t hz'_box).mpr ⟨rfl, rfl⟩
      have hAZ_t : A.Z (spacetimePoint4 0 (γ_C t)) = 0 := by
        rw [← E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hq_Q)]
        exact hZ_z'
      refine ⟨⟨hq_Vq, ?_⟩, hq_Q, hAZ_t⟩
      rw [hinv_z']; simp only [z'_t, Matrix.cons_val_one]; exact abs_lt.mpr ht
  -- 6. Deduce `InjOn z_Weyl`, open interval image, and constancy of `G_tw.u₃` on `V_ax ∩ Axis_Q`:
  have hinj_Vax : InjOn z_Weyl (V_ax ∩ Axis_Q) := by
    rw [hslice_eq]
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ heq
    rw [hgz_inj_and_surj.1 ht₁ ht₂ heq]
  have hsurj_Vax : Ioo (z_Weyl q₀ - η) (z_Weyl q₀ + η) ⊆ z_Weyl '' (V_ax ∩ Axis_Q) := by
    rw [hslice_eq, ← Set.image_comp]
    exact hgz_inj_and_surj.2
  have hu₃_const : ∀ q ∈ V_ax ∩ Axis_Q, G_tw.u₃ q = G_tw.u₃ q₀ := by
    rw [hslice_eq]
    have hγ_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ_C (Metric.ball 0 r₀) := by
      have hm : MapsTo (fun t : ℝ => t • basisVec4 1) (Metric.ball 0 r₀) (rot23Box4 C.δ) :=
        fun t ht => (hB0_sub (hsmul_mem_B0 1 (by simpa [Metric.mem_ball, Real.dist_eq] using ht))).1
      exact contDiff_spatialProj4.contDiffOn.comp
        (C.Φ_chart_smooth.comp hline1_cd.contDiffOn hm) (mapsTo_univ _ _)
    have hu_γ_hd : ∀ t ∈ Ioo (-δ₂) δ₂, HasDerivAt (fun s => G_tw.u₃ (γ_C s)) 0 t := by
      intro t ht
      have hqt_mem : γ_C t ∈ V_ax ∩ Axis_Q := by rw [hslice_eq]; exact ⟨t, ht, rfl⟩
      have hqt_Q : γ_C t ∈ S₀.Q := hqt_mem.2.1
      have hqt_wb : γ_C t ∈ E_col.W_ball := E_col.Q_sub_W_ball hqt_Q
      have hZ0 : E_col.Z_ext (spacetimePoint4 0 (γ_C t)) = 0 := by
        rw [E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hqt_Q)]
        exact hqt_mem.2.2
      have ht_r0 : t ∈ Metric.ball (0 : ℝ) r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le (abs_lt.mpr (hIcc_sub ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
          ((min_le_left _ _).trans (min_le_left _ _))
      have hd_γ : DifferentiableAt ℝ γ_C t :=
        ((hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ht_r0)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hd_u : DifferentiableAt ℝ G_tw.u₃ (γ_C t) :=
        ((G_tw.u₃_smooth.contDiffAt (E_col.W_ball_open.mem_nhds hqt_wb)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hc := HasFDerivAt.comp_hasDerivAt t (l := G_tw.u₃) (f := γ_C)
        hd_u.hasFDerivAt hd_γ.hasDerivAt
      rw [G_tw.u₃_fderiv_zero_of_axis (γ_C t) hqt_wb hZ0, _root_.zero_apply] at hc
      exact hc
    rintro _ ⟨t, ht, rfl⟩
    have hmvt : ∀ a b : ℝ, a ∈ Ioo (-δ₂) δ₂ → b ∈ Ioo (-δ₂) δ₂ → a < b →
        G_tw.u₃ (γ_C b) = G_tw.u₃ (γ_C a) := by
      intro a b ha hb hab
      have hsub : Icc a b ⊆ Ioo (-δ₂) δ₂ := fun s hs =>
        ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 hb.2⟩
      have hcont : ContinuousOn (fun s => G_tw.u₃ (γ_C s)) (Icc a b) :=
        fun s hs => (hu_γ_hd s (hsub hs)).continuousAt.continuousWithinAt
      obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s => G_tw.u₃ (γ_C s))
        (fun _ => (0 : ℝ)) hab hcont
        (fun s hs => hu_γ_hd s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩))
      have hnum0 : G_tw.u₃ (γ_C b) - G_tw.u₃ (γ_C a) = 0 :=
        (div_eq_zero_iff.mp hc_eq.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hab))
      linarith
    have h0_I : (0 : ℝ) ∈ Ioo (-δ₂) δ₂ := ⟨by linarith, hδ₂_pos⟩
    have heq0 : G_tw.u₃ (γ_C t) = G_tw.u₃ (γ_C 0) := by
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact (hmvt t 0 ht h0_I hlt).symm
      · rfl
      · exact hmvt 0 t h0_I ht hgt
    rwa [hγ_C0] at heq0
  exact ⟨V_ax, η, hV_ax_open, hq₀_Vax, fun _ h => hVq_sub_Q h.1, fun _ h => hVq_sub_U h.1,
    hη_pos, hinj_Vax, hsurj_Vax, hu₃_const⟩

/-- Global existence and uniqueness of the axis fiber `∃! q ∈ Axis_Q, z q = c` for every `c > 0`,
given any smooth `S¹`-invariant function `z : W_ball' → ℝ` vanishing on `∂Q`, having nonvanishing
`fderiv` at every axis point in `Q`, strictly increasing to `+∞` along one asymptotic axis ray
`t ↦ D_out.Φ_align ![0, 0, ε_ray * t]` (`ε_ray ∈ {1, -1}`), and diverging to `-∞` along the
opposite asymptotic axis ray `t ↦ D_out.Φ_align ![0, 0, -(ε_ray * t)]`. -/
private lemma axis_fiber_unique_pos_of_ray_limits4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    {r_ball' R_mono ε_ray : ℝ} {W_ball' : Set Vec3} {z : Vec3 → ℝ}
    (hr_gt_E : E_col.r_ball < r_ball')
    (hr_gt_34 : (3 / 4 : ℝ) < r_ball')
    (hr_lt_one : r_ball' < 1)
    (hWball'_img : W_ball' = S.toExterior.Ψ₃ '' exteriorBall3 r_ball')
    (hWball'_open : IsOpen W_ball')
    (hWball'_sub_Wball : W_ball' ⊆ E_col.W_ball)
    (hQ_sub_Wball' : S.toExterior.Q ⊆ W_ball')
    (hε_ray : ε_ray = 1 ∨ ε_ray = -1)
    (hR_mono_ge : D_out.R_out ≤ R_mono)
    (hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) z W_ball')
    (hz_inv_Q : ∀ θ : ℝ, ∀ q ∈ S.toExterior.Q, z (exteriorSpatialFlow3 S A θ q) = z q)
    (hz_hor : ∀ w ∈ unitSphere3, z (S.toExterior.Ψ₃ w) = 0)
    (hz_axis_ne : ∀ q₀ ∈ S.toExterior.Q, A.Z (spacetimePoint4 0 q₀) = 0 → fderiv ℝ z q₀ ≠ 0)
    (hmono_ray : StrictMonoOn (fun t : ℝ => z (D_out.Φ_align ![0, 0, ε_ray * t])) (Set.Ioi R_mono))
    (hlim_pos_ray : Tendsto (fun t : ℝ => z (D_out.Φ_align ![0, 0, ε_ray * t])) atTop atTop)
    (hlim_neg_ray : Tendsto (fun t : ℝ => z (D_out.Φ_align ![0, 0, -(ε_ray * t)])) atTop atBot) :
    ∀ c : ℝ, 0 < c →
      ∃! q : Vec3, (q ∈ S.toExterior.Q ∧ A.Z (spacetimePoint4 0 q) = 0) ∧ z q = c := by
  let S₀ := S.toExterior
  let Axis_Q : Set Vec3 := {q ∈ S₀.Q | A.Z (spacetimePoint4 0 q) = 0}
  let A_u : Set Vec3 := {u : Vec3 | 1 < euclidNorm3 u ∧ A.Z (spacetimePoint4 0 (S₀.Ψ₃ u)) = 0}
  have hε_sq : ε_ray ^ 2 = 1 := by rcases hε_ray with h | h <;> simp [h]
  have habs_ε : |ε_ray| = 1 := by rcases hε_ray with h | h <;> simp [h]
  have hΨ_cd_in : ContDiffOn ℝ (⊤ : ℕ∞) S₀.Ψ₃ (exteriorBall3 S₀.r_in) :=
    contDiffOn_pi.mpr S₀.Ψ₃_smooth
  have hΨ_maps_rb' : MapsTo S₀.Ψ₃ (exteriorBall3 r_ball') W_ball' := by
    rw [hWball'_img]; exact mapsTo_image _ _
  have hrb'_gt_rin : S₀.r_in < r_ball' := lt_trans E_col.r_ball_gt_r_in hr_gt_E
  have hrb'_sub_in : exteriorBall3 r_ball' ⊆ exteriorBall3 S₀.r_in := by
    intro u hu
    change S₀.r_in ^ 2 < euclidNormSq3 u
    have h1 : r_ball' ^ 2 < euclidNormSq3 u := hu
    nlinarith [S₀.r_in_pos, hrb'_gt_rin]
  have hext1_iff : ∀ u : Vec3, u ∈ exteriorBall3 1 ↔ 1 < euclidNorm3 u := by
    intro u
    change (1 : ℝ) ^ 2 < euclidNormSq3 u ↔ 1 < Real.sqrt (euclidNormSq3 u)
    have hnn : 0 ≤ euclidNormSq3 u := by unfold euclidNormSq3; positivity
    constructor
    · intro h; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    · intro h; have hsq := mul_self_lt_mul_self zero_le_one h
      rw [Real.mul_self_sqrt hnn, one_mul] at hsq; linarith
  have hAxis_eq_img : Axis_Q = S₀.Ψ₃ '' A_u := by
    ext q; constructor
    · rintro ⟨hq_Q, hAZ0⟩
      rw [S₀.Q_eq_image] at hq_Q; rcases hq_Q with ⟨u, hu_ext1, rfl⟩
      exact ⟨u, ⟨(hext1_iff u).mp hu_ext1, hAZ0⟩, rfl⟩
    · rintro ⟨u, ⟨hu_gt1, hAZ0⟩, rfl⟩
      refine ⟨?_, hAZ0⟩; rw [S₀.Q_eq_image]; exact ⟨u, (hext1_iff u).mpr hu_gt1, rfl⟩
  have hcoord_le_euclid : ∀ (v : Vec3) (i : Fin 3), |v i| ≤ euclidNorm3 v := by
    intro v i
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    unfold euclidNormSq3; rw [Fin.sum_univ_three]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hcl_Au_props : ∀ u ∈ closure A_u,
      1 ≤ euclidNorm3 u ∧ u ∈ exteriorBall3 r_ball' ∧
      E_col.Z_ext (spacetimePoint4 0 (S₀.Ψ₃ u)) = 0 := by
    intro u hu_cl
    have hclosed_ge1 : IsClosed {v : Vec3 | 1 ≤ euclidNorm3 v} :=
      isClosed_le continuous_const (Real.continuous_sqrt.comp continuous_euclidNormSq3)
    have hu_ge1 : 1 ≤ euclidNorm3 u := by
      have hm : u ∈ {v : Vec3 | 1 ≤ euclidNorm3 v} :=
        closure_minimal (fun _ hv => le_of_lt hv.1) hclosed_ge1 hu_cl
      exact hm
    have hu_rb' : u ∈ exteriorBall3 r_ball' := by
      change r_ball' ^ 2 < euclidNormSq3 u
      have hnn : 0 ≤ euclidNormSq3 u := by unfold euclidNormSq3; positivity
      have h1 : 1 ≤ euclidNormSq3 u := by
        have hsq := mul_self_le_mul_self zero_le_one hu_ge1
        dsimp only [euclidNorm3] at hsq
        rwa [Real.mul_self_sqrt hnn, one_mul] at hsq
      nlinarith [hr_gt_34, hr_lt_one]
    obtain ⟨u_seq, hu_seq_Au, hu_seq_lim⟩ := mem_closure_iff_seq_limit.mp hu_cl
    have hsp0_cont : Continuous (fun q : Vec3 => spacetimePoint4 0 q) := by
      apply continuous_pi; intro μ; cases μ using Fin.cases with
      | zero => exact continuous_const
      | succ i => exact (coordCLM3 i).continuous
    have hWball_sub_ext : E_col.W_ball ⊆ E_col.W_ext :=
      E_col.W_ball_sub_union.trans fun _ h => E_col.W_ext_eq ▸ h
    have hZ_cont_ext : ContinuousOn E_col.Z_ext (stationaryCylinder4 E_col.W_ext) :=
      (contDiffOn_pi.mpr E_col.periodic_flow.killing.smooth).continuousOn
    have hfn_ca : ContinuousAt (fun v => E_col.Z_ext (spacetimePoint4 0 (S₀.Ψ₃ v))) u := by
      have hΨ_ca : ContinuousAt S₀.Ψ₃ u :=
        (hΨ_cd_in.continuousOn.mono hrb'_sub_in).continuousAt
          ((isOpen_exteriorBall3 r_ball').mem_nhds hu_rb')
      have hx_ext : spacetimePoint4 0 (S₀.Ψ₃ u) ∈ stationaryCylinder4 E_col.W_ext :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (hWball_sub_ext (hWball'_sub_Wball (hΨ_maps_rb' hu_rb')))
      have hZ_ca : ContinuousAt E_col.Z_ext (spacetimePoint4 0 (S₀.Ψ₃ u)) :=
        hZ_cont_ext.continuousAt ((isOpen_stationaryCylinder4 E_col.W_ext_open).mem_nhds hx_ext)
      exact ContinuousAt.comp (g := E_col.Z_ext)
        (f := fun v => spacetimePoint4 0 (S₀.Ψ₃ v))
        hZ_ca (ContinuousAt.comp hsp0_cont.continuousAt hΨ_ca)
    have hZ_seq0 : ∀ n : ℕ, E_col.Z_ext (spacetimePoint4 0 (S₀.Ψ₃ (u_seq n))) = 0 := by
      intro n
      have hqn_Q : S₀.Ψ₃ (u_seq n) ∈ S₀.Q := by
        rw [S₀.Q_eq_image]; exact ⟨u_seq n, (hext1_iff _).mpr (hu_seq_Au n).1, rfl⟩
      rw [E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hqn_Q)]
      exact (hu_seq_Au n).2
    have hZ_lim0 : Tendsto (fun n => E_col.Z_ext (spacetimePoint4 0 (S₀.Ψ₃ (u_seq n))))
        atTop (nhds 0) :=
      (tendsto_const_nhds (x := (0 : Vec4))).congr fun n => (hZ_seq0 n).symm
    exact ⟨hu_ge1, hu_rb', tendsto_nhds_unique (hfn_ca.tendsto.comp hu_seq_lim) hZ_lim0⟩
  have hcompact_preimage : ∀ a b : ℝ, a ≤ b → 0 < a →
      let K_ab := {u ∈ closure A_u | a ≤ z (S₀.Ψ₃ u) ∧ z (S₀.Ψ₃ u) ≤ b}
      K_ab ⊆ A_u ∧ IsCompact K_ab := by
    intro a b _ ha_pos K_ab
    have hsub_Au : K_ab ⊆ A_u := by
      intro u ⟨hu_cl, ha_le, _⟩
      obtain ⟨hu_ge1, _, hZext0⟩ := hcl_Au_props u hu_cl
      have hu_ne1 : euclidNorm3 u ≠ 1 := by
        intro h1
        have hu_sph : u ∈ unitSphere3 := by
          change euclidNormSq3 u = 1
          have hnn : 0 ≤ euclidNormSq3 u := by unfold euclidNormSq3; positivity
          have hsq := congr_arg (· ^ 2) h1
          simpa [euclidNorm3, Real.sq_sqrt hnn] using hsq
        rw [hz_hor u hu_sph] at ha_le; linarith
      have hu_gt1 : 1 < euclidNorm3 u := lt_of_le_of_ne hu_ge1 hu_ne1.symm
      have hq_Q : S₀.Ψ₃ u ∈ S₀.Q := by
        rw [S₀.Q_eq_image]; exact ⟨u, (hext1_iff u).mpr hu_gt1, rfl⟩
      rw [E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hq_Q)] at hZext0
      exact ⟨hu_gt1, hZext0⟩
    have hK_closed : IsClosed K_ab := by
      refine IsSeqClosed.isClosed fun u_seq u hu_seq hu_lim => ?_
      have hu_cl : u ∈ closure A_u :=
        isClosed_closure.mem_of_tendsto hu_lim (Eventually.of_forall fun n => (hu_seq n).1)
      obtain ⟨_, hu_rb', _⟩ := hcl_Au_props u hu_cl
      have hzΨ_ca : ContinuousAt (fun v => z (S₀.Ψ₃ v)) u :=
        ContinuousAt.comp (g := z) (f := S₀.Ψ₃)
          (hz_cd.continuousOn.continuousAt (hWball'_open.mem_nhds (hΨ_maps_rb' hu_rb')))
          ((hΨ_cd_in.continuousOn.mono hrb'_sub_in).continuousAt
            ((isOpen_exteriorBall3 r_ball').mem_nhds hu_rb'))
      have hlim_z := hzΨ_ca.tendsto.comp hu_lim
      exact ⟨hu_cl,
        le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_z (fun n => (hu_seq n).2.1),
        le_of_tendsto_of_tendsto' hlim_z tendsto_const_nhds (fun n => (hu_seq n).2.2)⟩
    obtain ⟨B₁, hB₁⟩ := Filter.eventually_atTop.mp
      (hlim_pos_ray.eventually (Filter.eventually_gt_atTop (b + 1)))
    obtain ⟨B₂, hB₂⟩ := Filter.eventually_atTop.mp
      (hlim_neg_ray.eventually (Filter.eventually_lt_atBot (a - 1)))
    let B_far : ℝ := max (R_mono + 1) (max B₁ B₂)
    have hB_gt_Rout : D_out.R_out < B_far :=
      lt_of_le_of_lt hR_mono_ge (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    obtain ⟨R_B, hRB_gt1, hcovers_B⟩ := D_out.covers_outer B_far hB_gt_Rout
    have hK_bdd : Bornology.IsBounded K_ab := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R_B, fun u hu => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hu_Au : u ∈ A_u := hsub_Au hu
      have heucl_le : euclidNorm3 u ≤ R_B := by
        by_contra hgt; push Not at hgt
        have hq_Q : S₀.Ψ₃ u ∈ S₀.Q := by
          rw [S₀.Q_eq_image]; exact ⟨u, (hext1_iff u).mpr hu_Au.1, rfl⟩
        have hΨ_left_u : S₀.Ψ₃_inv (S₀.Ψ₃ u) = u :=
          S₀.Ψ₃_left_inv u (hrb'_sub_in (hcl_Au_props u hu.1).2.1)
        rw [← hΨ_left_u] at hgt
        obtain ⟨hq_Qout, hB_lt_w⟩ := hcovers_B (S₀.Ψ₃ u) hq_Q hgt
        let w := D_out.Φ_align_inv (S₀.Ψ₃ u)
        have hw_mem : w ∈ exteriorBall3 D_out.R_out := D_out.Φ_align_inv_maps hq_Qout
        have hΦw : D_out.Φ_align w = S₀.Ψ₃ u := D_out.Φ_align_right_inv _ hq_Qout
        obtain ⟨hw0, hw1⟩ := (D_out.axis_iff w hw_mem).mp (by rw [hΦw]; exact hu_Au.2)
        have hnorm_w : euclidNorm3 w = |w 2| := by
          unfold euclidNorm3 euclidNormSq3
          rw [Fin.sum_univ_three, hw0, hw1]
          have : (0 : ℝ) ^ 2 + 0 ^ 2 + (w 2) ^ 2 = (w 2) ^ 2 := by ring
          rw [this, Real.sqrt_sq_eq_abs]
        let s : ℝ := ε_ray * w 2
        have habs_s : |s| = |w 2| := by dsimp [s]; rw [abs_mul, habs_ε, one_mul]
        have hs_gt : B_far < |s| := by
          rw [habs_s]; change B_far < euclidNorm3 w at hB_lt_w; rwa [hnorm_w] at hB_lt_w
        have hw2_eq_εs : w 2 = ε_ray * s := by dsimp [s]; linear_combination (w 2) * hε_sq.symm
        rcases lt_or_gt_of_ne (show s ≠ 0 by
            intro h0; simp [h0] at hs_gt; linarith [D_out.R_out_ge_one]) with hs_neg | hs_pos
        · rw [abs_of_neg hs_neg] at hs_gt
          have ht_ge : B₂ ≤ -s :=
            le_trans ((le_max_right _ _).trans (le_max_right _ _)) (le_of_lt hs_gt)
          have hw_eq : w = ![0, 0, -(ε_ray * (-s))] := by
            ext i; fin_cases i <;> simp [hw0, hw1, hw2_eq_εs]
          have hval : z (S₀.Ψ₃ u) < a - 1 := by rw [← hΦw, hw_eq]; exact hB₂ (-s) ht_ge
          linarith [hu.2.1]
        · rw [abs_of_pos hs_pos] at hs_gt
          have ht_ge : B₁ ≤ s :=
            le_trans ((le_max_left _ _).trans (le_max_right _ _)) (le_of_lt hs_gt)
          have hw_eq : w = ![0, 0, ε_ray * s] := by
            ext i; fin_cases i <;> simp [hw0, hw1, ← hw2_eq_εs]
          have hval : b + 1 < z (S₀.Ψ₃ u) := by rw [← hΦw, hw_eq]; exact hB₁ s ht_ge
          linarith [hu.2.2]
      rw [pi_norm_le_iff_of_nonneg (by linarith [hRB_gt1])]
      exact fun i => le_trans (hcoord_le_euclid u i) heucl_le
    exact ⟨hsub_Au, Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩⟩
  let S_im : Set ℝ := Set.Ioi (0 : ℝ) ∩ (z '' Axis_Q)
  let S_miss : Set ℝ := Set.Ioi (0 : ℝ) \ (z '' Axis_Q)
  have hSim_open : IsOpen S_im := by
    rw [isOpen_iff_mem_nhds]
    rintro c ⟨(hc_pos : 0 < c), q₀, hq₀_ax, rfl⟩
    obtain ⟨V_ax, η, _, _, _, _, hη_pos, _, hsurj, _⟩ :=
      exists_local_axis_slice_curve4 S A E_col G_tw hWball'_open hQ_sub_Wball'
        hz_cd hz_inv_Q hz_axis_ne hq₀_ax.1 hq₀_ax.2 isOpen_univ (mem_univ q₀)
    let r_c := min η (z q₀ / 2)
    have hrc_pos : 0 < r_c := lt_min hη_pos (half_pos hc_pos)
    filter_upwards [Ioo_mem_nhds (by linarith : z q₀ - r_c < z q₀)
      (by linarith : z q₀ < z q₀ + r_c)] with c' hc'
    have hc'_pos : 0 < c' := by
      have : r_c ≤ z q₀ / 2 := min_le_right _ _; linarith [hc'.1]
    have hc'_η : c' ∈ Ioo (z q₀ - η) (z q₀ + η) :=
      ⟨by linarith [hc'.1, min_le_left η (z q₀ / 2)],
       by linarith [hc'.2, min_le_left η (z q₀ / 2)]⟩
    rcases hsurj hc'_η with ⟨q', ⟨_, hq'_ax⟩, hzq'⟩
    exact ⟨hc'_pos, q', hq'_ax, hzq'⟩
  have hSmiss_open : IsOpen S_miss := by
    rw [Metric.isOpen_iff]
    intro c ⟨(hc_pos : 0 < c), hc_not⟩
    by_contra hno; push Not at hno
    have hex : ∀ n : ℕ, ∃ cn : ℝ,
        dist cn c < min (c / 2) (1 / ((n : ℝ) + 1)) ∧ cn ∈ z '' Axis_Q := by
      intro n
      have hrn : 0 < min (c / 2) (1 / ((n : ℝ) + 1)) := lt_min (half_pos hc_pos) (by positivity)
      obtain ⟨cn, hcn_ball, hcn_not_miss⟩ := Set.not_subset.mp (hno _ hrn)
      rw [Metric.mem_ball] at hcn_ball
      have hcn_pos : 0 < cn := by
        have hd_le : |cn - c| < c / 2 := by
          rw [← Real.dist_eq]; exact lt_of_lt_of_le hcn_ball (min_le_left _ _)
        linarith [(abs_lt.mp hd_le).1]
      have hcn_in : cn ∈ z '' Axis_Q := by by_contra hni; exact hcn_not_miss ⟨hcn_pos, hni⟩
      exact ⟨cn, hcn_ball, hcn_in⟩
    choose c_seq hc_dist hc_im using hex
    have hc_lim : Tendsto c_seq atTop (nhds c) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => lt_trans (lt_of_lt_of_le (hc_dist n) (min_le_right _ _)) ?_⟩
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 := (div_lt_iff₀ hε).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    obtain ⟨hK_sub_Au, hK_comp⟩ := hcompact_preimage (c / 2) (2 * c) (by linarith) (half_pos hc_pos)
    have hex_u : ∀ n : ℕ, ∃ u : Vec3,
        u ∈ {v ∈ closure A_u | c / 2 ≤ z (S₀.Ψ₃ v) ∧ z (S₀.Ψ₃ v) ≤ 2 * c} ∧
        z (S₀.Ψ₃ u) = c_seq n := by
      intro n
      rcases hc_im n with ⟨qn, hqn_ax, hzq_n⟩
      rw [hAxis_eq_img] at hqn_ax; rcases hqn_ax with ⟨un, hun_Au, rfl⟩
      have hd := le_of_lt (lt_of_lt_of_le (hc_dist n) (min_le_left _ _))
      rw [Real.dist_eq] at hd; have hb := abs_le.mp hd
      exact ⟨un, ⟨subset_closure hun_Au, by linarith [hb.1], by linarith [hb.2]⟩, hzq_n⟩
    choose u_seq hu_K hzu_eq using hex_u
    obtain ⟨u_star, hu_star_K, φ, hφ_mono, hu_sub_lim⟩ := hK_comp.tendsto_subseq hu_K
    have hu_star_rb' : u_star ∈ exteriorBall3 r_ball' := (hcl_Au_props u_star hu_star_K.1).2.1
    have hzΨ_ca : ContinuousAt (fun v => z (S₀.Ψ₃ v)) u_star :=
      ContinuousAt.comp (g := z) (f := S₀.Ψ₃)
        (hz_cd.continuousOn.continuousAt (hWball'_open.mem_nhds (hΨ_maps_rb' hu_star_rb')))
        ((hΨ_cd_in.continuousOn.mono hrb'_sub_in).continuousAt
          ((isOpen_exteriorBall3 r_ball').mem_nhds hu_star_rb'))
    have hz_eq_c : z (S₀.Ψ₃ u_star) = c :=
      tendsto_nhds_unique (hzΨ_ca.tendsto.comp hu_sub_lim)
        ((hc_lim.comp hφ_mono.tendsto_atTop).congr fun k => (hzu_eq (φ k)).symm)
    have hq_star_ax : S₀.Ψ₃ u_star ∈ Axis_Q := by
      rw [hAxis_eq_img]; exact ⟨u_star, hK_sub_Au hu_star_K, rfl⟩
    exact hc_not ⟨S₀.Ψ₃ u_star, hq_star_ax, hz_eq_c⟩
  obtain ⟨B_pos, hB_pos⟩ := Filter.eventually_atTop.mp
    (hlim_pos_ray.eventually (Filter.eventually_gt_atTop (1 : ℝ)))
  obtain ⟨B_neg, hB_neg⟩ := Filter.eventually_atTop.mp
    (hlim_neg_ray.eventually (Filter.eventually_lt_atBot (0 : ℝ)))
  let B_0 : ℝ := max (R_mono + 1) (max B_pos B_neg)
  have hB0_gt_Rout : D_out.R_out < B_0 :=
    lt_of_le_of_lt hR_mono_ge (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  obtain ⟨R_B0, _, hcovers_B0⟩ := D_out.covers_outer B_0 hB0_gt_Rout
  let K_mid : Set Vec3 := closure A_u ∩ Metric.closedBall 0 R_B0
  have hK_mid_comp : IsCompact K_mid :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure.inter Metric.isClosed_closedBall,
       Metric.isBounded_closedBall.subset Set.inter_subset_right⟩
  have hzΨ_cont_Kmid : ContinuousOn (fun v => z (S₀.Ψ₃ v)) K_mid := by
    have hsub_rb' : K_mid ⊆ exteriorBall3 r_ball' := fun v hv => (hcl_Au_props v hv.1).2.1
    exact hz_cd.continuousOn.comp
      ((hΨ_cd_in.continuousOn.mono hrb'_sub_in).mono hsub_rb')
      fun v hv => hΨ_maps_rb' (hsub_rb' hv)
  obtain ⟨M_mid, hM_mid⟩ := hK_mid_comp.exists_bound_of_continuousOn hzΨ_cont_Kmid
  obtain ⟨t_big, hft_big, ht_big_B0⟩ :=
    ((hlim_pos_ray.eventually (Filter.eventually_gt_atTop (max 1 (M_mid + 1)))).and
      (Filter.eventually_gt_atTop B_0)).exists
  let c_big : ℝ := z (D_out.Φ_align ![0, 0, ε_ray * t_big])
  have hc_big_pos : 0 < c_big := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hft_big)
  have hc_big_gt_M : M_mid < c_big :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_of_lt hft_big))
  have hwt_big_mem : (![0, 0, ε_ray * t_big] : Vec3) ∈ exteriorBall3 D_out.R_out := by
    change D_out.R_out ^ 2 < euclidNormSq3 ![0, 0, ε_ray * t_big]
    unfold euclidNormSq3
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have ht_R : D_out.R_out < t_big := lt_trans hB0_gt_Rout ht_big_B0
    have hR_pos : 0 < D_out.R_out := lt_of_lt_of_le zero_lt_one D_out.R_out_ge_one
    have hsq_eq : (ε_ray * t_big) ^ 2 = t_big ^ 2 := by linear_combination (t_big ^ 2) * hε_sq
    nlinarith
  let q_big : Vec3 := D_out.Φ_align ![0, 0, ε_ray * t_big]
  have hq_big_ax : q_big ∈ Axis_Q :=
    ⟨S.Q_end_sub_Q (D_out.Q_out_sub_Q_end (D_out.Φ_align_maps hwt_big_mem)),
     (D_out.axis_iff _ hwt_big_mem).mpr ⟨rfl, rfl⟩⟩
  have hc_big_uniq : ∀ q ∈ Axis_Q, z q = c_big → q = q_big := by
    intro q hq_ax hzq
    rw [hAxis_eq_img] at hq_ax; rcases hq_ax with ⟨u, hu_Au, rfl⟩
    have hu_not_ball : u ∉ Metric.closedBall (0 : Vec3) R_B0 := by
      intro hu_ball
      have hb := hM_mid u ⟨subset_closure hu_Au, hu_ball⟩
      rw [Real.norm_eq_abs, hzq, abs_of_pos hc_big_pos] at hb; linarith
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu_not_ball
    have heucl_gt : R_B0 < euclidNorm3 u := by
      refine lt_of_lt_of_le hu_not_ball ?_
      rw [pi_norm_le_iff_of_nonneg (by unfold euclidNorm3; exact Real.sqrt_nonneg _)]
      exact fun i => hcoord_le_euclid u i
    have hq_Q : S₀.Ψ₃ u ∈ S₀.Q := by
      rw [S₀.Q_eq_image]; exact ⟨u, (hext1_iff u).mpr hu_Au.1, rfl⟩
    have hΨ_left_u : S₀.Ψ₃_inv (S₀.Ψ₃ u) = u :=
      S₀.Ψ₃_left_inv u (hrb'_sub_in (hcl_Au_props u (subset_closure hu_Au)).2.1)
    rw [← hΨ_left_u] at heucl_gt
    obtain ⟨hq_Qout, hB0_lt_w⟩ := hcovers_B0 (S₀.Ψ₃ u) hq_Q heucl_gt
    let w := D_out.Φ_align_inv (S₀.Ψ₃ u)
    have hw_mem : w ∈ exteriorBall3 D_out.R_out := D_out.Φ_align_inv_maps hq_Qout
    have hΦw : D_out.Φ_align w = S₀.Ψ₃ u := D_out.Φ_align_right_inv _ hq_Qout
    obtain ⟨hw0, hw1⟩ := (D_out.axis_iff w hw_mem).mp (by rw [hΦw]; exact hu_Au.2)
    have hnorm_w : euclidNorm3 w = |w 2| := by
      unfold euclidNorm3 euclidNormSq3
      rw [Fin.sum_univ_three, hw0, hw1]
      have : (0 : ℝ) ^ 2 + 0 ^ 2 + (w 2) ^ 2 = (w 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq_eq_abs]
    let s : ℝ := ε_ray * w 2
    have habs_s : |s| = |w 2| := by dsimp [s]; rw [abs_mul, habs_ε, one_mul]
    have hs_gt : B_0 < |s| := by
      rw [habs_s]; change B_0 < euclidNorm3 w at hB0_lt_w; rwa [hnorm_w] at hB0_lt_w
    have hw2_eq_εs : w 2 = ε_ray * s := by dsimp [s]; linear_combination (w 2) * hε_sq.symm
    have hs_pos : 0 < s := by
      by_contra hle; push Not at hle
      have hs_neg : s < 0 := lt_of_le_of_ne hle fun h0 => by
        simp [h0] at hs_gt; linarith [D_out.R_out_ge_one]
      rw [abs_of_neg hs_neg] at hs_gt
      have ht_ge : B_neg ≤ -s :=
        le_trans ((le_max_right _ _).trans (le_max_right _ _)) (le_of_lt hs_gt)
      have hw_eq : w = ![0, 0, -(ε_ray * (-s))] := by
        ext i; fin_cases i <;> simp [hw0, hw1, hw2_eq_εs]
      have hneg_val : z (S₀.Ψ₃ u) < 0 := by rw [← hΦw, hw_eq]; exact hB_neg (-s) ht_ge
      linarith
    rw [abs_of_pos hs_pos] at hs_gt
    have hs_Rmono : R_mono < s :=
      lt_trans (lt_of_lt_of_le (by linarith : R_mono < R_mono + 1) (le_max_left _ _)) hs_gt
    have ht_Rmono : R_mono < t_big :=
      lt_trans (lt_of_lt_of_le (by linarith : R_mono < R_mono + 1) (le_max_left _ _)) ht_big_B0
    have hw_eq : w = ![0, 0, ε_ray * s] := by
      ext i; fin_cases i <;> simp [hw0, hw1, ← hw2_eq_εs]
    have hza_eq : z (D_out.Φ_align ![0, 0, ε_ray * s]) = z (D_out.Φ_align ![0, 0, ε_ray * t_big]) := by
      rwa [← hw_eq, hΦw]
    have hs_eq_t : s = t_big := hmono_ray.injOn hs_Rmono ht_Rmono hza_eq
    rw [← hΦw, hw_eq, hs_eq_t]
  have hSim_all : ∀ c : ℝ, 0 < c → c ∈ z '' Axis_Q := by
    intro c hc
    by_contra hnot
    obtain ⟨x, _, hx_in, hx_miss⟩ := isPreconnected_Ioi S_im S_miss hSim_open hSmiss_open
      (fun y hy => by by_cases h : y ∈ z '' Axis_Q <;> [exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩])
      ⟨c_big, hc_big_pos, hc_big_pos, q_big, hq_big_ax, rfl⟩
      ⟨c, hc, hc, hnot⟩
    exact hx_miss.2 hx_in.2
  let U_uniq : Set ℝ := {c ∈ Set.Ioi (0 : ℝ) | ∃! q : Vec3, q ∈ Axis_Q ∧ z q = c}
  let U_mult : Set ℝ :=
    {c ∈ Set.Ioi (0 : ℝ) | ∃ q₁ ∈ Axis_Q, ∃ q₂ ∈ Axis_Q, q₁ ≠ q₂ ∧ z q₁ = c ∧ z q₂ = c}
  have hU_mult_open : IsOpen U_mult := by
    rw [isOpen_iff_mem_nhds]
    rintro c ⟨(hc_pos : 0 < c), q₁, hq₁_ax, q₂, hq₂_ax, hne12, hzq₁, hzq₂⟩
    have hd_pos : 0 < dist q₁ q₂ := dist_pos.mpr hne12
    let B₁ := Metric.ball q₁ (dist q₁ q₂ / 2)
    let B₂ := Metric.ball q₂ (dist q₁ q₂ / 2)
    have hdisj : Disjoint B₁ B₂ := Metric.ball_disjoint_ball (by linarith)
    obtain ⟨V₁, η₁, _, _, _, hV₁_B₁, hη₁_pos, _, hsurj₁, _⟩ :=
      exists_local_axis_slice_curve4 S A E_col G_tw hWball'_open hQ_sub_Wball'
        hz_cd hz_inv_Q hz_axis_ne hq₁_ax.1 hq₁_ax.2 Metric.isOpen_ball
        (Metric.mem_ball_self (half_pos hd_pos))
    obtain ⟨V₂, η₂, _, _, _, hV₂_B₂, hη₂_pos, _, hsurj₂, _⟩ :=
      exists_local_axis_slice_curve4 S A E_col G_tw hWball'_open hQ_sub_Wball'
        hz_cd hz_inv_Q hz_axis_ne hq₂_ax.1 hq₂_ax.2 Metric.isOpen_ball
        (Metric.mem_ball_self (half_pos hd_pos))
    let r_c := min (c / 2) (min η₁ η₂)
    have hrc_pos : 0 < r_c := lt_min (half_pos hc_pos) (lt_min hη₁_pos hη₂_pos)
    filter_upwards [Ioo_mem_nhds (by linarith : c - r_c < c) (by linarith : c < c + r_c)]
      with c' hc'
    have hc'_pos : 0 < c' := by have : r_c ≤ c / 2 := min_le_left _ _; linarith [hc'.1]
    have h1 : c' ∈ Ioo (z q₁ - η₁) (z q₁ + η₁) := by
      rw [hzq₁]; have : r_c ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
    have h2 : c' ∈ Ioo (z q₂ - η₂) (z q₂ + η₂) := by
      rw [hzq₂]; have : r_c ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
    rcases hsurj₁ h1 with ⟨q₁', ⟨hq₁'_V, hq₁'_ax⟩, hzq₁'⟩
    rcases hsurj₂ h2 with ⟨q₂', ⟨hq₂'_V, hq₂'_ax⟩, hzq₂'⟩
    have hne' : q₁' ≠ q₂' := fun heq =>
      Set.disjoint_left.mp hdisj (hV₁_B₁ hq₁'_V) (heq ▸ hV₂_B₂ hq₂'_V)
    exact ⟨hc'_pos, q₁', hq₁'_ax, q₂', hq₂'_ax, hne', hzq₁', hzq₂'⟩
  have hU_uniq_open : IsOpen U_uniq := by
    rw [Metric.isOpen_iff]
    rintro c ⟨(hc_pos : 0 < c), q₀, ⟨hq₀_ax, hzq₀⟩, hq₀_uniq⟩
    obtain ⟨V_ax, _, hVax_open, hq₀_Vax, _, _, _, hinj_Vax, _, _⟩ :=
      exists_local_axis_slice_curve4 S A E_col G_tw hWball'_open hQ_sub_Wball'
        hz_cd hz_inv_Q hz_axis_ne hq₀_ax.1 hq₀_ax.2 isOpen_univ (mem_univ q₀)
    by_contra hno; push Not at hno
    have hex : ∀ n : ℕ, ∃ (cn : ℝ) (qn : Vec3),
        dist cn c < min (c / 2) (1 / ((n : ℝ) + 1)) ∧
        qn ∈ Axis_Q ∧ qn ∉ V_ax ∧ z qn = cn := by
      intro n
      have hrn : 0 < min (c / 2) (1 / ((n : ℝ) + 1)) := lt_min (half_pos hc_pos) (by positivity)
      obtain ⟨cn, hcn_ball, hcn_not_u⟩ := Set.not_subset.mp (hno _ hrn)
      rw [Metric.mem_ball] at hcn_ball
      have hcn_pos : 0 < cn := by
        have hd_le : |cn - c| < c / 2 := by
          rw [← Real.dist_eq]; exact lt_of_lt_of_le hcn_ball (min_le_left _ _)
        linarith [(abs_lt.mp hd_le).1]
      obtain ⟨qa, hqa_ax, hzqa⟩ := hSim_all cn hcn_pos
      have hex_two : ∃ qb ∈ Axis_Q, qb ≠ qa ∧ z qb = cn := by
        by_contra hall_eq; apply hcn_not_u
        refine ⟨hcn_pos, qa, ⟨hqa_ax, hzqa⟩, fun y ⟨hy_ax, hzy⟩ => ?_⟩
        by_contra hne; exact hall_eq ⟨y, hy_ax, hne, hzy⟩
      obtain ⟨qb, hqb_ax, hne_ba, hzqb⟩ := hex_two
      by_cases hqa_V : qa ∈ V_ax
      · have hqb_notV : qb ∉ V_ax := fun hqb_V =>
          hne_ba (hinj_Vax ⟨hqb_V, hqb_ax⟩ ⟨hqa_V, hqa_ax⟩ (hzqb.trans hzqa.symm))
        exact ⟨cn, qb, hcn_ball, hqb_ax, hqb_notV, hzqb⟩
      · exact ⟨cn, qa, hcn_ball, hqa_ax, hqa_V, hzqa⟩
    choose c_seq q_seq hc_dist hq_ax hq_notV hzq_eq using hex
    have hc_lim : Tendsto c_seq atTop (nhds c) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => lt_trans (lt_of_lt_of_le (hc_dist n) (min_le_right _ _)) ?_⟩
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 := (div_lt_iff₀ hε).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    obtain ⟨hK_sub_Au, hK_comp⟩ := hcompact_preimage (c / 2) (2 * c) (by linarith) (half_pos hc_pos)
    have hex_u : ∀ n : ℕ, ∃ un : Vec3,
        un ∈ {v ∈ closure A_u | c / 2 ≤ z (S₀.Ψ₃ v) ∧ z (S₀.Ψ₃ v) ≤ 2 * c} ∧
        S₀.Ψ₃ un = q_seq n := by
      intro n
      have hqn := hq_ax n
      rw [hAxis_eq_img] at hqn; rcases hqn with ⟨un, hun_Au, hΨun⟩
      have hd := le_of_lt (lt_of_lt_of_le (hc_dist n) (min_le_left _ _))
      rw [Real.dist_eq] at hd; have hb := abs_le.mp hd
      have hzun : z (S₀.Ψ₃ un) = c_seq n := by rw [hΨun, hzq_eq n]
      exact ⟨un, ⟨subset_closure hun_Au, by linarith [hb.1], by linarith [hb.2]⟩, hΨun⟩
    choose u_seq hu_K hΨu_eq using hex_u
    obtain ⟨u_star, hu_star_K, φ, hφ_mono, hu_sub_lim⟩ := hK_comp.tendsto_subseq hu_K
    have hu_star_rb' : u_star ∈ exteriorBall3 r_ball' := (hcl_Au_props u_star hu_star_K.1).2.1
    have hΨ_ca : ContinuousAt S₀.Ψ₃ u_star :=
      (hΨ_cd_in.continuousOn.mono hrb'_sub_in).continuousAt
        ((isOpen_exteriorBall3 r_ball').mem_nhds hu_star_rb')
    have hq_sub_lim : Tendsto (fun k => q_seq (φ k)) atTop (nhds (S₀.Ψ₃ u_star)) :=
      (hΨ_ca.tendsto.comp hu_sub_lim).congr fun k => hΨu_eq (φ k)
    have hz_ca : ContinuousAt z (S₀.Ψ₃ u_star) :=
      hz_cd.continuousOn.continuousAt (hWball'_open.mem_nhds (hΨ_maps_rb' hu_star_rb'))
    have hz_eq_c : z (S₀.Ψ₃ u_star) = c :=
      tendsto_nhds_unique (hz_ca.tendsto.comp hq_sub_lim)
        ((hc_lim.comp hφ_mono.tendsto_atTop).congr fun k => (hzq_eq (φ k)).symm)
    have hq_star_ax : S₀.Ψ₃ u_star ∈ Axis_Q := by
      rw [hAxis_eq_img]; exact ⟨u_star, hK_sub_Au hu_star_K, rfl⟩
    have hq_star_eq : S₀.Ψ₃ u_star = q₀ := hq₀_uniq _ ⟨hq_star_ax, hz_eq_c⟩
    have hq_star_notV : S₀.Ψ₃ u_star ∈ V_axᶜ :=
      hVax_open.isClosed_compl.mem_of_tendsto hq_sub_lim
        (Eventually.of_forall fun k => hq_notV (φ k))
    exact hq_star_notV (hq_star_eq ▸ hq₀_Vax)
  intro c hc
  by_contra hnot_u
  obtain ⟨q₁, hq₁_ax, hzq₁⟩ := hSim_all c hc
  have hc_mult : c ∈ U_mult := by
    refine ⟨hc, q₁, hq₁_ax, ?_⟩
    by_contra hall; apply hnot_u
    refine ⟨q₁, ⟨hq₁_ax, hzq₁⟩, fun y ⟨hy_ax, hzy⟩ => ?_⟩
    by_contra hne; exact hall ⟨y, hy_ax, Ne.symm hne, hzq₁, hzy⟩
  obtain ⟨x, _, hx_u, hx_m⟩ := isPreconnected_Ioi U_uniq U_mult hU_uniq_open hU_mult_open
    (fun y hy => by
      by_cases hu : ∃! q : Vec3, q ∈ Axis_Q ∧ z q = y
      · exact Or.inl ⟨hy, hu⟩
      · obtain ⟨qa, hqa_ax, hzqa⟩ := hSim_all y hy
        have hex2 : ∃ qb ∈ Axis_Q, qb ≠ qa ∧ z qb = y := by
          by_contra hall; apply hu
          refine ⟨qa, ⟨hqa_ax, hzqa⟩, fun z ⟨hz_ax, hzz⟩ => ?_⟩
          by_contra hne; exact hall ⟨z, hz_ax, hne, hzz⟩
        obtain ⟨qb, hqb_ax, hne, hzqb⟩ := hex2
        exact Or.inr ⟨hy, qa, hqa_ax, qb, hqb_ax, hne.symm, hzqa, hzqb⟩)
    ⟨c_big, hc_big_pos, hc_big_pos, q_big, ⟨hq_big_ax, rfl⟩,
     fun y ⟨hy_ax, hzy⟩ => hc_big_uniq y hy_ax hzy⟩
    ⟨c, hc, hc_mult⟩
  rcases hx_u.2 with ⟨qx, _, hqx_uniq⟩
  rcases hx_m.2 with ⟨qa, hqa_ax, qb, hqb_ax, hne_ab, hzqa, hzqb⟩
  exact hne_ab ((hqx_uniq qa ⟨hqa_ax, hzqa⟩).trans (hqx_uniq qb ⟨hqb_ax, hzqb⟩).symm)

/-- Bundled global `C^∞` calibrated Weyl conjugate potential `z_Weyl : W_ball' → ℝ`, horizon
calibration (`z_Weyl|_{∂Q} ≡ 0` and outward null radial jet `2 * y_W / (1 + y_W²)` across all of
`unitSphere3`), outer asymptotic gradient bound & ray limits, and two-component symmetry-axis
decomposition `{q ∈ Q | Z (0, q) = 0} = Γ_plus ∪ Γ_minus` with `u₃|_{Γ_±} = ± 4 M a_W` and global
bijectivity `BijOn z_Weyl Γ_plus (Ioi 0)`, `BijOn z_Weyl Γ_minus (Iio 0)`. -/
structure WeylConjugatePotentialData4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A) where
  r_ball' : ℝ
  W_ball' : Set Vec3
  β_Weyl : Vec3 → Vec3
  z_Weyl : Vec3 → ℝ
  σ_pole : ℝ
  y_W : Vec3 → ℝ
  a_W : ℝ
  w_plus : Vec3
  w_minus : Vec3
  Γ_plus : Set Vec3
  Γ_minus : Set Vec3
  r_ball_lt : E_col.r_ball < r_ball'
  three_quarters_lt : (3 / 4 : ℝ) < r_ball'
  r_ball'_lt_one : r_ball' < 1
  W_ball'_eq_image : W_ball' = S.toExterior.Ψ₃ '' exteriorBall3 r_ball'
  W_ball'_eq_preimage :
    W_ball' = {q ∈ S.toExterior.Ω₃ | r_ball' ^ 2 < euclidNormSq3 (S.toExterior.Ψ₃_inv q)}
  W_ball'_open : IsOpen W_ball'
  W_ball'_sub_W_ball : W_ball' ⊆ E_col.W_ball
  Q_sub_W_ball' : S.toExterior.Q ⊆ W_ball'
  horizon_sub_W_ball' : S.toExterior.horizonSection3 ⊆ W_ball'
  β_Weyl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) β_Weyl W_ball'
  β_Weyl_eq :
    ∀ q ∈ W_ball',
      0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q) →
      ∀ i : Fin 3,
        β_Weyl q i =
          D_out.ε_z *
            weylConjugateOneForm4 S.toExterior.g stationaryVec4 E_col.Z_ext
              (spacetimePoint4 0 q) i.succ
  z_Weyl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) z_Weyl W_ball'
  z_Weyl_fderiv : ∀ q ∈ W_ball', HasFDerivAt z_Weyl (vecOneFormCLM3 β_Weyl q) q
  z_Weyl_pderiv3 : ∀ q ∈ W_ball', ∀ i : Fin 3, pderiv3 i z_Weyl q = β_Weyl q i
  z_Weyl_pderiv4 :
    ∀ x ∈ stationaryCylinder4 W_ball',
      0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g
            (spacetimePoint4 0 (spatialProj4 x)) →
      ∀ σ : Fin 4,
        pderiv4 σ (fun y => z_Weyl (spatialProj4 y)) x =
          D_out.ε_z * weylConjugateOneForm4 S.toExterior.g stationaryVec4 E_col.Z_ext x σ
  z_Weyl_invariant_Q :
    ∀ θ : ℝ, ∀ q ∈ S.toExterior.Q, z_Weyl (exteriorSpatialFlow3 S A θ q) = z_Weyl q
  z_Weyl_invariant_hor :
    ∀ β : ℝ, ∀ w ∈ unitSphere3,
      z_Weyl (S.toExterior.Ψ₃ (S.toExterior.sphereFlow3 β w)) = z_Weyl (S.toExterior.Ψ₃ w)
  σ_pole_def : σ_pole = D_out.ε_z * G_tw.σ_J * S.toExterior.ε_K
  σ_pole_cases : σ_pole = 1 ∨ σ_pole = -1
  y_W_def : ∀ w : Vec3, y_W w = σ_pole * G_tw.y_S w
  y_W_bounds : ∀ w ∈ unitSphere3, -1 ≤ y_W w ∧ y_W w ≤ 1
  a_W_def : a_W = -(D_out.ε_z * S.toExterior.ε_K * G_tw.k) * G_tw.M
  abs_a_W_eq_M : |a_W| = G_tw.M
  a_W_sq_eq_M_sq : a_W ^ 2 = G_tw.M ^ 2
  u₃_on_horizon_y_W :
    ∀ w ∈ unitSphere3,
      G_tw.u₃ (S.toExterior.Ψ₃ w) = 8 * G_tw.M * a_W * y_W w / (1 + (y_W w) ^ 2)
  z_Weyl_on_horizon : ∀ w ∈ unitSphere3, z_Weyl (S.toExterior.Ψ₃ w) = 0
  z_Weyl_on_horizonSection3 : ∀ q ∈ S.toExterior.horizonSection3, z_Weyl q = 0
  z_Weyl_outward_null_jet :
    ∀ w ∈ unitSphere3,
      fderiv ℝ z_Weyl (S.toExterior.Ψ₃ w) (spatialProj4 (S.toExterior.outwardNull4 w)) =
        2 * y_W w / (1 + (y_W w) ^ 2)
  w_plus_mem : w_plus ∈ unitSphere3
  w_plus_gen_zero : S.toExterior.sphereGen3 w_plus = 0
  y_W_w_plus : y_W w_plus = 1
  w_minus_mem : w_minus ∈ unitSphere3
  w_minus_gen_zero : S.toExterior.sphereGen3 w_minus = 0
  y_W_w_minus : y_W w_minus = -1
  sphere_gen_zero_iff_eq_poles :
    ∀ w ∈ unitSphere3, S.toExterior.sphereGen3 w = 0 ↔ (w = w_plus ∨ w = w_minus)
  z_Weyl_fderiv_ne_zero_axis_Q :
    ∀ q₀ ∈ S.toExterior.Q, A.Z (spacetimePoint4 0 q₀) = 0 → fderiv ℝ z_Weyl q₀ ≠ 0
  z_Weyl_fderiv_ne_zero_pole :
    ∀ w_pole ∈ unitSphere3, S.toExterior.sphereGen3 w_pole = 0 →
      fderiv ℝ z_Weyl (S.toExterior.Ψ₃ w_pole) ≠ 0
  z_Weyl_outer_fderiv_bound :
    ∀ w ∈ exteriorBall3 D_out.R_out, ∀ a : Fin 3,
      |fderiv ℝ (z_Weyl ∘ D_out.Φ_align) w (basisVec3 a) - (if a = 2 then 1 else 0)| ≤
        D_out.C_out / euclidNorm3 w
  z_Weyl_ray_plus_tendsto :
    Tendsto (fun t : ℝ => z_Weyl (D_out.Φ_align ![0, 0, t])) atTop atTop
  z_Weyl_ray_minus_tendsto :
    Tendsto (fun t : ℝ => z_Weyl (D_out.Φ_align ![0, 0, -t])) atTop atBot
  Γ_plus_def :
    Γ_plus = {q ∈ S.toExterior.Q | A.Z (spacetimePoint4 0 q) = 0 ∧ 0 < z_Weyl q}
  Γ_minus_def :
    Γ_minus = {q ∈ S.toExterior.Q | A.Z (spacetimePoint4 0 q) = 0 ∧ z_Weyl q < 0}
  axis_z_Weyl_ne_zero :
    ∀ q ∈ S.toExterior.Q, A.Z (spacetimePoint4 0 q) = 0 → z_Weyl q ≠ 0
  axis_split :
    {q ∈ S.toExterior.Q | A.Z (spacetimePoint4 0 q) = 0} = Γ_plus ∪ Γ_minus
  Γ_disjoint : Disjoint Γ_plus Γ_minus
  Γ_plus_connected : IsConnected Γ_plus
  Γ_minus_connected : IsConnected Γ_minus
  bijOn_Γ_plus : BijOn z_Weyl Γ_plus (Ioi 0)
  bijOn_Γ_minus : BijOn z_Weyl Γ_minus (Iio 0)
  u₃_on_Γ_plus : ∀ q ∈ Γ_plus, G_tw.u₃ q = 4 * G_tw.M * a_W
  u₃_on_Γ_minus : ∀ q ∈ Γ_minus, G_tw.u₃ q = -(4 * G_tw.M * a_W)

/-- Global construction of the calibrated Weyl conjugate potential and two-component symmetry-axis
bijectivity package `WeylConjugatePotentialData4`. -/
theorem exists_weyl_conjugate_potential_data4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A) :
    Nonempty (WeylConjugatePotentialData4 S A E_col G_tw D_out) := by
  let S₀ := S.toExterior
  obtain ⟨r_ball', W_ball', β_Weyl, z_raw,
    hr_gt_E, hr_gt_34, hr_lt_one, hWball'_img, hWball'_pre, hWball'_open, hWball'_sub_Wball,
    hQ_sub_Wball', hH_sub_Wball', hβ_cd, hβ_eq,
    hz_raw_cd, hz_raw_hd, hz_raw_p3, hz_raw_inv_Q, hz_raw_axis_ne⟩ :=
    exists_weyl_conjugate_potential_raw4 S A E_col G_tw D_out
  obtain ⟨hz_raw_inv_hor, ⟨c_H, hz_raw_hor⟩, hz_raw_jet⟩ :=
    raw_weyl_potential_horizon_calibration4 S A E_col G_tw D_out
      hr_gt_34 hr_lt_one hWball'_img hWball'_open hWball'_sub_Wball hH_sub_Wball'
      hβ_eq hz_raw_cd hz_raw_p3 hz_raw_inv_Q
  let z_Weyl : Vec3 → ℝ := fun q => z_raw q - c_H
  have hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_Weyl W_ball' := hz_raw_cd.sub contDiffOn_const
  have hz_hd : ∀ q ∈ W_ball', HasFDerivAt z_Weyl (vecOneFormCLM3 β_Weyl q) q :=
    fun q hq => (hz_raw_hd q hq).sub_const c_H
  have hz_p3 : ∀ q ∈ W_ball', ∀ i : Fin 3, pderiv3 i z_Weyl q = β_Weyl q i := by
    intro q hq i
    unfold pderiv3
    rw [(hz_hd q hq).fderiv, ← (hz_raw_hd q hq).fderiv]
    exact hz_raw_p3 q hq i
  have hz_p4 : ∀ x ∈ stationaryCylinder4 W_ball',
      0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g
            (spacetimePoint4 0 (spatialProj4 x)) →
      ∀ σ : Fin 4,
        pderiv4 σ (fun y => z_Weyl (spatialProj4 y)) x =
          D_out.ε_z * weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext x σ :=
    fun _ hx hW σ =>
      pderiv4_z4_eq_weylConjugateOneForm4 S A E_col D_out hWball'_open hWball'_sub_Wball
        hβ_eq hz_cd hz_p3 hx hW σ
  have hz_inv_Q : ∀ θ : ℝ, ∀ q ∈ S₀.Q, z_Weyl (exteriorSpatialFlow3 S A θ q) = z_Weyl q := by
    intro θ q hq; dsimp [z_Weyl]; rw [hz_raw_inv_Q θ q hq]
  have hz_inv_hor : ∀ β : ℝ, ∀ w ∈ unitSphere3,
      z_Weyl (S₀.Ψ₃ (S₀.sphereFlow3 β w)) = z_Weyl (S₀.Ψ₃ w) := by
    intro β w hw; dsimp [z_Weyl]; rw [hz_raw_inv_hor β w hw]
  have hz_hor : ∀ w ∈ unitSphere3, z_Weyl (S₀.Ψ₃ w) = 0 := by
    intro w hw; dsimp [z_Weyl]; rw [hz_raw_hor w hw, sub_self]
  have hz_hor_sec : ∀ q ∈ S₀.horizonSection3, z_Weyl q = 0 := by
    rintro _ ⟨w, hw, rfl⟩; exact hz_hor w hw
  have hz_axis_ne : ∀ q₀ ∈ S₀.Q, A.Z (spacetimePoint4 0 q₀) = 0 → fderiv ℝ z_Weyl q₀ ≠ 0 := by
    intro q₀ hq₀ hAZ0
    rw [(hz_hd q₀ (hQ_sub_Wball' hq₀)).fderiv, ← (hz_raw_hd q₀ (hQ_sub_Wball' hq₀)).fderiv]
    exact hz_raw_axis_ne q₀ hq₀ hAZ0
  -- Sign & spin parameters `σ_pole`, `y_W`, `a_W`, `w_plus`, `w_minus`:
  let σ_pole : ℝ := D_out.ε_z * G_tw.σ_J * S₀.ε_K
  have hεK_cases : S₀.ε_K = 1 ∨ S₀.ε_K = -1 := by
    have hsq := S₀.ε_K_sq
    have : (S₀.ε_K - 1) * (S₀.ε_K + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hσ_pole_cases : σ_pole = 1 ∨ σ_pole = -1 := by
    dsimp only [σ_pole]
    rcases D_out.ε_z_cases with h1 | h1 <;>
      rcases G_tw.σ_J_cases with h2 | h2 <;>
        rcases hεK_cases with h3 | h3 <;>
          simp [h1, h2, h3]
  have hσ_pole_sq : σ_pole ^ 2 = 1 := by
    rcases hσ_pole_cases with h1 | h1 <;> simp [h1]
  let y_W : Vec3 → ℝ := fun w => σ_pole * G_tw.y_S w
  have hy_W_sq : ∀ w : Vec3, (y_W w) ^ 2 = (G_tw.y_S w) ^ 2 := by
    intro w; dsimp [y_W]; linear_combination (G_tw.y_S w) ^ 2 * hσ_pole_sq
  have hy_W_bounds : ∀ w ∈ unitSphere3, -1 ≤ y_W w ∧ y_W w ≤ 1 := by
    intro w hw
    have hb := G_tw.y_S_bounds w hw
    dsimp only [y_W]
    rcases hσ_pole_cases with h1 | h1
    · rw [h1, one_mul]; exact hb
    · rw [h1]; constructor <;> linarith [hb.1, hb.2]
  let a_W : ℝ := -(D_out.ε_z * S₀.ε_K * G_tw.k) * G_tw.M
  have hsign_a_cases : -(D_out.ε_z * S₀.ε_K * G_tw.k) = 1 ∨ -(D_out.ε_z * S₀.ε_K * G_tw.k) = -1 := by
    rcases D_out.ε_z_cases with h1 | h1 <;>
      rcases hεK_cases with h2 | h2 <;>
        rcases G_tw.k_cases with h3 | h3 <;>
          simp [h1, h2, h3]
  have habs_a_W : |a_W| = G_tw.M := by
    dsimp only [a_W]; rw [abs_mul, abs_of_pos G_tw.M_pos]
    rcases hsign_a_cases with h1 | h1 <;> simp [h1]
  have ha_W_sq : a_W ^ 2 = G_tw.M ^ 2 := by
    have h1 := congr_arg (· ^ 2) habs_a_W
    simpa [sq_abs] using h1
  have hu₃_hor_yW : ∀ w ∈ unitSphere3,
      G_tw.u₃ (S₀.Ψ₃ w) = 8 * G_tw.M * a_W * y_W w / (1 + (y_W w) ^ 2) := by
    intro w hw
    rw [G_tw.u₃_on_horizon w hw, hy_W_sq w]
    dsimp only [a_W, y_W, σ_pole]
    congr 1
    rcases D_out.ε_z_cases with h1 | h1 <;> rcases hεK_cases with h2 | h2 <;> simp [h1, h2] <;> ring
  have hz_jet : ∀ w ∈ unitSphere3,
      fderiv ℝ z_Weyl (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w)) =
        2 * y_W w / (1 + (y_W w) ^ 2) := by
    intro w hw
    have hq_wb' : S₀.Ψ₃ w ∈ W_ball' := hH_sub_Wball' ⟨w, hw, rfl⟩
    rw [(hz_hd _ hq_wb').fderiv, ← (hz_raw_hd _ hq_wb').fderiv, hz_raw_jet w hw, hy_W_sq w]
  have hz_pole_ne : ∀ w_pole ∈ unitSphere3, S₀.sphereGen3 w_pole = 0 →
      fderiv ℝ z_Weyl (S₀.Ψ₃ w_pole) ≠ 0 := by
    intro w_pole hw_p hz_p hfd0
    have hy_cases : G_tw.y_S w_pole = 1 ∨ G_tw.y_S w_pole = -1 :=
      (G_tw.sphere_gen_zero_iff w_pole hw_p).mp hz_p
    have hyW_sq1 : (y_W w_pole) ^ 2 = 1 := by
      rw [hy_W_sq]; rcases hy_cases with h1 | h1 <;> simp [h1]
    have hyW_ne : y_W w_pole ≠ 0 := by intro h0; rw [h0] at hyW_sq1; norm_num at hyW_sq1
    have happ : fderiv ℝ z_Weyl (S₀.Ψ₃ w_pole) (spatialProj4 (S₀.outwardNull4 w_pole)) = 0 := by
      rw [hfd0]; simp
    rw [hz_jet w_pole hw_p, hyW_sq1] at happ
    have : y_W w_pole = 0 := by linarith
    exact hyW_ne this
  let w_plus : Vec3 := if σ_pole = 1 then G_tw.u_south else G_tw.u_north
  let w_minus : Vec3 := if σ_pole = 1 then G_tw.u_north else G_tw.u_south
  have hw_plus_mem : w_plus ∈ unitSphere3 := by
    dsimp [w_plus]; split_ifs <;> [exact G_tw.u_south_mem; exact G_tw.u_north_mem]
  have hw_plus_gen0 : S₀.sphereGen3 w_plus = 0 := by
    dsimp [w_plus]; split_ifs <;> [exact G_tw.u_south_gen_zero; exact G_tw.u_north_gen_zero]
  have hy_W_plus : y_W w_plus = 1 := by
    dsimp [w_plus, y_W]
    rcases hσ_pole_cases with h1 | h1
    · simp [h1, G_tw.y_S_south]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [h1, hne, G_tw.y_S_north]
  have hw_minus_mem : w_minus ∈ unitSphere3 := by
    dsimp [w_minus]; split_ifs <;> [exact G_tw.u_north_mem; exact G_tw.u_south_mem]
  have hw_minus_gen0 : S₀.sphereGen3 w_minus = 0 := by
    dsimp [w_minus]; split_ifs <;> [exact G_tw.u_north_gen_zero; exact G_tw.u_south_gen_zero]
  have hy_W_minus : y_W w_minus = -1 := by
    dsimp [w_minus, y_W]
    rcases hσ_pole_cases with h1 | h1
    · simp [h1, G_tw.y_S_north]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [h1, hne, G_tw.y_S_south]
  -- Outer asymptotic properties of `z_Weyl`:
  obtain ⟨hz_outer_bnd, hmono_plus, hanti_minus, hlim_plus, hlim_minus⟩ :=
    weyl_potential_outer_asymptotics4 S A E_col D_out hWball'_open hQ_sub_Wball'
      hβ_eq hz_cd hz_hd
  let R_mono : ℝ := max D_out.R_out (2 * D_out.C_out)
  -- Global axis sets `Axis_Q`, `Γ_plus`, `Γ_minus`:
  let Axis_Q : Set Vec3 := {q ∈ S₀.Q | A.Z (spacetimePoint4 0 q) = 0}
  let Γ_plus : Set Vec3 := {q ∈ S₀.Q | A.Z (spacetimePoint4 0 q) = 0 ∧ 0 < z_Weyl q}
  let Γ_minus : Set Vec3 := {q ∈ S₀.Q | A.Z (spacetimePoint4 0 q) = 0 ∧ z_Weyl q < 0}
  -- Fiber existence & uniqueness (`∃! q ∈ Axis_Q, z_Weyl q = c`) for all `c > 0` and all `c < 0`:
  have hfiber_pos : ∀ c : ℝ, 0 < c → ∃! q : Vec3, q ∈ Axis_Q ∧ z_Weyl q = c :=
    axis_fiber_unique_pos_of_ray_limits4 S A E_col G_tw D_out
      (ε_ray := 1) (R_mono := R_mono) hr_gt_E hr_gt_34 hr_lt_one hWball'_img hWball'_open
      hWball'_sub_Wball hQ_sub_Wball' (Or.inl rfl) (le_max_left _ _) hz_cd hz_inv_Q hz_hor
      hz_axis_ne (by simpa [one_mul] using hmono_plus)
      (by simpa [one_mul] using hlim_plus)
      (by simpa [one_mul] using hlim_minus)
  have hfiber_neg : ∀ c : ℝ, c < 0 → ∃! q : Vec3, q ∈ Axis_Q ∧ z_Weyl q = c := by
    let z_neg : Vec3 → ℝ := fun q => -z_Weyl q
    have hzn_axis_ne : ∀ q ∈ S₀.Q, A.Z (spacetimePoint4 0 q) = 0 → fderiv ℝ z_neg q ≠ 0 := by
      intro q hq hAZ0 h0
      have hd : DifferentiableAt ℝ z_Weyl q :=
        ((hz_cd.contDiffAt (hWball'_open.mem_nhds (hQ_sub_Wball' hq))).of_le
          (by simp)).differentiableAt one_ne_zero
      have hneg_fd : fderiv ℝ z_neg q = -(fderiv ℝ z_Weyl q) := hd.hasFDerivAt.neg.fderiv
      rw [hneg_fd, neg_eq_zero] at h0
      exact hz_axis_ne q hq hAZ0 h0
    have hmono_neg : StrictMonoOn (fun t : ℝ => z_neg (D_out.Φ_align ![0, 0, (-1 : ℝ) * t]))
        (Set.Ioi R_mono) := by
      intro a ha b hb hab
      dsimp only [z_neg]
      simp only [neg_one_mul, neg_lt_neg_iff]
      exact hanti_minus ha hb hab
    have hlim_neg_top : Tendsto (fun t : ℝ => z_neg (D_out.Φ_align ![0, 0, (-1 : ℝ) * t]))
        atTop atTop :=
      (Filter.tendsto_neg_atBot_atTop.comp hlim_minus).congr fun t => by
        dsimp [z_neg]; simp
    have hlim_neg_bot : Tendsto (fun t : ℝ => z_neg (D_out.Φ_align ![0, 0, -((-1 : ℝ) * t)]))
        atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp hlim_plus).congr fun t => by
        dsimp [z_neg]; simp
    have hpos_neg := axis_fiber_unique_pos_of_ray_limits4 S A E_col G_tw D_out
      (z := z_neg) (ε_ray := -1) (R_mono := R_mono) hr_gt_E hr_gt_34 hr_lt_one hWball'_img
      hWball'_open hWball'_sub_Wball hQ_sub_Wball' (Or.inr rfl) (le_max_left _ _) hz_cd.neg
      (fun θ q hq => by dsimp [z_neg]; rw [hz_inv_Q θ q hq])
      (fun w hw => by dsimp [z_neg]; rw [hz_hor w hw, neg_zero])
      hzn_axis_ne hmono_neg hlim_neg_top hlim_neg_bot
    intro c hc
    rcases hpos_neg (-c) (neg_pos.mpr hc) with ⟨q₀, ⟨hq₀_ax, hzq₀⟩, hq₀_uniq⟩
    exact ⟨q₀, ⟨hq₀_ax, by dsimp [z_neg] at hzq₀; linarith⟩,
      fun y ⟨hy_ax, hzy⟩ => hq₀_uniq y ⟨hy_ax, by dsimp [z_neg]; linarith⟩⟩
  -- Collar axis curves emanating from any pole `w_pole ∈ unitSphere3` (`S₀.sphereGen3 w_pole = 0`):
  have hpole_axis_curve : ∀ w_pole ∈ unitSphere3, S₀.sphereGen3 w_pole = 0 →
      ∀ {U_p : Set Vec3}, IsOpen U_p → S₀.Ψ₃ w_pole ∈ U_p →
        ∃ (δ_p : ℝ) (γ_p : ℝ → Vec3),
          0 < δ_p ∧
          ContDiffOn ℝ (⊤ : ℕ∞) γ_p (Metric.ball 0 δ_p) ∧
          γ_p 0 = S₀.Ψ₃ w_pole ∧
          HasDerivAt (fun s : ℝ => z_Weyl (γ_p s)) (y_W w_pole) 0 ∧
          (∀ s ∈ Metric.ball 0 δ_p, γ_p s ∈ U_p ∧ γ_p s ∈ W_ball') ∧
          (∀ s ∈ Ioo 0 δ_p, γ_p s ∈ Axis_Q) := by
    intro w_pole hw_p hz_p U_p hUp_open hqp_Up
    let W_p : Set Vec3 := U_p ∩ (E_col.W_inv ∩ W_ball')
    have hWp_open : IsOpen W_p := hUp_open.inter (E_col.W_inv_open.inter hWball'_open)
    have hWp_sub_col : W_p ⊆ S₀.W_col := fun _ h => A.W_col'_sub (E_col.W_inv_sub h.2.1)
    have hqp_H : S₀.Ψ₃ w_pole ∈ S₀.horizonSection3 := ⟨w_pole, hw_p, rfl⟩
    obtain ⟨δ_p, γ_p, hδp_pos, hγp_cd, hγp0, hγp_hd0, hγp_W, hγp_Q⟩ :=
      S₀.exists_axis_curve_in_collar hw_p hz_p hWp_open hWp_sub_col
        ⟨hqp_Up, E_col.horizon_sub_W_inv hqp_H, hH_sub_Wball' hqp_H⟩
    have hyW_sq1 : (y_W w_pole) ^ 2 = 1 := by
      rw [hy_W_sq]
      rcases (G_tw.sphere_gen_zero_iff w_pole hw_p).mp hz_p with h1 | h1 <;> simp [h1]
    have hd_z : DifferentiableAt ℝ z_Weyl (γ_p 0) := by
      rw [hγp0]
      exact ((hz_cd.contDiffAt (hWball'_open.mem_nhds (hH_sub_Wball' hqp_H))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := z_Weyl) (f := γ_p)
      hd_z.hasFDerivAt hγp_hd0
    rw [hγp0, hz_jet w_pole hw_p, hyW_sq1] at hc
    have hval : 2 * y_W w_pole / (1 + 1) = y_W w_pole := by ring
    rw [hval] at hc
    refine ⟨δ_p, γ_p, hδp_pos, hγp_cd, hγp0, hc,
      fun s hs => ⟨(hγp_W s hs).1.1, (hγp_W s hs).1.2.2⟩, fun s hs => ?_⟩
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ_p := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
    have hqs_Q : γ_p s ∈ S₀.Q := hγp_Q s hs
    have hqs_inv : γ_p s ∈ E_col.W_inv := (hγp_W s hs_ball).1.2.1
    have hAZ0 : A.Z (spacetimePoint4 0 (γ_p s)) = 0 := by
      rw [← E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hqs_Q),
          E_col.agrees_Z_on_W_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hqs_inv)]
      exact (hγp_W s hs_ball).2
    exact ⟨hqs_Q, hAZ0⟩
  -- Non-vanishing `z_Weyl q ≠ 0` on `Axis_Q`:
  have haxis_ne_zero : ∀ q ∈ S₀.Q, A.Z (spacetimePoint4 0 q) = 0 → z_Weyl q ≠ 0 := by
    intro q₀ hq₀_Q hAZ0 hzq0
    have hne_pole : q₀ ≠ S₀.Ψ₃ w_plus := by
      intro heq
      rw [S₀.Q_eq_image] at hq₀_Q
      rcases hq₀_Q with ⟨u, hu_ext1, hΨu⟩
      have hu_in : u ∈ exteriorBall3 S₀.r_in := by
        change S₀.r_in ^ 2 < euclidNormSq3 u
        have h1 : (1 : ℝ) ^ 2 < euclidNormSq3 u := hu_ext1
        nlinarith [S₀.r_in_pos, S₀.r_in_lt_one]
      have hw_in : w_plus ∈ exteriorBall3 S₀.r_in := by
        change S₀.r_in ^ 2 < euclidNormSq3 w_plus
        have h1 : euclidNormSq3 w_plus = 1 := hw_plus_mem
        rw [h1]; nlinarith [S₀.r_in_pos, S₀.r_in_lt_one]
      have hu_eq_w : u = w_plus := by
        rw [← S₀.Ψ₃_left_inv u hu_in, hΨu, heq, S₀.Ψ₃_left_inv w_plus hw_in]
      have h1 : (1 : ℝ) ^ 2 < euclidNormSq3 u := hu_ext1
      have h2 : euclidNormSq3 w_plus = 1 := hw_plus_mem
      rw [hu_eq_w, h2] at h1; norm_num at h1
    have hd_pos : 0 < dist q₀ (S₀.Ψ₃ w_plus) := dist_pos.mpr hne_pole
    let B₁ := Metric.ball q₀ (dist q₀ (S₀.Ψ₃ w_plus) / 2)
    let B₂ := Metric.ball (S₀.Ψ₃ w_plus) (dist q₀ (S₀.Ψ₃ w_plus) / 2)
    have hdisj : Disjoint B₁ B₂ := Metric.ball_disjoint_ball (by linarith)
    obtain ⟨V₁, η₁, _, _, _, hV₁_B₁, hη₁_pos, _, hsurj₁, _⟩ :=
      exists_local_axis_slice_curve4 S A E_col G_tw hWball'_open hQ_sub_Wball'
        hz_cd hz_inv_Q hz_axis_ne hq₀_Q hAZ0 Metric.isOpen_ball
        (Metric.mem_ball_self (half_pos hd_pos))
    obtain ⟨δ_p, γ_p, hδp_pos, hγp_cd, hγp0, hγp_hd, hγp_B₂, hγp_ax⟩ :=
      hpole_axis_curve w_plus hw_plus_mem hw_plus_gen0 Metric.isOpen_ball
        (Metric.mem_ball_self (half_pos hd_pos))
    rw [hy_W_plus] at hγp_hd
    have hz_γp0 : z_Weyl (γ_p 0) = 0 := by rw [hγp0]; exact hz_hor w_plus hw_plus_mem
    have hsl_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (1 / 2 : ℝ) < z_Weyl (γ_p s) / s :=
      (tendsto_div_nhdsGT_zero hz_γp0 hγp_hd).eventually
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨s₁, hs₁_Ioo, hs₁_sl⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT hδp_pos) hsl_ev).exists
    have hzs₁_pos : 0 < z_Weyl (γ_p s₁) := by
      have := (lt_div_iff₀ hs₁_Ioo.1).mp hs₁_sl
      linarith [hs₁_Ioo.1]
    have hcont_Icc : ContinuousOn (fun s => z_Weyl (γ_p s)) (Icc 0 s₁) := by
      intro s hs
      have hs_b : s ∈ Metric.ball (0 : ℝ) δ_p := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt hs.2 hs₁_Ioo.2
      exact ContinuousAt.continuousWithinAt
        ((hz_cd.continuousOn.continuousAt
          (hWball'_open.mem_nhds (hγp_B₂ s hs_b).2)).comp
          (hγp_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hs_b)))
    let c₀ : ℝ := min (η₁ / 2) (z_Weyl (γ_p s₁) / 2)
    have hc₀_pos : 0 < c₀ := lt_min (half_pos hη₁_pos) (half_pos hzs₁_pos)
    have hc₀_I₁ : c₀ ∈ Ioo (z_Weyl q₀ - η₁) (z_Weyl q₀ + η₁) := by
      rw [hzq0]
      have : c₀ ≤ η₁ / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    rcases hsurj₁ hc₀_I₁ with ⟨q₁, ⟨hq₁_V₁, hq₁_ax⟩, hzq₁⟩
    have hc₀_I₂ : c₀ ∈ Icc (z_Weyl (γ_p 0)) (z_Weyl (γ_p s₁)) := by
      rw [hz_γp0]
      have : c₀ ≤ z_Weyl (γ_p s₁) / 2 := min_le_right _ _
      exact ⟨le_of_lt hc₀_pos, by linarith⟩
    obtain ⟨s_c, hs_c_Icc, hzs_c⟩ :=
      intermediate_value_Icc (le_of_lt hs₁_Ioo.1) hcont_Icc hc₀_I₂
    change z_Weyl (γ_p s_c) = c₀ at hzs_c
    have hs_c_ne0 : s_c ≠ 0 := by intro heq; rw [heq, hz_γp0] at hzs_c; linarith
    have hs_c_nes1 : s_c ≠ s₁ := by
      intro heq
      rw [heq] at hzs_c
      have : c₀ ≤ z_Weyl (γ_p s₁) / 2 := min_le_right _ _
      linarith
    have hs_c_Ioo : s_c ∈ Ioo 0 δ_p :=
      ⟨lt_of_le_of_ne hs_c_Icc.1 hs_c_ne0.symm, lt_trans (lt_of_le_of_ne hs_c_Icc.2 hs_c_nes1) hs₁_Ioo.2⟩
    have hs_c_ball : s_c ∈ Metric.ball (0 : ℝ) δ_p := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_c_Ioo.1]; exact hs_c_Ioo.2
    let q₂ := γ_p s_c
    have hq₂_ax : q₂ ∈ Axis_Q := hγp_ax s_c hs_c_Ioo
    have hq₁_ne_q₂ : q₁ ≠ q₂ := fun heq =>
      Set.disjoint_left.mp hdisj (hV₁_B₁ hq₁_V₁) (heq ▸ (hγp_B₂ s_c hs_c_ball).1)
    rcases hfiber_pos c₀ hc₀_pos with ⟨q_u, _, hqu_uniq⟩
    exact hq₁_ne_q₂ ((hqu_uniq q₁ ⟨hq₁_ax, hzq₁⟩).trans (hqu_uniq q₂ ⟨hq₂_ax, hzs_c⟩).symm)
  -- Axis split, disjointness, bijectivity:
  have haxis_split : Axis_Q = Γ_plus ∪ Γ_minus := by
    ext q; constructor
    · rintro ⟨hq_Q, hAZ0⟩
      rcases lt_or_gt_of_ne (haxis_ne_zero q hq_Q hAZ0) with hn | hp
      · exact Or.inr ⟨hq_Q, hAZ0, hn⟩
      · exact Or.inl ⟨hq_Q, hAZ0, hp⟩
    · rintro (⟨hq_Q, hAZ0, _⟩ | ⟨hq_Q, hAZ0, _⟩) <;> exact ⟨hq_Q, hAZ0⟩
  have hΓ_disj : Disjoint Γ_plus Γ_minus :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.2.2 h2.2.2
  have hbij_plus : BijOn z_Weyl Γ_plus (Ioi 0) := by
    refine ⟨fun _ h => h.2.2, ?_, ?_⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      rcases hfiber_pos (z_Weyl q₁) hq₁.2.2 with ⟨q_u, _, hqu_uniq⟩
      exact (hqu_uniq q₁ ⟨⟨hq₁.1, hq₁.2.1⟩, rfl⟩).trans
        (hqu_uniq q₂ ⟨⟨hq₂.1, hq₂.2.1⟩, heq.symm⟩).symm
    · intro c (hc : 0 < c)
      rcases hfiber_pos c hc with ⟨q, ⟨⟨hq_Q, hAZ0⟩, hzq⟩, _⟩
      exact ⟨q, ⟨hq_Q, hAZ0, hzq.symm ▸ hc⟩, hzq⟩
  have hbij_minus : BijOn z_Weyl Γ_minus (Iio 0) := by
    refine ⟨fun _ h => h.2.2, ?_, ?_⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      rcases hfiber_neg (z_Weyl q₁) hq₁.2.2 with ⟨q_u, _, hqu_uniq⟩
      exact (hqu_uniq q₁ ⟨⟨hq₁.1, hq₁.2.1⟩, rfl⟩).trans
        (hqu_uniq q₂ ⟨⟨hq₂.1, hq₂.2.1⟩, heq.symm⟩).symm
    · intro c (hc : c < 0)
      rcases hfiber_neg c hc with ⟨q, ⟨⟨hq_Q, hAZ0⟩, hzq⟩, _⟩
      exact ⟨q, ⟨hq_Q, hAZ0, hzq.symm ▸ hc⟩, hzq⟩
  -- Connectedness of `Γ_plus` & `Γ_minus` and constancy of `G_tw.u₃`:
  have hopen_im_plus : ∀ U : Set Vec3, IsOpen U → IsOpen (z_Weyl '' (U ∩ Γ_plus)) := by
    intro U hU_open
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q₀, ⟨hq₀_U, hq₀_Q, hAZ0, hzq₀_pos⟩, rfl⟩
    obtain ⟨V_ax, η, _, _, _, hVax_U, hη_pos, _, hsurj, _⟩ :=
      exists_local_axis_slice_curve4 S A E_col G_tw hWball'_open hQ_sub_Wball'
        hz_cd hz_inv_Q hz_axis_ne hq₀_Q hAZ0 hU_open hq₀_U
    let r_c := min η (z_Weyl q₀ / 2)
    filter_upwards [Ioo_mem_nhds (by linarith [lt_min hη_pos (half_pos hzq₀_pos)] :
        z_Weyl q₀ - r_c < z_Weyl q₀)
      (by linarith [lt_min hη_pos (half_pos hzq₀_pos)] : z_Weyl q₀ < z_Weyl q₀ + r_c)] with c' hc'
    have hc'_pos : 0 < c' := by
      have : r_c ≤ z_Weyl q₀ / 2 := min_le_right _ _
      linarith [hc'.1]
    have hc'_η : c' ∈ Ioo (z_Weyl q₀ - η) (z_Weyl q₀ + η) :=
      ⟨by linarith [hc'.1, min_le_left η (z_Weyl q₀ / 2)],
       by linarith [hc'.2, min_le_left η (z_Weyl q₀ / 2)]⟩
    rcases hsurj hc'_η with ⟨q', ⟨hq'_V, hq'_Q, hAZ'⟩, hzq'⟩
    exact ⟨q', ⟨hVax_U hq'_V, hq'_Q, hAZ', hzq'.symm ▸ hc'_pos⟩, hzq'⟩
  have hopen_im_minus : ∀ U : Set Vec3, IsOpen U → IsOpen (z_Weyl '' (U ∩ Γ_minus)) := by
    intro U hU_open
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q₀, ⟨hq₀_U, hq₀_Q, hAZ0, hzq₀_neg⟩, rfl⟩
    obtain ⟨V_ax, η, _, _, _, hVax_U, hη_pos, _, hsurj, _⟩ :=
      exists_local_axis_slice_curve4 S A E_col G_tw hWball'_open hQ_sub_Wball'
        hz_cd hz_inv_Q hz_axis_ne hq₀_Q hAZ0 hU_open hq₀_U
    let r_c := min η (-(z_Weyl q₀) / 2)
    have hrc_pos : 0 < r_c := lt_min hη_pos (by linarith)
    filter_upwards [Ioo_mem_nhds (by linarith : z_Weyl q₀ - r_c < z_Weyl q₀)
      (by linarith : z_Weyl q₀ < z_Weyl q₀ + r_c)] with c' hc'
    have hc'_neg : c' < 0 := by
      have : r_c ≤ -(z_Weyl q₀) / 2 := min_le_right _ _
      linarith [hc'.2]
    have hc'_η : c' ∈ Ioo (z_Weyl q₀ - η) (z_Weyl q₀ + η) :=
      ⟨by linarith [hc'.1, min_le_left η (-(z_Weyl q₀) / 2)],
       by linarith [hc'.2, min_le_left η (-(z_Weyl q₀) / 2)]⟩
    rcases hsurj hc'_η with ⟨q', ⟨hq'_V, hq'_Q, hAZ'⟩, hzq'⟩
    exact ⟨q', ⟨hVax_U hq'_V, hq'_Q, hAZ', hzq'.symm ▸ hc'_neg⟩, hzq'⟩
  have hΓ_plus_conn : IsConnected Γ_plus := by
    have hne : Γ_plus.Nonempty := by
      rcases hbij_plus.surjOn (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from zero_lt_one) with ⟨q, hq, _⟩
      exact ⟨q, hq⟩
    refine ⟨hne, fun U₁ U₂ hU₁ hU₂ hcov ⟨q₁, hq₁_Γ, hq₁_U₁⟩ ⟨q₂, hq₂_Γ, hq₂_U₂⟩ => ?_⟩
    have him_eq : z_Weyl '' Γ_plus = Set.Ioi (0 : ℝ) := hbij_plus.image_eq
    have hcov_I : Set.Ioi (0 : ℝ) ⊆ z_Weyl '' (U₁ ∩ Γ_plus) ∪ z_Weyl '' (U₂ ∩ Γ_plus) := by
      rw [← him_eq]
      rintro _ ⟨q, hq_Γ, rfl⟩
      rcases hcov hq_Γ with h1 | h2
      · exact Or.inl ⟨q, ⟨h1, hq_Γ⟩, rfl⟩
      · exact Or.inr ⟨q, ⟨h2, hq_Γ⟩, rfl⟩
    obtain ⟨c, _, ⟨qa, ⟨hqa_U₁, hqa_Γ⟩, hzqa⟩, ⟨qb, ⟨hqb_U₂, hqb_Γ⟩, hzqb⟩⟩ :=
      isPreconnected_Ioi _ _ (hopen_im_plus U₁ hU₁) (hopen_im_plus U₂ hU₂) hcov_I
        ⟨z_Weyl q₁, hq₁_Γ.2.2, q₁, ⟨hq₁_U₁, hq₁_Γ⟩, rfl⟩
        ⟨z_Weyl q₂, hq₂_Γ.2.2, q₂, ⟨hq₂_U₂, hq₂_Γ⟩, rfl⟩
    have hab : qa = qb := hbij_plus.injOn hqa_Γ hqb_Γ (hzqa.trans hzqb.symm)
    exact ⟨qa, hqa_Γ, hqa_U₁, hab ▸ hqb_U₂⟩
  have hΓ_minus_conn : IsConnected Γ_minus := by
    have hne : Γ_minus.Nonempty := by
      rcases hbij_minus.surjOn (show (-1 : ℝ) ∈ Set.Iio (0 : ℝ) by norm_num) with ⟨q, hq, _⟩
      exact ⟨q, hq⟩
    refine ⟨hne, fun U₁ U₂ hU₁ hU₂ hcov ⟨q₁, hq₁_Γ, hq₁_U₁⟩ ⟨q₂, hq₂_Γ, hq₂_U₂⟩ => ?_⟩
    have him_eq : z_Weyl '' Γ_minus = Set.Iio (0 : ℝ) := hbij_minus.image_eq
    have hcov_I : Set.Iio (0 : ℝ) ⊆ z_Weyl '' (U₁ ∩ Γ_minus) ∪ z_Weyl '' (U₂ ∩ Γ_minus) := by
      rw [← him_eq]
      rintro _ ⟨q, hq_Γ, rfl⟩
      rcases hcov hq_Γ with h1 | h2
      · exact Or.inl ⟨q, ⟨h1, hq_Γ⟩, rfl⟩
      · exact Or.inr ⟨q, ⟨h2, hq_Γ⟩, rfl⟩
    obtain ⟨c, _, ⟨qa, ⟨hqa_U₁, hqa_Γ⟩, hzqa⟩, ⟨qb, ⟨hqb_U₂, hqb_Γ⟩, hzqb⟩⟩ :=
      isPreconnected_Iio _ _ (hopen_im_minus U₁ hU₁) (hopen_im_minus U₂ hU₂) hcov_I
        ⟨z_Weyl q₁, hq₁_Γ.2.2, q₁, ⟨hq₁_U₁, hq₁_Γ⟩, rfl⟩
        ⟨z_Weyl q₂, hq₂_Γ.2.2, q₂, ⟨hq₂_U₂, hq₂_Γ⟩, rfl⟩
    have hab : qa = qb := hbij_minus.injOn hqa_Γ hqb_Γ (hzqa.trans hzqb.symm)
    exact ⟨qa, hqa_Γ, hqa_U₁, hab ▸ hqb_U₂⟩
  -- `G_tw.u₃` constancy on any connected subset `Γ ⊆ Axis_Q`:
  have hu₃_const_on_conn : ∀ Γ : Set Vec3, Γ ⊆ Axis_Q → IsConnected Γ →
      ∀ q₁ ∈ Γ, ∀ q₂ ∈ Γ, G_tw.u₃ q₁ = G_tw.u₃ q₂ := by
    intro Γ hΓ_sub hΓ_conn q₁ hq₁ q₂ hq₂
    have hex_loc : ∀ q ∈ Axis_Q, ∃ V : Set Vec3, IsOpen V ∧ q ∈ V ∧
        ∀ q' ∈ V ∩ Axis_Q, G_tw.u₃ q' = G_tw.u₃ q := by
      intro q hq
      obtain ⟨V, _, hV_open, hq_V, _, _, _, _, _, hu_eq⟩ :=
        exists_local_axis_slice_curve4 S A E_col G_tw hWball'_open hQ_sub_Wball'
          hz_cd hz_inv_Q hz_axis_ne hq.1 hq.2 isOpen_univ (mem_univ q)
      exact ⟨V, hV_open, hq_V, hu_eq⟩
    let O₁ : Set Vec3 := {x : Vec3 | ∃ V : Set Vec3, IsOpen V ∧ x ∈ V ∧
      ∀ q' ∈ V ∩ Axis_Q, G_tw.u₃ q' = G_tw.u₃ q₁}
    let O₂ : Set Vec3 := {x : Vec3 | ∃ V : Set Vec3, IsOpen V ∧ x ∈ V ∧
      ∀ q' ∈ V ∩ Axis_Q, G_tw.u₃ q' ≠ G_tw.u₃ q₁}
    have hO₁_open : IsOpen O₁ := by
      rw [isOpen_iff_mem_nhds]; rintro x ⟨V, hV_open, hx_V, hV_eq⟩
      filter_upwards [hV_open.mem_nhds hx_V] with y hy using ⟨V, hV_open, hy, hV_eq⟩
    have hO₂_open : IsOpen O₂ := by
      rw [isOpen_iff_mem_nhds]; rintro x ⟨V, hV_open, hx_V, hV_ne⟩
      filter_upwards [hV_open.mem_nhds hx_V] with y hy using ⟨V, hV_open, hy, hV_ne⟩
    have hcov : Γ ⊆ O₁ ∪ O₂ := by
      intro q hq
      obtain ⟨V, hV_open, hq_V, hV_eq⟩ := hex_loc q (hΓ_sub hq)
      by_cases h : G_tw.u₃ q = G_tw.u₃ q₁
      · exact Or.inl ⟨V, hV_open, hq_V, fun q' hq' => (hV_eq q' hq').trans h⟩
      · exact Or.inr ⟨V, hV_open, hq_V, fun q' hq' => by rw [hV_eq q' hq']; exact h⟩
    have hq₁_O₁ : q₁ ∈ O₁ := by
      obtain ⟨V, hV_open, hq_V, hV_eq⟩ := hex_loc q₁ (hΓ_sub hq₁)
      exact ⟨V, hV_open, hq_V, hV_eq⟩
    by_contra hne
    obtain ⟨V, hV_open, hq₂_V, hV_eq⟩ := hex_loc q₂ (hΓ_sub hq₂)
    have hq₂_O₂ : q₂ ∈ O₂ :=
      ⟨V, hV_open, hq₂_V, fun q' hq' => by rw [hV_eq q' hq']; exact Ne.symm hne⟩
    obtain ⟨q, hq_Γ, ⟨V_a, _, hq_Va, hVa_eq⟩, ⟨V_b, _, hq_Vb, hVb_ne⟩⟩ :=
      hΓ_conn.2 O₁ O₂ hO₁_open hO₂_open hcov ⟨q₁, hq₁, hq₁_O₁⟩ ⟨q₂, hq₂, hq₂_O₂⟩
    exact hVb_ne q ⟨hq_Vb, hΓ_sub hq_Γ⟩ (hVa_eq q ⟨hq_Va, hΓ_sub hq_Γ⟩)
  have hu₃_Γ_plus : ∀ q ∈ Γ_plus, G_tw.u₃ q = 4 * G_tw.M * a_W := by
    intro q hq
    obtain ⟨δ_p, γ_p, hδp_pos, hγp_cd, hγp0, hγp_hd, hγp_W, hγp_ax⟩ :=
      hpole_axis_curve w_plus hw_plus_mem hw_plus_gen0 isOpen_univ (mem_univ _)
    rw [hy_W_plus] at hγp_hd
    have hz_γp0 : z_Weyl (γ_p 0) = 0 := by rw [hγp0]; exact hz_hor w_plus hw_plus_mem
    have hsl_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (1 / 2 : ℝ) < z_Weyl (γ_p s) / s :=
      (tendsto_div_nhdsGT_zero hz_γp0 hγp_hd).eventually
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hev_Γ : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), G_tw.u₃ (γ_p s) = G_tw.u₃ q := by
      filter_upwards [Ioo_mem_nhdsGT hδp_pos, hsl_ev] with s hs hsl
      have hz_pos : 0 < z_Weyl (γ_p s) := by
        have := (lt_div_iff₀ hs.1).mp hsl; linarith [hs.1]
      have hγs_ax := hγp_ax s hs
      exact hu₃_const_on_conn Γ_plus (fun _ h => ⟨h.1, h.2.1⟩) hΓ_plus_conn
        (γ_p s) ⟨hγs_ax.1, hγs_ax.2, hz_pos⟩ q hq
    have hu_γ_ca : ContinuousAt (fun s => G_tw.u₃ (γ_p s)) 0 :=
      ContinuousAt.comp
        (G_tw.u₃_smooth.continuousOn.continuousAt
          (E_col.W_ball_open.mem_nhds (hWball'_sub_Wball (hγp_W 0 (Metric.mem_ball_self hδp_pos)).2)))
        (hγp_cd.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδp_pos)))
    have ht1 : Tendsto (fun s => G_tw.u₃ (γ_p s)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (G_tw.u₃ (S₀.Ψ₃ w_plus))) := by
      simpa [hγp0] using hu_γ_ca.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun s => G_tw.u₃ (γ_p s)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (G_tw.u₃ q)) :=
      tendsto_const_nhds.congr' (hev_Γ.mono fun _ h => h.symm)
    have heq := tendsto_nhds_unique ht2 ht1
    rw [heq, hu₃_hor_yW w_plus hw_plus_mem, hy_W_plus]; ring
  have hu₃_Γ_minus : ∀ q ∈ Γ_minus, G_tw.u₃ q = -(4 * G_tw.M * a_W) := by
    intro q hq
    obtain ⟨δ_p, γ_p, hδp_pos, hγp_cd, hγp0, hγp_hd, hγp_W, hγp_ax⟩ :=
      hpole_axis_curve w_minus hw_minus_mem hw_minus_gen0 isOpen_univ (mem_univ _)
    rw [hy_W_minus] at hγp_hd
    have hz_γp0 : z_Weyl (γ_p 0) = 0 := by rw [hγp0]; exact hz_hor w_minus hw_minus_mem
    have hsl_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        z_Weyl (γ_p s) / s < -(1 / 2 : ℝ) :=
      (tendsto_div_nhdsGT_zero hz_γp0 hγp_hd).eventually
        (gt_mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2)))
    have hev_Γ : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), G_tw.u₃ (γ_p s) = G_tw.u₃ q := by
      filter_upwards [Ioo_mem_nhdsGT hδp_pos, hsl_ev] with s hs hsl
      have hz_neg : z_Weyl (γ_p s) < 0 := by
        have := (div_lt_iff₀ hs.1).mp hsl; linarith [hs.1]
      have hγs_ax := hγp_ax s hs
      exact hu₃_const_on_conn Γ_minus (fun _ h => ⟨h.1, h.2.1⟩) hΓ_minus_conn
        (γ_p s) ⟨hγs_ax.1, hγs_ax.2, hz_neg⟩ q hq
    have hu_γ_ca : ContinuousAt (fun s => G_tw.u₃ (γ_p s)) 0 :=
      ContinuousAt.comp
        (G_tw.u₃_smooth.continuousOn.continuousAt
          (E_col.W_ball_open.mem_nhds (hWball'_sub_Wball (hγp_W 0 (Metric.mem_ball_self hδp_pos)).2)))
        (hγp_cd.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδp_pos)))
    have ht1 : Tendsto (fun s => G_tw.u₃ (γ_p s)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (G_tw.u₃ (S₀.Ψ₃ w_minus))) := by
      simpa [hγp0] using hu_γ_ca.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun s => G_tw.u₃ (γ_p s)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (G_tw.u₃ q)) :=
      tendsto_const_nhds.congr' (hev_Γ.mono fun _ h => h.symm)
    have heq := tendsto_nhds_unique ht2 ht1
    rw [heq, hu₃_hor_yW w_minus hw_minus_mem, hy_W_minus]; ring
  -- Pole uniqueness `{w ∈ unitSphere3 | S₀.sphereGen3 w = 0} = {w_plus, w_minus}`:
  have hpole_iff : ∀ w ∈ unitSphere3, S₀.sphereGen3 w = 0 ↔ (w = w_plus ∨ w = w_minus) := by
    intro w hw
    refine ⟨fun hgen0 => ?_, fun h => ?_⟩
    · have hyW_cases : y_W w = 1 ∨ y_W w = -1 := by
        have hsq : (y_W w) ^ 2 = 1 := by
          rw [hy_W_sq]
          rcases (G_tw.sphere_gen_zero_iff w hw).mp hgen0 with h1 | h1 <;> simp [h1]
        have : (y_W w - 1) * (y_W w + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp this with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases hyW_cases with hy1 | hym1
      · refine Or.inl ?_
        by_contra hne
        have hΨ_ne : S₀.Ψ₃ w ≠ S₀.Ψ₃ w_plus := by
          intro hΨ_eq; apply hne
          have hw_in : w ∈ exteriorBall3 S₀.r_in := by
            change S₀.r_in ^ 2 < euclidNormSq3 w
            have h1 : euclidNormSq3 w = 1 := hw
            rw [h1]; nlinarith [S₀.r_in_pos, S₀.r_in_lt_one]
          have hwp_in : w_plus ∈ exteriorBall3 S₀.r_in := by
            change S₀.r_in ^ 2 < euclidNormSq3 w_plus
            have h1 : euclidNormSq3 w_plus = 1 := hw_plus_mem
            rw [h1]; nlinarith [S₀.r_in_pos, S₀.r_in_lt_one]
          rw [← S₀.Ψ₃_left_inv w hw_in, hΨ_eq, S₀.Ψ₃_left_inv w_plus hwp_in]
        have hd_pos : 0 < dist (S₀.Ψ₃ w) (S₀.Ψ₃ w_plus) := dist_pos.mpr hΨ_ne
        let B₁ := Metric.ball (S₀.Ψ₃ w) (dist (S₀.Ψ₃ w) (S₀.Ψ₃ w_plus) / 2)
        let B₂ := Metric.ball (S₀.Ψ₃ w_plus) (dist (S₀.Ψ₃ w) (S₀.Ψ₃ w_plus) / 2)
        have hdisj : Disjoint B₁ B₂ := Metric.ball_disjoint_ball (by linarith)
        obtain ⟨δ₁, γ₁, hδ₁_pos, hγ₁_cd, hγ₁0, hγ₁_hd, hγ₁_B₁, hγ₁_ax⟩ :=
          hpole_axis_curve w hw hgen0 Metric.isOpen_ball (Metric.mem_ball_self (half_pos hd_pos))
        obtain ⟨δ₂, γ₂, hδ₂_pos, hγ₂_cd, hγ₂0, hγ₂_hd, hγ₂_B₂, hγ₂_ax⟩ :=
          hpole_axis_curve w_plus hw_plus_mem hw_plus_gen0 Metric.isOpen_ball
            (Metric.mem_ball_self (half_pos hd_pos))
        rw [hy1] at hγ₁_hd; rw [hy_W_plus] at hγ₂_hd
        have hz_γ₁0 : z_Weyl (γ₁ 0) = 0 := by rw [hγ₁0]; exact hz_hor w hw
        have hz_γ₂0 : z_Weyl (γ₂ 0) = 0 := by rw [hγ₂0]; exact hz_hor w_plus hw_plus_mem
        obtain ⟨s₁, hs₁_Ioo, hs₁_sl⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ₁_pos)
          ((tendsto_div_nhdsGT_zero hz_γ₁0 hγ₁_hd).eventually
            (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1)))).exists
        obtain ⟨s₂, hs₂_Ioo, hs₂_sl⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ₂_pos)
          ((tendsto_div_nhdsGT_zero hz_γ₂0 hγ₂_hd).eventually
            (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1)))).exists
        have hzs₁_pos : 0 < z_Weyl (γ₁ s₁) := by
          have := (lt_div_iff₀ hs₁_Ioo.1).mp hs₁_sl; linarith [hs₁_Ioo.1]
        have hzs₂_pos : 0 < z_Weyl (γ₂ s₂) := by
          have := (lt_div_iff₀ hs₂_Ioo.1).mp hs₂_sl; linarith [hs₂_Ioo.1]
        have hc₁_cont : ContinuousOn (fun s => z_Weyl (γ₁ s)) (Icc 0 s₁) := by
          intro s hs
          have hsb : s ∈ Metric.ball (0 : ℝ) δ₁ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            exact lt_of_le_of_lt hs.2 hs₁_Ioo.2
          exact ContinuousAt.continuousWithinAt
            ((hz_cd.continuousOn.continuousAt (hWball'_open.mem_nhds (hγ₁_B₁ s hsb).2)).comp
              (hγ₁_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hsb)))
        have hc₂_cont : ContinuousOn (fun s => z_Weyl (γ₂ s)) (Icc 0 s₂) := by
          intro s hs
          have hsb : s ∈ Metric.ball (0 : ℝ) δ₂ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            exact lt_of_le_of_lt hs.2 hs₂_Ioo.2
          exact ContinuousAt.continuousWithinAt
            ((hz_cd.continuousOn.continuousAt (hWball'_open.mem_nhds (hγ₂_B₂ s hsb).2)).comp
              (hγ₂_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hsb)))
        let c₀ := min (z_Weyl (γ₁ s₁) / 2) (z_Weyl (γ₂ s₂) / 2)
        have hc₀_pos : 0 < c₀ := lt_min (half_pos hzs₁_pos) (half_pos hzs₂_pos)
        have hc₀_mem₁ : c₀ ∈ Icc (z_Weyl (γ₁ 0)) (z_Weyl (γ₁ s₁)) := by
          rw [hz_γ₁0]
          have : c₀ ≤ z_Weyl (γ₁ s₁) / 2 := min_le_left _ _
          exact ⟨le_of_lt hc₀_pos, by linarith⟩
        have hc₀_mem₂ : c₀ ∈ Icc (z_Weyl (γ₂ 0)) (z_Weyl (γ₂ s₂)) := by
          rw [hz_γ₂0]
          have : c₀ ≤ z_Weyl (γ₂ s₂) / 2 := min_le_right _ _
          exact ⟨le_of_lt hc₀_pos, by linarith⟩
        obtain ⟨t₁, ht₁_Icc, hzt₁⟩ :=
          intermediate_value_Icc (le_of_lt hs₁_Ioo.1) hc₁_cont hc₀_mem₁
        obtain ⟨t₂, ht₂_Icc, hzt₂⟩ :=
          intermediate_value_Icc (le_of_lt hs₂_Ioo.1) hc₂_cont hc₀_mem₂
        change z_Weyl (γ₁ t₁) = c₀ at hzt₁
        change z_Weyl (γ₂ t₂) = c₀ at hzt₂
        have ht₁_Ioo : t₁ ∈ Ioo 0 δ₁ :=
          ⟨lt_of_le_of_ne ht₁_Icc.1 (by intro rfl; linarith),
           lt_of_le_of_lt ht₁_Icc.2 hs₁_Ioo.2⟩
        have ht₂_Ioo : t₂ ∈ Ioo 0 δ₂ :=
          ⟨lt_of_le_of_ne ht₂_Icc.1 (by intro rfl; linarith),
           lt_of_le_of_lt ht₂_Icc.2 hs₂_Ioo.2⟩
        have ht₁_b : t₁ ∈ Metric.ball (0 : ℝ) δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_Ioo.1]; exact ht₁_Ioo.2
        have ht₂_b : t₂ ∈ Metric.ball (0 : ℝ) δ₂ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₂_Ioo.1]; exact ht₂_Ioo.2
        have hq_eq : γ₁ t₁ = γ₂ t₂ := hbij_plus.injOn
          ⟨(hγ₁_ax t₁ ht₁_Ioo).1, (hγ₁_ax t₁ ht₁_Ioo).2, hzt₁.symm ▸ hc₀_pos⟩
          ⟨(hγ₂_ax t₂ ht₂_Ioo).1, (hγ₂_ax t₂ ht₂_Ioo).2, hzt₂.symm ▸ hc₀_pos⟩
          (hzt₁.trans hzt₂.symm)
        exact Set.disjoint_left.mp hdisj (hγ₁_B₁ t₁ ht₁_b).1 (hq_eq ▸ (hγ₂_B₂ t₂ ht₂_b).1)
      · refine Or.inr ?_
        by_contra hne
        have hΨ_ne : S₀.Ψ₃ w ≠ S₀.Ψ₃ w_minus := by
          intro hΨ_eq; apply hne
          have hw_in : w ∈ exteriorBall3 S₀.r_in := by
            change S₀.r_in ^ 2 < euclidNormSq3 w
            have h1 : euclidNormSq3 w = 1 := hw
            rw [h1]; nlinarith [S₀.r_in_pos, S₀.r_in_lt_one]
          have hwm_in : w_minus ∈ exteriorBall3 S₀.r_in := by
            change S₀.r_in ^ 2 < euclidNormSq3 w_minus
            have h1 : euclidNormSq3 w_minus = 1 := hw_minus_mem
            rw [h1]; nlinarith [S₀.r_in_pos, S₀.r_in_lt_one]
          rw [← S₀.Ψ₃_left_inv w hw_in, hΨ_eq, S₀.Ψ₃_left_inv w_minus hwm_in]
        have hd_pos : 0 < dist (S₀.Ψ₃ w) (S₀.Ψ₃ w_minus) := dist_pos.mpr hΨ_ne
        let B₁ := Metric.ball (S₀.Ψ₃ w) (dist (S₀.Ψ₃ w) (S₀.Ψ₃ w_minus) / 2)
        let B₂ := Metric.ball (S₀.Ψ₃ w_minus) (dist (S₀.Ψ₃ w) (S₀.Ψ₃ w_minus) / 2)
        have hdisj : Disjoint B₁ B₂ := Metric.ball_disjoint_ball (by linarith)
        obtain ⟨δ₁, γ₁, hδ₁_pos, hγ₁_cd, hγ₁0, hγ₁_hd, hγ₁_B₁, hγ₁_ax⟩ :=
          hpole_axis_curve w hw hgen0 Metric.isOpen_ball (Metric.mem_ball_self (half_pos hd_pos))
        obtain ⟨δ₂, γ₂, hδ₂_pos, hγ₂_cd, hγ₂0, hγ₂_hd, hγ₂_B₂, hγ₂_ax⟩ :=
          hpole_axis_curve w_minus hw_minus_mem hw_minus_gen0 Metric.isOpen_ball
            (Metric.mem_ball_self (half_pos hd_pos))
        rw [hym1] at hγ₁_hd; rw [hy_W_minus] at hγ₂_hd
        have hz_γ₁0 : z_Weyl (γ₁ 0) = 0 := by rw [hγ₁0]; exact hz_hor w hw
        have hz_γ₂0 : z_Weyl (γ₂ 0) = 0 := by rw [hγ₂0]; exact hz_hor w_minus hw_minus_mem
        obtain ⟨s₁, hs₁_Ioo, hs₁_sl⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ₁_pos)
          ((tendsto_div_nhdsGT_zero hz_γ₁0 hγ₁_hd).eventually
            (gt_mem_nhds (by norm_num : (-1 : ℝ) < -(1/2))))).exists
        obtain ⟨s₂, hs₂_Ioo, hs₂_sl⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ₂_pos)
          ((tendsto_div_nhdsGT_zero hz_γ₂0 hγ₂_hd).eventually
            (gt_mem_nhds (by norm_num : (-1 : ℝ) < -(1/2))))).exists
        have hzs₁_neg : z_Weyl (γ₁ s₁) < 0 := by
          have := (div_lt_iff₀ hs₁_Ioo.1).mp hs₁_sl; linarith [hs₁_Ioo.1]
        have hzs₂_neg : z_Weyl (γ₂ s₂) < 0 := by
          have := (div_lt_iff₀ hs₂_Ioo.1).mp hs₂_sl; linarith [hs₂_Ioo.1]
        have hc₁_cont : ContinuousOn (fun s => z_Weyl (γ₁ s)) (Icc 0 s₁) := by
          intro s hs
          have hsb : s ∈ Metric.ball (0 : ℝ) δ₁ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            exact lt_of_le_of_lt hs.2 hs₁_Ioo.2
          exact ContinuousAt.continuousWithinAt
            ((hz_cd.continuousOn.continuousAt (hWball'_open.mem_nhds (hγ₁_B₁ s hsb).2)).comp
              (hγ₁_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hsb)))
        have hc₂_cont : ContinuousOn (fun s => z_Weyl (γ₂ s)) (Icc 0 s₂) := by
          intro s hs
          have hsb : s ∈ Metric.ball (0 : ℝ) δ₂ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            exact lt_of_le_of_lt hs.2 hs₂_Ioo.2
          exact ContinuousAt.continuousWithinAt
            ((hz_cd.continuousOn.continuousAt (hWball'_open.mem_nhds (hγ₂_B₂ s hsb).2)).comp
              (hγ₂_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hsb)))
        let c₀ := max (z_Weyl (γ₁ s₁) / 2) (z_Weyl (γ₂ s₂) / 2)
        have hc₀_neg : c₀ < 0 := max_lt (by linarith) (by linarith)
        have hc₀_mem₁ : c₀ ∈ Icc (z_Weyl (γ₁ s₁)) (z_Weyl (γ₁ 0)) := by
          rw [hz_γ₁0]
          have : z_Weyl (γ₁ s₁) / 2 ≤ c₀ := le_max_left _ _
          exact ⟨by linarith, le_of_lt hc₀_neg⟩
        have hc₀_mem₂ : c₀ ∈ Icc (z_Weyl (γ₂ s₂)) (z_Weyl (γ₂ 0)) := by
          rw [hz_γ₂0]
          have : z_Weyl (γ₂ s₂) / 2 ≤ c₀ := le_max_right _ _
          exact ⟨by linarith, le_of_lt hc₀_neg⟩
        obtain ⟨t₁, ht₁_Icc, hzt₁⟩ :=
          intermediate_value_Icc' (le_of_lt hs₁_Ioo.1) hc₁_cont hc₀_mem₁
        obtain ⟨t₂, ht₂_Icc, hzt₂⟩ :=
          intermediate_value_Icc' (le_of_lt hs₂_Ioo.1) hc₂_cont hc₀_mem₂
        change z_Weyl (γ₁ t₁) = c₀ at hzt₁
        change z_Weyl (γ₂ t₂) = c₀ at hzt₂
        have ht₁_Ioo : t₁ ∈ Ioo 0 δ₁ :=
          ⟨lt_of_le_of_ne ht₁_Icc.1 (by intro rfl; linarith),
           lt_of_le_of_lt ht₁_Icc.2 hs₁_Ioo.2⟩
        have ht₂_Ioo : t₂ ∈ Ioo 0 δ₂ :=
          ⟨lt_of_le_of_ne ht₂_Icc.1 (by intro rfl; linarith),
           lt_of_le_of_lt ht₂_Icc.2 hs₂_Ioo.2⟩
        have ht₁_b : t₁ ∈ Metric.ball (0 : ℝ) δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_Ioo.1]; exact ht₁_Ioo.2
        have ht₂_b : t₂ ∈ Metric.ball (0 : ℝ) δ₂ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₂_Ioo.1]; exact ht₂_Ioo.2
        have hq_eq : γ₁ t₁ = γ₂ t₂ := hbij_minus.injOn
          ⟨(hγ₁_ax t₁ ht₁_Ioo).1, (hγ₁_ax t₁ ht₁_Ioo).2, hzt₁.symm ▸ hc₀_neg⟩
          ⟨(hγ₂_ax t₂ ht₂_Ioo).1, (hγ₂_ax t₂ ht₂_Ioo).2, hzt₂.symm ▸ hc₀_neg⟩
          (hzt₁.trans hzt₂.symm)
        exact Set.disjoint_left.mp hdisj (hγ₁_B₁ t₁ ht₁_b).1 (hq_eq ▸ (hγ₂_B₂ t₂ ht₂_b).1)
    · rcases h with rfl | rfl
      · exact hw_plus_gen0
      · exact hw_minus_gen0
  exact ⟨
    { r_ball' := r_ball'
      W_ball' := W_ball'
      β_Weyl := β_Weyl
      z_Weyl := z_Weyl
      σ_pole := σ_pole
      y_W := y_W
      a_W := a_W
      w_plus := w_plus
      w_minus := w_minus
      Γ_plus := Γ_plus
      Γ_minus := Γ_minus
      r_ball_lt := hr_gt_E
      three_quarters_lt := hr_gt_34
      r_ball'_lt_one := hr_lt_one
      W_ball'_eq_image := hWball'_img
      W_ball'_eq_preimage := hWball'_pre
      W_ball'_open := hWball'_open
      W_ball'_sub_W_ball := hWball'_sub_Wball
      Q_sub_W_ball' := hQ_sub_Wball'
      horizon_sub_W_ball' := hH_sub_Wball'
      β_Weyl_smooth := hβ_cd
      β_Weyl_eq := hβ_eq
      z_Weyl_smooth := hz_cd
      z_Weyl_fderiv := hz_hd
      z_Weyl_pderiv3 := hz_p3
      z_Weyl_pderiv4 := hz_p4
      z_Weyl_invariant_Q := hz_inv_Q
      z_Weyl_invariant_hor := hz_inv_hor
      σ_pole_def := rfl
      σ_pole_cases := hσ_pole_cases
      y_W_def := fun _ => rfl
      y_W_bounds := hy_W_bounds
      a_W_def := rfl
      abs_a_W_eq_M := habs_a_W
      a_W_sq_eq_M_sq := ha_W_sq
      u₃_on_horizon_y_W := hu₃_hor_yW
      z_Weyl_on_horizon := hz_hor
      z_Weyl_on_horizonSection3 := hz_hor_sec
      z_Weyl_outward_null_jet := hz_jet
      w_plus_mem := hw_plus_mem
      w_plus_gen_zero := hw_plus_gen0
      y_W_w_plus := hy_W_plus
      w_minus_mem := hw_minus_mem
      w_minus_gen_zero := hw_minus_gen0
      y_W_w_minus := hy_W_minus
      sphere_gen_zero_iff_eq_poles := hpole_iff
      z_Weyl_fderiv_ne_zero_axis_Q := hz_axis_ne
      z_Weyl_fderiv_ne_zero_pole := hz_pole_ne
      z_Weyl_outer_fderiv_bound := hz_outer_bnd
      z_Weyl_ray_plus_tendsto := hlim_plus
      z_Weyl_ray_minus_tendsto := hlim_minus
      Γ_plus_def := rfl
      Γ_minus_def := rfl
      axis_z_Weyl_ne_zero := haxis_ne_zero
      axis_split := haxis_split
      Γ_disjoint := hΓ_disj
      Γ_plus_connected := hΓ_plus_conn
      Γ_minus_connected := hΓ_minus_conn
      bijOn_Γ_plus := hbij_plus
      bijOn_Γ_minus := hbij_minus
      u₃_on_Γ_plus := hu₃_Γ_plus
      u₃_on_Γ_minus := hu₃_Γ_minus }⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
