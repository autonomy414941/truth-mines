import Mathlib.Topology.Order.LocalExtr
import TruthMines.AngularGaussianModes.Meridian
import TruthMines.AngularGaussianModes.Spectral

/-!
# Global Unimodality, Complete Classification of Extrema on `S^{d-1}`, and Supercritical Refutation

This module completes the classification of all local and global extrema of the exact ESAG density
`esagDensity α e V` on the unit sphere `unitSphere d` (`S^{d-1} ⊂ EuclideanSpace ℝ (Fin d)`) under
`IsESAGParams α e V`:

* **Meridian reduction and Rayleigh-quotient monotonicity**: `esagDensity_on_latitude`,
  `meridianProfile_lt_of_lt_a`, and `meridianProfile_le_of_le_a` reduce `esagDensity` to
  `C * F_a(t)` along latitudes and establish strict antitonicity in `a = u^T V⁻¹ u` on `|t| < 1`,
  providing the upper and lower meridian envelopes used throughout the classification;
* **Theorem part (b)** (`isMaxOn_of_isLocalMaxOn`, `isMinOn_of_isLocalMinOn`): every local maximum
  on `unitSphere d` is a global maximum, and every local minimum on `unitSphere d` is a global
  minimum (proved directly via explicit continuous ascent/descent curves on `unitSphere d`);
* **Theorem part (c)** (`maximizers_eq_northPole_iff`, `maximizers_eq_latitudeSphere_of_gt`,
  `minimizers_eq_southPole_iff`, `minimizers_eq_latitudeSphere_of_lt`): complete classification of
  the maximizer and minimizer sets across the subcritical, equality, and supercritical regimes;
* **Theorem part (d)** (`northPole_not_isLocalMinOn`, `northPole_saddle_of_supercritical`):
  unconditional failure of local minimality at the north pole `e` under `det V = 1`, and complete
  refutation of Paine–Preston–Tsagris–Wood (2018) Proposition 1(ii) across the entire supercritical
  regime `ρ_max > H_d(α)`, where `e` is a saddle point (neither a local minimum nor a local
  maximum, with both strictly higher and strictly lower sphere points arbitrarily close to `e`).
-/

open scoped RealInnerProductSpace
open Filter Set Topology

namespace TruthMines.AngularGaussianModes

/-! ### ESAG density along latitudes, poles, and meridians -/

lemma esagNormConst_pos_of_params {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    0 < esagNormConst d α V :=
  esagNormConst_pos α (by rw [hp.cov_det]; exact zero_lt_one)

lemma esagDensity_on_latitude {d : ℕ} {α : ℝ} {e u : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hu_perp : ⟪e, u⟫ = 0) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    esagDensity α e V (t • e + Real.sqrt (1 - t ^ 2) • u) =
      esagNormConst d α V * meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)) t := by
  rw [esagDensity_eq_const_mul_radialIntegral, latitude_quad hp hu_perp ht,
    latitude_inner_axis t hp.axis_unit hu_perp]
  rfl

lemma esagDensity_northPole {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    esagDensity α e V e = esagNormConst d α V * radialMoment (d - 1) α := by
  rw [esagDensity_eq_const_mul_radialIntegral, hp.cov_inv_mulVec_axis,
    dotProduct_self_eq_norm_sq, hp.axis_unit, real_inner_self_eq_norm_sq, hp.axis_unit,
    radialMoment_eq_radialIntegral]
  congr 2 <;> ring

lemma esagDensity_southPole {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    esagDensity α e V (-e) = esagNormConst d α V * radialMoment (d - 1) (-α) := by
  rw [esagDensity_eq_const_mul_radialIntegral]
  have hneg_of : (-e).ofLp = -e.ofLp := rfl
  have hquad : dotProduct (-e).ofLp (V⁻¹.mulVec (-e).ofLp) = 1 := by
    rw [hneg_of, Matrix.mulVec_neg, hp.cov_inv_mulVec_axis, neg_dotProduct, dotProduct_neg,
      neg_neg, dotProduct_self_eq_norm_sq, hp.axis_unit]
    ring
  have hinner : inner ℝ e (-e) = -1 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hp.axis_unit]
    ring
  rw [hquad, hinner, radialMoment_eq_radialIntegral]
  congr 2
  ring

lemma esagDensity_northPole_eq_meridianProfile {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) (a : ℝ) :
    esagDensity α e V e = esagNormConst d α V * meridianProfile d α a 1 := by
  rw [esagDensity_northPole hp, meridianProfile_one]

lemma esagDensity_southPole_eq_meridianProfile {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) (a : ℝ) :
    esagDensity α e V (-e) = esagNormConst d α V * meridianProfile d α a (-1) := by
  rw [esagDensity_southPole hp, meridianProfile_neg_one]

lemma cos_sin_mem_unitSphere {d : ℕ} {e u : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1) (s : ℝ) :
    Real.cos s • e + Real.sin s • u ∈ unitSphere d := by
  change ‖Real.cos s • e + Real.sin s • u‖ = 1
  have hsq : ‖Real.cos s • e + Real.sin s • u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he, hu_norm, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      hu_perp]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (Real.cos s • e + Real.sin s • u)]

lemma neg_cos_sin_mem_unitSphere {d : ℕ} {e u : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1) (s : ℝ) :
    (-Real.cos s) • e + Real.sin s • u ∈ unitSphere d := by
  change ‖(-Real.cos s) • e + Real.sin s • u‖ = 1
  have hsq : ‖(-Real.cos s) • e + Real.sin s • u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he, hu_norm, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq, inner_smul_left, inner_smul_right,
      hu_perp]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg ((-Real.cos s) • e + Real.sin s • u)]

lemma esagDensity_on_cos_sin {d : ℕ} {α : ℝ} {e u : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hu_perp : ⟪e, u⟫ = 0) {s : ℝ} (hsin : 0 ≤ Real.sin s) :
    esagDensity α e V (Real.cos s • e + Real.sin s • u) =
      esagNormConst d α V *
        meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)) (Real.cos s) := by
  have hsq : 1 - (Real.cos s) ^ 2 = (Real.sin s) ^ 2 := by linarith [Real.cos_sq_add_sin_sq s]
  have hsqrt : Real.sqrt (1 - (Real.cos s) ^ 2) = Real.sin s := by
    rw [hsq, Real.sqrt_sq hsin]
  rw [← hsqrt]
  exact esagDensity_on_latitude hp hu_perp ⟨Real.neg_one_le_cos s, Real.cos_le_one s⟩

lemma esagDensity_on_neg_cos_sin {d : ℕ} {α : ℝ} {e u : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hu_perp : ⟪e, u⟫ = 0) {s : ℝ} (hsin : 0 ≤ Real.sin s) :
    esagDensity α e V ((-Real.cos s) • e + Real.sin s • u) =
      esagNormConst d α V *
        meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)) (-Real.cos s) := by
  have hsq : 1 - (-Real.cos s) ^ 2 = (Real.sin s) ^ 2 := by
    rw [neg_sq]; linarith [Real.cos_sq_add_sin_sq s]
  have hsqrt : Real.sqrt (1 - (-Real.cos s) ^ 2) = Real.sin s := by
    rw [hsq, Real.sqrt_sq hsin]
  rw [← hsqrt]
  exact esagDensity_on_latitude hp hu_perp
    ⟨by linarith [Real.cos_le_one s], by linarith [Real.neg_one_le_cos s]⟩

/-! ### Monotonicity in Rayleigh quotient `a` and half-interval meridian monotonicity -/

lemma meridianProfile_lt_of_lt_a (d : ℕ) (α : ℝ) {a₁ a₂ t : ℝ}
    (ha₁ : 0 < a₁) (hlt : a₁ < a₂) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    meridianProfile d α a₂ t < meridianProfile d α a₁ t := by
  unfold meridianProfile meridianIntegral
  have hD₁ : 0 < a₁ + (1 - a₁) * t ^ 2 :=
    meridianPrecision_pos ha₁ ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hDlt : a₁ + (1 - a₁) * t ^ 2 < a₂ + (1 - a₂) * t ^ 2 := by
    have hdiff : (a₂ + (1 - a₂) * t ^ 2) - (a₁ + (1 - a₁) * t ^ 2) = (1 - t ^ 2) * (a₂ - a₁) := by
      ring
    nlinarith
  exact radialIntegral_strictAnti_D (d - 1) hD₁ hDlt (α * t)

lemma meridianProfile_le_of_le_a (d : ℕ) (α : ℝ) {a₁ a₂ t : ℝ}
    (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    meridianProfile d α a₂ t ≤ meridianProfile d α a₁ t := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (meridianProfile_lt_of_lt_a d α ha₁ hlt ht)

lemma strictMonoOn_meridianProfile_Icc_neg_one_zero {d : ℕ} (hd : 2 ≤ d) {α a : ℝ}
    (hα : 0 < α) (ha : 0 < a) (ha1 : a ≤ 1) :
    StrictMonoOn (meridianProfile d α a) (Set.Icc (-1) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 0)
    ((continuousOn_meridianProfile hd α ha).mono (Set.Icc_subset_Icc_right (by norm_num))) ?_
  intro t ht
  rw [interior_Icc] at ht
  exact meridianProfile_deriv_pos_nonpos hd hα ha ha1 ⟨le_of_lt ht.1, le_of_lt ht.2⟩

lemma strictMonoOn_meridianProfile_Icc_zero_one {d : ℕ} (hd : 2 ≤ d) {α a : ℝ}
    (hα : 0 < α) (ha1 : 1 ≤ a) :
    StrictMonoOn (meridianProfile d α a) (Set.Icc 0 1) := by
  have ha : 0 < a := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    ((continuousOn_meridianProfile hd α ha).mono (Set.Icc_subset_Icc_left (by norm_num))) ?_
  intro t ht
  rw [interior_Icc] at ht
  exact meridianProfile_deriv_pos_nonneg hd hα ha1 ⟨le_of_lt ht.1, le_of_lt ht.2⟩

/-! ### Curve-based refutation of local extrema and `latitudeSphere` injectivity -/

lemma not_isLocalMaxOn_and_exists_gt_of_curve {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousAt γ 0) (h0 : γ 0 = y)
    (hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d)
    (hgt : ∀ᶠ s in 𝓝[>] (0 : ℝ), f y < f (γ s)) :
    ¬ IsLocalMaxOn f (unitSphere d) y ∧
      ∀ ε > 0, ∃ z ∈ unitSphere d, dist z y < ε ∧ f y < f z := by
  have hTy : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hT : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[unitSphere d] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hTy, hmem⟩
  constructor
  · intro hmax
    have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), f (γ s) ≤ f y := hT.eventually hmax
    obtain ⟨s, hles, hgts⟩ := (hle.and hgt).exists
    linarith
  · intro ε hε
    have hdist : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (γ s) y < ε :=
      hTy.eventually (Metric.ball_mem_nhds y hε)
    obtain ⟨s, ⟨hds, hms⟩, hgts⟩ := ((hdist.and hmem).and hgt).exists
    exact ⟨γ s, hms, hds, hgts⟩

lemma not_isLocalMinOn_and_exists_lt_of_curve {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousAt γ 0) (h0 : γ 0 = y)
    (hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d)
    (hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), f (γ s) < f y) :
    ¬ IsLocalMinOn f (unitSphere d) y ∧
      ∀ ε > 0, ∃ z ∈ unitSphere d, dist z y < ε ∧ f z < f y := by
  have hTy : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hT : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[unitSphere d] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hTy, hmem⟩
  constructor
  · intro hmin
    have hge : ∀ᶠ s in 𝓝[>] (0 : ℝ), f y ≤ f (γ s) := hT.eventually hmin
    obtain ⟨s, hges, hlts⟩ := (hge.and hlt).exists
    linarith
  · intro ε hε
    have hdist : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (γ s) y < ε :=
      hTy.eventually (Metric.ball_mem_nhds y hε)
    obtain ⟨s, ⟨hds, hms⟩, hlts⟩ := ((hdist.and hmem).and hlt).exists
    exact ⟨γ s, hms, hds, hlts⟩

lemma latitudeSphere_subset_unitSphere {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {ρ t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    latitudeSphere V e ρ t ⊆ unitSphere d := by
  rintro y ⟨u, ⟨hu_perp, _⟩, hu_norm, rfl⟩
  exact latitude_mem_unitSphere he hu_perp hu_norm ht

lemma latitudeSphere_inj {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {ρ : ℝ}
    (hρ : IsTransverseEigenvalue V e ρ) {t₁ t₂ : ℝ}
    (heq : latitudeSphere V e ρ t₁ = latitudeSphere V e ρ t₂) : t₁ = t₂ := by
  obtain ⟨u, hu_eig, hu_norm⟩ := exists_unit_transverseEigenvector hρ
  have hmem₁ : t₁ • e + Real.sqrt (1 - t₁ ^ 2) • u ∈ latitudeSphere V e ρ t₁ :=
    ⟨u, hu_eig, hu_norm, rfl⟩
  rw [heq] at hmem₁
  obtain ⟨u₂, ⟨hu₂_perp, _⟩, _, hy⟩ := hmem₁
  have h1 := latitude_inner_axis t₁ he hu_eig.1
  have h2 := latitude_inner_axis t₂ he hu₂_perp
  rw [hy] at h1
  linarith

/-! ### Unconditional pole non-extremality and supercritical saddle refutation (Theorem part (d)) -/

/-- **Unconditional non-minimality at the north pole**: under `det V = 1` (so `ρ_min ≤ 1`),
moving away from `e` along a smallest-variance transverse eigenvector strictly decreases `f`.
Hence `e` is never a local minimum of an ESAG density with `α > 0`. -/
theorem northPole_not_isLocalMinOn {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    ¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) e ∧
      ∀ ε > 0, ∃ y ∈ unitSphere d, dist y e < ε ∧ esagDensity α e V y < esagDensity α e V e := by
  obtain ⟨u, ⟨hu_perp, hu_eig⟩, hu_norm⟩ :=
    exists_unit_transverseEigenvector (minTransverseEigval_isLeast hp).1
  have hρ_pos : 0 < minTransverseEigval V e := minTransverseEigval_pos hp
  have hρ_le : minTransverseEigval V e ≤ 1 := minTransverseEigval_le_one hp
  have ha_eq : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) = (minTransverseEigval V e)⁻¹ :=
    (transverse_quad_bounds hp hu_perp hu_norm).2.2.2.mpr ⟨hu_perp, hu_eig⟩
  have ha1 : 1 ≤ (minTransverseEigval V e)⁻¹ := one_le_inv₀ hρ_pos |>.mpr hρ_le
  have hmono := strictMonoOn_meridianProfile_Icc_zero_one hp.dim_ge_two hp.alpha_pos ha1
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Real.cos s • e + Real.sin s • u
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = e := by simp [γ]
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d :=
    Eventually.of_forall fun s ↦ cos_sin_mem_unitSphere hp.axis_unit hu_perp hu_norm s
  have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.pi / 2 ∧ 0 < s :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))).and self_mem_nhdsWithin
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), esagDensity α e V (γ s) < esagDensity α e V e := by
    filter_upwards [hIoo] with s hs
    have hsin_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs.2 (by linarith [hs.1, Real.pi_pos])
    have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.2, Real.pi_pos], hs.1⟩
    have hcos_lt : Real.cos s < 1 := by
      have h1 : (Real.cos s) ^ 2 + (Real.sin s) ^ 2 = 1 := Real.cos_sq_add_sin_sq s
      have hle : Real.cos s ≤ 1 := Real.cos_le_one s
      nlinarith [sq_pos_of_pos hsin_pos]
    dsimp only [γ]
    rw [esagDensity_on_cos_sin hp hu_perp (le_of_lt hsin_pos), ha_eq,
      esagDensity_northPole_eq_meridianProfile hp (minTransverseEigval V e)⁻¹]
    exact mul_lt_mul_of_pos_left
      (hmono ⟨le_of_lt hcos_pos, le_of_lt hcos_lt⟩ ⟨zero_le_one, le_rfl⟩ hcos_lt)
      (esagNormConst_pos_of_params hp)
  exact not_isLocalMinOn_and_exists_lt_of_curve hcont h0 hmem hlt

/-- **Unconditional non-maximality at the south pole**: under `det V = 1` (so `ρ_max ≥ 1`),
moving away from `-e` along a largest-variance transverse eigenvector strictly increases `f`. -/
theorem southPole_not_isLocalMaxOn {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    ¬ IsLocalMaxOn (esagDensity α e V) (unitSphere d) (-e) ∧
      ∀ ε > 0, ∃ y ∈ unitSphere d, dist y (-e) < ε ∧
        esagDensity α e V (-e) < esagDensity α e V y := by
  obtain ⟨u, ⟨hu_perp, hu_eig⟩, hu_norm⟩ :=
    exists_unit_transverseEigenvector (maxTransverseEigval_isGreatest hp).1
  have hρ_pos : 0 < maxTransverseEigval V e := maxTransverseEigval_pos hp
  have hρ_ge : 1 ≤ maxTransverseEigval V e := one_le_maxTransverseEigval hp
  have ha_eq : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) = (maxTransverseEigval V e)⁻¹ :=
    (transverse_quad_bounds hp hu_perp hu_norm).2.2.1.mpr ⟨hu_perp, hu_eig⟩
  have ha_pos : 0 < (maxTransverseEigval V e)⁻¹ := inv_pos.mpr hρ_pos
  have ha1 : (maxTransverseEigval V e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ_ge
  have hmono := strictMonoOn_meridianProfile_Icc_neg_one_zero hp.dim_ge_two hp.alpha_pos ha_pos ha1
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (-Real.cos s) • e + Real.sin s • u
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = -e := by simp [γ]
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d :=
    Eventually.of_forall fun s ↦ neg_cos_sin_mem_unitSphere hp.axis_unit hu_perp hu_norm s
  have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.pi / 2 ∧ 0 < s :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))).and self_mem_nhdsWithin
  have hgt : ∀ᶠ s in 𝓝[>] (0 : ℝ), esagDensity α e V (-e) < esagDensity α e V (γ s) := by
    filter_upwards [hIoo] with s hs
    have hsin_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs.2 (by linarith [hs.1, Real.pi_pos])
    have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.2, Real.pi_pos], hs.1⟩
    have hcos_lt : Real.cos s < 1 := by
      have h1 : (Real.cos s) ^ 2 + (Real.sin s) ^ 2 = 1 := Real.cos_sq_add_sin_sq s
      have hle : Real.cos s ≤ 1 := Real.cos_le_one s
      nlinarith [sq_pos_of_pos hsin_pos]
    dsimp only [γ]
    rw [esagDensity_on_neg_cos_sin hp hu_perp (le_of_lt hsin_pos), ha_eq,
      esagDensity_southPole_eq_meridianProfile hp (maxTransverseEigval V e)⁻¹]
    exact mul_lt_mul_of_pos_left
      (hmono ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith))
      (esagNormConst_pos_of_params hp)
  exact not_isLocalMaxOn_and_exists_gt_of_curve hcont h0 hmem hgt

/-- **Theorem part (d)** (full supercritical refutation of Paine–Preston–Tsagris–Wood 2018
Proposition 1(ii)): whenever `ρ_max > H_d(α)` and `det V = 1`, the north pole `e` is a saddle point
— neither a local minimum nor a local maximum — with both strictly higher and strictly lower points
on `unitSphere d` arbitrarily close to `e`. -/
theorem northPole_saddle_of_supercritical {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hsuper : criticalThreshold d α < maxTransverseEigval V e) :
    ¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) e ∧
    ¬ IsLocalMaxOn (esagDensity α e V) (unitSphere d) e ∧
    ∀ ε > 0,
      (∃ y₁ ∈ unitSphere d, dist y₁ e < ε ∧ esagDensity α e V e < esagDensity α e V y₁) ∧
      (∃ y₂ ∈ unitSphere d, dist y₂ e < ε ∧ esagDensity α e V y₂ < esagDensity α e V e) := by
  have ⟨hnot_min, hex_lt⟩ := northPole_not_isLocalMinOn hp
  obtain ⟨u, ⟨hu_perp, hu_eig⟩, hu_norm⟩ :=
    exists_unit_transverseEigenvector (maxTransverseEigval_isGreatest hp).1
  have hH_pos : 0 < criticalThreshold d α :=
    lt_trans zero_lt_one (criticalThreshold_bounds hp.dim_ge_two hp.alpha_pos).2.2
  have hρ_pos : 0 < maxTransverseEigval V e := lt_trans hH_pos hsuper
  have ha_pos : 0 < (maxTransverseEigval V e)⁻¹ := inv_pos.mpr hρ_pos
  have ha_lt : (maxTransverseEigval V e)⁻¹ < (criticalThreshold d α)⁻¹ :=
    inv_strictAnti₀ hH_pos hsuper
  have ha_eq : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) = (maxTransverseEigval V e)⁻¹ :=
    (transverse_quad_bounds hp hu_perp hu_norm).2.2.1.mpr ⟨hu_perp, hu_eig⟩
  obtain ⟨tStar, ⟨htStar_Ioo, _, hanti⟩, _⟩ :=
    existsUnique_north_peak hp.dim_ge_two hp.alpha_pos ha_pos ha_lt
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Real.cos s • e + Real.sin s • u
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = e := by simp [γ]
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d :=
    Eventually.of_forall fun s ↦ cos_sin_mem_unitSphere hp.axis_unit hu_perp hu_norm s
  have hcos_gt : ∀ᶠ s in 𝓝[>] (0 : ℝ), tStar < Real.cos s := by
    have hc : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [Real.cos_zero] using
        (Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact hc.eventually (Ioi_mem_nhds htStar_Ioo.2)
  have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.pi ∧ 0 < s :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds Real.pi_pos)).and
      self_mem_nhdsWithin
  have hgt : ∀ᶠ s in 𝓝[>] (0 : ℝ), esagDensity α e V e < esagDensity α e V (γ s) := by
    filter_upwards [hIoo, hcos_gt] with s hs hct
    have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.2 hs.1
    have hcos_lt : Real.cos s < 1 := by
      have h1 : (Real.cos s) ^ 2 + (Real.sin s) ^ 2 = 1 := Real.cos_sq_add_sin_sq s
      have hle : Real.cos s ≤ 1 := Real.cos_le_one s
      nlinarith [sq_pos_of_pos hsin_pos]
    dsimp only [γ]
    rw [esagDensity_on_cos_sin hp hu_perp (le_of_lt hsin_pos), ha_eq,
      esagDensity_northPole_eq_meridianProfile hp (maxTransverseEigval V e)⁻¹]
    exact mul_lt_mul_of_pos_left
      (hanti ⟨le_of_lt hct, le_of_lt hcos_lt⟩ ⟨le_of_lt htStar_Ioo.2, le_rfl⟩ hcos_lt)
      (esagNormConst_pos_of_params hp)
  have ⟨hnot_max, hex_gt⟩ := not_isLocalMaxOn_and_exists_gt_of_curve hcont h0 hmem hgt
  exact ⟨hnot_min, hnot_max, fun ε hε ↦ ⟨hex_gt ε hε, hex_lt ε hε⟩⟩

/-- Dual supercritical southern saddle: whenever `ρ_min < H_d(-α)` and `det V = 1`, the south pole
`-e` is a saddle point (neither a local minimum nor a local maximum). -/
theorem southPole_saddle_of_supercritical {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hsuper : minTransverseEigval V e < criticalThreshold d (-α)) :
    ¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) (-e) ∧
    ¬ IsLocalMaxOn (esagDensity α e V) (unitSphere d) (-e) ∧
    ∀ ε > 0,
      (∃ y₁ ∈ unitSphere d, dist y₁ (-e) < ε ∧ esagDensity α e V (-e) < esagDensity α e V y₁) ∧
      (∃ y₂ ∈ unitSphere d, dist y₂ (-e) < ε ∧ esagDensity α e V y₂ < esagDensity α e V (-e)) := by
  have ⟨hnot_max, hex_gt⟩ := southPole_not_isLocalMaxOn hp
  obtain ⟨u, ⟨hu_perp, hu_eig⟩, hu_norm⟩ :=
    exists_unit_transverseEigenvector (minTransverseEigval_isLeast hp).1
  have hρ_pos : 0 < minTransverseEigval V e := minTransverseEigval_pos hp
  have ha_gt : (criticalThreshold d (-α))⁻¹ < (minTransverseEigval V e)⁻¹ :=
    inv_strictAnti₀ hρ_pos hsuper
  have ha_eq : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) = (minTransverseEigval V e)⁻¹ :=
    (transverse_quad_bounds hp hu_perp hu_norm).2.2.2.mpr ⟨hu_perp, hu_eig⟩
  obtain ⟨tStar, ⟨htStar_Ioo, hanti, _⟩, _⟩ :=
    existsUnique_south_trough hp.dim_ge_two hp.alpha_pos ha_gt
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (-Real.cos s) • e + Real.sin s • u
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = -e := by simp [γ]
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d :=
    Eventually.of_forall fun s ↦ neg_cos_sin_mem_unitSphere hp.axis_unit hu_perp hu_norm s
  have hncos_lt : ∀ᶠ s in 𝓝[>] (0 : ℝ), -Real.cos s < tStar := by
    have hc : Tendsto (fun s : ℝ ↦ -Real.cos s) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      have hc0 : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa [Real.cos_zero] using
          (Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact hc0.neg
    exact hc.eventually (Iio_mem_nhds htStar_Ioo.1)
  have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.pi ∧ 0 < s :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds Real.pi_pos)).and
      self_mem_nhdsWithin
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), esagDensity α e V (γ s) < esagDensity α e V (-e) := by
    filter_upwards [hIoo, hncos_lt] with s hs hct
    have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.2 hs.1
    have hcos_lt : Real.cos s < 1 := by
      have h1 : (Real.cos s) ^ 2 + (Real.sin s) ^ 2 = 1 := Real.cos_sq_add_sin_sq s
      have hle : Real.cos s ≤ 1 := Real.cos_le_one s
      nlinarith [sq_pos_of_pos hsin_pos]
    dsimp only [γ]
    rw [esagDensity_on_neg_cos_sin hp hu_perp (le_of_lt hsin_pos), ha_eq,
      esagDensity_southPole_eq_meridianProfile hp (minTransverseEigval V e)⁻¹]
    exact mul_lt_mul_of_pos_left
      (hanti ⟨le_rfl, le_of_lt htStar_Ioo.1⟩ ⟨by linarith, le_of_lt hct⟩ (by linarith))
      (esagNormConst_pos_of_params hp)
  have ⟨hnot_min, hex_lt⟩ := not_isLocalMinOn_and_exists_lt_of_curve hcont h0 hmem hlt
  exact ⟨hnot_min, hnot_max, fun ε hε ↦ ⟨hex_gt ε hε, hex_lt ε hε⟩⟩

/-! ### Interior angular and latitude-shift non-extremality helpers -/

private lemma not_isLocalMaxOn_of_quad_gt {d : ℕ} {α : ℝ} {e u : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1)
    (hgt : (maxTransverseEigval V e)⁻¹ < dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)) :
    ¬ IsLocalMaxOn (esagDensity α e V) (unitSphere d) (t • e + Real.sqrt (1 - t ^ 2) • u) := by
  obtain ⟨γu, hγu_cont, hγu0, hγu_sph, hγu_lt⟩ := exists_angular_quad_lt hp hu_perp hu_norm hgt
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ t • e + Real.sqrt (1 - t ^ 2) • γu s
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = t • e + Real.sqrt (1 - t ^ 2) • u := by simp [γ, hγu0]
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d :=
    Eventually.of_forall fun s ↦
      latitude_mem_unitSphere hp.axis_unit (hγu_sph s).1 (hγu_sph s).2 ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hf_gt : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      esagDensity α e V (t • e + Real.sqrt (1 - t ^ 2) • u) < esagDensity α e V (γ s) := by
    filter_upwards [hγu_lt] with s hs
    have hqa_pos : 0 < dotProduct (γu s).ofLp (V⁻¹.mulVec (γu s).ofLp) := by
      have hne : (γu s).ofLp ≠ 0 := by
        intro h0'
        have hzero : γu s = 0 := by ext k; exact congrFun h0' k
        have h1 := (hγu_sph s).2
        rw [hzero, norm_zero] at h1
        norm_num at h1
      exact hp.cov_inv_dot_pos hne
    dsimp only [γ]
    rw [esagDensity_on_latitude hp hu_perp ⟨le_of_lt ht.1, le_of_lt ht.2⟩,
      esagDensity_on_latitude hp (hγu_sph s).1 ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
    exact mul_lt_mul_of_pos_left (meridianProfile_lt_of_lt_a d α hqa_pos hs ht)
      (esagNormConst_pos_of_params hp)
  exact (not_isLocalMaxOn_and_exists_gt_of_curve hcont h0 hmem hf_gt).1

private lemma not_isLocalMinOn_of_quad_lt {d : ℕ} {α : ℝ} {e u : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1)
    (hlt : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) < (minTransverseEigval V e)⁻¹) :
    ¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) (t • e + Real.sqrt (1 - t ^ 2) • u) := by
  obtain ⟨γu, hγu_cont, hγu0, hγu_sph, hγu_gt⟩ := exists_angular_quad_gt hp hu_perp hu_norm hlt
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ t • e + Real.sqrt (1 - t ^ 2) • γu s
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = t • e + Real.sqrt (1 - t ^ 2) • u := by simp [γ, hγu0]
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d :=
    Eventually.of_forall fun s ↦
      latitude_mem_unitSphere hp.axis_unit (hγu_sph s).1 (hγu_sph s).2 ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hu_pos : 0 < dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) := by
    have hne : u.ofLp ≠ 0 := by
      intro h0'
      have hzero : u = 0 := by ext k; exact congrFun h0' k
      rw [hzero, norm_zero] at hu_norm
      norm_num at hu_norm
    exact hp.cov_inv_dot_pos hne
  have hf_lt : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      esagDensity α e V (γ s) < esagDensity α e V (t • e + Real.sqrt (1 - t ^ 2) • u) := by
    filter_upwards [hγu_gt] with s hs
    dsimp only [γ]
    rw [esagDensity_on_latitude hp hu_perp ⟨le_of_lt ht.1, le_of_lt ht.2⟩,
      esagDensity_on_latitude hp (hγu_sph s).1 ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
    exact mul_lt_mul_of_pos_left (meridianProfile_lt_of_lt_a d α hu_pos hs ht)
      (esagNormConst_pos_of_params hp)
  exact (not_isLocalMinOn_and_exists_lt_of_curve hcont h0 hmem hf_lt).1

private lemma not_isLocalMaxOn_of_latitude_ascent_up {d : ℕ} {α : ℝ}
    {e u : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {t b : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (htb : t < b) (hb1 : b ≤ 1)
    (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1)
    (hmono : StrictMonoOn (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp))) (Set.Icc (-1) b)) :
    ¬ IsLocalMaxOn (esagDensity α e V) (unitSphere d) (t • e + Real.sqrt (1 - t ^ 2) • u) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (t + s) • e + Real.sqrt (1 - (t + s) ^ 2) • u
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = t • e + Real.sqrt (1 - t ^ 2) • u := by simp [γ]
  have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < b - t ∧ 0 < s :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by linarith : (0 : ℝ) < b - t))).and self_mem_nhdsWithin
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d := by
    filter_upwards [hIoo] with s hs
    exact latitude_mem_unitSphere hp.axis_unit hu_perp hu_norm ⟨by linarith [ht.1, hs.2], by linarith [hs.1]⟩
  have hgt : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      esagDensity α e V (t • e + Real.sqrt (1 - t ^ 2) • u) < esagDensity α e V (γ s) := by
    filter_upwards [hIoo] with s hs
    dsimp only [γ]
    rw [esagDensity_on_latitude hp hu_perp ⟨le_of_lt ht.1, le_of_lt ht.2⟩,
      esagDensity_on_latitude hp hu_perp ⟨by linarith [ht.1, hs.2], by linarith [hs.1]⟩]
    exact mul_lt_mul_of_pos_left
      (hmono ⟨le_of_lt ht.1, le_of_lt htb⟩ ⟨by linarith [ht.1, hs.2], by linarith [hs.1]⟩ (by linarith [hs.2]))
      (esagNormConst_pos_of_params hp)
  exact (not_isLocalMaxOn_and_exists_gt_of_curve hcont h0 hmem hgt).1

private lemma not_isLocalMaxOn_of_latitude_ascent_down {d : ℕ} {α : ℝ}
    {e u : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {a0 t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (ha0t : a0 < t) (ha0m1 : -1 ≤ a0)
    (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1)
    (hanti : StrictAntiOn (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp))) (Set.Icc a0 1)) :
    ¬ IsLocalMaxOn (esagDensity α e V) (unitSphere d) (t • e + Real.sqrt (1 - t ^ 2) • u) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (t - s) • e + Real.sqrt (1 - (t - s) ^ 2) • u
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = t • e + Real.sqrt (1 - t ^ 2) • u := by simp [γ]
  have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t - a0 ∧ 0 < s :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by linarith : (0 : ℝ) < t - a0))).and self_mem_nhdsWithin
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d := by
    filter_upwards [hIoo] with s hs
    exact latitude_mem_unitSphere hp.axis_unit hu_perp hu_norm ⟨by linarith [hs.1], by linarith [ht.2, hs.2]⟩
  have hgt : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      esagDensity α e V (t • e + Real.sqrt (1 - t ^ 2) • u) < esagDensity α e V (γ s) := by
    filter_upwards [hIoo] with s hs
    dsimp only [γ]
    rw [esagDensity_on_latitude hp hu_perp ⟨le_of_lt ht.1, le_of_lt ht.2⟩,
      esagDensity_on_latitude hp hu_perp ⟨by linarith [hs.1], by linarith [ht.2, hs.2]⟩]
    exact mul_lt_mul_of_pos_left
      (hanti ⟨by linarith [hs.1], by linarith [ht.2, hs.2]⟩ ⟨le_of_lt ha0t, le_of_lt ht.2⟩ (by linarith [hs.2]))
      (esagNormConst_pos_of_params hp)
  exact (not_isLocalMaxOn_and_exists_gt_of_curve hcont h0 hmem hgt).1

private lemma not_isLocalMinOn_of_latitude_descent_down {d : ℕ} {α : ℝ}
    {e u : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {a0 t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (ha0t : a0 < t) (ha0m1 : -1 ≤ a0)
    (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1)
    (hmono : StrictMonoOn (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp))) (Set.Icc a0 1)) :
    ¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) (t • e + Real.sqrt (1 - t ^ 2) • u) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (t - s) • e + Real.sqrt (1 - (t - s) ^ 2) • u
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = t • e + Real.sqrt (1 - t ^ 2) • u := by simp [γ]
  have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t - a0 ∧ 0 < s :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by linarith : (0 : ℝ) < t - a0))).and self_mem_nhdsWithin
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d := by
    filter_upwards [hIoo] with s hs
    exact latitude_mem_unitSphere hp.axis_unit hu_perp hu_norm ⟨by linarith [hs.1], by linarith [ht.2, hs.2]⟩
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      esagDensity α e V (γ s) < esagDensity α e V (t • e + Real.sqrt (1 - t ^ 2) • u) := by
    filter_upwards [hIoo] with s hs
    dsimp only [γ]
    rw [esagDensity_on_latitude hp hu_perp ⟨le_of_lt ht.1, le_of_lt ht.2⟩,
      esagDensity_on_latitude hp hu_perp ⟨by linarith [hs.1], by linarith [ht.2, hs.2]⟩]
    exact mul_lt_mul_of_pos_left
      (hmono ⟨by linarith [hs.1], by linarith [ht.2, hs.2]⟩ ⟨le_of_lt ha0t, le_of_lt ht.2⟩ (by linarith [hs.2]))
      (esagNormConst_pos_of_params hp)
  exact (not_isLocalMinOn_and_exists_lt_of_curve hcont h0 hmem hlt).1

private lemma not_isLocalMinOn_of_latitude_descent_up {d : ℕ} {α : ℝ}
    {e u : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {t b : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (htb : t < b) (hb1 : b ≤ 1)
    (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1)
    (hanti : StrictAntiOn (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp))) (Set.Icc (-1) b)) :
    ¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) (t • e + Real.sqrt (1 - t ^ 2) • u) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (t + s) • e + Real.sqrt (1 - (t + s) ^ 2) • u
  have hcont : ContinuousAt γ 0 := by
    have : Continuous γ := by dsimp only [γ]; fun_prop
    exact this.continuousAt
  have h0 : γ 0 = t • e + Real.sqrt (1 - t ^ 2) • u := by simp [γ]
  have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < b - t ∧ 0 < s :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by linarith : (0 : ℝ) < b - t))).and self_mem_nhdsWithin
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ unitSphere d := by
    filter_upwards [hIoo] with s hs
    exact latitude_mem_unitSphere hp.axis_unit hu_perp hu_norm ⟨by linarith [ht.1, hs.2], by linarith [hs.1]⟩
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      esagDensity α e V (γ s) < esagDensity α e V (t • e + Real.sqrt (1 - t ^ 2) • u) := by
    filter_upwards [hIoo] with s hs
    dsimp only [γ]
    rw [esagDensity_on_latitude hp hu_perp ⟨le_of_lt ht.1, le_of_lt ht.2⟩,
      esagDensity_on_latitude hp hu_perp ⟨by linarith [ht.1, hs.2], by linarith [hs.1]⟩]
    exact mul_lt_mul_of_pos_left
      (hanti ⟨le_of_lt ht.1, le_of_lt htb⟩ ⟨by linarith [ht.1, hs.2], by linarith [hs.1]⟩ (by linarith [hs.2]))
      (esagNormConst_pos_of_params hp)
  exact (not_isLocalMinOn_and_exists_lt_of_curve hcont h0 hmem hlt).1

/-! ### Regime-wise maximizer and minimizer classification -/

private lemma north_subcritical_classification {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hle : maxTransverseEigval V e ≤ criticalThreshold d α) :
    (∀ y ∈ unitSphere d, IsMaxOn (esagDensity α e V) (unitSphere d) y ↔ y = e) ∧
    (∀ y ∈ unitSphere d, IsLocalMaxOn (esagDensity α e V) (unitSphere d) y → y = e) := by
  have hρ_pos : 0 < maxTransverseEigval V e := maxTransverseEigval_pos hp
  have hρ_ge1 : 1 ≤ maxTransverseEigval V e := one_le_maxTransverseEigval hp
  have ha_pos : 0 < (maxTransverseEigval V e)⁻¹ := inv_pos.mpr hρ_pos
  have ha1 : (maxTransverseEigval V e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ_ge1
  have ha_ge : (criticalThreshold d α)⁻¹ ≤ (maxTransverseEigval V e)⁻¹ :=
    inv_anti₀ hρ_pos hle
  have hmono := strictMonoOn_meridianProfile_of_ge_inv_north hp.dim_ge_two hp.alpha_pos ha1 ha_ge
  have hC_pos : 0 < esagNormConst d α V := esagNormConst_pos_of_params hp
  have hstrict : ∀ z ∈ unitSphere d, z ≠ e → esagDensity α e V z < esagDensity α e V e := by
    intro z hz hze
    have ht_Icc := sphere_inner_mem_Icc hp.axis_unit hz
    have ht_lt1 : ⟪e, z⟫ < 1 := lt_of_le_of_ne ht_Icc.2 fun h1 ↦
      hze ((sphere_eq_axis_iff hp.axis_unit hz).mp h1)
    rcases eq_or_lt_of_le ht_Icc.1 with ht_m1 | ht_gt_m1
    · have hz_neg : z = -e := (sphere_eq_neg_axis_iff hp.axis_unit hz).mp ht_m1.symm
      rw [hz_neg, esagDensity_southPole_eq_meridianProfile hp (maxTransverseEigval V e)⁻¹,
        esagDensity_northPole_eq_meridianProfile hp (maxTransverseEigval V e)⁻¹]
      exact mul_lt_mul_of_pos_left
        (hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)) hC_pos
    · have ht_Ioo : ⟪e, z⟫ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_gt_m1, ht_lt1⟩
      obtain ⟨u, hu_perp, hu_norm, hz_eq⟩ := sphere_interior_decomp hp.axis_unit hz ht_Ioo
      have hqb := transverse_quad_bounds hp hu_perp hu_norm
      rw [hz_eq, esagDensity_on_latitude hp hu_perp ht_Icc,
        esagDensity_northPole_eq_meridianProfile hp (maxTransverseEigval V e)⁻¹]
      have h1 : meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)) ⟪e, z⟫ ≤
          meridianProfile d α (maxTransverseEigval V e)⁻¹ ⟪e, z⟫ :=
        meridianProfile_le_of_le_a d α ha_pos hqb.1 ht_Ioo
      have h2 : meridianProfile d α (maxTransverseEigval V e)⁻¹ ⟪e, z⟫ <
          meridianProfile d α (maxTransverseEigval V e)⁻¹ 1 :=
        hmono ht_Icc ⟨by norm_num, le_rfl⟩ ht_lt1
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) hC_pos
  have he_max : IsMaxOn (esagDensity α e V) (unitSphere d) e := by
    intro z hz
    by_cases hze : z = e
    · rw [hze]; exact le_refl (esagDensity α e V e)
    · exact le_of_lt (hstrict z hz hze)
  constructor
  · intro y hy
    constructor
    · intro hymax
      by_contra hye
      have h1 : esagDensity α e V y < esagDensity α e V e := hstrict y hy hye
      have h2 : esagDensity α e V e ≤ esagDensity α e V y := hymax hp.axis_unit
      linarith
    · rintro rfl; exact he_max
  · intro y hy hyloc
    by_contra hye
    have ht_Icc := sphere_inner_mem_Icc hp.axis_unit hy
    have ht_lt1 : ⟪e, y⟫ < 1 := lt_of_le_of_ne ht_Icc.2 fun h1 ↦
      hye ((sphere_eq_axis_iff hp.axis_unit hy).mp h1)
    rcases eq_or_lt_of_le ht_Icc.1 with ht_m1 | ht_gt_m1
    · have hy_neg : y = -e := (sphere_eq_neg_axis_iff hp.axis_unit hy).mp ht_m1.symm
      rw [hy_neg] at hyloc
      exact (southPole_not_isLocalMaxOn hp).1 hyloc
    · have ht_Ioo : ⟪e, y⟫ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_gt_m1, ht_lt1⟩
      obtain ⟨u, hu_perp, hu_norm, hy_eq⟩ := sphere_interior_decomp hp.axis_unit hy ht_Ioo
      have hqb := transverse_quad_bounds hp hu_perp hu_norm
      rw [hy_eq] at hyloc
      rcases eq_or_lt_of_le hqb.1 with ha_eq | ha_gt
      · have hmono' : StrictMonoOn (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)))
            (Set.Icc (-1) 1) := by rw [← ha_eq]; exact hmono
        exact not_isLocalMaxOn_of_latitude_ascent_up hp ht_Ioo ht_lt1 le_rfl hu_perp hu_norm hmono' hyloc
      · exact not_isLocalMaxOn_of_quad_gt hp ht_Ioo hu_perp hu_norm ha_gt hyloc

private lemma north_supercritical_classification {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hgt : criticalThreshold d α < maxTransverseEigval V e) :
    ∃ tStar ∈ Set.Ioo (0 : ℝ) 1,
      (∀ y ∈ unitSphere d,
        IsMaxOn (esagDensity α e V) (unitSphere d) y ↔
          y ∈ latitudeSphere V e (maxTransverseEigval V e) tStar) ∧
      (∀ y ∈ unitSphere d,
        IsLocalMaxOn (esagDensity α e V) (unitSphere d) y →
          y ∈ latitudeSphere V e (maxTransverseEigval V e) tStar) := by
  have hH_pos : 0 < criticalThreshold d α :=
    lt_trans zero_lt_one (criticalThreshold_bounds hp.dim_ge_two hp.alpha_pos).2.2
  have hρ_pos : 0 < maxTransverseEigval V e := lt_trans hH_pos hgt
  have ha_pos : 0 < (maxTransverseEigval V e)⁻¹ := inv_pos.mpr hρ_pos
  have ha_lt : (maxTransverseEigval V e)⁻¹ < (criticalThreshold d α)⁻¹ :=
    inv_strictAnti₀ hH_pos hgt
  obtain ⟨tStar, ⟨htStar_Ioo, hmono, hanti⟩, _⟩ :=
    existsUnique_north_peak hp.dim_ge_two hp.alpha_pos ha_pos ha_lt
  have htStar_Icc : tStar ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [htStar_Ioo.1], le_of_lt htStar_Ioo.2⟩
  have hC_pos : 0 < esagNormConst d α V := esagNormConst_pos_of_params hp
  set M : ℝ := esagNormConst d α V * meridianProfile d α (maxTransverseEigval V e)⁻¹ tStar
  have hval_on : ∀ y ∈ latitudeSphere V e (maxTransverseEigval V e) tStar,
      esagDensity α e V y = M := by
    rintro y ⟨u, ⟨hu_perp, hu_eig⟩, hu_norm, rfl⟩
    have ha_eq := (transverse_quad_bounds hp hu_perp hu_norm).2.2.1.mpr ⟨hu_perp, hu_eig⟩
    rw [esagDensity_on_latitude hp hu_perp htStar_Icc, ha_eq]
  have hlt_off : ∀ z ∈ unitSphere d,
      z ∉ latitudeSphere V e (maxTransverseEigval V e) tStar → esagDensity α e V z < M := by
    intro z hz hznot
    have ht_Icc := sphere_inner_mem_Icc hp.axis_unit hz
    rcases eq_or_lt_of_le ht_Icc.1 with ht_m1 | ht_gt_m1
    · have hz_neg : z = -e := (sphere_eq_neg_axis_iff hp.axis_unit hz).mp ht_m1.symm
      rw [hz_neg, esagDensity_southPole_eq_meridianProfile hp (maxTransverseEigval V e)⁻¹]
      exact mul_lt_mul_of_pos_left
        (hmono ⟨le_rfl, by linarith [htStar_Ioo.1]⟩ ⟨by linarith [htStar_Ioo.1], le_rfl⟩
          (by linarith [htStar_Ioo.1])) hC_pos
    · rcases eq_or_lt_of_le ht_Icc.2 with ht_1 | ht_lt1
      · have hz_pos : z = e := (sphere_eq_axis_iff hp.axis_unit hz).mp ht_1
        rw [hz_pos, esagDensity_northPole_eq_meridianProfile hp (maxTransverseEigval V e)⁻¹]
        exact mul_lt_mul_of_pos_left
          (hanti ⟨le_rfl, le_of_lt htStar_Ioo.2⟩ ⟨le_of_lt htStar_Ioo.2, le_rfl⟩ htStar_Ioo.2) hC_pos
      · have ht_Ioo : ⟪e, z⟫ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_gt_m1, ht_lt1⟩
        obtain ⟨u, hu_perp, hu_norm, hz_eq⟩ := sphere_interior_decomp hp.axis_unit hz ht_Ioo
        have hqb := transverse_quad_bounds hp hu_perp hu_norm
        rw [hz_eq, esagDensity_on_latitude hp hu_perp ht_Icc]
        have hprof_le : meridianProfile d α (maxTransverseEigval V e)⁻¹ ⟪e, z⟫ ≤
            meridianProfile d α (maxTransverseEigval V e)⁻¹ tStar := by
          rcases le_total ⟪e, z⟫ tStar with hle | hge
          · exact hmono.monotoneOn ⟨ht_Icc.1, hle⟩ ⟨by linarith [htStar_Ioo.1], le_rfl⟩ hle
          · exact hanti.antitoneOn ⟨le_rfl, le_of_lt htStar_Ioo.2⟩ ⟨hge, ht_Icc.2⟩ hge
        rcases eq_or_lt_of_le hqb.1 with ha_eq | ha_gt
        · have hu_eig : u ∈ transverseEigenspace V e (maxTransverseEigval V e) :=
            hqb.2.2.1.mp ha_eq.symm
          have ht_ne : ⟪e, z⟫ ≠ tStar := by
            intro ht_eq
            apply hznot
            refine ⟨u, hu_eig, hu_norm, ?_⟩
            simpa [ht_eq] using hz_eq
          rw [← ha_eq]
          rcases lt_or_gt_of_ne ht_ne with ht_lt | ht_gt
          · exact mul_lt_mul_of_pos_left
              (hmono ⟨ht_Icc.1, le_of_lt ht_lt⟩ ⟨by linarith [htStar_Ioo.1], le_rfl⟩ ht_lt) hC_pos
          · exact mul_lt_mul_of_pos_left
              (hanti ⟨le_rfl, le_of_lt htStar_Ioo.2⟩ ⟨le_of_lt ht_gt, ht_Icc.2⟩ ht_gt) hC_pos
        · have h1 := meridianProfile_lt_of_lt_a d α ha_pos ha_gt ht_Ioo
          exact mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 hprof_le) hC_pos
  have hle_all : ∀ z ∈ unitSphere d, esagDensity α e V z ≤ M := by
    intro z hz
    by_cases hmem : z ∈ latitudeSphere V e (maxTransverseEigval V e) tStar
    · rw [hval_on z hmem]
    · exact le_of_lt (hlt_off z hz hmem)
  obtain ⟨u0, hu0_eig, hu0_norm⟩ :=
    exists_unit_transverseEigenvector (maxTransverseEigval_isGreatest hp).1
  let y0 : EuclideanSpace ℝ (Fin d) := tStar • e + Real.sqrt (1 - tStar ^ 2) • u0
  have hy0_lat : y0 ∈ latitudeSphere V e (maxTransverseEigval V e) tStar := ⟨u0, hu0_eig, hu0_norm, rfl⟩
  have hy0_sph : y0 ∈ unitSphere d := latitudeSphere_subset_unitSphere hp.axis_unit htStar_Icc hy0_lat
  refine ⟨tStar, htStar_Ioo, ?_, ?_⟩
  · intro y hy
    constructor
    · intro hymax
      by_contra hnot
      have h1 : esagDensity α e V y < M := hlt_off y hy hnot
      have h2 : M ≤ esagDensity α e V y := by rw [← hval_on y0 hy0_lat]; exact hymax hy0_sph
      linarith
    · intro hmem z hz
      rw [hval_on y hmem]
      exact hle_all z hz
  · intro y hy hyloc
    have ht_Icc := sphere_inner_mem_Icc hp.axis_unit hy
    rcases eq_or_lt_of_le ht_Icc.1 with ht_m1 | ht_gt_m1
    · have hy_neg : y = -e := (sphere_eq_neg_axis_iff hp.axis_unit hy).mp ht_m1.symm
      rw [hy_neg] at hyloc
      exact ((southPole_not_isLocalMaxOn hp).1 hyloc).elim
    · rcases eq_or_lt_of_le ht_Icc.2 with ht_1 | ht_lt1
      · have hy_pos : y = e := (sphere_eq_axis_iff hp.axis_unit hy).mp ht_1
        rw [hy_pos] at hyloc
        exact ((northPole_saddle_of_supercritical hp hgt).2.1 hyloc).elim
      · have ht_Ioo : ⟪e, y⟫ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_gt_m1, ht_lt1⟩
        obtain ⟨u, hu_perp, hu_norm, hy_eq⟩ := sphere_interior_decomp hp.axis_unit hy ht_Ioo
        have hqb := transverse_quad_bounds hp hu_perp hu_norm
        rw [hy_eq] at hyloc
        rcases eq_or_lt_of_le hqb.1 with ha_eq | ha_gt
        · have hu_eig : u ∈ transverseEigenspace V e (maxTransverseEigval V e) :=
            hqb.2.2.1.mp ha_eq.symm
          rcases lt_trichotomy ⟪e, y⟫ tStar with ht_lt | ht_eq | ht_gt
          · have hmono' : StrictMonoOn
                (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp))) (Set.Icc (-1) tStar) := by
              rw [← ha_eq]; exact hmono
            exact (not_isLocalMaxOn_of_latitude_ascent_up hp ht_Ioo ht_lt (le_of_lt htStar_Ioo.2)
              hu_perp hu_norm hmono' hyloc).elim
          · refine ⟨u, hu_eig, hu_norm, ?_⟩
            simpa [ht_eq] using hy_eq
          · have hanti' : StrictAntiOn
                (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp))) (Set.Icc tStar 1) := by
              rw [← ha_eq]; exact hanti
            exact (not_isLocalMaxOn_of_latitude_ascent_down hp ht_Ioo ht_gt
              (by linarith [htStar_Ioo.1]) hu_perp hu_norm hanti' hyloc).elim
        · exact (not_isLocalMaxOn_of_quad_gt hp ht_Ioo hu_perp hu_norm ha_gt hyloc).elim

private lemma south_subcritical_classification {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hge : criticalThreshold d (-α) ≤ minTransverseEigval V e) :
    (∀ y ∈ unitSphere d, IsMinOn (esagDensity α e V) (unitSphere d) y ↔ y = -e) ∧
    (∀ y ∈ unitSphere d, IsLocalMinOn (esagDensity α e V) (unitSphere d) y → y = -e) := by
  have hH_pos : 0 < criticalThreshold d (-α) := (criticalThreshold_bounds hp.dim_ge_two hp.alpha_pos).1
  have hρ_pos : 0 < minTransverseEigval V e := minTransverseEigval_pos hp
  have hρ_le1 : minTransverseEigval V e ≤ 1 := minTransverseEigval_le_one hp
  have ha1 : 1 ≤ (minTransverseEigval V e)⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_le1
  have ha_le : (minTransverseEigval V e)⁻¹ ≤ (criticalThreshold d (-α))⁻¹ :=
    inv_anti₀ hH_pos hge
  have hmono := strictMonoOn_meridianProfile_of_le_inv_south hp.dim_ge_two hp.alpha_pos ha1 ha_le
  have hC_pos : 0 < esagNormConst d α V := esagNormConst_pos_of_params hp
  have hstrict : ∀ z ∈ unitSphere d, z ≠ -e → esagDensity α e V (-e) < esagDensity α e V z := by
    intro z hz hzne
    have ht_Icc := sphere_inner_mem_Icc hp.axis_unit hz
    have ht_gt_m1 : -1 < ⟪e, z⟫ := lt_of_le_of_ne ht_Icc.1 fun h1 ↦
      hzne ((sphere_eq_neg_axis_iff hp.axis_unit hz).mp h1.symm)
    rcases eq_or_lt_of_le ht_Icc.2 with ht_1 | ht_lt1
    · have hz_pos : z = e := (sphere_eq_axis_iff hp.axis_unit hz).mp ht_1
      rw [hz_pos, esagDensity_southPole_eq_meridianProfile hp (minTransverseEigval V e)⁻¹,
        esagDensity_northPole_eq_meridianProfile hp (minTransverseEigval V e)⁻¹]
      exact mul_lt_mul_of_pos_left
        (hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)) hC_pos
    · have ht_Ioo : ⟪e, z⟫ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_gt_m1, ht_lt1⟩
      obtain ⟨u, hu_perp, hu_norm, hz_eq⟩ := sphere_interior_decomp hp.axis_unit hz ht_Ioo
      have hqb := transverse_quad_bounds hp hu_perp hu_norm
      have hu_pos : 0 < dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) := by
        have hne : u.ofLp ≠ 0 := by
          intro h0'
          have hzero : u = 0 := by ext k; exact congrFun h0' k
          rw [hzero, norm_zero] at hu_norm
          norm_num at hu_norm
        exact hp.cov_inv_dot_pos hne
      rw [hz_eq, esagDensity_on_latitude hp hu_perp ht_Icc,
        esagDensity_southPole_eq_meridianProfile hp (minTransverseEigval V e)⁻¹]
      have h1 : meridianProfile d α (minTransverseEigval V e)⁻¹ (-1) <
          meridianProfile d α (minTransverseEigval V e)⁻¹ ⟪e, z⟫ :=
        hmono ⟨le_rfl, by norm_num⟩ ht_Icc ht_gt_m1
      have h2 : meridianProfile d α (minTransverseEigval V e)⁻¹ ⟪e, z⟫ ≤
          meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)) ⟪e, z⟫ :=
        meridianProfile_le_of_le_a d α hu_pos hqb.2.1 ht_Ioo
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) hC_pos
  have hne_sph : -e ∈ unitSphere d := by
    change ‖-e‖ = 1
    rw [norm_neg]
    exact hp.axis_unit
  have hne_min : IsMinOn (esagDensity α e V) (unitSphere d) (-e) := by
    intro z hz
    by_cases hze : z = -e
    · rw [hze]; exact le_refl (esagDensity α e V (-e))
    · exact le_of_lt (hstrict z hz hze)
  constructor
  · intro y hy
    constructor
    · intro hymin
      by_contra hye
      have h1 : esagDensity α e V (-e) < esagDensity α e V y := hstrict y hy hye
      have h2 : esagDensity α e V y ≤ esagDensity α e V (-e) := hymin hne_sph
      linarith
    · rintro rfl; exact hne_min
  · intro y hy hyloc
    by_contra hye
    have ht_Icc := sphere_inner_mem_Icc hp.axis_unit hy
    have ht_gt_m1 : -1 < ⟪e, y⟫ := lt_of_le_of_ne ht_Icc.1 fun h1 ↦
      hye ((sphere_eq_neg_axis_iff hp.axis_unit hy).mp h1.symm)
    rcases eq_or_lt_of_le ht_Icc.2 with ht_1 | ht_lt1
    · have hy_pos : y = e := (sphere_eq_axis_iff hp.axis_unit hy).mp ht_1
      rw [hy_pos] at hyloc
      exact (northPole_not_isLocalMinOn hp).1 hyloc
    · have ht_Ioo : ⟪e, y⟫ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_gt_m1, ht_lt1⟩
      obtain ⟨u, hu_perp, hu_norm, hy_eq⟩ := sphere_interior_decomp hp.axis_unit hy ht_Ioo
      have hqb := transverse_quad_bounds hp hu_perp hu_norm
      rw [hy_eq] at hyloc
      rcases eq_or_lt_of_le hqb.2.1 with ha_eq | ha_lt
      · have hmono' : StrictMonoOn (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)))
            (Set.Icc (-1) 1) := by rw [ha_eq]; exact hmono
        exact not_isLocalMinOn_of_latitude_descent_down hp ht_Ioo ht_gt_m1 le_rfl hu_perp hu_norm
          hmono' hyloc
      · exact not_isLocalMinOn_of_quad_lt hp ht_Ioo hu_perp hu_norm ha_lt hyloc

private lemma south_supercritical_classification {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hlt : minTransverseEigval V e < criticalThreshold d (-α)) :
    ∃ tStar ∈ Set.Ioo (-1 : ℝ) 0,
      (∀ y ∈ unitSphere d,
        IsMinOn (esagDensity α e V) (unitSphere d) y ↔
          y ∈ latitudeSphere V e (minTransverseEigval V e) tStar) ∧
      (∀ y ∈ unitSphere d,
        IsLocalMinOn (esagDensity α e V) (unitSphere d) y →
          y ∈ latitudeSphere V e (minTransverseEigval V e) tStar) := by
  have hρ_pos : 0 < minTransverseEigval V e := minTransverseEigval_pos hp
  have ha_gt : (criticalThreshold d (-α))⁻¹ < (minTransverseEigval V e)⁻¹ :=
    inv_strictAnti₀ hρ_pos hlt
  obtain ⟨tStar, ⟨htStar_Ioo, hanti, hmono⟩, _⟩ :=
    existsUnique_south_trough hp.dim_ge_two hp.alpha_pos ha_gt
  have htStar_Icc : tStar ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt htStar_Ioo.1, by linarith [htStar_Ioo.2]⟩
  have hC_pos : 0 < esagNormConst d α V := esagNormConst_pos_of_params hp
  set m : ℝ := esagNormConst d α V * meridianProfile d α (minTransverseEigval V e)⁻¹ tStar
  have hval_on : ∀ y ∈ latitudeSphere V e (minTransverseEigval V e) tStar,
      esagDensity α e V y = m := by
    rintro y ⟨u, ⟨hu_perp, hu_eig⟩, hu_norm, rfl⟩
    have ha_eq := (transverse_quad_bounds hp hu_perp hu_norm).2.2.2.mpr ⟨hu_perp, hu_eig⟩
    rw [esagDensity_on_latitude hp hu_perp htStar_Icc, ha_eq]
  have hgt_off : ∀ z ∈ unitSphere d,
      z ∉ latitudeSphere V e (minTransverseEigval V e) tStar → m < esagDensity α e V z := by
    intro z hz hznot
    have ht_Icc := sphere_inner_mem_Icc hp.axis_unit hz
    rcases eq_or_lt_of_le ht_Icc.1 with ht_m1 | ht_gt_m1
    · have hz_neg : z = -e := (sphere_eq_neg_axis_iff hp.axis_unit hz).mp ht_m1.symm
      rw [hz_neg, esagDensity_southPole_eq_meridianProfile hp (minTransverseEigval V e)⁻¹]
      exact mul_lt_mul_of_pos_left
        (hanti ⟨le_rfl, le_of_lt htStar_Ioo.1⟩ ⟨le_of_lt htStar_Ioo.1, le_rfl⟩ htStar_Ioo.1) hC_pos
    · rcases eq_or_lt_of_le ht_Icc.2 with ht_1 | ht_lt1
      · have hz_pos : z = e := (sphere_eq_axis_iff hp.axis_unit hz).mp ht_1
        rw [hz_pos, esagDensity_northPole_eq_meridianProfile hp (minTransverseEigval V e)⁻¹]
        exact mul_lt_mul_of_pos_left
          (hmono ⟨le_rfl, by linarith [htStar_Ioo.2]⟩ ⟨by linarith [htStar_Ioo.2], le_rfl⟩
            (by linarith [htStar_Ioo.2])) hC_pos
      · have ht_Ioo : ⟪e, z⟫ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_gt_m1, ht_lt1⟩
        obtain ⟨u, hu_perp, hu_norm, hz_eq⟩ := sphere_interior_decomp hp.axis_unit hz ht_Ioo
        have hqb := transverse_quad_bounds hp hu_perp hu_norm
        have hu_pos : 0 < dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) := by
          have hne : u.ofLp ≠ 0 := by
            intro h0'
            have hzero : u = 0 := by ext k; exact congrFun h0' k
            rw [hzero, norm_zero] at hu_norm
            norm_num at hu_norm
          exact hp.cov_inv_dot_pos hne
        rw [hz_eq, esagDensity_on_latitude hp hu_perp ht_Icc]
        have hprof_ge : meridianProfile d α (minTransverseEigval V e)⁻¹ tStar ≤
            meridianProfile d α (minTransverseEigval V e)⁻¹ ⟪e, z⟫ := by
          rcases le_total ⟪e, z⟫ tStar with hle | hge
          · exact hanti.antitoneOn ⟨ht_Icc.1, hle⟩ ⟨le_of_lt htStar_Ioo.1, le_rfl⟩ hle
          · exact hmono.monotoneOn ⟨le_rfl, by linarith [htStar_Ioo.2]⟩ ⟨hge, ht_Icc.2⟩ hge
        rcases eq_or_lt_of_le hqb.2.1 with ha_eq | ha_lt
        · have hu_eig : u ∈ transverseEigenspace V e (minTransverseEigval V e) :=
            hqb.2.2.2.mp ha_eq
          have ht_ne : ⟪e, z⟫ ≠ tStar := by
            intro ht_eq
            apply hznot
            refine ⟨u, hu_eig, hu_norm, ?_⟩
            simpa [ht_eq] using hz_eq
          rw [ha_eq]
          rcases lt_or_gt_of_ne ht_ne with ht_lt | ht_gt
          · exact mul_lt_mul_of_pos_left
              (hanti ⟨ht_Icc.1, le_of_lt ht_lt⟩ ⟨le_of_lt htStar_Ioo.1, le_rfl⟩ ht_lt) hC_pos
          · exact mul_lt_mul_of_pos_left
              (hmono ⟨le_rfl, by linarith [htStar_Ioo.2]⟩ ⟨le_of_lt ht_gt, ht_Icc.2⟩ ht_gt) hC_pos
        · have h1 := meridianProfile_lt_of_lt_a d α hu_pos ha_lt ht_Ioo
          exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hprof_ge h1) hC_pos
  have hge_all : ∀ z ∈ unitSphere d, m ≤ esagDensity α e V z := by
    intro z hz
    by_cases hmem : z ∈ latitudeSphere V e (minTransverseEigval V e) tStar
    · rw [hval_on z hmem]
    · exact le_of_lt (hgt_off z hz hmem)
  obtain ⟨u0, hu0_eig, hu0_norm⟩ :=
    exists_unit_transverseEigenvector (minTransverseEigval_isLeast hp).1
  let y0 : EuclideanSpace ℝ (Fin d) := tStar • e + Real.sqrt (1 - tStar ^ 2) • u0
  have hy0_lat : y0 ∈ latitudeSphere V e (minTransverseEigval V e) tStar := ⟨u0, hu0_eig, hu0_norm, rfl⟩
  have hy0_sph : y0 ∈ unitSphere d := latitudeSphere_subset_unitSphere hp.axis_unit htStar_Icc hy0_lat
  refine ⟨tStar, htStar_Ioo, ?_, ?_⟩
  · intro y hy
    constructor
    · intro hymin
      by_contra hnot
      have h1 : m < esagDensity α e V y := hgt_off y hy hnot
      have h2 : esagDensity α e V y ≤ m := by rw [← hval_on y0 hy0_lat]; exact hymin hy0_sph
      linarith
    · intro hmem z hz
      rw [hval_on y hmem]
      exact hge_all z hz
  · intro y hy hyloc
    have ht_Icc := sphere_inner_mem_Icc hp.axis_unit hy
    rcases eq_or_lt_of_le ht_Icc.1 with ht_m1 | ht_gt_m1
    · have hy_neg : y = -e := (sphere_eq_neg_axis_iff hp.axis_unit hy).mp ht_m1.symm
      rw [hy_neg] at hyloc
      exact ((southPole_saddle_of_supercritical hp hlt).1 hyloc).elim
    · rcases eq_or_lt_of_le ht_Icc.2 with ht_1 | ht_lt1
      · have hy_pos : y = e := (sphere_eq_axis_iff hp.axis_unit hy).mp ht_1
        rw [hy_pos] at hyloc
        exact ((northPole_not_isLocalMinOn hp).1 hyloc).elim
      · have ht_Ioo : ⟪e, y⟫ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_gt_m1, ht_lt1⟩
        obtain ⟨u, hu_perp, hu_norm, hy_eq⟩ := sphere_interior_decomp hp.axis_unit hy ht_Ioo
        have hqb := transverse_quad_bounds hp hu_perp hu_norm
        rw [hy_eq] at hyloc
        rcases eq_or_lt_of_le hqb.2.1 with ha_eq | ha_lt
        · have hu_eig : u ∈ transverseEigenspace V e (minTransverseEigval V e) :=
            hqb.2.2.2.mp ha_eq
          rcases lt_trichotomy ⟪e, y⟫ tStar with ht_lt | ht_eq | ht_gt
          · have hanti' : StrictAntiOn
                (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp))) (Set.Icc (-1) tStar) := by
              rw [ha_eq]; exact hanti
            exact (not_isLocalMinOn_of_latitude_descent_up hp ht_Ioo ht_lt
              (by linarith [htStar_Ioo.2]) hu_perp hu_norm hanti' hyloc).elim
          · refine ⟨u, hu_eig, hu_norm, ?_⟩
            simpa [ht_eq] using hy_eq
          · have hmono' : StrictMonoOn
                (meridianProfile d α (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp))) (Set.Icc tStar 1) := by
              rw [ha_eq]; exact hmono
            exact (not_isLocalMinOn_of_latitude_descent_down hp ht_Ioo ht_gt
              (le_of_lt htStar_Ioo.1) hu_perp hu_norm hmono' hyloc).elim
        · exact (not_isLocalMinOn_of_quad_lt hp ht_Ioo hu_perp hu_norm ha_lt hyloc).elim

/-! ### Main Theorems (b) and (c) -/

/-- **Theorem part (b) (maxima)**: every local maximum of the ESAG density on `S^{d-1}` is a global
maximum. -/
theorem isMaxOn_of_isLocalMaxOn {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    ∀ y ∈ unitSphere d,
      IsLocalMaxOn (esagDensity α e V) (unitSphere d) y →
        IsMaxOn (esagDensity α e V) (unitSphere d) y := by
  intro y hy hloc
  rcases le_or_gt (maxTransverseEigval V e) (criticalThreshold d α) with hle | hgt
  · have ⟨hglob, hloc'⟩ := north_subcritical_classification hp hle
    exact (hglob y hy).mpr (hloc' y hy hloc)
  · obtain ⟨tStar, _, hglob, hloc'⟩ := north_supercritical_classification hp hgt
    exact (hglob y hy).mpr (hloc' y hy hloc)

/-- **Theorem part (b) (minima)**: every local minimum of the ESAG density on `S^{d-1}` is a global
minimum. -/
theorem isMinOn_of_isLocalMinOn {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    ∀ y ∈ unitSphere d,
      IsLocalMinOn (esagDensity α e V) (unitSphere d) y →
        IsMinOn (esagDensity α e V) (unitSphere d) y := by
  intro y hy hloc
  rcases le_or_gt (criticalThreshold d (-α)) (minTransverseEigval V e) with hge | hlt
  · have ⟨hglob, hloc'⟩ := south_subcritical_classification hp hge
    exact (hglob y hy).mpr (hloc' y hy hloc)
  · obtain ⟨tStar, _, hglob, hloc'⟩ := south_supercritical_classification hp hlt
    exact (hglob y hy).mpr (hloc' y hy hloc)

/-- **Theorem part (c) (subcritical/critical maxima)**: the set of global maximizers on `S^{d-1}`
is `{e}` if and only if `ρ_max ≤ H_d(α)`. -/
theorem maximizers_eq_northPole_iff {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    {y ∈ unitSphere d | IsMaxOn (esagDensity α e V) (unitSphere d) y} = {e} ↔
      maxTransverseEigval V e ≤ criticalThreshold d α := by
  constructor
  · intro heq
    by_contra hgt
    push Not at hgt
    obtain ⟨tStar, htStar_Ioo, hglob, _⟩ := north_supercritical_classification hp hgt
    have he_mem : e ∈ {y ∈ unitSphere d | IsMaxOn (esagDensity α e V) (unitSphere d) y} := by
      rw [heq]; exact Set.mem_singleton e
    have he_lat : e ∈ latitudeSphere V e (maxTransverseEigval V e) tStar :=
      (hglob e hp.axis_unit).mp he_mem.2
    obtain ⟨u, ⟨hu_perp, _⟩, _, he_eq⟩ := he_lat
    have h1 : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp.axis_unit]; ring
    have h2 : ⟪e, e⟫ = tStar := by
      have h := latitude_inner_axis tStar hp.axis_unit hu_perp
      rwa [← he_eq] at h
    linarith [htStar_Ioo.2]
  · intro hle
    have ⟨hglob, _⟩ := north_subcritical_classification hp hle
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, hmax⟩
      exact (hglob y hy).mp hmax
    · intro hy
      rw [hy]
      exact ⟨hp.axis_unit, (hglob e hp.axis_unit).mpr rfl⟩

/-- **Theorem part (c) (supercritical maxima)**: whenever `ρ_max > H_d(α)`, there is a unique
latitude `t ∈ (0, 1)` such that the set of global maximizers on `S^{d-1}` equals the northern
latitude sphere `latitudeSphere V e ρ_max t`. -/
theorem maximizers_eq_latitudeSphere_of_gt {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hgt : criticalThreshold d α < maxTransverseEigval V e) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
      {y ∈ unitSphere d | IsMaxOn (esagDensity α e V) (unitSphere d) y} =
        latitudeSphere V e (maxTransverseEigval V e) t := by
  obtain ⟨tStar, htStar_Ioo, hglob, _⟩ := north_supercritical_classification hp hgt
  have hset : {y ∈ unitSphere d | IsMaxOn (esagDensity α e V) (unitSphere d) y} =
      latitudeSphere V e (maxTransverseEigval V e) tStar := by
    ext y
    constructor
    · rintro ⟨hy, hmax⟩
      exact (hglob y hy).mp hmax
    · intro hlat
      have hy : y ∈ unitSphere d :=
        latitudeSphere_subset_unitSphere hp.axis_unit
          ⟨by linarith [htStar_Ioo.1], le_of_lt htStar_Ioo.2⟩ hlat
      exact ⟨hy, (hglob y hy).mpr hlat⟩
  refine ⟨tStar, ⟨htStar_Ioo, hset⟩, ?_⟩
  rintro t' ⟨_, ht'_eq⟩
  exact latitudeSphere_inj hp.axis_unit (maxTransverseEigval_isGreatest hp).1
    (ht'_eq.symm.trans hset)

/-- **Theorem part (c) (subcritical/critical minima)**: the set of global minimizers on `S^{d-1}`
is `{-e}` if and only if `ρ_min ≥ H_d(-α)`. -/
theorem minimizers_eq_southPole_iff {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    {y ∈ unitSphere d | IsMinOn (esagDensity α e V) (unitSphere d) y} = {-e} ↔
      criticalThreshold d (-α) ≤ minTransverseEigval V e := by
  have hne_sph : -e ∈ unitSphere d := by
    change ‖-e‖ = 1
    rw [norm_neg]
    exact hp.axis_unit
  constructor
  · intro heq
    by_contra hlt
    push Not at hlt
    obtain ⟨tStar, htStar_Ioo, hglob, _⟩ := south_supercritical_classification hp hlt
    have hne_mem : -e ∈ {y ∈ unitSphere d | IsMinOn (esagDensity α e V) (unitSphere d) y} := by
      rw [heq]; exact Set.mem_singleton (-e)
    have hne_lat : -e ∈ latitudeSphere V e (minTransverseEigval V e) tStar :=
      (hglob (-e) hne_sph).mp hne_mem.2
    obtain ⟨u, ⟨hu_perp, _⟩, _, hne_eq⟩ := hne_lat
    have h1 : ⟪e, -e⟫ = -1 := by rw [inner_neg_right, real_inner_self_eq_norm_sq, hp.axis_unit]; ring
    have h2 : ⟪e, -e⟫ = tStar := by
      conv_lhs => rw [hne_eq]
      exact latitude_inner_axis tStar hp.axis_unit hu_perp
    linarith [htStar_Ioo.1]
  · intro hge
    have ⟨hglob, _⟩ := south_subcritical_classification hp hge
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, hmin⟩
      exact (hglob y hy).mp hmin
    · rintro rfl
      exact ⟨hne_sph, (hglob (-e) hne_sph).mpr rfl⟩

/-- **Theorem part (c) (supercritical minima)**: whenever `ρ_min < H_d(-α)`, there is a unique
latitude `t ∈ (-1, 0)` such that the set of global minimizers on `S^{d-1}` equals the southern
latitude sphere `latitudeSphere V e ρ_min t`. -/
theorem minimizers_eq_latitudeSphere_of_lt {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hlt : minTransverseEigval V e < criticalThreshold d (-α)) :
    ∃! t : ℝ, t ∈ Set.Ioo (-1 : ℝ) 0 ∧
      {y ∈ unitSphere d | IsMinOn (esagDensity α e V) (unitSphere d) y} =
        latitudeSphere V e (minTransverseEigval V e) t := by
  obtain ⟨tStar, htStar_Ioo, hglob, _⟩ := south_supercritical_classification hp hlt
  have hset : {y ∈ unitSphere d | IsMinOn (esagDensity α e V) (unitSphere d) y} =
      latitudeSphere V e (minTransverseEigval V e) tStar := by
    ext y
    constructor
    · rintro ⟨hy, hmin⟩
      exact (hglob y hy).mp hmin
    · intro hlat
      have hy : y ∈ unitSphere d :=
        latitudeSphere_subset_unitSphere hp.axis_unit
          ⟨le_of_lt htStar_Ioo.1, by linarith [htStar_Ioo.2]⟩ hlat
      exact ⟨hy, (hglob y hy).mpr hlat⟩
  refine ⟨tStar, ⟨htStar_Ioo, hset⟩, ?_⟩
  rintro t' ⟨_, ht'_eq⟩
  exact latitudeSphere_inj hp.axis_unit (minTransverseEigval_isLeast hp).1
    (ht'_eq.symm.trans hset)

/-! ### Explicit non-vacuity and supercritical witness construction (`d ≥ 3`) -/

private lemma norm_toLp_single {d : ℕ} (k : Fin d) :
    ‖(WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(Pi.single k (1 : ℝ) : Fin d → ℝ) i‖ ^ 2 =
        if i = k then (1 : ℝ) else 0 := by
      intro i
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    change ∑ i : Fin d, ‖(Pi.single k (1 : ℝ) : Fin d → ℝ) i‖ ^ 2 = 1
    simp_rw [hterm]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin d))]

private lemma posDef_diagonal_of_pos {d : ℕ} {lam : Fin d → ℝ} (hpos : ∀ i, 0 < lam i) :
    (Matrix.diagonal lam).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose, Matrix.diagonal]
    · simp [Matrix.conjTranspose, Matrix.diagonal, hij, Ne.symm hij]
  · intro x hx
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.diagonal lam i j * xj) =
        ∑ i : Fin d, lam i * (x i) ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hterm : ∀ j : Fin d,
          star (x i) * Matrix.diagonal lam i j * x j = if j = i then lam i * (x i) ^ 2 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [Matrix.diagonal, star_trivial]; ring
        · simp [Matrix.diagonal, hji, Ne.symm hji]
      simp_rw [hterm]
      simp
    rw [hsum]
    have hex : ∃ i0 : Fin d, x i0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      exact hall i
    obtain ⟨i0, hi0⟩ := hex
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ lam i * (x i) ^ 2) (Finset.mem_univ i0)]
    have hterm_pos : 0 < lam i0 * (x i0) ^ 2 := mul_pos (hpos i0) (sq_pos_of_ne_zero hi0)
    have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i0, lam i * (x i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (hpos i)) (sq_nonneg _)
    linarith

/-- **Explicit non-vacuity**: for every dimension `d ≥ 2` and `α > 0`, there exist unit axis `e`
and covariance `V` satisfying `IsESAGParams α e V` (taking `V = 1` and `e = e_0`). -/
theorem exists_esagParams {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ (e : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ), IsESAGParams α e V := by
  let i0 : Fin d := ⟨0, by omega⟩
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
  refine ⟨e, 1, ⟨hd, hα, norm_toLp_single i0, ?_, by simp, Matrix.det_one⟩⟩
  simpa using posDef_diagonal_of_pos (d := d) (lam := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)

/-- **Supercritical regime non-vacuity and explicit counterexample witness**: for every dimension
`d ≥ 3` and every `α > 0`, taking `e = e_0` and `V = diag(1, R, R⁻¹, 1, …, 1)` with
`R = H_d(α) + 1 > H_d(α)` yields valid ESAG parameters (`IsESAGParams α e V`) in the supercritical
regime `criticalThreshold d α < maxTransverseEigval V e`, at which `e` is a saddle point
(refuting Paine–Preston–Tsagris–Wood 2018 Proposition 1(ii) non-vacuously in every dimension
`d ≥ 3` and for every `α > 0`). -/
theorem exists_supercritical_esagParams {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ (e : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ),
      IsESAGParams α e V ∧ criticalThreshold d α < maxTransverseEigval V e := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  let R : ℝ := criticalThreshold d α + 1
  have hH_gt : 1 < criticalThreshold d α := (criticalThreshold_bounds (by omega) hα).2.2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_gt : criticalThreshold d α < R := by dsimp only [R]; linarith
  let lam : Fin d → ℝ := fun i ↦ if i = i1 then R else if i = i2 then R⁻¹ else 1
  have hlam_pos : ∀ i : Fin d, 0 < lam i := by
    intro i
    dsimp only [lam]
    split_ifs
    · exact hR_pos
    · exact inv_pos.mpr hR_pos
    · exact zero_lt_one
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
  let V : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
  have hV_axis : V.mulVec e.ofLp = e.ofLp := by
    ext k
    change (Matrix.diagonal lam).mulVec (Pi.single i0 (1 : ℝ)) k =
      (Pi.single i0 (1 : ℝ) : Fin d → ℝ) k
    rw [Matrix.mulVec_diagonal]
    by_cases hk : k = i0
    · subst hk; simp [lam, h01, h02]
    · simp [Pi.single_eq_of_ne hk]
  have hV_det : V.det = 1 := by
    dsimp only [V]
    rw [Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i1)]
    have hi2_mem : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i1) lam hi2_mem]
    have hrest : ∏ i ∈ (Finset.univ.erase i1).erase i2, lam i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [lam, hi1, hi2]
    have hlam1 : lam i1 = R := by simp [lam]
    have hlam2 : lam i2 = R⁻¹ := by simp [lam, h12.symm]
    rw [hrest, hlam1, hlam2, mul_one, mul_inv_cancel₀ (ne_of_gt hR_pos)]
  have hp : IsESAGParams α e V :=
    ⟨by omega, hα, norm_toLp_single i0, posDef_diagonal_of_pos hlam_pos, hV_axis, hV_det⟩
  -- Witness `R` as a transverse eigenvalue via `u1 = e_1`.
  let u1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i1 (1 : ℝ))
  have hu1_ne : u1 ≠ 0 := by
    intro h0
    have h1 := norm_toLp_single i1
    change ‖u1‖ = 1 at h1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hu1_perp : ⟪e, u1⟫ = 0 := by
    rw [← dotProduct_eq_inner]
    change dotProduct (Pi.single i0 (1 : ℝ)) (Pi.single i1 (1 : ℝ)) = 0
    unfold dotProduct
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i0
    · subst hk; simp [Pi.single_eq_of_ne h01]
    · simp [Pi.single_eq_of_ne hk]
  have hu1_eig : V.mulVec u1.ofLp = R • u1.ofLp := by
    ext k
    change (Matrix.diagonal lam).mulVec (Pi.single i1 (1 : ℝ)) k =
      R * (Pi.single i1 (1 : ℝ) : Fin d → ℝ) k
    rw [Matrix.mulVec_diagonal]
    by_cases hk : k = i1
    · subst hk; simp [lam]
    · simp [Pi.single_eq_of_ne hk]
  have hR_eig : IsTransverseEigenvalue V e R := ⟨u1, hu1_ne, hu1_perp, hu1_eig⟩
  have hR_le : R ≤ maxTransverseEigval V e := (maxTransverseEigval_isGreatest hp).2 hR_eig
  exact ⟨e, V, hp, lt_of_lt_of_le hR_gt hR_le⟩

end TruthMines.AngularGaussianModes
