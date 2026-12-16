module

public import TruthMines.AnisotropicTrappedSurfaces.SharpSingleCapBarrier
public import TruthMines.AnisotropicTrappedSurfaces.CylindricalSymmetrizationAndPohozaev

/-!
# Hawking-Compactness Finite-Slab Obstruction and Deep-Slab Horizon Dichotomy

This module establishes **Headline Theorem 5** (`hawking_compactness_finite_slab_dichotomy`),
addressing the incoming-cone Klainerman–Luk–Rodnianski graph-cut regime of the supercritical
mass-to-radius compactness question for 4D vacuum trapped-surface formation (ProofAtlas 4D
Vacuum Weak Cosmic Censorship Featured Task 01; Klainerman–Luk–Rodnianski, *Invent. Math.* 198
(2014), 1–26; An, *Ann. of Math.* 201(3) (2025), 775–908).

Along an incoming vacuum null cone `H_bar_δ` originating from a round 2-sphere of radius
`r_cone > 0` with incoming expansion `tr χ_bar = -2 / r_cone` and outgoing expansion
`tr χ(ω) = (2 / r_cone)(1 - M₀(ω) / (2 r_cone))`, the physical scale-invariant Hawking
compactness `2 m_H / r_cone` equals
`1 + (1 / (16π)) ∫_{S²} tr χ(ω) tr χ_bar(ω) r_cone² dμ_{S²} = (1 / (8π r_cone)) ∫_{S²} M₀ dμ_{S²}`.
For every supercritical Hawking compactness `1 + Δ_H > 1` (`Δ_H > 0`), radius `r_cone > 0`, pole
`p ∈ S²`, and concentration angle `ε ∈ (0, π/2]`, we construct an explicit smooth profile
`M₀ ∈ C²(S²)` with `M₀ ≥ 0` and exact Hawking compactness `2 m_H / r_cone = 1 + Δ_H` such that:
1. **Finite-slab obstruction**: every (even non-axisymmetric) `R ∈ C²(S²)` with `R > 0` solving
   `klrRadiusOp R < (1 / 2) M₀` satisfies
   `R(-p) < (8 / 3) (1 + Δ_H) (sin²(ε/2) / cos²(ε/2)) r_cone`, ruling out KLR trapped graph cuts
   in any fixed characteristic slab `{ R ≥ λ_slab r_cone }` whenever
   `(8 / 3) (1 + Δ_H) tan²(ε/2) ≤ λ_slab`;
2. **Deep-slab trapped cut & nested outer untrapped barrier**: the exact same profile `M₀` admits
   smooth `R_in, R_out ∈ C²(S²)` with `0 < R_in(ω) < R_out(ω)`,
   `klrRadiusOp R_in (ω) < (1 / 2) M₀(ω) < klrRadiusOp R_out (ω)`, and
   `((1 / 16) (1 + Δ_H) sin²(ε/4)) r_cone ≤ R_in(-p) ≤ R_in(ω)` for all `ω ∈ S²`.
-/

@[expose] public section

namespace TruthMines.AnisotropicTrappedSurfaces

/-! ## Spherical Surface Integral and Physical Hawking Compactness `2 m_H / r_cone` -/

/-- Surface integral `∫_{S²} f(ω) dμ_{S²}(ω)` on the unit round 2-sphere `(S², γ₀)` in
Archimedes cylindrical coordinates `(u, α) ∈ [0, 2] × [0, 2π]` (`dμ_{S²} = du dα`). -/
noncomputable def sphereIntegral (p : UnitSphere2) (f : UnitSphere2 → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..2, (∫ α in (0 : ℝ)..(2 * Real.pi), f (cylMap p u α))

lemma sphereIntegral_eq_two_pi_mul_cylAvg (p : UnitSphere2) (f : UnitSphere2 → ℝ) :
    sphereIntegral p f = 2 * Real.pi * ∫ u in (0 : ℝ)..2, cylAvg f p u := by
  unfold sphereIntegral
  have hfun : (fun u : ℝ => ∫ α in (0 : ℝ)..(2 * Real.pi), f (cylMap p u α)) =
      fun u : ℝ => (2 * Real.pi) * cylAvg f p u := by
    funext u
    unfold cylAvg
    field_simp [ne_of_gt Real.pi_pos]
  rw [hfun, intervalIntegral.integral_const_mul]

lemma sphereIntegral_polarProfile (p : UnitSphere2) (h : ℝ → ℝ) :
    sphereIntegral p (polarProfile p h) = 2 * Real.pi * ∫ u in (0 : ℝ)..2, h u := by
  unfold sphereIntegral
  have hcongr : ∫ u in (0 : ℝ)..2,
      (∫ α in (0 : ℝ)..(2 * Real.pi), polarProfile p h (cylMap p u α)) =
      ∫ u in (0 : ℝ)..2, (2 * Real.pi) * h u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
    have hα : (fun α : ℝ => polarProfile p h (cylMap p u α)) = fun _ => h u := by
      funext α
      unfold polarProfile
      rw [dot3_pole_cylMap p hu α]
    rw [hα, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- Incoming null expansion `tr χ_bar = -2 / r_cone` of the initial round sphere `R ≡ r_cone`. -/
noncomputable def incomingExpansion (r_cone : ℝ) : ℝ :=
  -2 / r_cone

/-- Outgoing null expansion `tr χ(ω) = (2 / r_cone)(1 - M₀(ω) / (2 r_cone))` at `R ≡ r_cone`
after integrated incoming shear flux `M₀(ω)` across `[0, δ]`. -/
noncomputable def outgoingExpansion (r_cone : ℝ) (M₀ : UnitSphere2 → ℝ) (ω : UnitSphere2) : ℝ :=
  (2 / r_cone) * (1 - M₀ ω / (2 * r_cone))

/-- Physical scale-invariant Hawking compactness
`2 m_H / r_cone = 1 + (1 / (16π)) ∫_{S²} tr χ(ω) tr χ_bar(ω) r_cone² dμ_{S²}(ω)`
of the initial sphere of area `4π r_cone²`. -/
noncomputable def hawkingCompactness (p : UnitSphere2) (r_cone : ℝ)
    (M₀ : UnitSphere2 → ℝ) : ℝ :=
  1 + (1 / (16 * Real.pi)) *
    sphereIntegral p (fun ω => outgoingExpansion r_cone M₀ ω * incomingExpansion r_cone * r_cone ^ 2)

lemma hawkingCompactness_eq_shear_integral (p : UnitSphere2) {r_cone : ℝ}
    {M₀ : UnitSphere2 → ℝ} (hr : 0 < r_cone) (hM_cont : Continuous M₀) :
    hawkingCompactness p r_cone M₀ =
      (1 / (8 * Real.pi * r_cone)) * sphereIntegral p M₀ := by
  have hpt : ∀ ω : UnitSphere2,
      outgoingExpansion r_cone M₀ ω * incomingExpansion r_cone * r_cone ^ 2 =
        (-4 : ℝ) + (2 / r_cone) * M₀ ω := by
    intro ω
    unfold outgoingExpansion incomingExpansion
    field_simp [ne_of_gt hr]
    ring
  have havg : ∀ u : ℝ,
      cylAvg (fun ω => outgoingExpansion r_cone M₀ ω * incomingExpansion r_cone * r_cone ^ 2) p u =
        (-4 : ℝ) + (2 / r_cone) * cylAvg M₀ p u := by
    intro u
    unfold cylAvg
    have hfun : (fun α : ℝ =>
        outgoingExpansion r_cone M₀ (cylMap p u α) * incomingExpansion r_cone * r_cone ^ 2) =
        fun α : ℝ => (-4 : ℝ) + (2 / r_cone) * M₀ (cylMap p u α) := by
      funext α; exact hpt (cylMap p u α)
    have hα_cont : Continuous (fun α : ℝ => M₀ (cylMap p u α)) :=
      hM_cont.comp ((continuous_uncurry_cylMap p).comp (continuous_const.prodMk continuous_id))
    have hint1 : IntervalIntegrable (fun _ : ℝ => (-4 : ℝ)) MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun α : ℝ => (2 / r_cone) * M₀ (cylMap p u α))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul hα_cont).intervalIntegrable 0 (2 * Real.pi)
    rw [hfun, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    field_simp [ne_of_gt Real.pi_pos]
  unfold hawkingCompactness
  rw [sphereIntegral_eq_two_pi_mul_cylAvg, sphereIntegral_eq_two_pi_mul_cylAvg]
  have hfun_u : (fun u : ℝ =>
      cylAvg (fun ω => outgoingExpansion r_cone M₀ ω * incomingExpansion r_cone * r_cone ^ 2) p u) =
      fun u : ℝ => (-4 : ℝ) + (2 / r_cone) * cylAvg M₀ p u := funext havg
  have hint_u1 : IntervalIntegrable (fun _ : ℝ => (-4 : ℝ)) MeasureTheory.volume 0 2 :=
    intervalIntegrable_const
  have hint_u2 : IntervalIntegrable (fun u : ℝ => (2 / r_cone) * cylAvg M₀ p u)
      MeasureTheory.volume 0 2 :=
    (continuous_const.mul (continuous_cylAvg hM_cont p)).intervalIntegrable 0 2
  rw [hfun_u, intervalIntegral.integral_add hint_u1 hint_u2,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  field_simp [ne_of_gt Real.pi_pos, ne_of_gt hr]
  ring

/-! ## Smooth `C²` Cubic Cap Ramp and Normalized Supercritical Hawking Profile -/

/-- Globally `C²(ℝ)` cubic cap ramp `(u_ε - u)₊³`. -/
noncomputable def cubicCapRamp (u_ε u : ℝ) : ℝ :=
  if u ≤ u_ε then (u_ε - u) ^ 3 else 0

/-- First derivative `-3 (u_ε - u)₊²` of `cubicCapRamp u_ε`. -/
noncomputable def cubicCapRampDeriv1 (u_ε u : ℝ) : ℝ :=
  if u ≤ u_ε then -3 * (u_ε - u) ^ 2 else 0

/-- Second derivative `6 (u_ε - u)₊` of `cubicCapRamp u_ε`. -/
noncomputable def cubicCapRampDeriv2 (u_ε u : ℝ) : ℝ :=
  if u ≤ u_ε then 6 * (u_ε - u) else 0

/-- Global antiderivative `-(u_ε - u)₊⁴ / 4` of `cubicCapRamp u_ε`. -/
noncomputable def cubicCapAntideriv (u_ε u : ℝ) : ℝ :=
  if u ≤ u_ε then -(u_ε - u) ^ 4 / 4 else 0

lemma hasDerivAt_cubicCapRamp (u_ε u : ℝ) :
    HasDerivAt (cubicCapRamp u_ε) (cubicCapRampDeriv1 u_ε u) u := by
  unfold cubicCapRamp cubicCapRampDeriv1
  refine hasDerivAt_if_le_glue
    (fun s => (u_ε - s) ^ 3) (fun _ => (0 : ℝ))
    (fun s => -3 * (u_ε - s) ^ 2) (fun _ => (0 : ℝ))
    (by ring) (by ring) (fun _ => ?_) (fun _ => hasDerivAt_const u 0)
  exact (((hasDerivAt_const u u_ε).sub (hasDerivAt_id u)).pow 3).congr_deriv
    (by simp only [Pi.sub_apply, id_eq]; ring)

lemma hasDerivAt_cubicCapRampDeriv1 (u_ε u : ℝ) :
    HasDerivAt (cubicCapRampDeriv1 u_ε) (cubicCapRampDeriv2 u_ε u) u := by
  unfold cubicCapRampDeriv1 cubicCapRampDeriv2
  refine hasDerivAt_if_le_glue
    (fun s => -3 * (u_ε - s) ^ 2) (fun _ => (0 : ℝ))
    (fun s => 6 * (u_ε - s)) (fun _ => (0 : ℝ))
    (by ring) (by ring) (fun _ => ?_) (fun _ => hasDerivAt_const u 0)
  exact ((((hasDerivAt_const u u_ε).sub (hasDerivAt_id u)).pow 2).const_mul (-3)).congr_deriv
    (by simp only [Pi.sub_apply, id_eq]; ring)

lemma continuous_cubicCapRampDeriv2 (u_ε : ℝ) :
    Continuous (cubicCapRampDeriv2 u_ε) := by
  rw [continuous_iff_continuousAt]
  intro u
  unfold cubicCapRampDeriv2
  refine continuousAt_if_le_glue (by ring) (fun _ => ?_) (fun _ => continuousAt_const)
  exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt

open scoped ContDiff in
lemma contDiff_cubicCapRamp (u_ε : ℝ) : ContDiff ℝ 2 (cubicCapRamp u_ε) := by
  have hd1 : Differentiable ℝ (cubicCapRamp u_ε) :=
    fun u => (hasDerivAt_cubicCapRamp u_ε u).differentiableAt
  have hderiv1 : deriv (cubicCapRamp u_ε) = cubicCapRampDeriv1 u_ε :=
    funext fun u => (hasDerivAt_cubicCapRamp u_ε u).deriv
  have hd2 : Differentiable ℝ (cubicCapRampDeriv1 u_ε) :=
    fun u => (hasDerivAt_cubicCapRampDeriv1 u_ε u).differentiableAt
  have hderiv2 : deriv (cubicCapRampDeriv1 u_ε) = cubicCapRampDeriv2 u_ε :=
    funext fun u => (hasDerivAt_cubicCapRampDeriv1 u_ε u).deriv
  have hc1 : ContDiff ℝ 1 (cubicCapRampDeriv1 u_ε) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hd2, by simp, hderiv2 ▸ contDiff_zero.mpr (continuous_cubicCapRampDeriv2 u_ε)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hd1, by simp, hderiv1 ▸ hc1⟩

lemma hasDerivAt_cubicCapAntideriv (u_ε u : ℝ) :
    HasDerivAt (cubicCapAntideriv u_ε) (cubicCapRamp u_ε u) u := by
  unfold cubicCapAntideriv cubicCapRamp
  refine hasDerivAt_if_le_glue
    (fun s => -(u_ε - s) ^ 4 / 4) (fun _ => (0 : ℝ))
    (fun s => (u_ε - s) ^ 3) (fun _ => (0 : ℝ))
    (by ring) (by ring) (fun _ => ?_) (fun _ => hasDerivAt_const u 0)
  exact (((((hasDerivAt_const u u_ε).sub (hasDerivAt_id u)).pow 4).neg).div_const 4).congr_deriv
    (by simp only [Pi.sub_apply, id_eq]; ring)

lemma integral_cubicCapRamp {u_ε : ℝ} (hu0 : 0 ≤ u_ε) (hu2 : u_ε < 2) :
    ∫ u in (0 : ℝ)..2, cubicCapRamp u_ε u = u_ε ^ 4 / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_cubicCapAntideriv u_ε u)
    ((contDiff_cubicCapRamp u_ε).continuous.intervalIntegrable 0 2)]
  unfold cubicCapAntideriv
  have hnot2 : ¬ (2 : ℝ) ≤ u_ε := not_le.mpr hu2
  simp only [hnot2, ite_false, hu0, ite_true]
  ring

/-- Smooth `C²(S²)` shear-flux profile supported in the closed geodesic cap `B̄_p(ε)` and
normalized to have exact supercritical Hawking compactness `2 m_H / r_cone = 1 + Δ_H`. -/
noncomputable def smoothHawkingProfile (p : UnitSphere2) (r_cone Δ_H ε : ℝ) :
    UnitSphere2 → ℝ :=
  let u_ε := 2 * Real.sin (ε / 2) ^ 2
  polarProfile p (fun u => (16 * (1 + Δ_H) * r_cone / u_ε ^ 4) * cubicCapRamp u_ε u)

/-! ## Headline Theorem 5: Hawking-Compactness Finite-Slab Dichotomy -/

/-- **Headline Theorem 5 (Hawking-Compactness Finite-Slab Obstruction & Deep-Slab Dichotomy)**:
For every pole `p ∈ S²`, initial sphere radius `r_cone > 0`, supercritical Hawking-compactness
excess `Δ_H > 0`, and angular concentration radius `ε ∈ (0, π/2]`, the smooth shear-flux profile
`M₀ = smoothHawkingProfile p r_cone Δ_H ε ∈ C²(S²)` satisfies simultaneously:
1. `M₀ ∈ C²(S²)` and `M₀(ω) ≥ 0` everywhere on `S²`;
2. Exact supercritical Hawking compactness `hawkingCompactness p r_cone M₀ = 1 + Δ_H > 1`;
3. **Universal finite-slab obstruction**: every (even non-axisymmetric) smooth positive radius
   `R ∈ C²(S²)` solving `klrRadiusOp R (ω) < (1 / 2) M₀(ω)` on `S²` satisfies
   `R(-p) < (8 / 3) (1 + Δ_H) (sin²(ε/2) / cos²(ε/2)) r_cone`
   (ruling out KLR trapped graph cuts in `{ R ≥ λ_slab r_cone }` whenever
   `(8 / 3) (1 + Δ_H) tan²(ε/2) ≤ λ_slab`);
4. **Deep-slab trapped cut & nested outer untrapped barrier**: there exist smooth radii
   `R_in, R_out ∈ C²(S²)` satisfying `0 < R_in(ω) < R_out(ω)`,
   `klrRadiusOp R_in (ω) < (1 / 2) M₀(ω) < klrRadiusOp R_out (ω)`, and
   `((1 / 16) (1 + Δ_H) sin²(ε/4)) r_cone ≤ R_in(-p) ≤ R_in(ω)` for all `ω ∈ S²`. -/
theorem hawking_compactness_finite_slab_dichotomy
    (p : UnitSphere2) {r_cone Δ_H ε : ℝ}
    (hr_cone : 0 < r_cone) (hΔ : 0 < Δ_H)
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2) :
    let M₀ := smoothHawkingProfile p r_cone Δ_H ε
    IsC2OnSphere M₀ ∧
    (∀ ω, 0 ≤ M₀ ω) ∧
    hawkingCompactness p r_cone M₀ = 1 + Δ_H ∧
    (∀ R : UnitSphere2 → ℝ,
      IsC2OnSphere R →
      (∀ ω, 0 < R ω) →
      (∀ ω, klrRadiusOp R ω < (1 / 2 : ℝ) * M₀ ω) →
      R (antipode2 p) <
        ((8 / 3 : ℝ) * (1 + Δ_H) * (Real.sin (ε / 2) ^ 2 / Real.cos (ε / 2) ^ 2)) * r_cone) ∧
    (∃ R_in R_out : UnitSphere2 → ℝ,
      IsC2OnSphere R_in ∧
      IsC2OnSphere R_out ∧
      (∀ ω, 0 < R_in ω) ∧
      (∀ ω, R_in ω < R_out ω) ∧
      (∀ ω, klrRadiusOp R_in ω < (1 / 2 : ℝ) * M₀ ω) ∧
      (∀ ω, (1 / 2 : ℝ) * M₀ ω < klrRadiusOp R_out ω) ∧
      (∀ ω, R_in (antipode2 p) ≤ R_in ω) ∧
      ((1 / 16 : ℝ) * (1 + Δ_H) * Real.sin (ε / 4) ^ 2) * r_cone ≤ R_in (antipode2 p)) := by
  dsimp only
  set u_ε : ℝ := 2 * Real.sin (ε / 2) ^ 2
  have hsin_e2 : 0 < Real.sin (ε / 2) := sin_half_pos_of_mem_hemisphere hε0 hε_pi
  have hcos_e2 : 0 < Real.cos (ε / 2) := cos_half_pos_of_mem_hemisphere hε0 hε_pi
  have huε_pos : 0 < u_ε := by positivity
  have huε_le1 : u_ε ≤ 1 := two_sin_half_sq_le_one hε0 hε_pi
  have huε_lt2 : u_ε < 2 := by linarith
  have h1Δ : 0 < 1 + Δ_H := by linarith
  set A : ℝ := 16 * (1 + Δ_H) * r_cone / u_ε ^ 4
  have hA_pos : 0 < A := by positivity
  have hprof_c2 : ContDiffOn ℝ 2 (fun u => A * cubicCapRamp u_ε u)
      (Set.Ioo (-1 / 2 : ℝ) (5 / 2)) :=
    (contDiff_const.mul (contDiff_cubicCapRamp u_ε)).contDiffOn
  have hM_c2 : IsC2OnSphere (smoothHawkingProfile p r_cone Δ_H ε) :=
    isC2OnSphere_polarProfile p hprof_c2
  have hM_nn : ∀ ω, 0 ≤ smoothHawkingProfile p r_cone Δ_H ε ω := by
    intro ω
    change 0 ≤ A * cubicCapRamp u_ε (1 - dot3 p.1 ω.1)
    refine mul_nonneg (le_of_lt hA_pos) ?_
    unfold cubicCapRamp
    split_ifs with hle
    · exact pow_nonneg (by linarith) 3
    · exact le_rfl
  have hM_max : ∀ ω, smoothHawkingProfile p r_cone Δ_H ε ω ≤
      8 * (1 + Δ_H) * r_cone / Real.sin (ε / 2) ^ 2 := by
    intro ω
    set u := 1 - dot3 p.1 ω.1
    have hu_nn : 0 ≤ u := by linarith [(dot3_unit_mem_Icc p ω).2]
    have hramp_le : cubicCapRamp u_ε u ≤ u_ε ^ 3 := by
      unfold cubicCapRamp
      split_ifs with hle
      · exact pow_le_pow_left₀ (by linarith) (by linarith) 3
      · positivity
    have hmul : A * cubicCapRamp u_ε u ≤ A * u_ε ^ 3 :=
      mul_le_mul_of_nonneg_left hramp_le (le_of_lt hA_pos)
    have hAu : A * u_ε ^ 3 = 8 * (1 + Δ_H) * r_cone / Real.sin (ε / 2) ^ 2 := by
      simp only [A, u_ε]
      field_simp [ne_of_gt hsin_e2]; ring
    exact le_trans hmul (le_of_eq hAu)
  have hM_supp : ∀ ω, ¬ inClosedGeodesicCap p ε ω →
      smoothHawkingProfile p r_cone Δ_H ε ω ≤ 0 := by
    intro ω hnot
    rw [inClosedGeodesicCap_iff_height_le (le_of_lt hε0) (by linarith [Real.pi_pos]),
      one_sub_cos_eq_two_sin_half_sq, not_le] at hnot
    have hnot' : ¬ 1 - dot3 p.1 ω.1 ≤ u_ε := not_le.mpr hnot
    change A * cubicCapRamp u_ε (1 - dot3 p.1 ω.1) ≤ 0
    simp [cubicCapRamp, hnot']
  refine ⟨hM_c2, hM_nn, ?_, ?_, ?_⟩
  · rw [hawkingCompactness_eq_shear_integral p hr_cone hM_c2.continuous]
    unfold smoothHawkingProfile
    rw [sphereIntegral_polarProfile, intervalIntegral.integral_const_mul,
      integral_cubicCapRamp (le_of_lt huε_pos) huε_lt2]
    change (1 / (8 * Real.pi * r_cone)) * (2 * Real.pi * (A * (u_ε ^ 4 / 4))) = 1 + Δ_H
    simp only [A]
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hr_cone, ne_of_gt huε_pos]
    ring
  · intro R hR_c2 hR_pos hR_klr
    have hMstar_pos : 0 < 8 * (1 + Δ_H) * r_cone / Real.sin (ε / 2) ^ 2 := by positivity
    have hub := universal_single_cap_radius_upper_bound p hε0 hε_pi hMstar_pos
      hM_max hM_supp hR_c2 hR_pos hR_klr
    have hrew : (8 * (1 + Δ_H) * r_cone / Real.sin (ε / 2) ^ 2) * Real.sin (ε / 2) ^ 4 /
        (3 * Real.cos (ε / 2) ^ 2) =
        ((8 / 3 : ℝ) * (1 + Δ_H) * (Real.sin (ε / 2) ^ 2 / Real.cos (ε / 2) ^ 2)) * r_cone := by
      field_simp [ne_of_gt hsin_e2, ne_of_gt hcos_e2]
    linarith
  · have hε2_pos : 0 < ε / 2 := by linarith
    have hε2_pi : ε / 2 ≤ Real.pi / 2 := by linarith
    have hsin_e4 : 0 < Real.sin (ε / 4) := by
      simpa [show (ε / 2) / 2 = ε / 4 by ring] using
        sin_half_pos_of_mem_hemisphere hε2_pos hε2_pi
    have hcos_e4 : 0 < Real.cos (ε / 4) := by
      simpa [show (ε / 2) / 2 = ε / 4 by ring] using
        cos_half_pos_of_mem_hemisphere hε2_pos hε2_pi
    have hcos_e4_sq : (1 / 2 : ℝ) < Real.cos (ε / 4) ^ 2 := by
      have hc := Real.cos_two_mul (ε / 4)
      rw [show 2 * (ε / 4) = ε / 2 by ring] at hc
      linarith
    have hsin_dbl : Real.sin (ε / 2) ^ 2 = 4 * Real.sin (ε / 4) ^ 2 * Real.cos (ε / 4) ^ 2 := by
      have hs := Real.sin_two_mul (ε / 4)
      rw [show 2 * (ε / 4) = ε / 2 by ring] at hs
      rw [hs]; ring
    have hM_in_cap : ∀ ω, inGeodesicCap p (ε / 2) ω →
        (1 + Δ_H) / Real.sin (ε / 2) ^ 2 ≤ smoothHawkingProfile p r_cone Δ_H ε ω / r_cone := by
      intro ω hcap
      rw [inGeodesicCap_iff_height_lt (le_of_lt hε2_pos) (by linarith [Real.pi_pos]),
        one_sub_cos_eq_two_sin_half_sq, show (ε / 2) / 2 = ε / 4 by ring] at hcap
      set u := 1 - dot3 p.1 ω.1
      have hu_lt_half : u < u_ε / 2 := by
        have h1 : 2 * Real.sin (ε / 4) ^ 2 < u_ε / 2 := by
          change 2 * Real.sin (ε / 4) ^ 2 < (2 * Real.sin (ε / 2) ^ 2) / 2
          rw [hsin_dbl]
          nlinarith [sq_pos_of_pos hsin_e4]
        linarith
      have hle_uε : u ≤ u_ε := by linarith
      have hramp_ge : (u_ε / 2) ^ 3 ≤ cubicCapRamp u_ε u := by
        unfold cubicCapRamp
        simp only [hle_uε, ite_true]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hM_ge : A * (u_ε / 2) ^ 3 ≤ smoothHawkingProfile p r_cone Δ_H ε ω :=
        mul_le_mul_of_nonneg_left hramp_ge (le_of_lt hA_pos)
      have hdiv := div_le_div_of_nonneg_right hM_ge (le_of_lt hr_cone)
      have hlhs : A * (u_ε / 2) ^ 3 / r_cone = (1 + Δ_H) / Real.sin (ε / 2) ^ 2 := by
        simp only [A, u_ε]
        field_simp [ne_of_gt hr_cone, ne_of_gt hsin_e2]; ring
      rwa [hlhs] at hdiv
    have hMin_pos : 0 < (1 + Δ_H) / Real.sin (ε / 2) ^ 2 := by positivity
    rcases sharp_single_cap_barrier_upper_bound p hε2_pos hε2_pi hMin_pos (η := 1) one_pos
        (M₀ := fun ω => smoothHawkingProfile p r_cone Δ_H ε ω / r_cone)
        (fun ω => div_nonneg (hM_nn ω) (le_of_lt hr_cone))
        hM_in_cap with
      ⟨φ_in, hφin_c2, hφin_pde, hφin_max, hφin_ub⟩
    set c_out : ℝ := -Real.log (5 * (1 + Δ_H) / Real.sin (ε / 2) ^ 2)
    let φ_out : UnitSphere2 → ℝ := fun _ => c_out
    have hφout_c2 : IsC2OnSphere φ_out := isC2OnSphere_const c_out
    have hc_pos : 0 < 5 * (1 + Δ_H) / Real.sin (ε / 2) ^ 2 := by positivity
    have hexp_out : Real.exp c_out = Real.sin (ε / 2) ^ 2 / (5 * (1 + Δ_H)) := by
      simp only [c_out, Real.exp_neg, Real.exp_log hc_pos]
      field_simp [ne_of_gt h1Δ, ne_of_gt hsin_e2]
    have hφout_sub : ∀ ω,
        (1 / 2 : ℝ) * (smoothHawkingProfile p r_cone Δ_H ε ω / r_cone) * Real.exp (φ_out ω) <
          sphereLaplacian φ_out ω + 1 := by
      intro ω
      change (1 / 2 : ℝ) * (smoothHawkingProfile p r_cone Δ_H ε ω / r_cone) * Real.exp c_out <
        sphereLaplacian (fun _ => c_out) ω + 1
      rw [sphereLaplacian_const, hexp_out, zero_add]
      have hdiv_max : smoothHawkingProfile p r_cone Δ_H ε ω / r_cone ≤
          8 * (1 + Δ_H) / Real.sin (ε / 2) ^ 2 := by
        have h1 := div_le_div_of_nonneg_right (hM_max ω) (le_of_lt hr_cone)
        have h2 : (8 * (1 + Δ_H) * r_cone / Real.sin (ε / 2) ^ 2) / r_cone =
            8 * (1 + Δ_H) / Real.sin (ε / 2) ^ 2 := by
          field_simp [ne_of_gt hr_cone, ne_of_gt hsin_e2]
        rwa [h2] at h1
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv_max (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by positivity : 0 ≤ Real.sin (ε / 2) ^ 2 / (5 * (1 + Δ_H)))
      have hrhs : (1 / 2 : ℝ) * (8 * (1 + Δ_H) / Real.sin (ε / 2) ^ 2) *
          (Real.sin (ε / 2) ^ 2 / (5 * (1 + Δ_H))) = 4 / 5 := by
        field_simp [ne_of_gt h1Δ, ne_of_gt hsin_e2]; ring
      linarith
    have hφ_lt : ∀ ω, φ_out ω < φ_in ω :=
      liouville_sub_lt_of_strict hφout_c2 hφin_c2
        (fun ω => div_nonneg (hM_nn ω) (le_of_lt hr_cone))
        hφout_sub (fun ω => le_of_lt (hφin_pde ω))
    let R_in : UnitSphere2 → ℝ := fun ω => r_cone * Real.exp (-φ_in ω)
    let R_out : UnitSphere2 → ℝ := fun ω => r_cone * Real.exp (-φ_out ω)
    refine ⟨R_in, R_out,
      isC2OnSphere_radiusOfPhi r_cone hφin_c2,
      isC2OnSphere_radiusOfPhi r_cone hφout_c2,
      fun ω => mul_pos hr_cone (Real.exp_pos _), ?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg (hφ_lt ω))) hr_cone
    · intro ω
      change klrRadiusOp (fun q => r_cone * Real.exp (-φ_in q)) ω < _
      rw [klrRadiusOp_radiusOfPhi r_cone (ne_of_gt hr_cone) hφin_c2 ω]
      have hmul := mul_lt_mul_of_pos_left (hφin_pde ω)
        (mul_pos hr_cone (Real.exp_pos (-φ_in ω)))
      have hcancel : (r_cone * Real.exp (-φ_in ω)) *
          ((1 / 2 : ℝ) * (smoothHawkingProfile p r_cone Δ_H ε ω / r_cone) * Real.exp (φ_in ω)) =
          (1 / 2 : ℝ) * smoothHawkingProfile p r_cone Δ_H ε ω := by
        have hexp1 : Real.exp (-φ_in ω) * Real.exp (φ_in ω) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hrew : (r_cone * Real.exp (-φ_in ω)) *
            ((1 / 2 : ℝ) * (smoothHawkingProfile p r_cone Δ_H ε ω / r_cone) * Real.exp (φ_in ω)) =
            (1 / 2 : ℝ) * (r_cone / r_cone) * smoothHawkingProfile p r_cone Δ_H ε ω *
              (Real.exp (-φ_in ω) * Real.exp (φ_in ω)) := by ring
        rw [hrew, div_self (ne_of_gt hr_cone), hexp1]; ring
      rwa [hcancel] at hmul
    · intro ω
      change _ < klrRadiusOp (fun q => r_cone * Real.exp (-φ_out q)) ω
      rw [klrRadiusOp_radiusOfPhi r_cone (ne_of_gt hr_cone) hφout_c2 ω]
      have hmul := mul_lt_mul_of_pos_left (hφout_sub ω)
        (mul_pos hr_cone (Real.exp_pos (-φ_out ω)))
      have hcancel : (r_cone * Real.exp (-φ_out ω)) *
          ((1 / 2 : ℝ) * (smoothHawkingProfile p r_cone Δ_H ε ω / r_cone) * Real.exp (φ_out ω)) =
          (1 / 2 : ℝ) * smoothHawkingProfile p r_cone Δ_H ε ω := by
        have hexp1 : Real.exp (-φ_out ω) * Real.exp (φ_out ω) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hrew : (r_cone * Real.exp (-φ_out ω)) *
            ((1 / 2 : ℝ) * (smoothHawkingProfile p r_cone Δ_H ε ω / r_cone) * Real.exp (φ_out ω)) =
            (1 / 2 : ℝ) * (r_cone / r_cone) * smoothHawkingProfile p r_cone Δ_H ε ω *
              (Real.exp (-φ_out ω) * Real.exp (φ_out ω)) := by ring
        rw [hrew, div_self (ne_of_gt hr_cone), hexp1]; ring
      rwa [hcancel] at hmul
    · intro ω
      have hφ_le : φ_in ω ≤ φ_in (antipode2 p) := Real.exp_le_exp.mp (hφin_max ω)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hφ_le)) (le_of_lt hr_cone)
    · rw [show (ε / 2) / 2 = ε / 4 by ring] at hφin_ub
      have hub_simp : (3 + (1 : ℝ)) /
          (((1 + Δ_H) / Real.sin (ε / 2) ^ 2) * Real.sin (ε / 4) ^ 4 * Real.cos (ε / 4) ^ 2) =
          16 / ((1 + Δ_H) * Real.sin (ε / 4) ^ 2) := by
        rw [hsin_dbl]
        field_simp [ne_of_gt h1Δ, ne_of_gt hsin_e4, ne_of_gt hcos_e4]; ring
      rw [hub_simp] at hφin_ub
      have hinv := one_div_le_one_div_of_le (Real.exp_pos (φ_in (antipode2 p))) hφin_ub
      rw [one_div_div, show 1 / Real.exp (φ_in (antipode2 p)) =
        Real.exp (-φ_in (antipode2 p)) by rw [Real.exp_neg, one_div]] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt hr_cone)
      have hlhs : r_cone * ((1 + Δ_H) * Real.sin (ε / 4) ^ 2 / 16) =
          ((1 / 16 : ℝ) * (1 + Δ_H) * Real.sin (ε / 4) ^ 2) * r_cone := by ring
      change _ ≤ r_cone * Real.exp (-φ_in (antipode2 p))
      linarith

end TruthMines.AnisotropicTrappedSurfaces
