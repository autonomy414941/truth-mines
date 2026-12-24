module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.HorizonNhekCalibration
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarMetric

/-!
# Step 1C-1 (Part 4): Global Pole-Free `C^∞` NHEK `S²` Diffeomorphism and Horizon Cross-Section Calibration

Constructs the global pole-free `C^∞` NHEK sphere map `nhekSphereMap3` (`σ_S2 : Vec3 → Vec3`) on
`shellO_S2` from `exists_calibrated_affine_gnc_horizon_data`, proving:
1. Smoothness and closed-form ODE integral identity of the polar radial kernel `nhekPolarKernel`
   canceling the `√(1 - y²)` polar coordinate singularity at both `y = -1` and `y = +1`.
2. Global `C^∞` regularity `ContDiffOn ℝ (⊤ : ℕ∞) σ_S2 shellO_S2` across all six overlapping open
   charts (`x > 0`, `x < 0`, `y > 0`, `y < 0`, south polar cap via `E_minus`, north polar cap via
   `E_plus`).
3. `SO(2)` equivariance `σ_S2 (rotZ3 θ x) = Φ_tilde θ (σ_S2 x)`, radial invariance
   `σ_S2 (radProjS2 x) = σ_S2 x`, and surjectivity `SurjOn σ_S2 unitSphere2 unitSphere2` (plus full
   bijectivity `BijOn σ_S2 unitSphere2 unitSphere2` when `InjOn` is combined).
4. Exact NHEK cross-section metric pullback identity on `unitSphere2` and vanishing transverse
   meridian shift derivative along `{r = 0}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Function intervalIntegral Matrix MeasureTheory Metric Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### 1. Closed-Form Polar Kernel `nhekPolarKernel` and `C^∞` Smoothness on `(-4/5, 4/5)` -/

/-- Smooth cutoff bump equal to `1` on `[-(2π + 1/10), 2π + 1/10]` and supported inside
`(-(11/5)π, (11/5)π)`. -/
def nhekPolarBump : ContDiffBump (0 : ℝ) :=
  ⟨2 * Real.pi + 1 / 10, 2 * Real.pi * (11 / 10),
    by positivity,
    by have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi; linarith⟩

/-- Globally `C^∞` bounded extension of `(θ / (2π))²` from `[0, 2π]` to `ℝ` satisfying
`0 ≤ nhekTauSq θ ≤ 121 / 100` for all `θ ∈ ℝ` and `nhekTauSq (2π t) = t²` for `t ∈ [0, 1]`. -/
def nhekTauSq (θ : ℝ) : ℝ :=
  (θ / (2 * Real.pi)) ^ 2 * (nhekPolarBump : ℝ → ℝ) θ

/-- Closed-form `C^∞` polar radial factor `κ_pole(a₀, u)` on `(-4/5, 4/5)` such that for
`r ∈ [0, √(3/4)]`, `s_of_y (-√(1 - r²)) = r * nhekPolarKernel a₀ (r²)` and
`L_mer - s_of_y (√(1 - r²)) = r * nhekPolarKernel a₀ (r²)`. -/
def nhekPolarKernel (a₀ u : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (2 * Real.pi)⁻¹ * a₀ * Real.sqrt ((2 - nhekTauSq θ * u) / (1 - nhekTauSq θ * u))

private lemma nhekTauSq_properties :
    ContDiff ℝ (⊤ : ℕ∞) nhekTauSq ∧
    (∀ θ : ℝ, 0 ≤ nhekTauSq θ ∧ nhekTauSq θ ≤ 121 / 100) ∧
    (∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), nhekTauSq θ = (θ / (2 * Real.pi)) ^ 2) := by
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) (nhekPolarBump : ℝ → ℝ) :=
    contDiff_const.contDiffBump contDiff_const contDiff_const contDiff_id
  have hsm : ContDiff ℝ (⊤ : ℕ∞) nhekTauSq :=
    ((contDiff_id.div_const (2 * Real.pi)).pow 2).mul hb_sm
  refine ⟨hsm, ?_, ?_⟩
  · intro θ
    have hb_nn : 0 ≤ (nhekPolarBump : ℝ → ℝ) θ := nhekPolarBump.nonneg
    have hb_le1 : (nhekPolarBump : ℝ → ℝ) θ ≤ 1 := nhekPolarBump.le_one
    refine ⟨mul_nonneg (sq_nonneg _) hb_nn, ?_⟩
    by_cases hlt : |θ| < 2 * Real.pi * (11 / 10)
    · have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      have hdiv : |θ / (2 * Real.pi)| < 11 / 10 := by
        rw [abs_div, abs_of_pos h2pi_pos, div_lt_iff₀ h2pi_pos]
        linarith
      have hsq : (θ / (2 * Real.pi)) ^ 2 ≤ 121 / 100 := by
        have h1 : |θ / (2 * Real.pi)| ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by
          have ha := abs_nonneg (θ / (2 * Real.pi))
          nlinarith only [ha, hdiv]
        rw [sq_abs] at h1
        linarith
      calc nhekTauSq θ = (θ / (2 * Real.pi)) ^ 2 * (nhekPolarBump : ℝ → ℝ) θ := rfl
        _ ≤ (121 / 100) * 1 := mul_le_mul hsq hb_le1 hb_nn (by norm_num)
        _ = 121 / 100 := by ring
    · have hge : nhekPolarBump.rOut ≤ dist θ 0 := by
        rw [Real.dist_eq, sub_zero]
        exact not_lt.mp hlt
      have hz : (nhekPolarBump : ℝ → ℝ) θ = 0 := nhekPolarBump.zero_of_le_dist hge
      unfold nhekTauSq
      rw [hz, mul_zero]
      norm_num
  · intro θ hθ
    have hmem : θ ∈ closedBall (0 : ℝ) nhekPolarBump.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
      change θ ≤ 2 * Real.pi + 1 / 10
      linarith [hθ.2]
    unfold nhekTauSq
    rw [nhekPolarBump.one_of_mem_closedBall hmem, mul_one]

lemma contDiffOn_nhekPolarKernel (a₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nhekPolarKernel a₀) (Ioo (-4 / 5 : ℝ) (4 / 5)) := by
  rcases nhekTauSq_properties with ⟨hτ_sm, hτ_bds, _⟩
  let Ω_u : Set ℝ := Ioo (-4 / 5 : ℝ) (4 / 5)
  let K : ℝ × ℝ → ℝ := fun p =>
    (2 * Real.pi)⁻¹ * a₀ * Real.sqrt ((2 - nhekTauSq p.2 * p.1) / (1 - nhekTauSq p.2 * p.1))
  have hden_pos : ∀ p ∈ Ω_u ×ˢ (Set.univ : Set ℝ), 0 < 1 - nhekTauSq p.2 * p.1 := by
    intro p hp
    have hu1 : -4 / 5 < p.1 := hp.1.1
    have hu2 : p.1 < 4 / 5 := hp.1.2
    have hτ := hτ_bds p.2
    nlinarith only [hu1, hu2, hτ.1, hτ.2]
  have hnum_pos : ∀ p ∈ Ω_u ×ˢ (Set.univ : Set ℝ), 0 < 2 - nhekTauSq p.2 * p.1 := by
    intro p hp
    linarith [hden_pos p hp]
  have hnum_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 2 - nhekTauSq p.2 * p.1)
      (Ω_u ×ˢ (Set.univ : Set ℝ)) :=
    (contDiff_const.sub ((hτ_sm.comp contDiff_snd).mul contDiff_fst)).contDiffOn
  have hden_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 - nhekTauSq p.2 * p.1)
      (Ω_u ×ˢ (Set.univ : Set ℝ)) :=
    (contDiff_const.sub ((hτ_sm.comp contDiff_snd).mul contDiff_fst)).contDiffOn
  have hquo_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (2 - nhekTauSq p.2 * p.1) / (1 - nhekTauSq p.2 * p.1))
      (Ω_u ×ˢ (Set.univ : Set ℝ)) :=
    hnum_sm.div hden_sm fun p hp => (hden_pos p hp).ne'
  have hsqrt_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => Real.sqrt ((2 - nhekTauSq p.2 * p.1) / (1 - nhekTauSq p.2 * p.1)))
      (Ω_u ×ˢ (Set.univ : Set ℝ)) := by
    intro p hp
    have hq_pos : 0 < (2 - nhekTauSq p.2 * p.1) / (1 - nhekTauSq p.2 * p.1) :=
      div_pos (hnum_pos p hp) (hden_pos p hp)
    exact ((hquo_sm.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).sqrt
      hq_pos.ne').contDiffWithinAt
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K (Ω_u ×ˢ (Set.univ : Set ℝ)) :=
    contDiffOn_const.mul hsqrt_sm
  exact contDiffOn_parametric_twoPi_integral isOpen_Ioo hK_sm

lemma nhekPolarKernel_eq_unit_integral_and_le {a₀ u : ℝ} (ha₀ : 0 < a₀)
    (hu : u ∈ Icc (0 : ℝ) (3 / 4)) :
    nhekPolarKernel a₀ u =
      (∫ t in (0 : ℝ)..1, a₀ * Real.sqrt ((2 - t ^ 2 * u) / (1 - t ^ 2 * u))) ∧
    0 < nhekPolarKernel a₀ u ∧
    nhekPolarKernel a₀ u ≤ 3 * a₀ := by
  rcases nhekTauSq_properties with ⟨_, _, hτ_eq⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  let f : ℝ → ℝ := fun t => a₀ * Real.sqrt ((2 - t ^ 2 * u) / (1 - t ^ 2 * u))
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
    refine (continuousOn_const.sub ((continuousOn_id.pow 2).mul continuousOn_const)).div
      (continuousOn_const.sub ((continuousOn_id.pow 2).mul continuousOn_const)) ?_
    intro t ht
    have ht_sq : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht.2]
    have htu : t ^ 2 * u ≤ 3 / 4 := by nlinarith only [ht.1, ht_sq, hu.1, hu.2]
    linarith
  have hint_eq : nhekPolarKernel a₀ u = ∫ t in (0 : ℝ)..1, f t := by
    unfold nhekPolarKernel
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * Real.pi)⁻¹ * a₀ *
            Real.sqrt ((2 - nhekTauSq θ * u) / (1 - nhekTauSq θ * u))) =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ * (2 * Real.pi)⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le h2pi_pos.le] at hθ
      dsimp only [f]
      have h1 : (θ * (2 * Real.pi)⁻¹) ^ 2 = nhekTauSq θ := by
        rw [hτ_eq θ hθ, div_eq_mul_inv]
      rw [h1]
      ring
    rw [hcongr]
    have hcomp := intervalIntegral.integral_comp_mul_right f (inv_ne_zero h2pi_ne)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [hcomp, smul_eq_mul, inv_inv, zero_mul, mul_inv_cancel₀ h2pi_ne]
    field_simp [h2pi_ne]
  have hf_bds : ∀ t ∈ Icc (0 : ℝ) 1, a₀ ≤ f t ∧ f t ≤ 3 * a₀ := by
    intro t ht
    have ht_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have ht_le1 : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht.2]
    have htu_nn : 0 ≤ t ^ 2 * u := mul_nonneg ht_nn hu.1
    have htu_le : t ^ 2 * u ≤ 3 / 4 := by nlinarith only [ht_nn, ht_le1, hu.1, hu.2]
    have hden_pos : 0 < 1 - t ^ 2 * u := by linarith
    have hq_ge1 : 1 ≤ (2 - t ^ 2 * u) / (1 - t ^ 2 * u) := by
      rw [le_div_iff₀ hden_pos]; linarith
    have hq_le9 : (2 - t ^ 2 * u) / (1 - t ^ 2 * u) ≤ 3 ^ 2 := by
      rw [div_le_iff₀ hden_pos]; linarith
    have hsq_ge1 : 1 ≤ Real.sqrt ((2 - t ^ 2 * u) / (1 - t ^ 2 * u)) := by
      have h1 := Real.sqrt_le_sqrt hq_ge1
      rwa [Real.sqrt_one] at h1
    have hsq_le3 : Real.sqrt ((2 - t ^ 2 * u) / (1 - t ^ 2 * u)) ≤ 3 := by
      have h1 := Real.sqrt_le_sqrt hq_le9
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h1
    dsimp only [f]
    exact ⟨by nlinarith only [ha₀, hsq_ge1], by nlinarith only [ha₀, hsq_le3]⟩
  have hint_f : IntervalIntegrable f volume (0 : ℝ) 1 :=
    hf_cont.intervalIntegrable_of_Icc (by norm_num)
  have hint_ge : a₀ ≤ ∫ t in (0 : ℝ)..1, f t := by
    have h1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      intervalIntegrable_const hint_f fun t ht => (hf_bds t ht).1
    simpa using h1
  have hint_le : (∫ t in (0 : ℝ)..1, f t) ≤ 3 * a₀ := by
    have h1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hint_f intervalIntegrable_const fun t ht => (hf_bds t ht).2
    simpa using h1
  exact ⟨hint_eq, by linarith [hint_eq, hint_ge, ha₀], by linarith [hint_eq, hint_le]⟩

private lemma eq_on_Icc_of_zero_and_deriv_eq {R : ℝ} (hR : 0 < R) {f g f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R)) (hg_cont : ContinuousOn g (Icc 0 R))
    (hf0 : f 0 = g 0)
    (hf_d : ∀ r ∈ Ioo 0 R, HasDerivAt f (f' r) r)
    (hg_d : ∀ r ∈ Ioo 0 R, HasDerivAt g (f' r) r) :
    ∀ r ∈ Icc 0 R, f r = g r := by
  have hmono1 : MonotoneOn (fun r => f r - g r) (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R) (hf_cont.sub hg_cont)
    · intro r hr
      rw [interior_Icc] at hr
      exact ((hf_d r hr).sub (hg_d r hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hd := (hf_d r hr).sub (hg_d r hr)
      rw [sub_self] at hd
      rw [hd.deriv]
  have hmono2 : MonotoneOn (fun r => g r - f r) (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R) (hg_cont.sub hf_cont)
    · intro r hr
      rw [interior_Icc] at hr
      exact ((hg_d r hr).sub (hf_d r hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hd := (hg_d r hr).sub (hf_d r hr)
      rw [sub_self] at hd
      rw [hd.deriv]
  intro r hr
  have h0_mem : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
  have h1 := hmono1 h0_mem hr hr.1
  have h2 := hmono2 h0_mem hr hr.1
  dsimp only at h1 h2
  linarith

lemma nhekPolarKernel_meridian_eq
    {R_0_sq a₀ L_mer : ℝ} {R_jac s_of_y P : ℝ → ℝ}
    (ha₀_pos : 0 < a₀) (hR0_a0 : R_0_sq = 2 * a₀ ^ 2)
    (hs_cont : ContinuousOn s_of_y (Icc (-1 : ℝ) 1))
    (hs_neg1 : s_of_y (-1) = 0) (hs_pos1 : s_of_y 1 = L_mer)
    (hs_maps_Ioo : MapsTo s_of_y (Ioo (-1 : ℝ) 1) (Ioo 0 L_mer))
    (hR_pos_Ioo : ∀ s ∈ Ioo 0 L_mer, 0 < R_jac s)
    (hs_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt s_of_y (R_0_sq / R_jac (s_of_y y)) y)
    (hP_eq : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y ∧ P y = (R_jac (s_of_y y)) ^ 2 / R_0_sq)
    (hP_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2)) :
    ∀ r ∈ Icc (0 : ℝ) (Real.sqrt (3 / 4)),
      s_of_y (-Real.sqrt (1 - r ^ 2)) = r * nhekPolarKernel a₀ (r ^ 2) ∧
      L_mer - s_of_y (Real.sqrt (1 - r ^ 2)) = r * nhekPolarKernel a₀ (r ^ 2) := by
  let R_max : ℝ := Real.sqrt (3 / 4)
  have hR_pos : 0 < R_max := Real.sqrt_pos.mpr (by norm_num)
  have hR_sq : R_max ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  -- Exact closed-form derivative of s_of_y on (-1, 1)
  have hs_d_nhek : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt s_of_y (a₀ * Real.sqrt ((1 + y ^ 2) / (1 - y ^ 2))) y := by
    intro y hy
    have hy_Icc : y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hy
    have h1_sub_pos : 0 < 1 - y ^ 2 := by nlinarith only [hy.1, hy.2]
    have h1_add_pos : 0 < 1 + y ^ 2 := by positivity
    have hR_pos' : 0 < R_jac (s_of_y y) := hR_pos_Ioo _ (hs_maps_Ioo hy)
    have hR_sq_eq : (R_jac (s_of_y y)) ^ 2 = 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
      have hp1 := (hP_eq y hy).2
      have hp2 := hP_nhek y hy_Icc
      rw [hp2, hR0_a0] at hp1
      have ha2_ne : 2 * a₀ ^ 2 ≠ 0 := by positivity
      field_simp [ha2_ne, h1_add_pos.ne'] at hp1 ⊢
      linarith
    have hR_val : R_jac (s_of_y y) = 2 * a₀ * Real.sqrt ((1 - y ^ 2) / (1 + y ^ 2)) := by
      have h1 := congr_arg Real.sqrt hR_sq_eq
      rw [Real.sqrt_sq hR_pos'.le] at h1
      have hrw : 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) =
          (2 * a₀) ^ 2 * ((1 - y ^ 2) / (1 + y ^ 2)) := by ring
      rw [hrw, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * a₀)] at h1
      exact h1
    have hval_eq : R_0_sq / R_jac (s_of_y y) = a₀ * Real.sqrt ((1 + y ^ 2) / (1 - y ^ 2)) := by
      rw [hR0_a0, hR_val, Real.sqrt_div h1_sub_pos.le, Real.sqrt_div h1_add_pos.le]
      have hsq1 : Real.sqrt (1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_sub_pos).ne'
      have hsq2 : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_add_pos).ne'
      have ha_ne : a₀ ≠ 0 := ha₀_pos.ne'
      field_simp [ha_ne, hsq1, hsq2]
    rw [← hval_eq]
    exact hs_deriv y hy
  let g_int : ℝ → ℝ := fun v =>
    a₀ * Real.sqrt ((2 - min (v ^ 2) (3 / 4)) / (1 - min (v ^ 2) (3 / 4)))
  let F_int : ℝ → ℝ := fun r => ∫ v in (0 : ℝ)..r, g_int v
  have hg_all_cont : Continuous g_int := by
    refine continuous_const.mul (Continuous.sqrt ?_)
    have hmin_c : Continuous (fun v : ℝ => min (v ^ 2) (3 / 4)) :=
      (continuous_id.pow 2).min continuous_const
    refine (continuous_const.sub hmin_c).div (continuous_const.sub hmin_c) ?_
    intro v
    have hle : min (v ^ 2) (3 / 4) ≤ 3 / 4 := min_le_right _ _
    linarith
  have hg_eq : ∀ v ∈ Icc 0 R_max,
      g_int v = a₀ * Real.sqrt ((2 - v ^ 2) / (1 - v ^ 2)) := by
    intro v hv
    have hv_sq : v ^ 2 ≤ 3 / 4 := by
      have h1 : v ^ 2 ≤ R_max ^ 2 := by nlinarith only [hv.1, hv.2]
      rwa [hR_sq] at h1
    dsimp only [g_int]
    rw [min_eq_left hv_sq]
  have hF_d_all : ∀ r : ℝ, HasDerivAt F_int (g_int r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right
      (hg_all_cont.intervalIntegrable 0 r)
      (hg_all_cont.stronglyMeasurableAtFilter volume (𝓝 r))
      hg_all_cont.continuousAt
  have hF_cont : ContinuousOn F_int (Icc 0 R_max) :=
    fun r _ => (hF_d_all r).continuousAt.continuousWithinAt
  have hF_0 : F_int 0 = 0 := intervalIntegral.integral_same
  have hF_d : ∀ r ∈ Ioo 0 R_max, HasDerivAt F_int (g_int r) r :=
    fun r _ => hF_d_all r
  have hF_eq_ker : ∀ r ∈ Icc 0 R_max, F_int r = r * nhekPolarKernel a₀ (r ^ 2) := by
    intro r hr
    by_cases hr0 : r = 0
    · rw [hr0, hF_0, zero_mul]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hr2_mem : r ^ 2 ∈ Icc (0 : ℝ) (3 / 4) := by
        refine ⟨sq_nonneg r, ?_⟩
        have h1 : r ^ 2 ≤ R_max ^ 2 := by nlinarith only [hr.1, hr.2]
        rwa [hR_sq] at h1
      rw [(nhekPolarKernel_eq_unit_integral_and_le ha₀_pos hr2_mem).1]
      have hcongr :
          (∫ t in (0 : ℝ)..1, a₀ * Real.sqrt ((2 - t ^ 2 * r ^ 2) / (1 - t ^ 2 * r ^ 2))) =
          ∫ t in (0 : ℝ)..1, g_int (t * r) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have htr_mem : t * r ∈ Icc 0 R_max :=
          ⟨mul_nonneg ht.1 hr.1, by nlinarith only [ht.1, ht.2, hr.1, hr.2]⟩
        rw [hg_eq (t * r) htr_mem]
        have htr : (t * r) ^ 2 = t ^ 2 * r ^ 2 := by ring
        rw [htr]
      rw [hcongr, intervalIntegral.integral_comp_mul_right g_int hr_pos.ne',
          smul_eq_mul, zero_mul, one_mul, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
  -- Check y_p(r) = √(1 - r²) ∈ [0, 1] and y_m(r) = -√(1 - r²) ∈ [-1, 0]
  have hyp_maps_Icc : ∀ r ∈ Icc 0 R_max, Real.sqrt (1 - r ^ 2) ∈ Icc (-1 : ℝ) 1 := by
    intro r hr
    have hr2 : r ^ 2 ≤ 3 / 4 := by
      have h1 : r ^ 2 ≤ R_max ^ 2 := by nlinarith only [hr.1, hr.2]
      rwa [hR_sq] at h1
    have hle1 : Real.sqrt (1 - r ^ 2) ≤ 1 := by
      have h1 := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg r] : 1 - r ^ 2 ≤ 1)
      rwa [Real.sqrt_one] at h1
    exact ⟨by linarith [Real.sqrt_nonneg (1 - r ^ 2)], hle1⟩
  have hym_maps_Icc : ∀ r ∈ Icc 0 R_max, -Real.sqrt (1 - r ^ 2) ∈ Icc (-1 : ℝ) 1 := by
    intro r hr
    have h := hyp_maps_Icc r hr
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hyp_maps_Ioo : ∀ r ∈ Ioo 0 R_max, Real.sqrt (1 - r ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
    intro r hr
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
    have hr2_le : r ^ 2 < 3 / 4 := by
      have h1 : r ^ 2 < R_max ^ 2 := by nlinarith only [hr.1, hr.2]
      rwa [hR_sq] at h1
    have hpos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hlt1 : Real.sqrt (1 - r ^ 2) < 1 := by
      have h1 : Real.sqrt (1 - r ^ 2) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      rwa [Real.sqrt_one] at h1
    exact ⟨by linarith, hlt1⟩
  have hym_maps_Ioo : ∀ r ∈ Ioo 0 R_max, -Real.sqrt (1 - r ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
    intro r hr
    have h := hyp_maps_Ioo r hr
    have hpos : 0 < Real.sqrt (1 - r ^ 2) := by
      have hr2_lt : r ^ 2 < 3 / 4 := by
        have h1 : r ^ 2 < R_max ^ 2 := by nlinarith only [hr.1, hr.2]
        rwa [hR_sq] at h1
      exact Real.sqrt_pos.mpr (by linarith)
    exact ⟨by linarith [h.2], by linarith [hpos]⟩
  have hd_sqrt : ∀ r ∈ Ioo 0 R_max,
      HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (-r / Real.sqrt (1 - r ^ 2)) r := by
    intro r hr
    have hr2_lt : r ^ 2 < 3 / 4 := by
      have h1 : r ^ 2 < R_max ^ 2 := by nlinarith only [hr.1, hr.2]
      rwa [hR_sq] at h1
    have h1_pos : 0 < 1 - r ^ 2 := by linarith
    have hpoly : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * r) r := by
      have h1 := (hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_id r).fun_pow 2)
      have hval : (0 : ℝ) - (2 : ℕ) * id r ^ (2 - 1) * 1 = -2 * r := by dsimp; ring
      rwa [hval] at h1
    have h1 := hpoly.sqrt h1_pos.ne'
    have hval : (-2 * r) / (2 * Real.sqrt (1 - r ^ 2)) = -r / Real.sqrt (1 - r ^ 2) := by ring
    rwa [hval] at h1
  let s_m : ℝ → ℝ := fun r => s_of_y (-Real.sqrt (1 - r ^ 2))
  let s_p : ℝ → ℝ := fun r => L_mer - s_of_y (Real.sqrt (1 - r ^ 2))
  have hsm_cont : ContinuousOn s_m (Icc 0 R_max) :=
    hs_cont.comp ((Continuous.sqrt (continuous_const.sub (continuous_id.pow 2))).neg.continuousOn)
      hym_maps_Icc
  have hsp_cont : ContinuousOn s_p (Icc 0 R_max) :=
    continuousOn_const.sub (hs_cont.comp
      (Continuous.sqrt (continuous_const.sub (continuous_id.pow 2))).continuousOn hyp_maps_Icc)
  have hsm_0 : s_m 0 = F_int 0 := by
    dsimp only [s_m]; rw [sq, mul_zero, sub_zero, Real.sqrt_one, hs_neg1, hF_0]
  have hsp_0 : s_p 0 = F_int 0 := by
    dsimp only [s_p]; rw [sq, mul_zero, sub_zero, Real.sqrt_one, hs_pos1, sub_self, hF_0]
  have hsm_d : ∀ r ∈ Ioo 0 R_max, HasDerivAt s_m (g_int r) r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hr2_lt : r ^ 2 < 3 / 4 := by
      have h1 : r ^ 2 < R_max ^ 2 := by nlinarith only [hr.1, hr.2]
      rwa [hR_sq] at h1
    have h1_pos : 0 < 1 - r ^ 2 := by linarith
    have hsq_sq : (Real.sqrt (1 - r ^ 2)) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1_pos.le
    have h1 := (hs_d_nhek _ (hym_maps_Ioo r hr)).comp r (hd_sqrt r hr).fun_neg
    have hval : a₀ * Real.sqrt ((1 + (-Real.sqrt (1 - r ^ 2)) ^ 2) /
          (1 - (-Real.sqrt (1 - r ^ 2)) ^ 2)) * -(-r / Real.sqrt (1 - r ^ 2)) = g_int r := by
      rw [hg_eq r (Ioo_subset_Icc_self hr), neg_sq, hsq_sq]
      have hnum : 1 + (1 - r ^ 2) = 2 - r ^ 2 := by ring
      have hden : 1 - (1 - r ^ 2) = r ^ 2 := by ring
      rw [hnum, hden, Real.sqrt_div (by linarith : 0 ≤ 2 - r ^ 2), Real.sqrt_sq hr_pos.le,
          Real.sqrt_div (by linarith : 0 ≤ 2 - r ^ 2)]
      have hsq_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
      field_simp [hr_pos.ne', hsq_ne]
    rwa [hval] at h1
  have hsp_d : ∀ r ∈ Ioo 0 R_max, HasDerivAt s_p (g_int r) r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hr2_lt : r ^ 2 < 3 / 4 := by
      have h1 : r ^ 2 < R_max ^ 2 := by nlinarith only [hr.1, hr.2]
      rwa [hR_sq] at h1
    have h1_pos : 0 < 1 - r ^ 2 := by linarith
    have hsq_sq : (Real.sqrt (1 - r ^ 2)) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1_pos.le
    have h1 := (hasDerivAt_const r L_mer).fun_sub
      ((hs_d_nhek _ (hyp_maps_Ioo r hr)).comp r (hd_sqrt r hr))
    have hval : 0 - a₀ * Real.sqrt ((1 + (Real.sqrt (1 - r ^ 2)) ^ 2) /
          (1 - (Real.sqrt (1 - r ^ 2)) ^ 2)) * (-r / Real.sqrt (1 - r ^ 2)) = g_int r := by
      rw [hg_eq r (Ioo_subset_Icc_self hr), hsq_sq]
      have hnum : 1 + (1 - r ^ 2) = 2 - r ^ 2 := by ring
      have hden : 1 - (1 - r ^ 2) = r ^ 2 := by ring
      rw [hnum, hden, Real.sqrt_div (by linarith : 0 ≤ 2 - r ^ 2), Real.sqrt_sq hr_pos.le,
          Real.sqrt_div (by linarith : 0 ≤ 2 - r ^ 2)]
      have hsq_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
      field_simp [hr_pos.ne', hsq_ne]; ring
    rwa [hval] at h1
  have h1 := eq_on_Icc_of_zero_and_deriv_eq hR_pos hsm_cont hF_cont hsm_0 hsm_d hF_d
  have h2 := eq_on_Icc_of_zero_and_deriv_eq hR_pos hsp_cont hF_cont hsp_0 hsp_d hF_d
  intro r hr
  exact ⟨(h1 r hr).trans (hF_eq_ker r hr), (h2 r hr).trans (hF_eq_ker r hr)⟩

/-! ### 2. Global Pole-Free `C^∞` NHEK `S²` Map `nhekSphereMap3` on `shellO_S2` -/

/-- Azimuthal angle `φ ∈ [-π/2, 3π/2]` of `(x, y) ∈ ℝ²` satisfying
`(√(x² + y²) cos φ, √(x² + y²) sin φ) = (x, y)` everywhere on `ℝ²`. -/
def azimuthalAngle2 (x y : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y / x)
  else if x < 0 then Real.pi + Real.arctan (y / x)
  else if 0 < y then Real.pi / 2
  else if y < 0 then -(Real.pi / 2)
  else 0

private lemma vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma azimuthalAngle2_cos_sin (x y : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.cos (azimuthalAngle2 x y) = x ∧
    Real.sqrt (x ^ 2 + y ^ 2) * Real.sin (azimuthalAngle2 x y) = y := by
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  change r * Real.cos (azimuthalAngle2 x y) = x ∧
    r * Real.sin (azimuthalAngle2 x y) = y
  unfold azimuthalAngle2
  by_cases hx_pos : 0 < x
  · rw [ite_eq_left hx_pos, Real.cos_arctan, Real.sin_arctan]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hsq_eq : Real.sqrt (1 + (y / x) ^ 2) = r / x := by
      have hrw : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by
        field_simp [hx_pos.ne']
      rw [hrw, Real.sqrt_div (by positivity), Real.sqrt_sq hx_pos.le]
    rw [hsq_eq]
    exact ⟨by field_simp [hx_pos.ne', hr_pos.ne'], by field_simp [hx_pos.ne', hr_pos.ne']⟩
  · rw [ite_eq_right hx_pos]
    by_cases hx_neg : x < 0
    · rw [ite_eq_left hx_neg]
      have hcos_pi : Real.cos (Real.pi + Real.arctan (y / x)) = -Real.cos (Real.arctan (y / x)) := by
        rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
      have hsin_pi : Real.sin (Real.pi + Real.arctan (y / x)) = -Real.sin (Real.arctan (y / x)) := by
        rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
      rw [hcos_pi, hsin_pi, Real.cos_arctan, Real.sin_arctan]
      have hmx_pos : 0 < -x := neg_pos.mpr hx_neg
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith only [hmx_pos, sq_nonneg y])
      have hsq_eq : Real.sqrt (1 + (y / x) ^ 2) = r / (-x) := by
        have hrw : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / (-x) ^ 2 := by
          field_simp [hx_neg.ne]
        rw [hrw, Real.sqrt_div (by positivity), Real.sqrt_sq hmx_pos.le]
      rw [hsq_eq]
      exact ⟨by field_simp [hx_neg.ne, hmx_pos.ne', hr_pos.ne'],
             by field_simp [hx_neg.ne, hmx_pos.ne', hr_pos.ne']⟩
    · rw [ite_eq_right hx_neg]
      have hx0 : x = 0 := le_antisymm (not_lt.mp hx_pos) (not_lt.mp hx_neg)
      by_cases hy_pos : 0 < y
      · rw [ite_eq_left hy_pos]
        dsimp only [r]
        rw [hx0, zero_pow (by norm_num), zero_add, Real.sqrt_sq hy_pos.le,
            Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hy_pos]
        by_cases hy_neg : y < 0
        · rw [ite_eq_left hy_neg]
          have hmy_pos : 0 < -y := neg_pos.mpr hy_neg
          have hr_eq : r = -y := by
            dsimp only [r]
            have h1 : x ^ 2 + y ^ 2 = (-y) ^ 2 := by rw [hx0]; ring
            rw [h1, Real.sqrt_sq hmy_pos.le]
          rw [hr_eq, hx0, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
          exact ⟨by ring, by ring⟩
        · rw [ite_eq_right hy_neg]
          have hy0 : y = 0 := le_antisymm (not_lt.mp hy_pos) (not_lt.mp hy_neg)
          dsimp only [r]
          rw [hx0, hy0]; simp

private lemma cos_sin_eq_exists_int_two_pi {φ₁ φ₂ : ℝ}
    (hcos : Real.cos φ₁ = Real.cos φ₂) (hsin : Real.sin φ₁ = Real.sin φ₂) :
    ∃ k : ℤ, φ₁ = φ₂ + (k : ℝ) * (2 * Real.pi) := by
  have hcos_diff : Real.cos (φ₁ - φ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    have hcs := Real.cos_sq_add_sin_sq φ₂
    nlinarith only [hcs]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let θ := φ₁ - φ₂
  let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  let δ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hk_le : (k : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hk_lt : (θ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hδ_ge : -Real.pi ≤ δ := by
    have hm := (le_div_iff₀ h2pi_pos).mp hk_le
    dsimp only [δ]; linarith
  have hδ_lt : δ < Real.pi := by
    have hm := (div_lt_iff₀ h2pi_pos).mp hk_lt
    dsimp only [δ]; linarith
  have hcos_δ : Real.cos δ = 1 := by
    have heq : δ = θ - (k : ℝ) * (2 * Real.pi) := rfl
    rw [heq, Real.cos_sub_int_mul_two_pi]
    exact hcos_diff
  have hsin_half_sq : Real.sin (δ / 2) ^ 2 = 0 := by
    have h2 : Real.cos δ = 2 * Real.cos (δ / 2) ^ 2 - 1 := by
      have hrw : δ = 2 * (δ / 2) := by ring
      conv_lhs => rw [hrw]
      exact Real.cos_two_mul (δ / 2)
    have hcs := Real.cos_sq_add_sin_sq (δ / 2)
    nlinarith only [hcos_δ, h2, hcs]
  have hsin_half : Real.sin (δ / 2) = 0 := sq_eq_zero_iff.mp hsin_half_sq
  have hδ0 : δ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hp1 : 0 < -(δ / 2) := by linarith
      have hp2 : -(δ / 2) < Real.pi := by linarith [Real.pi_pos]
      have hs := Real.sin_pos_of_pos_of_lt_pi hp1 hp2
      rw [Real.sin_neg, hsin_half, neg_zero] at hs
      exact lt_irrefl 0 hs
    · have hp1 : 0 < δ / 2 := by linarith
      have hp2 : δ / 2 < Real.pi := by linarith [Real.pi_pos]
      have hs := Real.sin_pos_of_pos_of_lt_pi hp1 hp2
      rw [hsin_half] at hs
      exact lt_irrefl 0 hs
  refine ⟨k, ?_⟩
  dsimp only [δ, θ] at hδ0
  linarith

/-- Global pole-free `C^∞` NHEK `S²` map `σ_S2 : Vec3 → Vec3` on `shellO_S2`, intertwining
standard `z`-axis rotations `rotZ3 θ` with the intrinsic section `SO(2)` isometry flow
`Φ_tilde θ` and sending `sphereChart2 y φ` to `Φ_tilde φ (m (s_of_y y))`. -/
def nhekSphereMap3 (Φ_tilde : ℝ → Vec3 → Vec3) (m : ℝ → Vec3) (s_of_y : ℝ → ℝ)
    (p_minus p_plus : Vec3) (x : Vec3) : Vec3 :=
  let q := radProjS2 x
  if q 0 = 0 ∧ q 1 = 0 then
    if 0 ≤ q 2 then p_plus else p_minus
  else
    Φ_tilde (azimuthalAngle2 (q 0) (q 1)) (m (s_of_y (q 2)))

private lemma phi_tilde_int_two_pi {Φ_tilde : ℝ → Vec3 → Vec3}
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q) :
    ∀ (k : ℤ) (θ : ℝ), ∀ q ∈ shellO_S2,
      Φ_tilde (θ + (k : ℝ) * (2 * Real.pi)) q = Φ_tilde θ q := by
  intro k
  refine Int.induction_on k ?_ ?_ ?_
  · intro θ q _; simp
  · intro i ih θ q hq
    push_cast at ih ⊢
    have hrw : θ + ((i : ℝ) + 1) * (2 * Real.pi) =
        (θ + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [hrw, hΦ_add_2pi _ q hq, ih θ q hq]
  · intro i ih θ q hq
    push_cast at ih ⊢
    have hrw : (θ + (-(i : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
        θ + (-(i : ℝ)) * (2 * Real.pi) := by ring
    rw [← hΦ_add_2pi _ q hq, hrw, ih θ q hq]

private lemma unitSphere2_coords_sq_sum {q : Vec3} (hq : q ∈ unitSphere2) :
    (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
  have h1 : ‖q‖ ^ 2 = 1 := by
    have hq1 : ‖q‖ = 1 := hq
    rw [hq1]; norm_num
  rw [PiLp.norm_sq_eq_of_L2] at h1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
  exact h1

private lemma unitSphere2_eq_sphereChart2 {q : Vec3} (hq : q ∈ unitSphere2) :
    q 2 ∈ Icc (-1 : ℝ) 1 ∧
    q = sphereChart2 (q 2) (azimuthalAngle2 (q 0) (q 1)) := by
  have hsum := unitSphere2_coords_sq_sum hq
  have hy_sq : (q 2) ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (q 0), sq_nonneg (q 1), hsum]
  have hy_mem : q 2 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith only [hy_sq], by nlinarith only [hy_sq]⟩
  have hr_eq : Real.sqrt (1 - (q 2) ^ 2) = Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) := by
    congr 1; linarith
  have hcs := azimuthalAngle2_cos_sin (q 0) (q 1)
  refine ⟨hy_mem, vec3_ext ?_ ?_ ?_⟩
  · dsimp only [sphereChart2]; rw [mkVec3_zero, hr_eq, hcs.1]
  · dsimp only [sphereChart2]; rw [mkVec3_one, hr_eq, hcs.2]
  · dsimp only [sphereChart2]; rw [mkVec3_two]

lemma nhekSphereMap3_sphereChart2
    {Φ_tilde : ℝ → Vec3 → Vec3} {m : ℝ → Vec3} {s_of_y : ℝ → ℝ}
    {p_minus p_plus : Vec3} {L_mer : ℝ}
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_poles : ∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus)
    (hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2)
    (hm_0 : m 0 = p_minus) (hm_L : m L_mer = p_plus)
    (hs_neg1 : s_of_y (-1) = 0) (hs_pos1 : s_of_y 1 = L_mer) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus (sphereChart2 y φ) =
        Φ_tilde φ (m (s_of_y y)) := by
  intro y hy φ
  have hq_S2 : sphereChart2 y φ ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy φ
  unfold nhekSphereMap3
  rw [radProjS2_eq_self hq_S2]
  by_cases hy_eq1 : y = 1
  · subst hy_eq1
    have h00 : (sphereChart2 1 φ) 0 = 0 ∧ (sphereChart2 1 φ) 1 = 0 := by
      simp [sphereChart2]
    have h2 : (0 : ℝ) ≤ (sphereChart2 1 φ) 2 := by simp [sphereChart2]
    rw [ite_eq_left h00, ite_eq_left h2, hs_pos1, hm_L, (hΦ_poles φ).2]
  · by_cases hy_eqm1 : y = -1
    · subst hy_eqm1
      have h00 : (sphereChart2 (-1) φ) 0 = 0 ∧ (sphereChart2 (-1) φ) 1 = 0 := by
        simp [sphereChart2]
      have h2 : ¬ ((0 : ℝ) ≤ (sphereChart2 (-1) φ) 2) := by
        simp [sphereChart2]
      rw [ite_eq_left h00, ite_eq_right h2, hs_neg1, hm_0, (hΦ_poles φ).1]
    · have hy_Ioo : y ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hy.1 (Ne.symm hy_eqm1), lt_of_le_of_ne hy.2 hy_eq1⟩
      have h1_pos : 0 < 1 - y ^ 2 := by nlinarith only [hy_Ioo.1, hy_Ioo.2]
      let r := Real.sqrt (1 - y ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr h1_pos
      have hnot00 : ¬ ((sphereChart2 y φ) 0 = 0 ∧ (sphereChart2 y φ) 1 = 0) := by
        rintro ⟨hc0, hs0⟩
        dsimp only [sphereChart2] at hc0 hs0
        rw [mkVec3_zero] at hc0
        rw [mkVec3_one] at hs0
        change r * Real.cos φ = 0 at hc0
        change r * Real.sin φ = 0 at hs0
        have hcs := Real.cos_sq_add_sin_sq φ
        have hmul0 : r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) = 0 := by
          nlinarith only [hc0, hs0]
        rw [hcs, mul_one] at hmul0
        nlinarith only [hr_pos, hmul0]
      rw [ite_eq_right hnot00]
      let φ₀ := azimuthalAngle2 ((sphereChart2 y φ) 0) ((sphereChart2 y φ) 1)
      have hcs₀ := azimuthalAngle2_cos_sin ((sphereChart2 y φ) 0) ((sphereChart2 y φ) 1)
      have hr_xy : Real.sqrt (((sphereChart2 y φ) 0) ^ 2 + ((sphereChart2 y φ) 1) ^ 2) = r := by
        have hsum := unitSphere2_coords_sq_sum hq_S2
        have hq2 : (sphereChart2 y φ) 2 = y := by simp [sphereChart2]
        rw [hq2] at hsum
        dsimp only [r]
        congr 1; linarith
      rw [hr_xy] at hcs₀
      have hc_eq : Real.cos φ₀ = Real.cos φ := by
        have h1 : r * Real.cos φ₀ = r * Real.cos φ := by
          rw [hcs₀.1]; dsimp only [sphereChart2]; rw [mkVec3_zero]
        exact mul_left_cancel₀ hr_pos.ne' h1
      have hs_eq : Real.sin φ₀ = Real.sin φ := by
        have h1 : r * Real.sin φ₀ = r * Real.sin φ := by
          rw [hcs₀.2]; dsimp only [sphereChart2]; rw [mkVec3_one]
        exact mul_left_cancel₀ hr_pos.ne' h1
      rcases cos_sin_eq_exists_int_two_pi hc_eq hs_eq with ⟨k, hk⟩
      have hq2 : (sphereChart2 y φ) 2 = y := by simp [sphereChart2]
      change Φ_tilde φ₀ (m (s_of_y ((sphereChart2 y φ) 2))) = Φ_tilde φ (m (s_of_y y))
      rw [hq2, hk]
      exact phi_tilde_int_two_pi hΦ_add_2pi k φ (m (s_of_y y))
        (unitSphere2_subset_shellO_S2 (hm_S2 _))

private lemma shellO_S2_ne_zero {x : Vec3} (hx : x ∈ shellO_S2) : x ≠ 0 := by
  intro h0
  have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1
  rw [h0, norm_zero] at h1
  norm_num at h1

lemma nhekSphereMap3_algebraic_properties
    {Φ_tilde : ℝ → Vec3 → Vec3} {m : ℝ → Vec3} {s_of_y y_of_s : ℝ → ℝ}
    {p_minus p_plus : Vec3} {L_mer : ℝ}
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q))
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_poles : ∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus)
    (hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2)
    (hm_0 : m 0 = p_minus) (hm_L : m L_mer = p_plus)
    (hs_neg1 : s_of_y (-1) = 0) (hs_pos1 : s_of_y 1 = L_mer)
    (hy_0 : y_of_s 0 = -1) (hy_L : y_of_s L_mer = 1)
    (hy_strict : StrictMonoOn y_of_s (Icc 0 L_mer))
    (hs_left_inv : ∀ s ∈ Icc 0 L_mer, s_of_y (y_of_s s) = s)
    (hsurj_S2 : ∀ q ∈ unitSphere2,
      ∃ s ∈ Icc 0 L_mer, ∃ θ ∈ Icc 0 (2 * Real.pi), Φ_tilde θ (m s) = q) :
    let σ_S2 := nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus
    (∀ x ∈ shellO_S2, σ_S2 x ∈ unitSphere2) ∧
    (∀ x ∈ shellO_S2, σ_S2 (radProjS2 x) = σ_S2 x) ∧
    (∀ θ : ℝ, ∀ x ∈ shellO_S2, σ_S2 (rotZ3 θ x) = Φ_tilde θ (σ_S2 x)) ∧
    SurjOn σ_S2 unitSphere2 unitSphere2 := by
  let σ_S2 := nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus
  change (∀ x ∈ shellO_S2, σ_S2 x ∈ unitSphere2) ∧
    (∀ x ∈ shellO_S2, σ_S2 (radProjS2 x) = σ_S2 x) ∧
    (∀ θ : ℝ, ∀ x ∈ shellO_S2, σ_S2 (rotZ3 θ x) = Φ_tilde θ (σ_S2 x)) ∧
    SurjOn σ_S2 unitSphere2 unitSphere2
  have hchart : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      σ_S2 (sphereChart2 y φ) = Φ_tilde φ (m (s_of_y y)) :=
    nhekSphereMap3_sphereChart2 hΦ_add_2pi hΦ_poles hm_S2 hm_0 hm_L hs_neg1 hs_pos1
  have hrad_eq : ∀ x ∈ shellO_S2, σ_S2 (radProjS2 x) = σ_S2 x := by
    intro x hx
    have hq_S2 : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx)
    unfold σ_S2 nhekSphereMap3
    rw [radProjS2_eq_self hq_S2]
  have hval_q : ∀ q ∈ unitSphere2,
      σ_S2 q = Φ_tilde (azimuthalAngle2 (q 0) (q 1)) (m (s_of_y (q 2))) := by
    intro q hq
    rcases unitSphere2_eq_sphereChart2 hq with ⟨hy_mem, hq_eq⟩
    conv_lhs => rw [hq_eq]
    exact hchart (q 2) hy_mem (azimuthalAngle2 (q 0) (q 1))
  refine ⟨?_, hrad_eq, ?_, ?_⟩
  · intro x hx
    have hq_S2 : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx)
    rw [← hrad_eq x hx, hval_q _ hq_S2]
    exact hΦ_S2 _ (hm_S2 _)
  · intro θ x hx
    have hx_ne : x ≠ 0 := shellO_S2_ne_zero hx
    let q := radProjS2 x
    have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hx_ne
    have hrot_sh : rotZ3 θ x ∈ shellO_S2 := by
      have hnorm : ‖rotZ3 θ x‖ = ‖x‖ := by
        have hsq : ‖rotZ3 θ x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotZ3,
            mkVec3_zero, mkVec3_one, mkVec3_two]
          have hcs := Real.cos_sq_add_sin_sq θ
          calc (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
                (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 + (x 2) ^ 2
              = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) + (x 2) ^ 2 := by ring
            _ = 1 * ((x 0) ^ 2 + (x 1) ^ 2) + (x 2) ^ 2 := by rw [hcs]
            _ = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by ring
        nlinarith only [norm_nonneg (rotZ3 θ x), norm_nonneg x, hsq]
      exact ⟨by rw [hnorm]; exact hx.1, by rw [hnorm]; exact hx.2⟩
    rw [← hrad_eq (rotZ3 θ x) hrot_sh, radProjS2_rotZ3 θ x, ← hrad_eq x hx]
    rcases unitSphere2_eq_sphereChart2 hq_S2 with ⟨hy_mem, hq_eq⟩
    let φ := azimuthalAngle2 (q 0) (q 1)
    change σ_S2 (rotZ3 θ q) = Φ_tilde θ (σ_S2 q)
    conv_lhs => rw [hq_eq]
    rw [rotZ3_sphereChart2, hchart (q 2) hy_mem (φ + θ), add_comm φ θ,
        hΦ_add θ φ _ (unitSphere2_subset_shellO_S2 (hm_S2 _))]
    conv_rhs => rw [hq_eq]
    rw [hchart (q 2) hy_mem φ]
  · intro p hp
    rcases hsurj_S2 p hp with ⟨s, hs, θ, _, hEq⟩
    have hy_mem : y_of_s s ∈ Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [← hy_0]
        rcases eq_or_lt_of_le hs.1 with rfl | hpos
        · exact le_rfl
        · exact (hy_strict ⟨le_rfl, le_trans hs.1 hs.2⟩ hs hpos).le
      · rw [← hy_L]
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact le_rfl
        · exact (hy_strict hs ⟨le_trans hs.1 hs.2, le_rfl⟩ hlt).le
    refine ⟨sphereChart2 (y_of_s s) θ, sphereChart2_mem_unitSphere2 hy_mem θ, ?_⟩
    rw [hchart (y_of_s s) hy_mem θ, hs_left_inv s hs, hEq]

lemma contDiffOn_nhekSphereMap3
    {Φ_tilde : ℝ → Vec3 → Vec3} {m : ℝ → Vec3} {R_jac s_of_y P : ℝ → ℝ}
    {p_minus p_plus : Vec3} {E_minus E_plus : ℝ × ℝ → Vec3}
    {R_0_sq a₀ L_mer : ℝ}
    (ha₀_pos : 0 < a₀) (hR0_a0 : R_0_sq = 2 * a₀ ^ 2)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde) ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_poles : ∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus)
    (hm_sm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2)
    (hm_0 : m 0 = p_minus) (hm_L : m L_mer = p_plus)
    (hR_pos_Ioo : ∀ s ∈ Ioo 0 L_mer, 0 < R_jac s)
    (hs_cont : ContinuousOn s_of_y (Icc (-1 : ℝ) 1))
    (hs_sm : ContDiffOn ℝ (⊤ : ℕ∞) s_of_y (Ioo (-1 : ℝ) 1))
    (hs_neg1 : s_of_y (-1) = 0) (hs_pos1 : s_of_y 1 = L_mer)
    (hs_maps_Ioo : MapsTo s_of_y (Ioo (-1 : ℝ) 1) (Ioo 0 L_mer))
    (hs_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt s_of_y (R_0_sq / R_jac (s_of_y y)) y)
    (hP_eq : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < P y ∧ P y = (R_jac (s_of_y y)) ^ 2 / R_0_sq)
    (hP_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2))
    (hEm_sm : ContDiffOn ℝ (⊤ : ℕ∞) E_minus {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15})
    (hEp_sm : ContDiffOn ℝ (⊤ : ℕ∞) E_plus {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15})
    (hE_polar : ∀ ρ θ : ℝ, ρ ^ 2 < 15 →
      E_minus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m ρ) ∧
      E_plus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m (L_mer - ρ))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) shellO_S2 := by
  let σ_S2 := nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus
  have hchart := nhekSphereMap3_sphereChart2 hΦ_add_2pi hΦ_poles hm_S2 hm_0 hm_L hs_neg1 hs_pos1
  have hOpen_sh : IsOpen shellO_S2 := isOpen_shellO_S2
  have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞) radProjS2 shellO_S2 :=
    contDiffOn_radProjS2 fun _ hx => shellO_S2_ne_zero hx
  have hcoord_sm : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => radProjS2 x i) shellO_S2 :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hrad_sm
  have hker_mer := nhekPolarKernel_meridian_eq ha₀_pos hR0_a0 hs_cont hs_neg1 hs_pos1
    hs_maps_Ioo hR_pos_Ioo hs_deriv hP_eq hP_nhek
  -- Helper: equatorial chart smoothness on any open U_eq ⊆ shellO_S2 where |(radProjS2 x) 2| < 1
  have heq_chart_sm : ∀ {U_eq : Set Vec3} {φ_fn : Vec3 → ℝ},
      IsOpen U_eq → U_eq ⊆ shellO_S2 →
      ContDiffOn ℝ (⊤ : ℕ∞) φ_fn U_eq →
      (∀ x ∈ U_eq, (radProjS2 x) 2 ∈ Ioo (-1 : ℝ) 1) →
      (∀ x ∈ U_eq, radProjS2 x = sphereChart2 ((radProjS2 x) 2) (φ_fn x)) →
      ∀ x₀ ∈ U_eq, ContDiffAt ℝ (⊤ : ℕ∞) σ_S2 x₀ := by
    intro U_eq φ_fn hOpenU hU_sub hφ_sm hy_Ioo hsph x₀ hx₀
    let F_eq : Vec3 → Vec3 := fun x => Φ_tilde (φ_fn x) (m (s_of_y ((radProjS2 x) 2)))
    have hs_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => s_of_y ((radProjS2 x) 2)) U_eq :=
      hs_sm.comp ((hcoord_sm 2).mono hU_sub) hy_Ioo
    have hm_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => m (s_of_y ((radProjS2 x) 2))) U_eq :=
      hm_sm.comp_contDiffOn hs_comp
    have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_eq U_eq :=
      hΦ_sm.comp (hφ_sm.prodMk hm_comp) fun x _ =>
        ⟨trivial, unitSphere2_subset_shellO_S2 (hm_S2 _)⟩
    have hev : σ_S2 =ᶠ[𝓝 x₀] F_eq := by
      filter_upwards [hOpenU.mem_nhds hx₀] with x hx
      have hq_S2 : radProjS2 x ∈ unitSphere2 :=
        radProjS2_mem_unitSphere2 (shellO_S2_ne_zero (hU_sub hx))
      have hrad_x : σ_S2 x = σ_S2 (radProjS2 x) := by
        unfold σ_S2 nhekSphereMap3; rw [radProjS2_eq_self hq_S2]
      rw [hrad_x]
      conv_lhs => rw [hsph x hx]
      exact hchart _ (Ioo_subset_Icc_self (hy_Ioo x hx)) (φ_fn x)
    exact (hF_sm.contDiffAt (hOpenU.mem_nhds hx₀)).congr_of_eventuallyEq hev
  intro x₀ hx₀
  let q₀ := radProjS2 x₀
  have hq₀_S2 : q₀ ∈ unitSphere2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx₀)
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hpx : 0 < q₀ 0
  · let U_eq := {x ∈ shellO_S2 | 0 < (radProjS2 x) 0}
    have hOpenU : IsOpen U_eq :=
      hrad_sm.continuousOn.isOpen_inter_preimage hOpen_sh
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
    refine heq_chart_sm hOpenU (fun _ hx => hx.1)
      (((hcoord_sm 1).mono fun _ hx => hx.1).div
        ((hcoord_sm 0).mono fun _ hx => hx.1) fun _ hx => hx.2.ne').arctan
      (fun x hx => ?_) (fun x hx => ?_) x₀ ⟨hx₀, hpx⟩
    · have hsum := unitSphere2_coords_sq_sum (radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1))
      have hpos : 0 < (radProjS2 x 0) ^ 2 := sq_pos_of_pos hx.2
      have hlt : (radProjS2 x 2) ^ 2 < 1 := by
        nlinarith only [hsum, hpos, sq_nonneg (radProjS2 x 1)]
      exact ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
    · have hq_S2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1)
      rcases unitSphere2_eq_sphereChart2 hq_S2 with ⟨_, hq_eq⟩
      have haz : azimuthalAngle2 (radProjS2 x 0) (radProjS2 x 1) =
          Real.arctan (radProjS2 x 1 / radProjS2 x 0) := by
        unfold azimuthalAngle2; rw [ite_eq_left hx.2]
      rwa [haz] at hq_eq
  · by_cases hnx : q₀ 0 < 0
    · let U_eq := {x ∈ shellO_S2 | (radProjS2 x) 0 < 0}
      have hOpenU : IsOpen U_eq :=
        hrad_sm.continuousOn.isOpen_inter_preimage hOpen_sh
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const)
      refine heq_chart_sm hOpenU (fun _ hx => hx.1)
        ((contDiffOn_const (c := Real.pi)).add ((((hcoord_sm 1).mono fun _ hx => hx.1).div
          ((hcoord_sm 0).mono fun _ hx => hx.1) fun _ hx => hx.2.ne).arctan))
        (fun x hx => ?_) (fun x hx => ?_) x₀ ⟨hx₀, hnx⟩
      · have hsum := unitSphere2_coords_sq_sum (radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1))
        have hpos : 0 < (radProjS2 x 0) ^ 2 := sq_pos_of_neg hx.2
        have hlt : (radProjS2 x 2) ^ 2 < 1 := by
          nlinarith only [hsum, hpos, sq_nonneg (radProjS2 x 1)]
        exact ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
      · have hq_S2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1)
        rcases unitSphere2_eq_sphereChart2 hq_S2 with ⟨_, hq_eq⟩
        have haz : azimuthalAngle2 (radProjS2 x 0) (radProjS2 x 1) =
            Real.pi + Real.arctan (radProjS2 x 1 / radProjS2 x 0) := by
          unfold azimuthalAngle2
          rw [ite_eq_right (not_lt.mpr hx.2.le), ite_eq_left hx.2]
        rwa [haz] at hq_eq
    · by_cases hpy : 0 < q₀ 1
      · let U_eq := {x ∈ shellO_S2 | 0 < (radProjS2 x) 1}
        have hOpenU : IsOpen U_eq :=
          hrad_sm.continuousOn.isOpen_inter_preimage hOpen_sh
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
        refine heq_chart_sm hOpenU (fun _ hx => hx.1)
          ((contDiffOn_const (c := Real.pi / 2)).sub ((((hcoord_sm 0).mono fun _ hx => hx.1).div
            ((hcoord_sm 1).mono fun _ hx => hx.1) fun _ hx => hx.2.ne').arctan))
          (fun x hx => ?_) (fun x hx => ?_) x₀ ⟨hx₀, hpy⟩
        · have hsum := unitSphere2_coords_sq_sum (radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1))
          have hpos : 0 < (radProjS2 x 1) ^ 2 := sq_pos_of_pos hx.2
          have hlt : (radProjS2 x 2) ^ 2 < 1 := by
            nlinarith only [hsum, hpos, sq_nonneg (radProjS2 x 0)]
          exact ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
        · let q := radProjS2 x
          have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1)
          have hsum := unitSphere2_coords_sq_sum hq_S2
          let r := Real.sqrt (1 - (q 2) ^ 2)
          have hr_eq : r = Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) := by
            dsimp only [r]; congr 1; linarith
          have hq1_pos : 0 < q 1 := hx.2
          have hr_pos : 0 < r := by
            rw [hr_eq]; exact Real.sqrt_pos.mpr (by positivity)
          have hsq_den : Real.sqrt (1 + (q 0 / q 1) ^ 2) = r / q 1 := by
            have hrw : 1 + (q 0 / q 1) ^ 2 = ((q 0) ^ 2 + (q 1) ^ 2) / (q 1) ^ 2 := by
              field_simp [hq1_pos.ne']; ring
            rw [hrw, Real.sqrt_div (by positivity), Real.sqrt_sq hq1_pos.le, ← hr_eq]
          let φ := Real.pi / 2 - Real.arctan (q 0 / q 1)
          have hcos_φ : Real.cos φ = q 0 / r := by
            dsimp only [φ]
            rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
                zero_add, Real.sin_arctan, hsq_den]
            field_simp [hq1_pos.ne', hr_pos.ne']
          have hsin_φ : Real.sin φ = q 1 / r := by
            dsimp only [φ]
            rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul,
                sub_zero, Real.cos_arctan, hsq_den]
            field_simp [hq1_pos.ne', hr_pos.ne']
          refine vec3_ext ?_ ?_ ?_
          · dsimp only [sphereChart2]; rw [mkVec3_zero]
            change q 0 = r * Real.cos φ
            rw [hcos_φ]; field_simp [hr_pos.ne']
          · dsimp only [sphereChart2]; rw [mkVec3_one]
            change q 1 = r * Real.sin φ
            rw [hsin_φ]; field_simp [hr_pos.ne']
          · dsimp only [sphereChart2]; rw [mkVec3_two]
      · by_cases hny : q₀ 1 < 0
        · let U_eq := {x ∈ shellO_S2 | (radProjS2 x) 1 < 0}
          have hOpenU : IsOpen U_eq :=
            hrad_sm.continuousOn.isOpen_inter_preimage hOpen_sh
              (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous continuous_const)
          refine heq_chart_sm hOpenU (fun _ hx => hx.1)
            ((contDiffOn_const (c := -(Real.pi / 2))).sub
              ((((hcoord_sm 0).mono fun _ hx => hx.1).div
                ((hcoord_sm 1).mono fun _ hx => hx.1) fun _ hx => hx.2.ne).arctan))
            (fun x hx => ?_) (fun x hx => ?_) x₀ ⟨hx₀, hny⟩
          · have hsum := unitSphere2_coords_sq_sum (radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1))
            have hpos : 0 < (radProjS2 x 1) ^ 2 := sq_pos_of_neg hx.2
            have hlt : (radProjS2 x 2) ^ 2 < 1 := by
              nlinarith only [hsum, hpos, sq_nonneg (radProjS2 x 0)]
            exact ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
          · let q := radProjS2 x
            have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1)
            have hsum := unitSphere2_coords_sq_sum hq_S2
            let r := Real.sqrt (1 - (q 2) ^ 2)
            have hr_eq : r = Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) := by
              dsimp only [r]; congr 1; linarith
            have hq1_neg : q 1 < 0 := hx.2
            have hmq1_pos : 0 < -q 1 := neg_pos.mpr hq1_neg
            have hr_pos : 0 < r := by
              rw [hr_eq]; exact Real.sqrt_pos.mpr (by nlinarith only [hmq1_pos, sq_nonneg (q 0)])
            have hsq_den : Real.sqrt (1 + (q 0 / q 1) ^ 2) = r / (-q 1) := by
              have hrw : 1 + (q 0 / q 1) ^ 2 = ((q 0) ^ 2 + (q 1) ^ 2) / (-q 1) ^ 2 := by
                field_simp [hq1_neg.ne]; ring
              rw [hrw, Real.sqrt_div (by positivity), Real.sqrt_sq hmq1_pos.le, ← hr_eq]
            let φ := -(Real.pi / 2) - Real.arctan (q 0 / q 1)
            have hcos_φ : Real.cos φ = q 0 / r := by
              dsimp only [φ]
              have hrw_φ : -(Real.pi / 2) - Real.arctan (q 0 / q 1) =
                  -(Real.pi / 2 + Real.arctan (q 0 / q 1)) := by ring
              rw [hrw_φ, Real.cos_neg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
                  zero_mul, one_mul, zero_sub, Real.sin_arctan, hsq_den]
              field_simp [hq1_neg.ne, hmq1_pos.ne', hr_pos.ne']
            have hsin_φ : Real.sin φ = q 1 / r := by
              dsimp only [φ]
              have hrw_φ : -(Real.pi / 2) - Real.arctan (q 0 / q 1) =
                  -(Real.pi / 2 + Real.arctan (q 0 / q 1)) := by ring
              rw [hrw_φ, Real.sin_neg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
                  one_mul, zero_mul, add_zero, Real.cos_arctan, hsq_den]
              field_simp [hq1_neg.ne, hmq1_pos.ne', hr_pos.ne']
            refine vec3_ext ?_ ?_ ?_
            · dsimp only [sphereChart2]; rw [mkVec3_zero]
              change q 0 = r * Real.cos φ
              rw [hcos_φ]; field_simp [hr_pos.ne']
            · dsimp only [sphereChart2]; rw [mkVec3_one]
              change q 1 = r * Real.sin φ
              rw [hsin_φ]; field_simp [hr_pos.ne']
            · dsimp only [sphereChart2]; rw [mkVec3_two]
        · -- Polar cap cases: q₀ 0 = 0 ∧ q₀ 1 = 0, so (q₀ 2)² = 1
          have hq₀0 : q₀ 0 = 0 := le_antisymm (not_lt.mp hpx) (not_lt.mp hnx)
          have hq₀1 : q₀ 1 = 0 := le_antisymm (not_lt.mp hpy) (not_lt.mp hny)
          have hsum₀ := unitSphere2_coords_sq_sum hq₀_S2
          rw [hq₀0, hq₀1] at hsum₀
          have hq₀2_ne : q₀ 2 ≠ 0 := by
            intro h0; rw [h0] at hsum₀; norm_num at hsum₀
          let δ_u : ℝ := min (3 / 4) (1 / (1 + a₀ ^ 2))
          have hδ_pos : 0 < δ_u := lt_min (by norm_num) (by positivity)
          have hδ_le34 : δ_u ≤ 3 / 4 := min_le_left _ _
          have hδ_le_a : δ_u ≤ 1 / (1 + a₀ ^ 2) := min_le_right _ _
          let u_fn : Vec3 → ℝ := fun x => (radProjS2 x 0) ^ 2 + (radProjS2 x 1) ^ 2
          have hu_sm : ContDiffOn ℝ (⊤ : ℕ∞) u_fn shellO_S2 :=
            ((hcoord_sm 0).pow 2).add ((hcoord_sm 1).pow 2)
          have hu_x₀ : u_fn x₀ = 0 := by
            dsimp only [u_fn]; change q₀ 0 ^ 2 + q₀ 1 ^ 2 = 0; rw [hq₀0, hq₀1]; ring
          let P_fn : Vec3 → ℝ × ℝ := fun x =>
            (nhekPolarKernel a₀ (u_fn x) * radProjS2 x 0,
             nhekPolarKernel a₀ (u_fn x) * radProjS2 x 1)
          have hker_comp_sm :
              ContDiffOn ℝ (⊤ : ℕ∞) (fun x => nhekPolarKernel a₀ (u_fn x))
                {x ∈ shellO_S2 | u_fn x < δ_u} := by
            refine (contDiffOn_nhekPolarKernel a₀).comp
              (hu_sm.mono fun _ hx => hx.1) fun x hx => ?_
            have hu_nn : 0 ≤ u_fn x := add_nonneg (sq_nonneg _) (sq_nonneg _)
            exact ⟨by linarith, lt_of_lt_of_le hx.2 (by linarith [hδ_le34])⟩
          have hP_sm : ContDiffOn ℝ (⊤ : ℕ∞) P_fn {x ∈ shellO_S2 | u_fn x < δ_u} :=
            (hker_comp_sm.mul ((hcoord_sm 0).mono fun _ hx => hx.1)).prodMk
              (hker_comp_sm.mul ((hcoord_sm 1).mono fun _ hx => hx.1))
          have hP_lt15 : ∀ x ∈ {x ∈ shellO_S2 | u_fn x < δ_u},
              (P_fn x).1 ^ 2 + (P_fn x).2 ^ 2 < 15 := by
            intro x hx
            have hu_nn : 0 ≤ u_fn x := add_nonneg (sq_nonneg _) (sq_nonneg _)
            have hu_mem : u_fn x ∈ Icc (0 : ℝ) (3 / 4) :=
              ⟨hu_nn, le_of_lt (lt_of_lt_of_le hx.2 hδ_le34)⟩
            have hker_bds := nhekPolarKernel_eq_unit_integral_and_le ha₀_pos hu_mem
            have hsq_eq : (P_fn x).1 ^ 2 + (P_fn x).2 ^ 2 =
                (nhekPolarKernel a₀ (u_fn x)) ^ 2 * u_fn x := by
              dsimp only [P_fn, u_fn]; ring
            rw [hsq_eq]
            have hker_sq : (nhekPolarKernel a₀ (u_fn x)) ^ 2 ≤ 9 * a₀ ^ 2 := by
              nlinarith only [hker_bds.2.1, hker_bds.2.2]
            have h1 : (nhekPolarKernel a₀ (u_fn x)) ^ 2 * u_fn x ≤ 9 * a₀ ^ 2 * δ_u := by
              calc (nhekPolarKernel a₀ (u_fn x)) ^ 2 * u_fn x
                  ≤ (9 * a₀ ^ 2) * u_fn x := mul_le_mul_of_nonneg_right hker_sq hu_nn
                _ ≤ (9 * a₀ ^ 2) * δ_u :=
                    mul_le_mul_of_nonneg_left hx.2.le (by positivity)
            have h2 : 9 * a₀ ^ 2 * δ_u < 15 := by
              have h3 : 9 * a₀ ^ 2 * δ_u ≤ 9 * a₀ ^ 2 * (1 / (1 + a₀ ^ 2)) :=
                mul_le_mul_of_nonneg_left hδ_le_a (by positivity)
              have h4 : 9 * a₀ ^ 2 * (1 / (1 + a₀ ^ 2)) < 9 := by
                rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < 1 + a₀ ^ 2)]
                linarith
              linarith
            linarith
          rcases lt_or_gt_of_ne hq₀2_ne with hsouth | hnorth
          · -- South polar cap: q₀ 2 < 0
            let U_cap := {x ∈ shellO_S2 | (radProjS2 x) 2 < 0 ∧ u_fn x < δ_u}
            have hOpenU : IsOpen U_cap := by
              have h1 : IsOpen {x ∈ shellO_S2 | (radProjS2 x) 2 < 0} :=
                hrad_sm.continuousOn.isOpen_inter_preimage hOpen_sh
                  (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous continuous_const)
              have h2 : IsOpen {x ∈ shellO_S2 | u_fn x < δ_u} :=
                hu_sm.continuousOn.isOpen_inter_preimage hOpen_sh (isOpen_Iio)
              convert h1.inter h2 using 1
              ext x; simp [U_cap, and_left_comm, and_assoc]
            have hx₀_U : x₀ ∈ U_cap := ⟨hx₀, hsouth, by rw [hu_x₀]; exact hδ_pos⟩
            have hcomp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => E_minus (P_fn x)) U_cap :=
              hEm_sm.comp (hP_sm.mono fun _ hx => ⟨hx.1, hx.2.2⟩)
                fun x hx => hP_lt15 x ⟨hx.1, hx.2.2⟩
            have hev : σ_S2 =ᶠ[𝓝 x₀] fun x => E_minus (P_fn x) := by
              filter_upwards [hOpenU.mem_nhds hx₀_U] with x hx
              let q := radProjS2 x
              have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1)
              have hsum := unitSphere2_coords_sq_sum hq_S2
              let r := Real.sqrt (u_fn x)
              have hr_mem : r ∈ Icc (0 : ℝ) (Real.sqrt (3 / 4)) :=
                ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (le_of_lt (lt_of_lt_of_le hx.2.2 hδ_le34))⟩
              have hr_sq : r ^ 2 = u_fn x :=
                Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
              have hq2_eq : q 2 = -Real.sqrt (1 - r ^ 2) := by
                have h1 : 1 - r ^ 2 = (q 2) ^ 2 := by rw [hr_sq]; dsimp only [u_fn, q]; linarith
                rw [h1, Real.sqrt_sq_eq_abs, abs_of_neg hx.2.1]; ring
              let φ := azimuthalAngle2 (q 0) (q 1)
              have hcs := azimuthalAngle2_cos_sin (q 0) (q 1)
              have hP_polar : P_fn x = ((r * nhekPolarKernel a₀ (r ^ 2)) * Real.cos φ,
                  (r * nhekPolarKernel a₀ (r ^ 2)) * Real.sin φ) := by
                have hq0_eq : q 0 = r * Real.cos φ := hcs.1.symm
                have hq1_eq : q 1 = r * Real.sin φ := hcs.2.symm
                change (nhekPolarKernel a₀ (u_fn x) * q 0,
                  nhekPolarKernel a₀ (u_fn x) * q 1) = _
                rw [← hr_sq, hq0_eq, hq1_eq]
                ext <;> dsimp <;> ring
              have hρ_lt15 : (r * nhekPolarKernel a₀ (r ^ 2)) ^ 2 < 15 := by
                have h1 := hP_lt15 x ⟨hx.1, hx.2.2⟩
                rw [hP_polar] at h1
                have hc2s2 := Real.cos_sq_add_sin_sq φ
                nlinarith only [h1, hc2s2]
              rw [hP_polar, (hE_polar _ φ hρ_lt15).1, ← (hker_mer r hr_mem).1, ← hq2_eq]
              rcases unitSphere2_eq_sphereChart2 hq_S2 with ⟨hy_mem, hq_eq⟩
              have hrad_x : σ_S2 x = σ_S2 q := by
                unfold σ_S2 nhekSphereMap3; rw [radProjS2_eq_self hq_S2]
              rw [hrad_x]
              conv_lhs => rw [hq_eq]
              exact hchart (q 2) hy_mem φ
            exact (hcomp_sm.contDiffAt (hOpenU.mem_nhds hx₀_U)).congr_of_eventuallyEq hev
          · -- North polar cap: 0 < q₀ 2
            let U_cap := {x ∈ shellO_S2 | 0 < (radProjS2 x) 2 ∧ u_fn x < δ_u}
            have hOpenU : IsOpen U_cap := by
              have h1 : IsOpen {x ∈ shellO_S2 | 0 < (radProjS2 x) 2} :=
                hrad_sm.continuousOn.isOpen_inter_preimage hOpen_sh
                  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)
              have h2 : IsOpen {x ∈ shellO_S2 | u_fn x < δ_u} :=
                hu_sm.continuousOn.isOpen_inter_preimage hOpen_sh (isOpen_Iio)
              convert h1.inter h2 using 1
              ext x; simp [U_cap, and_left_comm, and_assoc]
            have hx₀_U : x₀ ∈ U_cap := ⟨hx₀, hnorth, by rw [hu_x₀]; exact hδ_pos⟩
            have hcomp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => E_plus (P_fn x)) U_cap :=
              hEp_sm.comp (hP_sm.mono fun _ hx => ⟨hx.1, hx.2.2⟩)
                fun x hx => hP_lt15 x ⟨hx.1, hx.2.2⟩
            have hev : σ_S2 =ᶠ[𝓝 x₀] fun x => E_plus (P_fn x) := by
              filter_upwards [hOpenU.mem_nhds hx₀_U] with x hx
              let q := radProjS2 x
              have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx.1)
              have hsum := unitSphere2_coords_sq_sum hq_S2
              let r := Real.sqrt (u_fn x)
              have hr_mem : r ∈ Icc (0 : ℝ) (Real.sqrt (3 / 4)) :=
                ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (le_of_lt (lt_of_lt_of_le hx.2.2 hδ_le34))⟩
              have hr_sq : r ^ 2 = u_fn x :=
                Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
              have hq2_eq : q 2 = Real.sqrt (1 - r ^ 2) := by
                have h1 : 1 - r ^ 2 = (q 2) ^ 2 := by rw [hr_sq]; dsimp only [u_fn, q]; linarith
                rw [h1, Real.sqrt_sq hx.2.1.le]
              let φ := azimuthalAngle2 (q 0) (q 1)
              have hcs := azimuthalAngle2_cos_sin (q 0) (q 1)
              have hP_polar : P_fn x = ((r * nhekPolarKernel a₀ (r ^ 2)) * Real.cos φ,
                  (r * nhekPolarKernel a₀ (r ^ 2)) * Real.sin φ) := by
                have hq0_eq : q 0 = r * Real.cos φ := hcs.1.symm
                have hq1_eq : q 1 = r * Real.sin φ := hcs.2.symm
                change (nhekPolarKernel a₀ (u_fn x) * q 0,
                  nhekPolarKernel a₀ (u_fn x) * q 1) = _
                rw [← hr_sq, hq0_eq, hq1_eq]
                ext <;> dsimp <;> ring
              have hρ_lt15 : (r * nhekPolarKernel a₀ (r ^ 2)) ^ 2 < 15 := by
                have h1 := hP_lt15 x ⟨hx.1, hx.2.2⟩
                rw [hP_polar] at h1
                have hc2s2 := Real.cos_sq_add_sin_sq φ
                nlinarith only [h1, hc2s2]
              have hsub_eq : L_mer - (r * nhekPolarKernel a₀ (r ^ 2)) = s_of_y (q 2) := by
                have h2 := (hker_mer r hr_mem).2
                rw [← hq2_eq] at h2
                linarith
              rw [hP_polar, (hE_polar _ φ hρ_lt15).2, hsub_eq]
              rcases unitSphere2_eq_sphereChart2 hq_S2 with ⟨hy_mem, hq_eq⟩
              have hrad_x : σ_S2 x = σ_S2 q := by
                unfold σ_S2 nhekSphereMap3; rw [radProjS2_eq_self hq_S2]
              rw [hrad_x]
              conv_lhs => rw [hq_eq]
              exact hchart (q 2) hy_mem φ
            exact (hcomp_sm.contDiffAt (hOpenU.mem_nhds hx₀_U)).congr_of_eventuallyEq hev

/-! ### 3. Boosted Stationary GNC Map `nhekBoostedGeodesicMap4`, Exact NHEK Cross-Section Pullback, and Meridian Shift Derivative Cancellation -/

/-- Dunajski–Lucietti radial boost factor `Γ_0(x) = a₀² (1 + ((radProjS2 x) 2)²)` on `shellO_S2`. -/
def nhekBoostScale3 (a₀ : ℝ) (x : Vec3) : ℝ :=
  a₀ ^ 2 * (1 + (radProjS2 x 2) ^ 2)

/-- Boosted stationary Gaussian null geodesic map
`Ψ₀ r x = Ψ_aff (a₀² (1 + ((radProjS2 x) 2)²) * r) (σ_S2 x)` on `(-r₀, r₀) × shellO_S2`. -/
def nhekBoostedGeodesicMap4 (Ψ_aff : ℝ → Vec3 → Vec4) (σ_S2 : Vec3 → Vec3)
    (a₀ r : ℝ) (x : Vec3) : Vec4 :=
  Ψ_aff (nhekBoostScale3 a₀ x * r) (σ_S2 x)

private lemma sphereChart2_hasDerivAt_y {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (-1 : ℝ) 1) (φ₀ : ℝ) :
    let q := sphereChart2 y₀ φ₀
    let e_y := mkVec3 (-y₀ * q 0 / (1 - y₀ ^ 2)) (-y₀ * q 1 / (1 - y₀ ^ 2)) 1
    HasDerivAt (fun y => sphereChart2 y φ₀) e_y y₀ := by
  dsimp only
  have h1_pos : 0 < 1 - y₀ ^ 2 := by nlinarith only [hy₀.1, hy₀.2]
  have hsq_pos : 0 < Real.sqrt (1 - y₀ ^ 2) := Real.sqrt_pos.mpr h1_pos
  have hsq_sq : (Real.sqrt (1 - y₀ ^ 2)) ^ 2 = 1 - y₀ ^ 2 := Real.sq_sqrt h1_pos.le
  have hd_sqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2))
      (-y₀ / Real.sqrt (1 - y₀ ^ 2)) y₀ := by
    have hpoly : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * y₀) y₀ := by
      have h1 := (hasDerivAt_const y₀ (1 : ℝ)).fun_sub ((hasDerivAt_id y₀).fun_pow 2)
      have hval : (0 : ℝ) - (2 : ℕ) * id y₀ ^ (2 - 1) * 1 = -2 * y₀ := by dsimp; ring
      rwa [hval] at h1
    have h1 := hpoly.sqrt h1_pos.ne'
    have hval : (-2 * y₀) / (2 * Real.sqrt (1 - y₀ ^ 2)) = -y₀ / Real.sqrt (1 - y₀ ^ 2) := by ring
    rwa [hval] at h1
  apply hasDerivAt_vec3_of_coords
  intro i; fin_cases i
  · simp only [sphereChart2, mkVec3_zero]
    have h1 := hd_sqrt.mul_const (Real.cos φ₀)
    have hval : (-y₀ / Real.sqrt (1 - y₀ ^ 2)) * Real.cos φ₀ =
        -y₀ * (Real.sqrt (1 - y₀ ^ 2) * Real.cos φ₀) / (1 - y₀ ^ 2) := by
      field_simp [hsq_pos.ne', h1_pos.ne']
      rw [hsq_sq]
    rwa [hval] at h1
  · simp only [sphereChart2, mkVec3_one]
    have h1 := hd_sqrt.mul_const (Real.sin φ₀)
    have hval : (-y₀ / Real.sqrt (1 - y₀ ^ 2)) * Real.sin φ₀ =
        -y₀ * (Real.sqrt (1 - y₀ ^ 2) * Real.sin φ₀) / (1 - y₀ ^ 2) := by
      field_simp [hsq_pos.ne', h1_pos.ne']
      rw [hsq_sq]
    rwa [hval] at h1
  · change HasDerivAt (fun z => (sphereChart2 z φ₀) 2)
      ((mkVec3 (-y₀ * (sphereChart2 y₀ φ₀) 0 / (1 - y₀ ^ 2))
               (-y₀ * (sphereChart2 y₀ φ₀) 1 / (1 - y₀ ^ 2)) 1) 2) y₀
    dsimp only [sphereChart2]
    simp_rw [mkVec3_two]
    exact hasDerivAt_id y₀

private lemma sphereChart2_hasDerivAt_phi (y₀ φ₀ : ℝ) :
    let q := sphereChart2 y₀ φ₀
    HasDerivAt (fun φ => sphereChart2 y₀ φ) (mkVec3 (-q 1) (q 0) 0) φ₀ := by
  dsimp only
  apply hasDerivAt_vec3_of_coords
  intro i; fin_cases i
  · simp only [sphereChart2, mkVec3_zero, mkVec3_one]
    have h1 := (Real.hasDerivAt_cos φ₀).const_mul (Real.sqrt (1 - y₀ ^ 2))
    have hval : Real.sqrt (1 - y₀ ^ 2) * (-Real.sin φ₀) =
        -(Real.sqrt (1 - y₀ ^ 2) * Real.sin φ₀) := by ring
    rwa [hval] at h1
  · simp only [sphereChart2, mkVec3_zero, mkVec3_one]
    exact (Real.hasDerivAt_sin φ₀).const_mul (Real.sqrt (1 - y₀ ^ 2))
  · change HasDerivAt (fun z => (sphereChart2 y₀ z) 2)
      ((mkVec3 (-(sphereChart2 y₀ φ₀) 1) ((sphereChart2 y₀ φ₀) 0) 0) 2) φ₀
    dsimp only [sphereChart2]
    simp_rw [mkVec3_two]
    exact hasDerivAt_const φ₀ y₀

private lemma sphere_tangent_decomp_nonpole {q u : Vec3} (hq : q ∈ unitSphere2)
    (hy₀ : q 2 ∈ Ioo (-1 : ℝ) 1) (hu : @inner ℝ Vec3 _ q u = 0) :
    let e_y := mkVec3 (-q 2 * q 0 / (1 - (q 2) ^ 2)) (-q 2 * q 1 / (1 - (q 2) ^ 2)) 1
    let e_φ := mkVec3 (-q 1) (q 0) 0
    u = (u 2) • e_y + ((q 0 * u 1 - q 1 * u 0) / (1 - (q 2) ^ 2)) • e_φ := by
  dsimp only
  have hsum := unitSphere2_coords_sq_sum hq
  have h1_pos : 0 < 1 - (q 2) ^ 2 := by nlinarith only [hy₀.1, hy₀.2]
  have hxy : (q 0) ^ 2 + (q 1) ^ 2 = 1 - (q 2) ^ 2 := by linarith
  have hinner : q 0 * u 0 + q 1 * u 1 + q 2 * u 2 = 0 := by
    rw [PiLp.inner_apply] at hu
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hu
    linarith
  have hq2u2 : q 2 * u 2 = -(q 0 * u 0 + q 1 * u 1) := by linarith
  refine vec3_ext ?_ ?_ ?_
  · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        mkVec3_zero, mkVec3_zero]
    field_simp [h1_pos.ne']
    rw [show u 2 * q 2 * q 0 = (q 2 * u 2) * q 0 by ring, hq2u2, ← hxy]
    ring
  · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        mkVec3_one, mkVec3_one]
    field_simp [h1_pos.ne']
    rw [show u 2 * q 2 * q 1 = (q 2 * u 2) * q 1 by ring, hq2u2, ← hxy]
    ring
  · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        mkVec3_two, mkVec3_two]
    ring

private lemma vec4_ext {u v : Vec4}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) :
    u = v := by
  ext μ; fin_cases μ
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma hasDerivAt_mkVec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t₀ : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t₀) (h₁ : HasDerivAt f₁ d₁ t₀)
    (h₂ : HasDerivAt f₂ d₂ t₀) (h₃ : HasDerivAt f₃ d₃ t₀) :
    HasDerivAt (fun t => mkVec4 (f₀ t) (f₁ t) (f₂ t) (f₃ t))
      (d₀ • basisVec4 0 + d₁ • basisVec4 1 + d₂ • basisVec4 2 + d₃ • basisVec4 3) t₀ := by
  have heq : (fun t => mkVec4 (f₀ t) (f₁ t) (f₂ t) (f₃ t)) =
      fun t => f₀ t • basisVec4 0 + f₁ t • basisVec4 1 +
        f₂ t • basisVec4 2 + f₃ t • basisVec4 3 := by
    ext t μ; fin_cases μ <;> simp [mkVec4, basisVec4]
  rw [heq]
  exact (((h₀.smul_const (basisVec4 0)).add (h₁.smul_const (basisVec4 1))).add
    (h₂.smul_const (basisVec4 2))).add (h₃.smul_const (basisVec4 3))

private lemma tendsto_mkVec3 {α : Type*} {l : Filter α}
    {f₀ f₁ f₂ : α → ℝ} {q : Vec3}
    (h₀ : Tendsto f₀ l (𝓝 (q 0))) (h₁ : Tendsto f₁ l (𝓝 (q 1)))
    (h₂ : Tendsto f₂ l (𝓝 (q 2))) :
    Tendsto (fun n => mkVec3 (f₀ n) (f₁ n) (f₂ n)) l (𝓝 q) := by
  have heq : (fun n => mkVec3 (f₀ n) (f₁ n) (f₂ n)) =
      fun n => f₀ n • basisVec3 0 + f₁ n • basisVec3 1 + f₂ n • basisVec3 2 := by
    ext n i; fin_cases i <;> simp [mkVec3, basisVec3]
  have hq_eq : q = q 0 • basisVec3 0 + q 1 • basisVec3 1 + q 2 • basisVec3 2 := by
    ext i; fin_cases i <;> simp [basisVec3]
  rw [heq, hq_eq]
  exact ((h₀.smul_const (basisVec3 0)).add (h₁.smul_const (basisVec3 1))).add
    (h₂.smul_const (basisVec3 2))

private lemma pullbackSym2_4_eq_bilinForm4 {Φ : Vec4 → Vec4} {g : Sym2Field4} {z : Vec4}
    (hd : DifferentiableAt ℝ Φ z) (α β : Fin 4) :
    pullbackSym2_4 Φ g z α β =
      bilinForm4 (g (Φ z)) (fderiv ℝ Φ z (basisVec4 α)) (fderiv ℝ Φ z (basisVec4 β)) := by
  have hcoord : ∀ μ γ : Fin 4,
      jacobianMat4 Φ z μ γ = (fderiv ℝ Φ z (basisVec4 γ)) μ := by
    intro μ γ
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt.comp z hd.hasFDerivAt
    change fderiv ℝ (fun w => Φ w μ) z (basisVec4 γ) = _
    have hcomp' : HasFDerivAt (fun w => Φ w μ)
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).comp (fderiv ℝ Φ z)) z := hcomp
    rw [hcomp'.fderiv]
    rfl
  dsimp only [pullbackSym2_4, bilinForm4]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hcoord, Fin.sum_univ_four]
  ring

private lemma nhekBoostedGeodesicMap4_fderiv_nonpole
    {T : VecField4} {ΦT : ℝ → Vec4 → Vec4} {Ω : Set Vec4}
    {Φ_tilde : ℝ → Vec3 → Vec3} {m : ℝ → Vec3} {σ_S2 : Vec3 → Vec3}
    {Ψ_aff : ℝ → Vec3 → Vec4} {s_of_y : ℝ → ℝ}
    {r_aff0 a₀ Ω_rot : ℝ}
    (ha₀_pos : 0 < a₀) (_hr0_pos : 0 < r_aff0)
    (hΦT_zero : ∀ x ∈ Ω, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ Ω, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2))
    (hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω)
    (hchart : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, σ_S2 (sphereChart2 y φ) = Φ_tilde φ (m (s_of_y y)))
    (hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) σ_S2 shellO_S2)
    (hσ_S2 : ∀ x ∈ shellO_S2, σ_S2 x ∈ unitSphere2)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot)
      (affineGncBox4 r_aff0)) :
    let r_fn0 := r_aff0 / (3 * a₀ ^ 2)
    let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
    let Ξ_aff := corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot
    0 < r_fn0 ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r_fn0) r_fn0 ×ˢ shellO_S2) ∧
    (∀ r ∈ Ioo (-r_fn0) r_fn0, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ₀ r) shellO_S2) ∧
    (∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ x ∈ shellO_S2,
      nhekBoostScale3 a₀ x * r ∈ Ioo (-r_aff0) r_aff0 ∧ Ψ₀ r x ∈ Ω) ∧
    (∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      Ψ₀ r (sphereChart2 y φ) = Ξ_aff (mkVec4 0 (a₀ ^ 2 * (1 + y ^ 2) * r) y φ)) ∧
    (∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ y₀ ∈ Ioo (-1 : ℝ) 1, ∀ φ₀ : ℝ,
      let q := sphereChart2 y₀ φ₀
      let e_y := mkVec3 (-y₀ * q 0 / (1 - y₀ ^ 2)) (-y₀ * q 1 / (1 - y₀ ^ 2)) 1
      let e_φ := mkVec3 (-q 1) (q 0) 0
      let z_r := mkVec4 0 (a₀ ^ 2 * (1 + y₀ ^ 2) * r) y₀ φ₀
      z_r ∈ affineGncBox4 r_aff0 ∧
      fderiv ℝ (Ψ₀ r) q e_y =
        (2 * a₀ ^ 2 * y₀ * r) • fderiv ℝ Ξ_aff z_r (basisVec4 1) +
          fderiv ℝ Ξ_aff z_r (basisVec4 2) ∧
      fderiv ℝ (Ψ₀ r) q e_φ = fderiv ℝ Ξ_aff z_r (basisVec4 3) ∧
      T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q e_φ = fderiv ℝ Ξ_aff z_r (basisVec4 0)) := by
  dsimp only
  let r_fn0 := r_aff0 / (3 * a₀ ^ 2)
  let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
  let Ξ_aff := corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot
  have hrfn0_pos : 0 < r_fn0 := by dsimp only [r_fn0]; positivity
  have hΓ_bds : ∀ x ∈ shellO_S2, a₀ ^ 2 ≤ nhekBoostScale3 a₀ x ∧ nhekBoostScale3 a₀ x ≤ 2 * a₀ ^ 2 := by
    intro x hx
    have hq_S2 := radProjS2_mem_unitSphere2 (shellO_S2_ne_zero hx)
    have hsum := unitSphere2_coords_sq_sum hq_S2
    have hsq_nn : 0 ≤ (radProjS2 x 2) ^ 2 := sq_nonneg _
    have hsq_le1 : (radProjS2 x 2) ^ 2 ≤ 1 := by
      nlinarith only [hsum, sq_nonneg (radProjS2 x 0), sq_nonneg (radProjS2 x 1)]
    unfold nhekBoostScale3
    exact ⟨by nlinarith only [ha₀_pos, hsq_nn], by nlinarith only [ha₀_pos, hsq_le1]⟩
  have hscale_mem : ∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ x ∈ shellO_S2,
      nhekBoostScale3 a₀ x * r ∈ Ioo (-r_aff0) r_aff0 := by
    intro r hr x hx
    have hb := hΓ_bds x hx
    have habs_r : |r| < r_aff0 / (3 * a₀ ^ 2) := abs_lt.mpr hr
    have habs_mul : |nhekBoostScale3 a₀ x * r| < r_aff0 := by
      rw [abs_mul, abs_of_pos (by nlinarith only [ha₀_pos, hb.1])]
      calc nhekBoostScale3 a₀ x * |r|
          ≤ (2 * a₀ ^ 2) * |r| := mul_le_mul_of_nonneg_right hb.2 (abs_nonneg r)
        _ < (2 * a₀ ^ 2) * (r_aff0 / (3 * a₀ ^ 2)) :=
            mul_lt_mul_of_pos_left habs_r (by positivity)
        _ = (2 / 3) * r_aff0 := by field_simp [ha₀_pos.ne']
        _ < r_aff0 := by linarith
    exact abs_lt.mp habs_mul
  have hOpen_sh : IsOpen shellO_S2 := isOpen_shellO_S2
  have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞) radProjS2 shellO_S2 :=
    contDiffOn_radProjS2 fun _ hx => shellO_S2_ne_zero hx
  have hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (nhekBoostScale3 a₀) shellO_S2 :=
    contDiffOn_const.mul (contDiffOn_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) 2).contDiff.comp_contDiffOn hrad_sm).pow 2))
  have hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r_fn0) r_fn0 ×ˢ shellO_S2) := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => (nhekBoostScale3 a₀ p.2 * p.1, σ_S2 p.2))
        (Ioo (-r_fn0) r_fn0 ×ˢ shellO_S2) :=
      ((hΓ_sm.comp contDiff_snd.contDiffOn fun _ hp => hp.2).mul contDiff_fst.contDiffOn).prodMk
        (hσ_sm.comp contDiff_snd.contDiffOn fun _ hp => hp.2)
    exact hΨ_sm.comp harg fun p hp =>
      ⟨hscale_mem p.1 hp.1 p.2 hp.2, unitSphere2_subset_shellO_S2 (hσ_S2 p.2 hp.2)⟩
  have hΨ₀_Ω : ∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ x ∈ shellO_S2, Ψ₀ r x ∈ Ω :=
    fun r hr x hx => hΨ_Ω _ (hscale_mem r hr x hx) _ (unitSphere2_subset_shellO_S2 (hσ_S2 x hx))
  have hΨ₀r_sm : ∀ r ∈ Ioo (-r_fn0) r_fn0, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ₀ r) shellO_S2 := by
    intro r hr
    have harg_r : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec3 => (nhekBoostScale3 a₀ x * r, σ_S2 x)) shellO_S2 :=
      (hΓ_sm.mul (contDiffOn_const (c := r))).prodMk hσ_sm
    exact hΨ_sm.comp harg_r fun x hx =>
      ⟨hscale_mem r hr x hx, unitSphere2_subset_shellO_S2 (hσ_S2 x hx)⟩
  -- Key relation on non-poles: Ψ₀ r (sphereChart2 y φ) = Ξ_aff (mkVec4 0 (a₀²(1+y²)r) y φ)
  have hΨ₀_eq_Ξ : ∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      Ψ₀ r (sphereChart2 y φ) = Ξ_aff (mkVec4 0 (a₀ ^ 2 * (1 + y ^ 2) * r) y φ) := by
    intro r hr y hy φ
    have hy_Icc : y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hy
    have hq_S2 : sphereChart2 y φ ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_Icc φ
    have hq_sh : sphereChart2 y φ ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2
    have hΓ_eq : nhekBoostScale3 a₀ (sphereChart2 y φ) = a₀ ^ 2 * (1 + y ^ 2) := by
      unfold nhekBoostScale3
      rw [radProjS2_eq_self hq_S2]
      dsimp only [sphereChart2]; rw [mkVec3_two]
    let z := mkVec4 0 (a₀ ^ 2 * (1 + y ^ 2) * r) y φ
    change Ψ₀ r (sphereChart2 y φ) = Ξ_aff z
    dsimp only [Ψ₀, nhekBoostedGeodesicMap4, Ξ_aff, corotAffineMap4]
    have hz0 : z 0 = 0 := mkVec4_zero _ _ _ _
    have hz1 : z 1 = a₀ ^ 2 * (1 + y ^ 2) * r := mkVec4_one _ _ _ _
    have hz2 : z 2 = y := mkVec4_two _ _ _ _
    have hz3 : z 3 = φ := mkVec4_three _ _ _ _
    rw [hz0, hz1, hz2, hz3, mul_zero, sub_zero, hΓ_eq, hchart y hy_Icc φ]
    have hs_mem : a₀ ^ 2 * (1 + y ^ 2) * r ∈ Ioo (-r_aff0) r_aff0 := by
      rw [← hΓ_eq]; exact hscale_mem r hr _ hq_sh
    have hm_sh : Φ_tilde φ (m (s_of_y y)) ∈ shellO_S2 := by
      rw [← hchart y hy_Icc φ]
      exact unitSphere2_subset_shellO_S2 (hσ_S2 _ hq_sh)
    exact (hΦT_zero _ (hΨ_Ω _ hs_mem _ hm_sh)).symm
  -- Derivatives of Ψ₀ r along e_y and e_φ at non-poles q = sphereChart2 y₀ φ₀
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  have hΨ₀_fderiv_nonpole : ∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ y₀ ∈ Ioo (-1 : ℝ) 1, ∀ φ₀ : ℝ,
      let q := sphereChart2 y₀ φ₀
      let e_y := mkVec3 (-y₀ * q 0 / (1 - y₀ ^ 2)) (-y₀ * q 1 / (1 - y₀ ^ 2)) 1
      let e_φ := mkVec3 (-q 1) (q 0) 0
      let z_r := mkVec4 0 (a₀ ^ 2 * (1 + y₀ ^ 2) * r) y₀ φ₀
      z_r ∈ affineGncBox4 r_aff0 ∧
      fderiv ℝ (Ψ₀ r) q e_y =
        (2 * a₀ ^ 2 * y₀ * r) • fderiv ℝ Ξ_aff z_r (basisVec4 1) +
          fderiv ℝ Ξ_aff z_r (basisVec4 2) ∧
      fderiv ℝ (Ψ₀ r) q e_φ = fderiv ℝ Ξ_aff z_r (basisVec4 3) ∧
      T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q e_φ = fderiv ℝ Ξ_aff z_r (basisVec4 0) := by
    intro r hr y₀ hy₀ φ₀
    dsimp only
    let q := sphereChart2 y₀ φ₀
    let e_y := mkVec3 (-y₀ * q 0 / (1 - y₀ ^ 2)) (-y₀ * q 1 / (1 - y₀ ^ 2)) 1
    let e_φ := mkVec3 (-q 1) (q 0) 0
    let z_r := mkVec4 0 (a₀ ^ 2 * (1 + y₀ ^ 2) * r) y₀ φ₀
    have hq_S2 : q ∈ unitSphere2 := sphereChart2_mem_unitSphere2 (Ioo_subset_Icc_self hy₀) φ₀
    have hq_sh : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2
    have hΓ_eq : nhekBoostScale3 a₀ q = a₀ ^ 2 * (1 + y₀ ^ 2) := by
      unfold nhekBoostScale3; rw [radProjS2_eq_self hq_S2]
      dsimp only [q, sphereChart2]; rw [mkVec3_two]
    have hzr_mem : z_r ∈ affineGncBox4 r_aff0 := by
      refine ⟨?_, ?_⟩
      · dsimp only [z_r]; rw [mkVec4_one, ← hΓ_eq]; exact hscale_mem r hr q hq_sh
      · dsimp only [z_r]; rw [mkVec4_two]; exact hy₀
    have hd_Ψr : DifferentiableAt ℝ (Ψ₀ r) q :=
      ((hΨ₀r_sm r hr).contDiffAt (hOpen_sh.mem_nhds hq_sh)).differentiableAt (by decide)
    have hd_Ξ : DifferentiableAt ℝ Ξ_aff z_r :=
      (hΞ_sm.contDiffAt (hOpen_box.mem_nhds hzr_mem)).differentiableAt (by decide)
    -- 1. e_y derivative
    have hdy_lhs : HasDerivAt (fun y => Ψ₀ r (sphereChart2 y φ₀)) (fderiv ℝ (Ψ₀ r) q e_y) y₀ := by
      have h1 := hd_Ψr.hasFDerivAt.comp_hasDerivAt y₀ (sphereChart2_hasDerivAt_y hy₀ φ₀)
      exact h1
    let γ_y : ℝ → Vec4 := fun y => mkVec4 0 (a₀ ^ 2 * (1 + y ^ 2) * r) y φ₀
    have hγy_d : HasDerivAt γ_y ((2 * a₀ ^ 2 * y₀ * r) • basisVec4 1 + basisVec4 2) y₀ := by
      have hq_d : HasDerivAt (fun y : ℝ => a₀ ^ 2 * (1 + y ^ 2) * r) (2 * a₀ ^ 2 * y₀ * r) y₀ := by
        have h0 := (hasDerivAt_const y₀ (1 : ℝ)).fun_add ((hasDerivAt_id y₀).fun_pow 2)
        have hval0 : (0 : ℝ) + (2 : ℕ) * id y₀ ^ (2 - 1) * 1 = 2 * y₀ := by dsimp; ring
        rw [hval0] at h0
        have h1 := (h0.const_mul (a₀ ^ 2)).mul_const r
        have hval1 : a₀ ^ 2 * (2 * y₀) * r = 2 * a₀ ^ 2 * y₀ * r := by ring
        rwa [hval1] at h1
      have hd := hasDerivAt_mkVec4 (hasDerivAt_const y₀ (0 : ℝ)) hq_d
        (hasDerivAt_id y₀) (hasDerivAt_const y₀ φ₀)
      simpa only [id_eq, zero_smul, one_smul, zero_add, add_zero] using hd
    have hdy_rhs : HasDerivAt (fun y => Ξ_aff (γ_y y))
        ((2 * a₀ ^ 2 * y₀ * r) • fderiv ℝ Ξ_aff z_r (basisVec4 1) +
          fderiv ℝ Ξ_aff z_r (basisVec4 2)) y₀ := by
      have h1 := hd_Ξ.hasFDerivAt.comp_hasDerivAt y₀ hγy_d
      rwa [map_add, map_smul] at h1
    have hev_y : (fun y => Ψ₀ r (sphereChart2 y φ₀)) =ᶠ[𝓝 y₀] fun y => Ξ_aff (γ_y y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy₀] with y hy
      exact hΨ₀_eq_Ξ r hr y hy φ₀
    have hey_eq := (hdy_lhs.congr_of_eventuallyEq hev_y.symm).unique hdy_rhs
    -- 2. e_φ derivative
    have hdφ_lhs : HasDerivAt (fun φ => Ψ₀ r (sphereChart2 y₀ φ)) (fderiv ℝ (Ψ₀ r) q e_φ) φ₀ := by
      have h1 := hd_Ψr.hasFDerivAt.comp_hasDerivAt φ₀ (sphereChart2_hasDerivAt_phi y₀ φ₀)
      exact h1
    let γ_φ : ℝ → Vec4 := fun φ => mkVec4 0 (a₀ ^ 2 * (1 + y₀ ^ 2) * r) y₀ φ
    have hγφ_d : HasDerivAt γ_φ (basisVec4 3) φ₀ := by
      have hd := hasDerivAt_mkVec4 (hasDerivAt_const φ₀ (0 : ℝ))
        (hasDerivAt_const φ₀ (a₀ ^ 2 * (1 + y₀ ^ 2) * r))
        (hasDerivAt_const φ₀ y₀) (hasDerivAt_id φ₀)
      simpa only [id_eq, zero_smul, one_smul, zero_add] using hd
    have hdφ_rhs : HasDerivAt (fun φ => Ξ_aff (γ_φ φ)) (fderiv ℝ Ξ_aff z_r (basisVec4 3)) φ₀ := by
      have h1 := hd_Ξ.hasFDerivAt.comp_hasDerivAt φ₀ hγφ_d
      exact h1
    have hev_φ : (fun φ => Ψ₀ r (sphereChart2 y₀ φ)) =ᶠ[𝓝 φ₀] fun φ => Ξ_aff (γ_φ φ) :=
      Filter.Eventually.of_forall fun φ => hΨ₀_eq_Ξ r hr y₀ hy₀ φ
    have heφ_eq := (hdφ_lhs.congr_of_eventuallyEq hev_φ.symm).unique hdφ_rhs
    -- 3. Stationary vector T(Ψ₀ r q) - Ω_rot • d(Ψ₀ r) e_φ = ∂_0 Ξ_aff z_r
    let γ_v : ℝ → Vec4 := fun v => mkVec4 v (a₀ ^ 2 * (1 + y₀ ^ 2) * r) y₀ (φ₀ + Ω_rot * v)
    have hγv_0 : γ_v 0 = z_r := by
      refine vec4_ext ?_ ?_ ?_ ?_ <;>
        simp [γ_v, z_r]
    have hγv_d : HasDerivAt γ_v (basisVec4 0 + Ω_rot • basisVec4 3) (0 : ℝ) := by
      have hlin : HasDerivAt (fun v : ℝ => φ₀ + Ω_rot * v) Ω_rot (0 : ℝ) := by
        have h1 := (hasDerivAt_const (0 : ℝ) φ₀).fun_add
          ((hasDerivAt_id (0 : ℝ)).const_mul Ω_rot)
        have hval : (0 : ℝ) + Ω_rot * 1 = Ω_rot := by ring
        rwa [hval] at h1
      have hd := hasDerivAt_mkVec4 (hasDerivAt_id (0 : ℝ))
        (hasDerivAt_const (0 : ℝ) (a₀ ^ 2 * (1 + y₀ ^ 2) * r))
        (hasDerivAt_const (0 : ℝ) y₀) hlin
      simpa only [id_eq, zero_smul, one_smul, add_zero] using hd
    have hd_Ξ_v : DifferentiableAt ℝ Ξ_aff (γ_v 0) := by rwa [hγv_0]
    have hdv_rhs : HasDerivAt (fun v => Ξ_aff (γ_v v))
        (fderiv ℝ Ξ_aff z_r (basisVec4 0) + Ω_rot • fderiv ℝ Ξ_aff z_r (basisVec4 3)) (0 : ℝ) := by
      have h1 := hd_Ξ_v.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγv_d
      rwa [hγv_0, map_add, map_smul] at h1
    have hΞ_γv : ∀ v : ℝ, Ξ_aff (γ_v v) = ΦT v (Ψ₀ r q) := by
      intro v
      change ΦT ((γ_v v) 0)
          (Ψ_aff ((γ_v v) 1)
            (Φ_tilde ((γ_v v) 3 - Ω_rot * (γ_v v) 0)
              (m (s_of_y ((γ_v v) 2))))) =
        ΦT v (Ψ_aff (nhekBoostScale3 a₀ q * r) (σ_S2 q))
      dsimp only [γ_v]
      rw [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      have hsub : φ₀ + Ω_rot * v - Ω_rot * v = φ₀ := by ring
      rw [hsub, hΓ_eq]
      dsimp only [q]
      rw [hchart y₀ (Ioo_subset_Icc_self hy₀) φ₀]
    have hdv_lhs : HasDerivAt (fun v => Ξ_aff (γ_v v)) (T (Ψ₀ r q)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun v => ΦT v (Ψ₀ r q)) (T (Ψ₀ r q)) (0 : ℝ) :=
        hasDerivAt_vec4_of_coords (hΦT_gen (Ψ₀ r q) (hΨ₀_Ω r hr q hq_sh))
      simpa only [hΞ_γv] using h1
    have hT_eq := hdv_lhs.unique hdv_rhs
    have hK_eq : T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q e_φ =
        fderiv ℝ Ξ_aff z_r (basisVec4 0) := by
      rw [hT_eq, heφ_eq, add_sub_cancel_right]
    exact ⟨hzr_mem, hey_eq, heφ_eq, hK_eq⟩
  exact ⟨hrfn0_pos, hΨ₀_sm, hΨ₀r_sm,
    fun r hr x hx => ⟨hscale_mem r hr x hx, hΨ₀_Ω r hr x hx⟩,
    hΨ₀_eq_Ξ, hΨ₀_fderiv_nonpole⟩

private lemma nhekBoostedGeodesicMap4_section_metric
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4} {Ω : Set Vec4}
    {Φ_tilde : ℝ → Vec3 → Vec3} {m : ℝ → Vec3} {σ_S2 : Vec3 → Vec3}
    {Ψ_aff : ℝ → Vec3 → Vec4} {s_of_y P : ℝ → ℝ}
    {r_aff0 R_0_sq a₀ Ω_rot : ℝ}
    (ha₀_pos : 0 < a₀) (hr0_pos : 0 < r_aff0) (hR0_a0 : R_0_sq = 2 * a₀ ^ 2)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hg_symm : ∀ x ∈ Ω, (g x).IsSymm)
    (hΦT_zero : ∀ x ∈ Ω, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ Ω, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hOpen_Ω : IsOpen Ω)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2))
    (hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω)
    (hchart : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, σ_S2 (sphereChart2 y φ) = Φ_tilde φ (m (s_of_y y)))
    (hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) σ_S2 shellO_S2)
    (hσ_S2 : ∀ x ∈ shellO_S2, σ_S2 x ∈ unitSphere2)
    (hP_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2))
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot)
      (affineGncBox4 r_aff0))
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      let G_aff := pullbackSym2_4 (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot) g
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2)) :
    let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
    ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0) := by
  dsimp only
  let r_fn0 := r_aff0 / (3 * a₀ ^ 2)
  let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
  let Ξ_aff := corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot
  rcases nhekBoostedGeodesicMap4_fderiv_nonpole ha₀_pos hr0_pos hΦT_zero hΦT_gen hΨ_sm hΨ_Ω
      hchart hσ_sm hσ_S2 hΞ_sm with
    ⟨hrfn0_pos, _hΨ₀_sm, hΨ₀r_sm, hΨ₀_mem, hΨ₀_eq_Ξ, hΨ₀_fderiv_nonpole⟩
  have hOpen_sh : IsOpen shellO_S2 := isOpen_shellO_S2
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  have h0_mem : (0 : ℝ) ∈ Ioo (-r_fn0) r_fn0 := ⟨by linarith, hrfn0_pos⟩
  have hΨ₀_Ω : ∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ x ∈ shellO_S2, Ψ₀ r x ∈ Ω :=
    fun r hr x hx => (hΨ₀_mem r hr x hx).2
  have hΨ₀0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ₀ 0) shellO_S2 := hΨ₀r_sm 0 h0_mem
  have hnonpole : ∀ q ∈ unitSphere2, q 2 ∈ Ioo (-1 : ℝ) 1 →
      ∀ u w : Vec3, @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
        bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
          a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
          a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
            (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0) := by
    intro q hq hy₀ u w hu hw
    rcases unitSphere2_eq_sphereChart2 hq with ⟨hy_Icc, hq_eq⟩
    let y₀ := q 2
    let φ₀ := azimuthalAngle2 (q 0) (q 1)
    have hfd := hΨ₀_fderiv_nonpole 0 h0_mem y₀ hy₀ φ₀
    dsimp only at hfd
    rw [← hq_eq] at hfd
    simp only [mul_zero, zero_smul, zero_add] at hfd
    let e_y := mkVec3 (-y₀ * q 0 / (1 - y₀ ^ 2)) (-y₀ * q 1 / (1 - y₀ ^ 2)) 1
    let e_φ := mkVec3 (-q 1) (q 0) 0
    let z_0 := mkVec4 0 0 y₀ φ₀
    have hz0_1 : z_0 1 = 0 := by simp [z_0]
    have hz0_2 : z_0 2 = y₀ := by simp [z_0]
    have hΨ0_eq : Ψ₀ 0 q = Ξ_aff z_0 := by
      conv_lhs => rw [hq_eq]
      simpa only [mul_zero] using hΨ₀_eq_Ξ 0 h0_mem y₀ hy₀ φ₀
    have hdu := sphere_tangent_decomp_nonpole hq hy₀ hu
    have hdw := sphere_tangent_decomp_nonpole hq hy₀ hw
    let c_y := u 2
    let c_φ := (q 0 * u 1 - q 1 * u 0) / (1 - y₀ ^ 2)
    let d_y := w 2
    let d_φ := (q 0 * w 1 - q 1 * w 0) / (1 - y₀ ^ 2)
    have hey0 : fderiv ℝ (Ψ₀ 0) q e_y = fderiv ℝ Ξ_aff z_0 (basisVec4 2) := hfd.2.1
    have heφ0 : fderiv ℝ (Ψ₀ 0) q e_φ = fderiv ℝ Ξ_aff z_0 (basisVec4 3) := hfd.2.2.1
    have hfdu : fderiv ℝ (Ψ₀ 0) q u =
        c_y • fderiv ℝ Ξ_aff z_0 (basisVec4 2) + c_φ • fderiv ℝ Ξ_aff z_0 (basisVec4 3) := by
      conv_lhs => rw [hdu]
      rw [map_add, map_smul, map_smul, hey0, heφ0]
    have hfdw : fderiv ℝ (Ψ₀ 0) q w =
        d_y • fderiv ℝ Ξ_aff z_0 (basisVec4 2) + d_φ • fderiv ℝ Ξ_aff z_0 (basisVec4 3) := by
      conv_lhs => rw [hdw]
      rw [map_add, map_smul, map_smul, hey0, heφ0]
    have hd_Ξ0 : DifferentiableAt ℝ Ξ_aff z_0 :=
      (hΞ_sm.contDiffAt (hOpen_box.mem_nhds hfd.1)).differentiableAt (by decide)
    have hg22 : bilinForm4 (g (Ξ_aff z_0))
        (fderiv ℝ Ξ_aff z_0 (basisVec4 2)) (fderiv ℝ Ξ_aff z_0 (basisVec4 2)) =
        R_0_sq / P y₀ := by
      have h := (hG_hor z_0 hfd.1 hz0_1).1
      rw [hz0_2, pullbackSym2_4_eq_bilinForm4 hd_Ξ0 2 2] at h
      exact h
    have hg23 : bilinForm4 (g (Ξ_aff z_0))
        (fderiv ℝ Ξ_aff z_0 (basisVec4 2)) (fderiv ℝ Ξ_aff z_0 (basisVec4 3)) = 0 := by
      have h := (hG_hor z_0 hfd.1 hz0_1).2.1
      rwa [pullbackSym2_4_eq_bilinForm4 hd_Ξ0 2 3] at h
    have hg32 : bilinForm4 (g (Ξ_aff z_0))
        (fderiv ℝ Ξ_aff z_0 (basisVec4 3)) (fderiv ℝ Ξ_aff z_0 (basisVec4 2)) = 0 := by
      have hsym := hg_symm (Ψ₀ 0 q) (hΨ₀_Ω 0 h0_mem q (unitSphere2_subset_shellO_S2 hq))
      rw [hΨ0_eq] at hsym
      rw [bilinForm4_symm hsym, hg23]
    have hg33 : bilinForm4 (g (Ξ_aff z_0))
        (fderiv ℝ Ξ_aff z_0 (basisVec4 3)) (fderiv ℝ Ξ_aff z_0 (basisVec4 3)) =
        R_0_sq * P y₀ := by
      have h := (hG_hor z_0 hfd.1 hz0_1).2.2
      rw [hz0_2, pullbackSym2_4_eq_bilinForm4 hd_Ξ0 3 3] at h
      exact h
    rw [hfdu, hfdw, hΨ0_eq,
        bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
        bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
        bilinForm4_smul_right, bilinForm4_smul_right, bilinForm4_smul_right,
        bilinForm4_smul_right,
        hg22, hg23, hg32, hg33]
    have h1_pos : 0 < 1 - y₀ ^ 2 := by nlinarith only [hy₀.1, hy₀.2]
    have h1_add : 0 < 1 + y₀ ^ 2 := by positivity
    have hsum := unitSphere2_coords_sq_sum hq
    have hxy : (q 0) ^ 2 + (q 1) ^ 2 = 1 - y₀ ^ 2 := by dsimp only [y₀]; linarith
    have huw_inner : @inner ℝ Vec3 _ u w =
        c_y * d_y / (1 - y₀ ^ 2) + c_φ * d_φ * (1 - y₀ ^ 2) := by
      have hdu' : u = c_y • e_y + c_φ • e_φ := hdu
      have hdw' : w = d_y • e_y + d_φ • e_φ := hdw
      conv_lhs => rw [hdu', hdw']
      rw [PiLp.inner_apply]
      dsimp only [e_y, e_φ]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero, mkVec3_one, mkVec3_two]
      field_simp [h1_pos.ne']
      linear_combination (c_y * d_y * y₀ ^ 2 + c_φ * d_φ * (1 - y₀ ^ 2) ^ 2) * hxy
    have hcφ_mul : q 0 * u 1 - q 1 * u 0 = c_φ * (1 - y₀ ^ 2) := by
      dsimp only [c_φ]; field_simp [h1_pos.ne']
    have hdφ_mul : q 0 * w 1 - q 1 * w 0 = d_φ * (1 - y₀ ^ 2) := by
      dsimp only [d_φ]; field_simp [h1_pos.ne']
    change c_y * (d_y * (R_0_sq / P y₀)) + c_y * (d_φ * 0) +
        (c_φ * (d_y * 0) + c_φ * (d_φ * (R_0_sq * P y₀))) =
      a₀ ^ 2 * (1 + y₀ ^ 2) * @inner ℝ Vec3 _ u w +
      a₀ ^ 2 * ((3 + y₀ ^ 2) / (1 + y₀ ^ 2)) *
        (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0)
    rw [hP_nhek y₀ hy_Icc, hR0_a0, huw_inner, hcφ_mul, hdφ_mul]
    field_simp [ha₀_pos.ne', h1_pos.ne', h1_add.ne']
    ring
  -- Extend to poles q 2 = ±1 by continuity of fderiv ℝ (Ψ₀ 0) on shellO_S2
  intro q hq u w hu hw
  by_cases hy_lt : |q 2| < 1
  · exact hnonpole q hq (abs_lt.mp hy_lt) u w hu hw
  · have hfd0_cont : ContinuousOn (fderiv ℝ (Ψ₀ 0)) shellO_S2 := by
      have hfd0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Ψ₀ 0)) shellO_S2 :=
        hΨ₀0_sm.fderiv_of_isOpen hOpen_sh (by simp)
      exact hfd0_sm.continuousOn
    let L_fn : Vec3 × Vec3 × Vec3 → ℝ := fun p =>
      bilinForm4 (g (Ψ₀ 0 p.1)) (fderiv ℝ (Ψ₀ 0) p.1 p.2.1) (fderiv ℝ (Ψ₀ 0) p.1 p.2.2)
    let R_fn : Vec3 × Vec3 × Vec3 → ℝ := fun p =>
      a₀ ^ 2 * (1 + (p.1 2) ^ 2) * @inner ℝ Vec3 _ p.2.1 p.2.2 +
      a₀ ^ 2 * ((3 + (p.1 2) ^ 2) / (1 + (p.1 2) ^ 2)) *
        (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * (p.1 0 * p.2.2 1 - p.1 1 * p.2.2 0)
    have hL_cont : ContinuousAt L_fn (q, u, w) := by
      have hq_sh : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq
      have hΨ_c : ContinuousAt (Ψ₀ 0) q :=
        hΨ₀0_sm.continuousOn.continuousAt (hOpen_sh.mem_nhds hq_sh)
      have hfd_c : ContinuousAt (fderiv ℝ (Ψ₀ 0)) q :=
        hfd0_cont.continuousAt (hOpen_sh.mem_nhds hq_sh)
      have hvu_c : ContinuousAt (fun p : Vec3 × Vec3 × Vec3 => fderiv ℝ (Ψ₀ 0) p.1 p.2.1)
          (q, u, w) :=
        (hfd_c.comp continuousAt_fst).clm_apply (continuousAt_fst.comp continuousAt_snd)
      have hvw_c : ContinuousAt (fun p : Vec3 × Vec3 × Vec3 => fderiv ℝ (Ψ₀ 0) p.1 p.2.2)
          (q, u, w) :=
        (hfd_c.comp continuousAt_fst).clm_apply (continuousAt_snd.comp continuousAt_snd)
      have hterm : ∀ μ ν : Fin 4,
          Tendsto (fun p : Vec3 × Vec3 × Vec3 =>
            g (Ψ₀ 0 p.1) μ ν * (fderiv ℝ (Ψ₀ 0) p.1 p.2.1) μ * (fderiv ℝ (Ψ₀ 0) p.1 p.2.2) ν)
            (𝓝 (q, u, w))
            (𝓝 (g (Ψ₀ 0 q) μ ν * (fderiv ℝ (Ψ₀ 0) q u) μ * (fderiv ℝ (Ψ₀ 0) q w) ν)) := by
        intro μ ν
        have hg_c : ContinuousAt (fun x => g x μ ν) (Ψ₀ 0 q) :=
          (hg_sm μ ν).continuousOn.continuousAt (hOpen_Ω.mem_nhds (hΨ₀_Ω 0 h0_mem q hq_sh))
        have hg_t : Tendsto (fun p : Vec3 × Vec3 × Vec3 => g (Ψ₀ 0 p.1) μ ν)
            (𝓝 (q, u, w)) (𝓝 (g (Ψ₀ 0 q) μ ν)) :=
          (hg_c.tendsto.comp hΨ_c.tendsto).comp continuousAt_fst.tendsto
        have hu_t : Tendsto (fun p : Vec3 × Vec3 × Vec3 => (fderiv ℝ (Ψ₀ 0) p.1 p.2.1) μ)
            (𝓝 (q, u, w)) (𝓝 ((fderiv ℝ (Ψ₀ 0) q u) μ)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) μ).continuous.tendsto _).comp hvu_c.tendsto
        have hw_t : Tendsto (fun p : Vec3 × Vec3 × Vec3 => (fderiv ℝ (Ψ₀ 0) p.1 p.2.2) ν)
            (𝓝 (q, u, w)) (𝓝 ((fderiv ℝ (Ψ₀ 0) q w) ν)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) ν).continuous.tendsto _).comp hvw_c.tendsto
        exact (hg_t.mul hu_t).mul hw_t
      show Tendsto L_fn (𝓝 (q, u, w)) (𝓝 (L_fn (q, u, w)))
      unfold L_fn bilinForm4
      exact tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ => hterm μ ν
    have hR_cont : ContinuousAt R_fn (q, u, w) := by
      have h1 : (1 : ℝ) + (q 2) ^ 2 ≠ 0 := by positivity
      unfold R_fn
      fun_prop (disch := exact h1)
    let σ_z : ℝ := if 0 ≤ q 2 then 1 else -1
    have hsum := unitSphere2_coords_sq_sum hq
    have hq2_sq : (q 2) ^ 2 = 1 := by
      have hle : (q 2) ^ 2 ≤ 1 := by nlinarith only [hsum, sq_nonneg (q 0), sq_nonneg (q 1)]
      have hge : 1 ≤ |q 2| := not_lt.mp hy_lt
      nlinarith only [hle, hge, sq_abs (q 2)]
    have hq0 : q 0 = 0 := by nlinarith only [hsum, hq2_sq, sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq1 : q 1 = 0 := by nlinarith only [hsum, hq2_sq, sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq2_eq : q 2 = σ_z := by
      dsimp only [σ_z]
      by_cases hnn : 0 ≤ q 2
      · rw [ite_eq_left hnn]; nlinarith only [hq2_sq, hnn]
      · rw [ite_eq_right hnn]; have hneg : q 2 < 0 := not_le.mp hnn; nlinarith only [hq2_sq, hneg]
    let ε_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
    let q_seq : ℕ → Vec3 := fun n =>
      mkVec3 (Real.sin (ε_seq n)) 0 (σ_z * Real.cos (ε_seq n))
    let u_seq : ℕ → Vec3 := fun n => sphereTangentProj3 (q_seq n) u
    let w_seq : ℕ → Vec3 := fun n => sphereTangentProj3 (q_seq n) w
    have hε_tend : Tendsto ε_seq atTop (𝓝 0) := by
      simpa only [ε_seq, zero_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hq_tend : Tendsto q_seq atTop (𝓝 q) := by
      refine tendsto_mkVec3 ?_ ?_ ?_
      · rw [hq0]
        simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp hε_tend
      · rw [hq1]
        exact tendsto_const_nhds
      · rw [hq2_eq]
        have hc : Continuous fun t : ℝ => σ_z * Real.cos t :=
          continuous_const.mul Real.continuous_cos
        simpa [Function.comp_def] using (hc.tendsto 0).comp hε_tend
    have hproj_cont : ∀ v : Vec3, Continuous (fun z : Vec3 => sphereTangentProj3 z v) := by
      intro v
      change Continuous fun z : Vec3 => v - (@inner ℝ Vec3 _ z v) • z
      have hi : Continuous fun z : Vec3 => @inner ℝ Vec3 _ z v :=
        (continuous_id (X := Vec3)).inner (continuous_const (y := v))
      exact (continuous_const (y := v)).sub (hi.smul (continuous_id (X := Vec3)))
    have hu_tend : Tendsto u_seq atTop (𝓝 u) := by
      have h1 := ((hproj_cont u).tendsto q).comp hq_tend
      have hpu : sphereTangentProj3 q u = u := by
        unfold sphereTangentProj3; rw [hu, zero_smul, sub_zero]
      rwa [hpu] at h1
    have hw_tend : Tendsto w_seq atTop (𝓝 w) := by
      have h1 := ((hproj_cont w).tendsto q).comp hq_tend
      have hpw : sphereTangentProj3 q w = w := by
        unfold sphereTangentProj3; rw [hw, zero_smul, sub_zero]
      rwa [hpw] at h1
    have hseq_eq : ∀ n : ℕ, L_fn (q_seq n, u_seq n, w_seq n) =
        R_fn (q_seq n, u_seq n, w_seq n) := by
      intro n
      have hσ_sq : σ_z ^ 2 = 1 := by
        dsimp only [σ_z]; split_ifs <;> norm_num
      have hε_pos : 0 < ε_seq n := by dsimp only [ε_seq]; positivity
      have hε_lt : ε_seq n < Real.pi := by
        have h1 : ε_seq n ≤ 1 / 2 := by
          dsimp only [ε_seq]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [Real.two_le_pi]
      have hsin_pos : 0 < Real.sin (ε_seq n) := Real.sin_pos_of_pos_of_lt_pi hε_pos hε_lt
      have hqn_S2 : q_seq n ∈ unitSphere2 := by
        change ‖q_seq n‖ = 1
        have hsq : ‖q_seq n‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2]
          dsimp only [q_seq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
            mkVec3_zero, mkVec3_one, mkVec3_two]
          have hcs := Real.cos_sq_add_sin_sq (ε_seq n)
          calc Real.sin (ε_seq n) ^ 2 + 0 ^ 2 + (σ_z * Real.cos (ε_seq n)) ^ 2
              = Real.sin (ε_seq n) ^ 2 + σ_z ^ 2 * Real.cos (ε_seq n) ^ 2 := by ring
            _ = 1 := by rw [hσ_sq]; linarith
        nlinarith only [norm_nonneg (q_seq n), hsq]
      have hqn_Ioo : (q_seq n) 2 ∈ Ioo (-1 : ℝ) 1 := by
        have hsum_n := unitSphere2_coords_sq_sum hqn_S2
        have h0_pos : 0 < ((q_seq n) 0) ^ 2 := by
          dsimp only [q_seq]; rw [mkVec3_zero]; exact sq_pos_of_pos hsin_pos
        have hlt : ((q_seq n) 2) ^ 2 < 1 := by
          nlinarith only [hsum_n, h0_pos, sq_nonneg ((q_seq n) 1)]
        exact ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
      have hun_orth : @inner ℝ Vec3 _ (q_seq n) (u_seq n) = 0 := by
        dsimp only [u_seq, sphereTangentProj3]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            show ‖q_seq n‖ = 1 from hqn_S2]; ring
      have hwn_orth : @inner ℝ Vec3 _ (q_seq n) (w_seq n) = 0 := by
        dsimp only [w_seq, sphereTangentProj3]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            show ‖q_seq n‖ = 1 from hqn_S2]; ring
      exact hnonpole (q_seq n) hqn_S2 hqn_Ioo (u_seq n) (w_seq n) hun_orth hwn_orth
    have hprod_tend : Tendsto (fun n => (q_seq n, u_seq n, w_seq n)) atTop (𝓝 (q, u, w)) :=
      hq_tend.prodMk_nhds (hu_tend.prodMk_nhds hw_tend)
    have htL : Tendsto (fun n => L_fn (q_seq n, u_seq n, w_seq n)) atTop (𝓝 (L_fn (q, u, w))) :=
      hL_cont.tendsto.comp hprod_tend
    have htR : Tendsto (fun n => R_fn (q_seq n, u_seq n, w_seq n)) atTop (𝓝 (R_fn (q, u, w))) :=
      hR_cont.tendsto.comp hprod_tend
    simp_rw [hseq_eq] at htL
    exact tendsto_nhds_unique htL htR

private lemma nhekBoostedGeodesicMap4_meridian_shift_deriv
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4} {Ω : Set Vec4}
    {Φ_tilde : ℝ → Vec3 → Vec3} {m : ℝ → Vec3} {σ_S2 : Vec3 → Vec3}
    {Ψ_aff : ℝ → Vec3 → Vec4} {s_of_y h_y : ℝ → ℝ}
    {r_aff0 a₀ Ω_rot : ℝ}
    (ha₀_pos : 0 < a₀) (hr0_pos : 0 < r_aff0)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T Ω)
    (hΦT_zero : ∀ x ∈ Ω, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ Ω, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2))
    (hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω)
    (hchart : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, σ_S2 (sphereChart2 y φ) = Φ_tilde φ (m (s_of_y y)))
    (hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) σ_S2 shellO_S2)
    (hσ_S2 : ∀ x ∈ shellO_S2, σ_S2 x ∈ unitSphere2)
    (hhy_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2))
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot)
      (affineGncBox4 r_aff0))
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w => pullbackSym2_4 (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot) g w α β)
      (affineGncBox4 r_aff0))
    (hG_gauge : ∀ z ∈ affineGncBox4 r_aff0,
      let G_aff := pullbackSym2_4 (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot) g
      G_aff z 0 1 = 1)
    (hG_shift : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      let G_aff := pullbackSym2_4 (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot) g
      pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2)) :
    let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
    ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (g (Ψ₀ r q))
          (T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q (mkVec3 (-q 1) (q 0) 0))
          (fderiv ℝ (Ψ₀ r) q u))
        0 0 := by
  dsimp only
  let r_fn0 := r_aff0 / (3 * a₀ ^ 2)
  let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
  let Ξ_aff := corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot
  let G_aff := pullbackSym2_4 Ξ_aff g
  rcases nhekBoostedGeodesicMap4_fderiv_nonpole ha₀_pos hr0_pos hΦT_zero hΦT_gen hΨ_sm hΨ_Ω
      hchart hσ_sm hσ_S2 hΞ_sm with
    ⟨hrfn0_pos, hΨ₀_sm, _hΨ₀r_sm, hΨ₀_mem, hΨ₀_eq_Ξ, hΨ₀_fderiv_nonpole⟩
  have hOpen_sh : IsOpen shellO_S2 := isOpen_shellO_S2
  have hOpen_box : IsOpen (affineGncBox4 r_aff0) := isOpen_affineGncBox4 r_aff0
  have h0_mem : (0 : ℝ) ∈ Ioo (-r_fn0) r_fn0 := ⟨by linarith, hrfn0_pos⟩
  have hΨ₀_Ω : ∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ x ∈ shellO_S2, Ψ₀ r x ∈ Ω :=
    fun r hr x hx => (hΨ₀_mem r hr x hx).2
  let P_dom : Set (ℝ × Vec3) := Ioo (-r_fn0) r_fn0 ×ˢ shellO_S2
  have hOpenP : IsOpen P_dom := isOpen_Ioo.prod hOpen_sh
  have hfd_unc_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry Ψ₀)) P_dom :=
    hΨ₀_sm.fderiv_of_isOpen hOpenP (by simp)
  have hfdx_eq : ∀ p ∈ P_dom, ∀ v : Vec3,
      fderiv ℝ (Ψ₀ p.1) p.2 v = fderiv ℝ (Function.uncurry Ψ₀) p ((0 : ℝ), v) := by
    intro p hp v
    have hd_unc : DifferentiableAt ℝ (Function.uncurry Ψ₀) p :=
      (hΨ₀_sm.contDiffAt (hOpenP.mem_nhds hp)).differentiableAt (by decide)
    have hmk : HasFDerivAt (fun x : Vec3 => (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ Vec3) p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    have hcomp := hd_unc.hasFDerivAt.comp p.2 hmk
    have hcomp' : HasFDerivAt (Ψ₀ p.1)
        ((fderiv ℝ (Function.uncurry Ψ₀) p).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 := hcomp
    rw [hcomp'.fderiv]
    rfl
  let e_ax : Vec3 → Vec3 := fun x => mkVec3 (-x 1) (x 0) 0
  have heax_sm : ContDiff ℝ (⊤ : ℕ∞) e_ax := by
    have heq : e_ax = fun x : Vec3 => (-x 1) • basisVec3 0 + (x 0) • basisVec3 1 := by
      ext x i
      fin_cases i <;> simp [e_ax, mkVec3, basisVec3]
    rw [heq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg).smul contDiff_const).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul contDiff_const)
  let K_p : ℝ × Vec3 → Vec4 := fun p =>
    T (Function.uncurry Ψ₀ p) - Ω_rot • fderiv ℝ (Function.uncurry Ψ₀) p ((0 : ℝ), e_ax p.2)
  have hKp_sm : ContDiffOn ℝ (⊤ : ℕ∞) K_p P_dom :=
    (hT_sm.comp hΨ₀_sm fun p hp => hΨ₀_Ω p.1 hp.1 p.2 hp.2).sub
      ((contDiffOn_const (c := Ω_rot)).smul (hfd_unc_sm.clm_apply
        ((contDiffOn_const (c := (0 : ℝ))).prodMk (heax_sm.comp contDiff_snd).contDiffOn)))
  let B_p : (ℝ × Vec3) × Vec3 → ℝ := fun pu =>
    bilinForm4 (g (Function.uncurry Ψ₀ pu.1)) (K_p pu.1)
      (fderiv ℝ (Function.uncurry Ψ₀) pu.1 ((0 : ℝ), pu.2))
  have hBp_sm : ContDiffOn ℝ (⊤ : ℕ∞) B_p (P_dom ×ˢ (Set.univ : Set Vec3)) := by
    unfold B_p bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    have hg_c : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun pu : (ℝ × Vec3) × Vec3 => g (Function.uncurry Ψ₀ pu.1) μ ν)
        (P_dom ×ˢ (Set.univ : Set Vec3)) :=
      (hg_sm μ ν).comp (hΨ₀_sm.comp contDiff_fst.contDiffOn fun pu hpu => hpu.1)
        fun pu hpu => hΨ₀_Ω pu.1.1 hpu.1.1 pu.1.2 hpu.1.2
    have hK_c : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun pu : (ℝ × Vec3) × Vec3 => K_p pu.1 μ)
        (P_dom ×ˢ (Set.univ : Set Vec3)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn
        (hKp_sm.comp contDiff_fst.contDiffOn fun pu hpu => hpu.1)
    have hfd_c : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun pu : (ℝ × Vec3) × Vec3 =>
          (fderiv ℝ (Function.uncurry Ψ₀) pu.1 ((0 : ℝ), pu.2)) ν)
        (P_dom ×ˢ (Set.univ : Set Vec3)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
        ((hfd_unc_sm.comp contDiff_fst.contDiffOn fun pu hpu => hpu.1).clm_apply
          ((contDiffOn_const (c := (0 : ℝ))).prodMk contDiff_snd.contDiffOn))
    exact (hg_c.mul hK_c).mul hfd_c
  have hBp_eq : ∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ q ∈ shellO_S2, ∀ u : Vec3,
      B_p ((r, q), u) =
        bilinForm4 (g (Ψ₀ r q))
          (T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q (e_ax q))
          (fderiv ℝ (Ψ₀ r) q u) := by
    intro r hr q hq u
    have hp : (r, q) ∈ P_dom := ⟨hr, hq⟩
    dsimp only [B_p, K_p, Function.uncurry]
    rw [← hfdx_eq (r, q) hp (e_ax q), ← hfdx_eq (r, q) hp u]
  let D_mer : Vec3 × Vec3 → ℝ := fun qu =>
    fderiv ℝ B_p ((0, qu.1), qu.2) (((1 : ℝ), (0 : Vec3)), (0 : Vec3))
  have hD_hasDeriv : ∀ q ∈ shellO_S2, ∀ u : Vec3,
      HasDerivAt (fun r => B_p ((r, q), u)) (D_mer (q, u)) 0 := by
    intro q hq u
    have hmem : (((0 : ℝ), q), u) ∈ P_dom ×ˢ (Set.univ : Set Vec3) := ⟨⟨h0_mem, hq⟩, trivial⟩
    have hd : DifferentiableAt ℝ B_p ((0, q), u) :=
      (hBp_sm.contDiffAt ((hOpenP.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by decide)
    have hcurve : HasDerivAt (fun r : ℝ => ((r, q), u))
        (((1 : ℝ), (0 : Vec3)), (0 : Vec3)) (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q)).prodMk
        (hasDerivAt_const (0 : ℝ) u)
    exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
  have hD_cont : ContinuousOn D_mer (shellO_S2 ×ˢ (Set.univ : Set Vec3)) := by
    have hfd_B : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ B_p) (P_dom ×ˢ (Set.univ : Set Vec3)) :=
      hBp_sm.fderiv_of_isOpen (hOpenP.prod isOpen_univ) (by simp)
    have hin_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun qu : Vec3 × Vec3 => (((0 : ℝ), qu.1), qu.2))
        (shellO_S2 ×ˢ (Set.univ : Set Vec3)) :=
      (contDiffOn_const.prodMk contDiff_fst.contDiffOn).prodMk contDiff_snd.contDiffOn
    exact ((hfd_B.comp hin_sm fun qu hqu => ⟨⟨h0_mem, hqu.1⟩, trivial⟩).clm_apply
      contDiffOn_const).continuousOn
  -- Prove D_mer (q, u) = 0 at non-poles |q 2| < 1 with ⟨q, u⟩ = 0 and q 0 u 1 - q 1 u 0 = 0
  have hD_nonpole : ∀ q ∈ unitSphere2, q 2 ∈ Ioo (-1 : ℝ) 1 →
      ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
        D_mer (q, u) = 0 := by
    intro q hq hy₀ u hu hmer
    rcases unitSphere2_eq_sphereChart2 hq with ⟨hy_Icc, hq_eq⟩
    let y₀ := q 2
    let φ₀ := azimuthalAngle2 (q 0) (q 1)
    let e_y := mkVec3 (-y₀ * q 0 / (1 - y₀ ^ 2)) (-y₀ * q 1 / (1 - y₀ ^ 2)) 1
    have hdu := sphere_tangent_decomp_nonpole hq hy₀ hu
    dsimp only at hdu
    rw [hmer, zero_div, zero_smul, add_zero] at hdu
    -- Check B_p ((r, q), e_y) = 2 a₀² y₀ r + G_aff (mkVec4 0 (a₀²(1+y₀²)r) y₀ φ₀) 0 2
    have hBp_ey : ∀ r ∈ Ioo (-r_fn0) r_fn0,
        B_p ((r, q), u) =
          (u 2) * (2 * a₀ ^ 2 * y₀ * r +
            G_aff (mkVec4 0 (a₀ ^ 2 * (1 + y₀ ^ 2) * r) y₀ φ₀) 0 2) := by
      intro r hr
      rw [hBp_eq r hr q (unitSphere2_subset_shellO_S2 hq) u]
      have hfd := hΨ₀_fderiv_nonpole r hr y₀ hy₀ φ₀
      rw [← hq_eq] at hfd
      let z_r := mkVec4 0 (a₀ ^ 2 * (1 + y₀ ^ 2) * r) y₀ φ₀
      have hΨr_eq : Ψ₀ r q = Ξ_aff z_r := by
        conv_lhs => rw [hq_eq]
        exact hΨ₀_eq_Ξ r hr y₀ hy₀ φ₀
      have hfdu_r : fderiv ℝ (Ψ₀ r) q u = (u 2) • fderiv ℝ (Ψ₀ r) q e_y := by
        conv_lhs => rw [hdu]
        rw [map_smul]
      have hKp_r : T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q (e_ax q) =
          fderiv ℝ Ξ_aff z_r (basisVec4 0) := hfd.2.2.2
      have hd_Ξr : DifferentiableAt ℝ Ξ_aff z_r :=
        (hΞ_sm.contDiffAt (hOpen_box.mem_nhds hfd.1)).differentiableAt (by decide)
      have hg01 : bilinForm4 (g (Ξ_aff z_r))
          (fderiv ℝ Ξ_aff z_r (basisVec4 0)) (fderiv ℝ Ξ_aff z_r (basisVec4 1)) = 1 := by
        have h : pullbackSym2_4 Ξ_aff g z_r 0 1 = 1 := hG_gauge z_r hfd.1
        rwa [pullbackSym2_4_eq_bilinForm4 hd_Ξr 0 1] at h
      have hg02 : bilinForm4 (g (Ξ_aff z_r))
          (fderiv ℝ Ξ_aff z_r (basisVec4 0)) (fderiv ℝ Ξ_aff z_r (basisVec4 2)) =
          G_aff z_r 0 2 :=
        (pullbackSym2_4_eq_bilinForm4 hd_Ξr 0 2).symm
      rw [hfdu_r, hKp_r, hΨr_eq, hfd.2.1,
          bilinForm4_smul_right, bilinForm4_add_right, bilinForm4_smul_right,
          hg01, hg02]
      ring
    -- Compute r-derivative of 2 a₀² y₀ r + G_aff (mkVec4 0 (a₀²(1+y₀²)r) y₀ φ₀) 0 2 at r = 0
    let z_0 := mkVec4 0 0 y₀ φ₀
    have hz0_mem : z_0 ∈ affineGncBox4 r_aff0 := by
      refine ⟨?_, ?_⟩
      · dsimp only [z_0]; rw [mkVec4_one]; exact ⟨by linarith, hr0_pos⟩
      · dsimp only [z_0]; rw [mkVec4_two]; exact hy₀
    have hz0_1 : z_0 1 = 0 := by simp [z_0]
    have hz0_2 : z_0 2 = y₀ := by simp [z_0]
    let γ_r : ℝ → Vec4 := fun r => mkVec4 0 (a₀ ^ 2 * (1 + y₀ ^ 2) * r) y₀ φ₀
    have hγr_0 : γ_r 0 = z_0 := by
      refine vec4_ext ?_ ?_ ?_ ?_ <;> simp [γ_r, z_0]
    have hγr_d : HasDerivAt γ_r ((a₀ ^ 2 * (1 + y₀ ^ 2)) • basisVec4 1) (0 : ℝ) := by
      have hlin : HasDerivAt (fun r : ℝ => a₀ ^ 2 * (1 + y₀ ^ 2) * r)
          (a₀ ^ 2 * (1 + y₀ ^ 2)) (0 : ℝ) := by
        have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (a₀ ^ 2 * (1 + y₀ ^ 2))
        have hval : a₀ ^ 2 * (1 + y₀ ^ 2) * 1 = a₀ ^ 2 * (1 + y₀ ^ 2) := by ring
        rwa [hval] at h1
      have hd := hasDerivAt_mkVec4 (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hlin
        (hasDerivAt_const (0 : ℝ) y₀) (hasDerivAt_const (0 : ℝ) φ₀)
      simpa only [zero_smul, zero_add, add_zero] using hd
    have hd_G02 : DifferentiableAt ℝ (fun w => G_aff w 0 2) (γ_r 0) := by
      rw [hγr_0]
      exact ((hG_sm 0 2).contDiffAt (hOpen_box.mem_nhds hz0_mem)).differentiableAt (by decide)
    have hd_Gcomp : HasDerivAt (fun r => G_aff (γ_r r) 0 2)
        ((a₀ ^ 2 * (1 + y₀ ^ 2)) * pderiv4 1 (fun w => G_aff w 0 2) z_0) (0 : ℝ) := by
      have h1 := hd_G02.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγr_d
      rw [hγr_0, map_smul, smul_eq_mul] at h1
      exact h1
    have hd_lin : HasDerivAt (fun r : ℝ => 2 * a₀ ^ 2 * y₀ * r) (2 * a₀ ^ 2 * y₀) (0 : ℝ) := by
      have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (2 * a₀ ^ 2 * y₀)
      have hval : 2 * a₀ ^ 2 * y₀ * 1 = 2 * a₀ ^ 2 * y₀ := by ring
      rwa [hval] at h1
    have hd_rhs := (hd_lin.fun_add hd_Gcomp).const_mul (u 2)
    have hp1_val : pderiv4 1 (fun w => G_aff w 0 2) z_0 = -2 * y₀ / (1 + y₀ ^ 2) := by
      have h1 := hG_shift z_0 hz0_mem hz0_1
      rw [hz0_2, hhy_nhek y₀ hy_Icc] at h1
      exact h1
    have hval0 : (u 2) * (2 * a₀ ^ 2 * y₀ +
        (a₀ ^ 2 * (1 + y₀ ^ 2)) * pderiv4 1 (fun w => G_aff w 0 2) z_0) = 0 := by
      rw [hp1_val]
      have h1_ne : (1 : ℝ) + y₀ ^ 2 ≠ 0 := by positivity
      field_simp [h1_ne]; ring
    rw [hval0] at hd_rhs
    have hev_r : (fun r => B_p ((r, q), u)) =ᶠ[𝓝 (0 : ℝ)]
        fun r => (u 2) * (2 * a₀ ^ 2 * y₀ * r + G_aff (γ_r r) 0 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with r hr using hBp_ey r hr
    exact ((hD_hasDeriv q (unitSphere2_subset_shellO_S2 hq) u).congr_of_eventuallyEq
      hev_r.symm).unique hd_rhs
  -- Extend D_mer (q, u) = 0 to poles q 2 = ±1 by continuity along a meridian approaching the pole
  intro q hq u hu hmer
  have hD_goal : D_mer (q, u) = 0 := by
    by_cases hy_lt : |q 2| < 1
    · exact hD_nonpole q hq (abs_lt.mp hy_lt) u hu hmer
    · let σ_z : ℝ := if 0 ≤ q 2 then 1 else -1
      have hsum := unitSphere2_coords_sq_sum hq
      have hq2_sq : (q 2) ^ 2 = 1 := by
        have hle : (q 2) ^ 2 ≤ 1 := by nlinarith only [hsum, sq_nonneg (q 0), sq_nonneg (q 1)]
        have hge : 1 ≤ |q 2| := not_lt.mp hy_lt
        nlinarith only [hle, hge, sq_abs (q 2)]
      have hq0 : q 0 = 0 := by nlinarith only [hsum, hq2_sq, sq_nonneg (q 0), sq_nonneg (q 1)]
      have hq1 : q 1 = 0 := by nlinarith only [hsum, hq2_sq, sq_nonneg (q 0), sq_nonneg (q 1)]
      have hq2_eq : q 2 = σ_z := by
        dsimp only [σ_z]
        by_cases hnn : 0 ≤ q 2
        · rw [ite_eq_left hnn]; nlinarith only [hq2_sq, hnn]
        · rw [ite_eq_right hnn]; have hneg : q 2 < 0 := not_le.mp hnn; nlinarith only [hq2_sq, hneg]
      have hu2 : u 2 = 0 := by
        rw [PiLp.inner_apply] at hu
        simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, hq0, hq1, hq2_eq] at hu
        have hσ_ne : σ_z ≠ 0 := by dsimp only [σ_z]; split_ifs <;> norm_num
        have hu' : u 2 * σ_z = 0 := by linarith
        exact (mul_eq_zero.mp hu').resolve_right hσ_ne
      let α := azimuthalAngle2 (u 0) (u 1)
      let r_u := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)
      have hcs_u := azimuthalAngle2_cos_sin (u 0) (u 1)
      let ε_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
      let q_seq : ℕ → Vec3 := fun n =>
        mkVec3 ((-σ_z) * Real.sin (ε_seq n) * Real.cos α)
               ((-σ_z) * Real.sin (ε_seq n) * Real.sin α)
               (σ_z * Real.cos (ε_seq n))
      let u_seq : ℕ → Vec3 := fun n =>
        mkVec3 (r_u * Real.cos (ε_seq n) * Real.cos α)
               (r_u * Real.cos (ε_seq n) * Real.sin α)
               (r_u * Real.sin (ε_seq n))
      have hε_tend : Tendsto ε_seq atTop (𝓝 0) := by
        simpa only [ε_seq, zero_div] using
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      have hq_tend : Tendsto q_seq atTop (𝓝 q) := by
        refine tendsto_mkVec3 ?_ ?_ ?_
        · rw [hq0]
          have hc : Continuous fun t : ℝ => (-σ_z) * Real.sin t * Real.cos α :=
            (continuous_const.mul Real.continuous_sin).mul continuous_const
          simpa [Function.comp_def] using (hc.tendsto 0).comp hε_tend
        · rw [hq1]
          have hc : Continuous fun t : ℝ => (-σ_z) * Real.sin t * Real.sin α :=
            (continuous_const.mul Real.continuous_sin).mul continuous_const
          simpa [Function.comp_def] using (hc.tendsto 0).comp hε_tend
        · rw [hq2_eq]
          have hc : Continuous fun t : ℝ => σ_z * Real.cos t :=
            continuous_const.mul Real.continuous_cos
          simpa [Function.comp_def] using (hc.tendsto 0).comp hε_tend
      have hu_tend : Tendsto u_seq atTop (𝓝 u) := by
        refine tendsto_mkVec3 ?_ ?_ ?_
        · have hc : Continuous fun t : ℝ => r_u * Real.cos t * Real.cos α :=
            (continuous_const.mul Real.continuous_cos).mul continuous_const
          simpa [Function.comp_def, hcs_u.1, r_u, α] using (hc.tendsto 0).comp hε_tend
        · have hc : Continuous fun t : ℝ => r_u * Real.cos t * Real.sin α :=
            (continuous_const.mul Real.continuous_cos).mul continuous_const
          simpa [Function.comp_def, hcs_u.2, r_u, α] using (hc.tendsto 0).comp hε_tend
        · rw [hu2]
          have hc : Continuous fun t : ℝ => r_u * Real.sin t :=
            continuous_const.mul Real.continuous_sin
          simpa [Function.comp_def] using (hc.tendsto 0).comp hε_tend
      have hseq0 : ∀ n : ℕ, D_mer (q_seq n, u_seq n) = 0 := by
        intro n
        have hσ_sq : σ_z ^ 2 = 1 := by dsimp only [σ_z]; split_ifs <;> norm_num
        have hε_pos : 0 < ε_seq n := by dsimp only [ε_seq]; positivity
        have hε_lt : ε_seq n < Real.pi := by
          have h1 : ε_seq n ≤ 1 / 2 := by
            dsimp only [ε_seq]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [Real.two_le_pi]
        have hsin_pos : 0 < Real.sin (ε_seq n) := Real.sin_pos_of_pos_of_lt_pi hε_pos hε_lt
        have hqn_S2 : q_seq n ∈ unitSphere2 := by
          change ‖q_seq n‖ = 1
          have hsq : ‖q_seq n‖ ^ 2 = 1 := by
            rw [PiLp.norm_sq_eq_of_L2]
            dsimp only [q_seq]
            simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
              mkVec3_zero, mkVec3_one, mkVec3_two]
            have hcs1 := Real.cos_sq_add_sin_sq (ε_seq n)
            have hcs2 := Real.cos_sq_add_sin_sq α
            calc ((-σ_z) * Real.sin (ε_seq n) * Real.cos α) ^ 2 +
                  ((-σ_z) * Real.sin (ε_seq n) * Real.sin α) ^ 2 +
                  (σ_z * Real.cos (ε_seq n)) ^ 2
                = σ_z ^ 2 * (Real.sin (ε_seq n) ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) +
                    Real.cos (ε_seq n) ^ 2) := by ring
              _ = 1 := by rw [hσ_sq, hcs2, mul_one, one_mul]; linarith
          nlinarith only [norm_nonneg (q_seq n), hsq]
        have hqn_Ioo : (q_seq n) 2 ∈ Ioo (-1 : ℝ) 1 := by
          have hsum_n := unitSphere2_coords_sq_sum hqn_S2
          have hcs_α := Real.cos_sq_add_sin_sq α
          have hxy_pos : 0 < ((q_seq n) 0) ^ 2 + ((q_seq n) 1) ^ 2 := by
            dsimp only [q_seq]; rw [mkVec3_zero, mkVec3_one]
            have h1 : ((-σ_z) * Real.sin (ε_seq n) * Real.cos α) ^ 2 +
                ((-σ_z) * Real.sin (ε_seq n) * Real.sin α) ^ 2 =
                σ_z ^ 2 * Real.sin (ε_seq n) ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
            rw [h1, hσ_sq, hcs_α, one_mul, mul_one]
            exact sq_pos_of_pos hsin_pos
          have hlt : ((q_seq n) 2) ^ 2 < 1 := by nlinarith only [hsum_n, hxy_pos]
          exact ⟨by nlinarith only [hlt], by nlinarith only [hlt]⟩
        have hun_orth : @inner ℝ Vec3 _ (q_seq n) (u_seq n) = 0 := by
          rw [PiLp.inner_apply]
          dsimp only [q_seq, u_seq]
          simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
            mkVec3_zero, mkVec3_one, mkVec3_two]
          have hcs_α := Real.cos_sq_add_sin_sq α
          calc (r_u * Real.cos (ε_seq n) * Real.cos α) *
                  ((-σ_z) * Real.sin (ε_seq n) * Real.cos α) +
                (r_u * Real.cos (ε_seq n) * Real.sin α) *
                  ((-σ_z) * Real.sin (ε_seq n) * Real.sin α) +
                (r_u * Real.sin (ε_seq n)) * (σ_z * Real.cos (ε_seq n))
              = (-σ_z) * r_u * Real.sin (ε_seq n) * Real.cos (ε_seq n) *
                  (Real.cos α ^ 2 + Real.sin α ^ 2) +
                σ_z * r_u * Real.sin (ε_seq n) * Real.cos (ε_seq n) := by ring
            _ = 0 := by rw [hcs_α]; ring
        have hun_mer : (q_seq n) 0 * (u_seq n) 1 - (q_seq n) 1 * (u_seq n) 0 = 0 := by
          dsimp only [q_seq, u_seq]
          rw [mkVec3_zero, mkVec3_one, mkVec3_one, mkVec3_zero]
          ring
        exact hD_nonpole (q_seq n) hqn_S2 hqn_Ioo (u_seq n) hun_orth hun_mer
      have hDc : ContinuousAt D_mer (q, u) :=
        hD_cont.continuousAt ((hOpen_sh.prod isOpen_univ).mem_nhds
          ⟨unitSphere2_subset_shellO_S2 hq, trivial⟩)
      have htend := hDc.tendsto.comp (hq_tend.prodMk_nhds hu_tend)
      have hfn0 : (D_mer ∘ fun n => (q_seq n, u_seq n)) = fun _ => (0 : ℝ) := funext hseq0
      rw [hfn0] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
  have hq_sh : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq
  have hd := hD_hasDeriv q hq_sh u
  rw [hD_goal] at hd
  have hev : (fun r => B_p ((r, q), u)) =ᶠ[𝓝 (0 : ℝ)]
      fun r => bilinForm4 (g (Ψ₀ r q))
        (T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q (e_ax q))
        (fderiv ℝ (Ψ₀ r) q u) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with r hr using hBp_eq r hr q hq_sh u
  exact hd.congr_of_eventuallyEq hev.symm

lemma nhekBoostedGeodesicMap4_properties
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4} {Ω : Set Vec4}
    {Φ_tilde : ℝ → Vec3 → Vec3} {m : ℝ → Vec3}
    {Ψ_aff : ℝ → Vec3 → Vec4} {s_of_y P h_y : ℝ → ℝ}
    {p_minus p_plus : Vec3} {r_aff0 R_0_sq a₀ Ω_rot L_mer : ℝ}
    (ha₀_pos : 0 < a₀) (hr0_pos : 0 < r_aff0) (hR0_a0 : R_0_sq = 2 * a₀ ^ 2)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hg_symm : ∀ x ∈ Ω, (g x).IsSymm)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T Ω)
    (hΦT_zero : ∀ x ∈ Ω, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ Ω, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hOpen_Ω : IsOpen Ω)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_aff) (Ioo (-r_aff0) r_aff0 ×ˢ shellO_S2))
    (hΨ_Ω : ∀ r ∈ Ioo (-r_aff0) r_aff0, ∀ x ∈ shellO_S2, Ψ_aff r x ∈ Ω)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_poles : ∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus)
    (hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2)
    (hm_0 : m 0 = p_minus) (hm_L : m L_mer = p_plus)
    (hs_neg1 : s_of_y (-1) = 0) (hs_pos1 : s_of_y 1 = L_mer)
    (hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) shellO_S2)
    (hσ_S2 : ∀ x ∈ shellO_S2, nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus x ∈ unitSphere2)
    (hP_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2))
    (hhy_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2))
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot)
      (affineGncBox4 r_aff0))
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w => pullbackSym2_4 (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot) g w α β)
      (affineGncBox4 r_aff0))
    (hG_gauge : ∀ z ∈ affineGncBox4 r_aff0,
      let G_aff := pullbackSym2_4 (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot) g
      G_aff z 0 1 = 1)
    (hG_hor : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      let G_aff := pullbackSym2_4 (corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot) g
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2)) :
    let σ_S2 := nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus
    let r_fn0 := r_aff0 / (3 * a₀ ^ 2)
    let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
    0 < r_fn0 ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r_fn0) r_fn0 ×ˢ shellO_S2) ∧
    (∀ r ∈ Ioo (-r_fn0) r_fn0, ∀ x ∈ shellO_S2,
      nhekBoostScale3 a₀ x * r ∈ Ioo (-r_aff0) r_aff0 ∧ Ψ₀ r x ∈ Ω) ∧
    (∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0)) ∧
    (∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (g (Ψ₀ r q))
          (T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q (mkVec3 (-q 1) (q 0) 0))
          (fderiv ℝ (Ψ₀ r) q u))
        0 0) := by
  have hchart := nhekSphereMap3_sphereChart2 hΦ_add_2pi hΦ_poles hm_S2 hm_0 hm_L hs_neg1 hs_pos1
  rcases nhekBoostedGeodesicMap4_fderiv_nonpole ha₀_pos hr0_pos hΦT_zero hΦT_gen hΨ_sm hΨ_Ω
      hchart hσ_sm hσ_S2 hΞ_sm with
    ⟨hrfn0_pos, hΨ₀_sm, _, hΨ₀_mem, _, _⟩
  exact ⟨hrfn0_pos, hΨ₀_sm, hΨ₀_mem,
    nhekBoostedGeodesicMap4_section_metric ha₀_pos hr0_pos hR0_a0 hg_sm hg_symm
      hΦT_zero hΦT_gen hOpen_Ω hΨ_sm hΨ_Ω hchart hσ_sm hσ_S2 hP_nhek hΞ_sm
      (fun z hz hz1 => ⟨(hG_hor z hz hz1).1, (hG_hor z hz hz1).2.1, (hG_hor z hz hz1).2.2.1⟩),
    nhekBoostedGeodesicMap4_meridian_shift_deriv ha₀_pos hr0_pos hg_sm hT_sm
      hΦT_zero hΦT_gen hΨ_sm hΨ_Ω hchart hσ_sm hσ_S2 hhy_nhek hΞ_sm hG_sm hG_gauge
      (fun z hz hz1 => (hG_hor z hz hz1).2.2.2)⟩

/-! ### 4. Global Bijectivity `BijOn σ_S2 unitSphere2 unitSphere2` and Master NHEK Horizon Calibration Package -/

/-- Global bijectivity `BijOn σ_S2 unitSphere2 unitSphere2` of the pole-free `C^∞` NHEK sphere map
`σ_S2 = nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus`. Since `F_3(x) = ‖x‖² • σ_S2 x` has
invertible differential at every `q ∈ unitSphere2` (from the nondegenerate NHEK cross-section
pullback metric) and preserves `unitSphere2`, fiber cardinality over connected `unitSphere2` is
clopen and equals `1` at the south pole `p_minus`. -/
lemma bijOn_nhekSphereMap3_unitSphere2
    {g : Sym2Field4} {ι_HI : Vec3 → Vec4}
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3}
    {m J_perp : ℝ → Vec3} {R_jac s_of_y : ℝ → ℝ}
    {p_minus p_plus : Vec3} {a₀ L_mer : ℝ}
    (ha₀_pos : 0 < a₀)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι_HI)
    (hp_ne_poles : p_minus ≠ p_plus)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2, Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_poles : ∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus)
    (hΦ_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι_HI (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι_HI q) u w)
    (hZ_minus : Z_rad p_minus = 0)
    (hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2)
    (hm_0 : m 0 = p_minus) (hm_L : m L_mer = p_plus)
    (hJ_unit : ∀ s : ℝ, bilin3 (cylMetricMat3 g ι_HI (m s)) (J_perp s) (J_perp s) = 1)
    (hZ_along_rot : ∀ θ s : ℝ,
      Z_rad (Φ_tilde θ (m s)) = R_jac s • (fderiv ℝ (Φ_tilde θ) (m s) (J_perp s)))
    (hR_pos_Ioo : ∀ s ∈ Ioo 0 L_mer, 0 < R_jac s)
    (hs_neg1 : s_of_y (-1) = 0) (hs_pos1 : s_of_y 1 = L_mer)
    (hs_maps_Ioo : MapsTo s_of_y (Ioo (-1 : ℝ) 1) (Ioo 0 L_mer))
    (hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) shellO_S2)
    (hσ_S2 : ∀ x ∈ shellO_S2, nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus x ∈ unitSphere2)
    (hσ_surj : SurjOn (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) unitSphere2 unitSphere2)
    (hsec_metric : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (ι_HI (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus q)))
        (fderiv ℝ (ι_HI ∘ nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) q u)
        (fderiv ℝ (ι_HI ∘ nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0)) :
    BijOn (nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus) unitSphere2 unitSphere2 := by
  let σ_S2 := nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus
  have hOpen_sh : IsOpen shellO_S2 := isOpen_shellO_S2
  have hchart := nhekSphereMap3_sphereChart2 hΦ_add_2pi hΦ_poles hm_S2 hm_0 hm_L hs_neg1 hs_pos1
  let sqN : Vec3 → ℝ := fun x => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
  have hsqN_eq : ∀ x : Vec3, sqN x = ‖x‖ ^ 2 := by
    intro x; rw [PiLp.norm_sq_eq_of_L2]
    simp [sqN, Fin.sum_univ_three]
  have hsqN_sm : ContDiff ℝ (⊤ : ℕ∞) sqN :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2)
  have hsqN_deriv : ∀ (x v : Vec3),
      HasDerivAt (fun t : ℝ => sqN (x + t • v)) (2 * @inner ℝ Vec3 _ x v) 0 := by
    intro x v
    have hfn : (fun t : ℝ => sqN (x + t • v)) =
        fun t : ℝ => (x 0 + t * v 0) ^ 2 + (x 1 + t * v 1) ^ 2 + (x 2 + t * v 2) ^ 2 := by
      ext t; simp [sqN]
    rw [hfn]
    have hd0 : HasDerivAt (fun t : ℝ => (x 0 + t * v 0) ^ 2) (2 * (x 0 * v 0)) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (x 0)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v 0))).fun_pow 2
      have hv : (2 : ℕ) * (x 0 + id (0 : ℝ) * v 0) ^ (2 - 1) * (0 + 1 * v 0) = 2 * (x 0 * v 0) := by
        dsimp; ring
      rwa [hv] at h1
    have hd1 : HasDerivAt (fun t : ℝ => (x 1 + t * v 1) ^ 2) (2 * (x 1 * v 1)) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (x 1)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v 1))).fun_pow 2
      have hv : (2 : ℕ) * (x 1 + id (0 : ℝ) * v 1) ^ (2 - 1) * (0 + 1 * v 1) = 2 * (x 1 * v 1) := by
        dsimp; ring
      rwa [hv] at h1
    have hd2 : HasDerivAt (fun t : ℝ => (x 2 + t * v 2) ^ 2) (2 * (x 2 * v 2)) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (x 2)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v 2))).fun_pow 2
      have hv : (2 : ℕ) * (x 2 + id (0 : ℝ) * v 2) ^ (2 - 1) * (0 + 1 * v 2) = 2 * (x 2 * v 2) := by
        dsimp; ring
      rwa [hv] at h1
    have hsum := (hd0.fun_add hd1).fun_add hd2
    have hval : 2 * (x 0 * v 0) + 2 * (x 1 * v 1) + 2 * (x 2 * v 2) =
        2 * @inner ℝ Vec3 _ x v := by
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      ring
    rwa [hval] at hsum
  let F_3 : Vec3 → Vec3 := fun x => sqN x • σ_S2 x
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_3 shellO_S2 :=
    hsqN_sm.contDiffOn.smul hσ_sm
  have hF_eq_S2 : ∀ q ∈ unitSphere2, F_3 q = σ_S2 q := by
    intro q hq
    have h1 : sqN q = 1 := by rw [hsqN_eq, show ‖q‖ = 1 from hq, one_pow]
    dsimp only [F_3]; rw [h1, one_smul]
  have hF_mem_S2_iff : ∀ x ∈ shellO_S2, F_3 x ∈ unitSphere2 ↔ x ∈ unitSphere2 := by
    intro x hx
    change ‖sqN x • σ_S2 x‖ = 1 ↔ ‖x‖ = 1
    rw [norm_smul, hsqN_eq, Real.norm_of_nonneg (sq_nonneg ‖x‖),
        show ‖σ_S2 x‖ = 1 from hσ_S2 x hx, mul_one]
    constructor
    · intro h1; nlinarith only [norm_nonneg x, h1]
    · intro h1; rw [h1, one_pow]
  -- Local bijection property of F_3 around every q₀ ∈ unitSphere2
  have hloc : ∀ q₀ ∈ unitSphere2, ∀ W : Set Vec3, IsOpen W → q₀ ∈ W → W ⊆ shellO_S2 →
      ∃ U V : Set Vec3, IsOpen U ∧ IsOpen V ∧ q₀ ∈ U ∧ U ⊆ W ∧ σ_S2 q₀ ∈ V ∧
        InjOn F_3 U ∧ ∀ y ∈ V, ∃ x ∈ U, F_3 x = y := by
    intro q₀ hq₀ W hOpenW hq₀_W hW_sub
    have hq₀_sh : q₀ ∈ shellO_S2 := hW_sub hq₀_W
    have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F_3 q₀ := hF_sm.contDiffAt (hOpen_sh.mem_nhds hq₀_sh)
    have hσ_at : DifferentiableAt ℝ σ_S2 q₀ :=
      (hσ_sm.contDiffAt (hOpen_sh.mem_nhds hq₀_sh)).differentiableAt (by decide)
    have hdF_at : DifferentiableAt ℝ F_3 q₀ := hF_at.differentiableAt (by decide)
    have hsq_q₀ : sqN q₀ = 1 := by rw [hsqN_eq, show ‖q₀‖ = 1 from hq₀, one_pow]
    have hlin_at : ∀ (x u : Vec3), HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
      intro x u
      have h1 := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const u)
      simpa only [id_eq, zero_add, one_smul] using h1
    have hfd_F : ∀ v : Vec3,
        fderiv ℝ F_3 q₀ v = (2 * @inner ℝ Vec3 _ q₀ v) • σ_S2 q₀ + fderiv ℝ σ_S2 q₀ v := by
      intro v
      let γ : ℝ → Vec3 := fun t => q₀ + t • v
      have hγ0 : γ 0 = q₀ := by simp [γ]
      have hdF_γ : DifferentiableAt ℝ F_3 (γ 0) := by rwa [hγ0]
      have hdσ_γ : DifferentiableAt ℝ σ_S2 (γ 0) := by rwa [hγ0]
      have hlhs : HasDerivAt (fun t : ℝ => F_3 (γ t)) (fderiv ℝ F_3 q₀ v) 0 := by
        have h1 := hdF_γ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hlin_at q₀ v)
        rwa [hγ0] at h1
      have hdσ : HasDerivAt (fun t : ℝ => σ_S2 (γ t)) (fderiv ℝ σ_S2 q₀ v) 0 := by
        have h1 := hdσ_γ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hlin_at q₀ v)
        rwa [hγ0] at h1
      have hrhs : HasDerivAt (fun t : ℝ => F_3 (γ t))
          ((2 * @inner ℝ Vec3 _ q₀ v) • σ_S2 q₀ + fderiv ℝ σ_S2 q₀ v) 0 := by
        have h1 := (hsqN_deriv q₀ v).smul hdσ
        have hval : (1 : ℝ) • fderiv ℝ σ_S2 q₀ v + (2 * @inner ℝ Vec3 _ q₀ v) • σ_S2 q₀ =
            (2 * @inner ℝ Vec3 _ q₀ v) • σ_S2 q₀ + fderiv ℝ σ_S2 q₀ v := by
          rw [one_smul, add_comm]
        change HasDerivAt (fun t : ℝ => sqN (γ t) • σ_S2 (γ t))
          (sqN (γ 0) • fderiv ℝ σ_S2 q₀ v + (2 * @inner ℝ Vec3 _ q₀ v) • σ_S2 (γ 0)) 0 at h1
        rwa [hγ0, hsq_q₀, hval] at h1
      exact hlhs.unique hrhs
    have hfd_σ_orth : ∀ v : Vec3, @inner ℝ Vec3 _ (σ_S2 q₀) (fderiv ℝ σ_S2 q₀ v) = 0 := by
      intro v
      let γ : ℝ → Vec3 := fun t => q₀ + t • v
      have hγ0 : γ 0 = q₀ := by simp [γ]
      have hdσ_γ : DifferentiableAt ℝ σ_S2 (γ 0) := by rwa [hγ0]
      have hdσ : HasDerivAt (fun t : ℝ => σ_S2 (γ t)) (fderiv ℝ σ_S2 q₀ v) 0 := by
        have h1 := hdσ_γ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hlin_at q₀ v)
        rwa [hγ0] at h1
      have hsqN_fd : DifferentiableAt ℝ sqN (σ_S2 (γ 0)) :=
        (hsqN_sm.differentiable (by decide)).differentiableAt
      have h1 : HasDerivAt (fun t : ℝ => sqN (σ_S2 (γ t)))
          (fderiv ℝ sqN (σ_S2 q₀) (fderiv ℝ σ_S2 q₀ v)) 0 := by
        have hc := hsqN_fd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdσ
        rwa [hγ0] at hc
      have h2 : fderiv ℝ sqN (σ_S2 q₀) (fderiv ℝ σ_S2 q₀ v) =
          2 * @inner ℝ Vec3 _ (σ_S2 q₀) (fderiv ℝ σ_S2 q₀ v) := by
        let w := fderiv ℝ σ_S2 q₀ v
        let γ_w : ℝ → Vec3 := fun t => σ_S2 q₀ + t • w
        have hγw0 : γ_w 0 = σ_S2 q₀ := by simp [γ_w]
        have hsqN_w : DifferentiableAt ℝ sqN (γ_w 0) :=
          (hsqN_sm.differentiable (by decide)).differentiableAt
        have ha : HasDerivAt (fun t : ℝ => sqN (γ_w t))
            (fderiv ℝ sqN (σ_S2 q₀) w) 0 := by
          have hc := hsqN_w.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hlin_at (σ_S2 q₀) w)
          rwa [hγw0] at hc
        exact ha.unique (hsqN_deriv (σ_S2 q₀) w)
      rw [h2] at h1
      have hev : (fun t : ℝ => sqN (σ_S2 (γ t))) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
        have hcont : Continuous γ :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hmem0 : (0 : ℝ) ∈ γ ⁻¹' shellO_S2 := by
          change γ 0 ∈ shellO_S2; rwa [hγ0]
        filter_upwards [(hOpen_sh.preimage hcont).mem_nhds hmem0] with t ht
        rw [hsqN_eq, show ‖σ_S2 (γ t)‖ = 1 from hσ_S2 _ ht, one_pow]
      have h0 := (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      linarith
    have hinj_L : Function.Injective (fderiv ℝ F_3 q₀) := by
      intro v₁ v₂ hEq
      let v := v₁ - v₂
      have hv0 : fderiv ℝ F_3 q₀ v = 0 := by
        dsimp only [v]; rw [map_sub, hEq, sub_self]
      rw [hfd_F v] at hv0
      have hinner_0 : @inner ℝ Vec3 _ q₀ v = 0 := by
        have hi := congr_arg (@inner ℝ Vec3 _ (σ_S2 q₀)) hv0
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
            show ‖σ_S2 q₀‖ = 1 from hσ_S2 q₀ hq₀_sh, hfd_σ_orth v, inner_zero_right] at hi
        linarith
      rw [hinner_0, mul_zero, zero_smul, zero_add] at hv0
      have hcomp_fd : fderiv ℝ (ι_HI ∘ σ_S2) q₀ v = 0 := by
        have hd_ι : DifferentiableAt ℝ ι_HI (σ_S2 q₀) :=
          (hι_sm.differentiable (by decide)).differentiableAt
        have hc := hd_ι.hasFDerivAt.comp q₀ hσ_at.hasFDerivAt
        rw [hc.fderiv, ContinuousLinearMap.comp_apply, hv0, map_zero]
      have hm0 := hsec_metric q₀ hq₀ v v hinner_0 hinner_0
      rw [hcomp_fd] at hm0
      have hbf0 : bilinForm4 (g (ι_HI (σ_S2 q₀))) 0 0 = 0 := by unfold bilinForm4; simp
      rw [hbf0] at hm0
      have hc1_pos : 0 < a₀ ^ 2 * (1 + (q₀ 2) ^ 2) := by positivity
      have hc2_nn : 0 ≤ a₀ ^ 2 * ((3 + (q₀ 2) ^ 2) / (1 + (q₀ 2) ^ 2)) *
          (q₀ 0 * v 1 - q₀ 1 * v 0) * (q₀ 0 * v 1 - q₀ 1 * v 0) := by
        have h1 : 0 ≤ a₀ ^ 2 * ((3 + (q₀ 2) ^ 2) / (1 + (q₀ 2) ^ 2)) := by positivity
        have h2 : 0 ≤ (q₀ 0 * v 1 - q₀ 1 * v 0) ^ 2 := sq_nonneg _
        nlinarith only [h1, h2]
      have hvv_nn : 0 ≤ @inner ℝ Vec3 _ v v := real_inner_self_nonneg
      have hvv0 : @inner ℝ Vec3 _ v v = 0 := by nlinarith only [hm0, hc1_pos, hc2_nn, hvv_nn]
      have hv_eq0 : v = 0 := inner_self_eq_zero.mp hvv0
      exact sub_eq_zero.mp hv_eq0
    let L_eq : Vec3 ≃L[ℝ] Vec3 :=
      (LinearEquiv.ofBijective (fderiv ℝ F_3 q₀).toLinearMap
        ⟨hinj_L, LinearMap.injective_iff_surjective.mp hinj_L⟩).toContinuousLinearEquiv
    have hd_equiv : HasFDerivAt F_3 (L_eq : Vec3 →L[ℝ] Vec3) q₀ := by
      have hcoe : (L_eq : Vec3 →L[ℝ] Vec3) = fderiv ℝ F_3 q₀ :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hcoe]
      exact hdF_at.hasFDerivAt
    let e₀ := hF_at.toOpenPartialHomeomorph F_3 hd_equiv (by simp)
    let e := e₀.restrOpen W hOpenW
    have hq₀_src : q₀ ∈ e.source :=
      ⟨hF_at.mem_toOpenPartialHomeomorph_source hd_equiv (by simp), hq₀_W⟩
    have hσ_tgt : σ_S2 q₀ ∈ e.target := by
      have hm := e.map_source hq₀_src
      change F_3 q₀ ∈ e.target at hm
      rwa [hF_eq_S2 q₀ hq₀] at hm
    refine ⟨e.source, e.target, e.open_source, e.open_target, hq₀_src,
      fun _ hx => hx.2, hσ_tgt, e.injOn, fun y hy => ⟨e.symm y, e.map_target hy, e.right_inv hy⟩⟩
  -- Unique preimage of p_minus on unitSphere2
  have hp_minus_unique : ∀ q ∈ unitSphere2, σ_S2 q = p_minus → q = mkVec3 0 0 (-1) := by
    intro q hq hEq
    rcases unitSphere2_eq_sphereChart2 hq with ⟨hy_Icc, hq_eq⟩
    have h1 : σ_S2 q = Φ_tilde (azimuthalAngle2 (q 0) (q 1)) (m (s_of_y (q 2))) := by
      conv_lhs => rw [hq_eq]
      exact hchart (q 2) hy_Icc (azimuthalAngle2 (q 0) (q 1))
    rw [h1] at hEq
    let φ := azimuthalAngle2 (q 0) (q 1)
    let s := s_of_y (q 2)
    have hZ_eq : Z_rad (Φ_tilde φ (m s)) = 0 := by rw [hEq, hZ_minus]
    rw [hZ_along_rot φ s] at hZ_eq
    have hnormZ : bilin3 (cylMetricMat3 g ι_HI (Φ_tilde φ (m s)))
        (R_jac s • fderiv ℝ (Φ_tilde φ) (m s) (J_perp s))
        (R_jac s • fderiv ℝ (Φ_tilde φ) (m s) (J_perp s)) = 0 := by
      rw [hZ_eq]; unfold bilin3; simp
    rw [bilin3_smul_left, bilin3_smul_right,
        hΦ_iso φ (m s) (unitSphere2_subset_shellO_S2 (hm_S2 s)), hJ_unit s, mul_one] at hnormZ
    have hR0 : R_jac s = 0 := by nlinarith only [hnormZ]
    have hnot_Ioo : q 2 ∉ Ioo (-1 : ℝ) 1 := by
      intro hy_Ioo
      have hs_pos := hR_pos_Ioo s (hs_maps_Ioo hy_Ioo)
      linarith
    have hy_cases : q 2 = -1 ∨ q 2 = 1 := by
      rcases eq_or_lt_of_le hy_Icc.1 with h1 | h1
      · exact Or.inl h1.symm
      · rcases eq_or_lt_of_le hy_Icc.2 with h2 | h2
        · exact Or.inr h2
        · exact False.elim (hnot_Ioo ⟨h1, h2⟩)
    rcases hy_cases with hym1 | hyp1
    · have hsum := unitSphere2_coords_sq_sum hq
      rw [hym1] at hsum
      have hq0 : q 0 = 0 := by nlinarith only [hsum, sq_nonneg (q 0), sq_nonneg (q 1)]
      have hq1 : q 1 = 0 := by nlinarith only [hsum, sq_nonneg (q 0), sq_nonneg (q 1)]
      exact vec3_ext (by simp [hq0]) (by simp [hq1]) (by simp [hym1])
    · exfalso
      rw [hyp1, hs_pos1, hm_L, (hΦ_poles φ).2] at hEq
      exact hp_ne_poles hEq.symm
  -- Clopen fiber-uniqueness locus A_1 on connected unitSphere2
  let A_1 : Set Vec3 :=
    {p ∈ unitSphere2 | ∀ q₁ ∈ unitSphere2, ∀ q₂ ∈ unitSphere2,
      σ_S2 q₁ = p → σ_S2 q₂ = p → q₁ = q₂}
  let U_1 : Set Vec3 :=
    {y : Vec3 | ∃ V : Set Vec3, IsOpen V ∧ y ∈ V ∧ V ∩ unitSphere2 ⊆ A_1}
  let U_2 : Set Vec3 :=
    {y : Vec3 | ∃ V : Set Vec3, IsOpen V ∧ y ∈ V ∧ V ∩ unitSphere2 ⊆ A_1ᶜ}
  have hOpen1 : IsOpen U_1 :=
    isOpen_iff_forall_mem_open.mpr fun _ ⟨V, hV, hyV, hsub⟩ =>
      ⟨V, fun z hz => ⟨V, hV, hz, hsub⟩, hV, hyV⟩
  have hOpen2 : IsOpen U_2 :=
    isOpen_iff_forall_mem_open.mpr fun _ ⟨V, hV, hyV, hsub⟩ =>
      ⟨V, fun z hz => ⟨V, hV, hz, hsub⟩, hV, hyV⟩
  have hA1_sub_U1 : A_1 ⊆ U_1 := by
    intro p₀ hp₀
    rcases hσ_surj hp₀.1 with ⟨q₀, hq₀, hσ_q₀⟩
    rcases hloc q₀ hq₀ shellO_S2 hOpen_sh (unitSphere2_subset_shellO_S2 hq₀) Subset.rfl with
      ⟨U, V, hOpenU, hOpenV, hq₀_U, _, hσ_V, hinjU, _⟩
    let K_comp : Set Vec3 := unitSphere2 \ U
    have hK_comp : IsCompact K_comp := isCompact_unitSphere2.diff hOpenU
    have hσK_closed : IsClosed (σ_S2 '' K_comp) :=
      (hK_comp.image_of_continuousOn (hσ_sm.continuousOn.mono fun _ hx =>
        unitSphere2_subset_shellO_S2 hx.1)).isClosed
    have hp₀_not_K : p₀ ∉ σ_S2 '' K_comp := by
      rintro ⟨q', ⟨hq'_S2, hq'_notU⟩, hσ_q'⟩
      have hEq : q' = q₀ := hp₀.2 q' hq'_S2 q₀ hq₀ hσ_q' hσ_q₀
      exact hq'_notU (hEq ▸ hq₀_U)
    let W := V \ (σ_S2 '' K_comp)
    have hOpenW : IsOpen W := hOpenV.sdiff hσK_closed
    have hp₀_W : p₀ ∈ W := ⟨hσ_q₀ ▸ hσ_V, hp₀_not_K⟩
    refine ⟨W, hOpenW, hp₀_W, fun p ⟨hpW, hpS2⟩ => ⟨hpS2, ?_⟩⟩
    intro q₁ hq₁ q₂ hq₂ h1 h2
    have hq₁_U : q₁ ∈ U := by
      by_contra hnot
      exact hpW.2 ⟨q₁, ⟨hq₁, hnot⟩, h1⟩
    have hq₂_U : q₂ ∈ U := by
      by_contra hnot
      exact hpW.2 ⟨q₂, ⟨hq₂, hnot⟩, h2⟩
    apply hinjU hq₁_U hq₂_U
    rw [hF_eq_S2 q₁ hq₁, hF_eq_S2 q₂ hq₂, h1, h2]
  have hcompl_sub_U2 : unitSphere2 \ A_1 ⊆ U_2 := by
    intro p₀ ⟨hp₀_S2, hp₀_notA1⟩
    have hex : ∃ q₁ ∈ unitSphere2, ∃ q₂ ∈ unitSphere2,
        σ_S2 q₁ = p₀ ∧ σ_S2 q₂ = p₀ ∧ q₁ ≠ q₂ := by
      by_contra hall
      push Not at hall
      exact hp₀_notA1 ⟨hp₀_S2, fun q₁ hq₁ q₂ hq₂ h1 h2 => hall q₁ hq₁ q₂ hq₂ h1 h2⟩
    rcases hex with ⟨q₁, hq₁, q₂, hq₂, hσ1, hσ2, hne12⟩
    let r : ℝ := dist q₁ q₂ / 2
    have hr_pos : 0 < r := half_pos (dist_pos.mpr hne12)
    have hdisj : Disjoint (ball q₁ r) (ball q₂ r) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Metric.mem_ball] at hz1 hz2
      have htri := dist_triangle_right q₁ q₂ z
      rw [dist_comm z q₁] at hz1
      rw [dist_comm z q₂] at hz2
      dsimp only [r] at hz1 hz2
      linarith
    rcases hloc q₁ hq₁ (shellO_S2 ∩ ball q₁ r) (hOpen_sh.inter isOpen_ball)
        ⟨unitSphere2_subset_shellO_S2 hq₁, Metric.mem_ball_self hr_pos⟩ inter_subset_left with
      ⟨U₁, V₁, _, hOpenV₁, _, hU₁_sub, hσ1_V₁, _, hsurj1⟩
    rcases hloc q₂ hq₂ (shellO_S2 ∩ ball q₂ r) (hOpen_sh.inter isOpen_ball)
        ⟨unitSphere2_subset_shellO_S2 hq₂, Metric.mem_ball_self hr_pos⟩ inter_subset_left with
      ⟨U₂, V₂, _, hOpenV₂, _, hU₂_sub, hσ2_V₂, _, hsurj2⟩
    let W := V₁ ∩ V₂
    refine ⟨W, hOpenV₁.inter hOpenV₂, ⟨hσ1 ▸ hσ1_V₁, hσ2 ▸ hσ2_V₂⟩, fun p ⟨hpW, hpS2⟩ hpA1 => ?_⟩
    rcases hsurj1 p hpW.1 with ⟨x₁, hx₁_U₁, hFx₁⟩
    rcases hsurj2 p hpW.2 with ⟨x₂, hx₂_U₂, hFx₂⟩
    have hx₁_S2 : x₁ ∈ unitSphere2 :=
      (hF_mem_S2_iff x₁ (hU₁_sub hx₁_U₁).1).mp (hFx₁.symm ▸ hpS2)
    have hx₂_S2 : x₂ ∈ unitSphere2 :=
      (hF_mem_S2_iff x₂ (hU₂_sub hx₂_U₂).1).mp (hFx₂.symm ▸ hpS2)
    have hσx₁ : σ_S2 x₁ = p := by rw [← hF_eq_S2 x₁ hx₁_S2, hFx₁]
    have hσx₂ : σ_S2 x₂ = p := by rw [← hF_eq_S2 x₂ hx₂_S2, hFx₂]
    have hx_eq : x₁ = x₂ := hpA1.2 x₁ hx₁_S2 x₂ hx₂_S2 hσx₁ hσx₂
    exact Set.disjoint_left.mp hdisj (hU₁_sub hx₁_U₁).2 (hx_eq ▸ (hU₂_sub hx₂_U₂).2)
  have hp_minus_S2 : p_minus ∈ unitSphere2 := hm_0 ▸ hm_S2 0
  have hp_minus_A1 : p_minus ∈ A_1 :=
    ⟨hp_minus_S2, fun q₁ hq₁ q₂ hq₂ h1 h2 =>
      (hp_minus_unique q₁ hq₁ h1).trans (hp_minus_unique q₂ hq₂ h2).symm⟩
  have hU1_ne : (unitSphere2 ∩ U_1).Nonempty := ⟨p_minus, hp_minus_S2, hA1_sub_U1 hp_minus_A1⟩
  have hcover : unitSphere2 ⊆ U_1 ∪ U_2 := fun p hp => by
    by_cases hpA : p ∈ A_1
    · exact Or.inl (hA1_sub_U1 hpA)
    · exact Or.inr (hcompl_sub_U2 ⟨hp, hpA⟩)
  have hS2_sub_A1 : unitSphere2 ⊆ A_1 := by
    intro p hp
    by_contra hp_not
    have hU2_ne : (unitSphere2 ∩ U_2).Nonempty := ⟨p, hp, hcompl_sub_U2 ⟨hp, hp_not⟩⟩
    rcases isConnected_unitSphere2.isPreconnected U_1 U_2 hOpen1 hOpen2 hcover hU1_ne hU2_ne with
      ⟨z, hzS2, ⟨V₁, _, hzV₁, hsub1⟩, ⟨V₂, _, hzV₂, hsub2⟩⟩
    exact (hsub2 ⟨hzV₂, hzS2⟩) (hsub1 ⟨hzV₁, hzS2⟩)
  refine ⟨fun q hq => hσ_S2 q (unitSphere2_subset_shellO_S2 hq), ?_, hσ_surj⟩
  intro q₁ hq₁ q₂ hq₂ hEq
  have hp_A1 : σ_S2 q₂ ∈ A_1 := hS2_sub_A1 (hσ_S2 q₂ (unitSphere2_subset_shellO_S2 hq₂))
  exact hp_A1.2 q₁ hq₁ q₂ hq₂ hEq rfl

end TruthMines.Results.RotatingDegenerateHawkingRigidity
