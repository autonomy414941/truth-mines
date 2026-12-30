/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.VonMisesFisherPoincare.Interval

/-!
# The radial Poisson field on a polar interval

The inverse of the radial weighted derivative is given by its
primitive, divided by the density. The zero weighted mean makes the
primitive vanish at both endpoints. The field is bounded by a
constant times sine, and its derivative is bounded. These facts give
the actual endpoint conditions for the ground-state comparison
without assuming an eigenfunction decomposition.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter _root_.MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

def polarPrimitive (d : ℕ) (κ : ℝ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ t in 0..θ, polarWeight d κ t * f t

def polarPoissonField (d : ℕ) (κ : ℝ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  polarPrimitive d κ f θ / polarWeight d κ θ

def polarPoissonDerivative (d : ℕ) (κ : ℝ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  f θ - polarDrift d κ θ * polarPoissonField d κ f θ

theorem hasDerivAt_polarPrimitive (d : ℕ) (κ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (θ : ℝ) :
    HasDerivAt (polarPrimitive d κ f) (polarWeight d κ θ * f θ) θ := by
  have hcont : Continuous (fun t => polarWeight d κ t * f t) :=
    (polarWeight_contDiff d κ).continuous.mul hf
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont.continuousAt

theorem hasDerivAt_polarPoissonField (d : ℕ) (κ : ℝ) (hd : 0 < d)
    {f : ℝ → ℝ} (hf : Continuous f) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (polarPoissonField d κ f) (polarPoissonDerivative d κ f θ) θ := by
  have hw := (polarWeight_pos d κ hθ).ne'
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have h := (hasDerivAt_polarPrimitive d κ hf θ).div (hasDerivAt_polarWeight d κ θ hd hs) hw
  have heq : polarPoissonDerivative d κ f θ =
      (polarWeight d κ θ * f θ * polarWeight d κ θ -
        polarPrimitive d κ f θ * (polarWeight d κ θ * polarDrift d κ θ)) /
        polarWeight d κ θ ^ 2 := by
    unfold polarPoissonDerivative polarPoissonField
    field_simp [hw] <;> ring
  have hfun : polarPoissonField d κ f = polarPrimitive d κ f / polarWeight d κ := by
    funext t
    rfl
  rw [heq, hfun]
  exact h

private theorem polarWeight_nonneg_on (d : ℕ) (κ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    0 ≤ polarWeight d κ θ :=
  mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) _) (Real.exp_pos _).le

private theorem polarWeight_le_of_sin_le (d : ℕ) (κ : ℝ) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) Real.pi) (hxy : Real.sin x ≤ Real.sin y) :
    polarWeight d κ x ≤ Real.exp (2 * |κ|) * polarWeight d κ y := by
  have hsx := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
  have hsy := hsx.trans hxy
  have hax : |κ * Real.cos x| ≤ |κ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg κ) (Real.abs_cos_le_one _)
  have hay : |κ * Real.cos y| ≤ |κ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg κ) (Real.abs_cos_le_one _)
  have he : Real.exp (κ * Real.cos x) ≤
      Real.exp (2 * |κ|) * Real.exp (κ * Real.cos y) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp hax).2, (abs_le.mp hay).1]
  unfold polarWeight
  calc
    _ ≤ Real.sin y ^ d * (Real.exp (2 * |κ|) * Real.exp (κ * Real.cos y)) :=
      mul_le_mul (pow_le_pow_left₀ hsx hxy _) he (Real.exp_pos _).le (pow_nonneg hsy _)
    _ = _ := by ring

private theorem polarPrimitive_bound_interval (d : ℕ) (κ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) {M a b θ : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ x ∈ Icc (0 : ℝ) Real.pi, |f x| ≤ M)
    (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hab : a ≤ b)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hs : ∀ x ∈ Icc a b, Real.sin x ≤ Real.sin θ) :
    |∫ x in a..b, polarWeight d κ x * f x| ≤
      (b - a) * (M * Real.exp (2 * |κ|) * polarWeight d κ θ) := by
  have hw := (polarWeight_pos d κ hθ).le
  have hcont : Continuous (fun x => |polarWeight d κ x * f x|) :=
    ((polarWeight_contDiff d κ).continuous.mul hf).abs
  calc
    _ ≤ ∫ x in a..b, |polarWeight d κ x * f x| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _x in a..b, M * Real.exp (2 * |κ|) * polarWeight d κ θ := by
      apply intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro x hx
      have hxx : x ∈ Icc (0 : ℝ) Real.pi := ⟨ha.trans hx.1, hx.2.trans hb⟩
      rw [abs_mul, abs_of_nonneg (polarWeight_nonneg_on d κ hxx)]
      calc
        _ ≤ polarWeight d κ x * M :=
          mul_le_mul_of_nonneg_left (hfM x hxx) (polarWeight_nonneg_on d κ hxx)
        _ ≤ (Real.exp (2 * |κ|) * polarWeight d κ θ) * M :=
          mul_le_mul_of_nonneg_right (polarWeight_le_of_sin_le d κ hxx (hs x hx)) hM
        _ = _ := by ring
    _ = _ := by
      simp [intervalIntegral.integral_const]
      ring

/-- The radial field vanishes at the poles, with an explicit linear
bound in sine. The right-hand bound uses the zero weighted mean. -/
theorem polarPoissonField_abs_le_sin (d : ℕ) (κ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hmean : polarPrimitive d κ f Real.pi = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      |polarPoissonField d κ f θ| ≤ C * Real.sin θ := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) Real.pi)).exists_bound_of_continuousOn hf.continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMf : ∀ θ ∈ Icc (0 : ℝ) Real.pi, |f θ| ≤ M := by
    intro θ hθ
    have hh : |f θ| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ θ hθ
    exact hh.trans (le_max_left _ _)
  let A : ℝ := M * Real.exp (2 * |κ|)
  have hA : 0 ≤ A := mul_nonneg hM (Real.exp_pos _).le
  refine ⟨A * (Real.pi / 2), mul_nonneg hA (by positivity), ?_⟩
  intro θ hθ
  have hw := polarWeight_pos d κ hθ
  have hcont : Continuous (fun t => polarWeight d κ t * f t) :=
    (polarWeight_contDiff d κ).continuous.mul hf
  have hle_half : ∀ {x : ℝ}, 0 ≤ x → x ≤ Real.pi / 2 →
      x ≤ Real.pi / 2 * Real.sin x := by
    intro x hx hx'
    have h := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx hx') (by positivity : 0 ≤ Real.pi / 2)
    have hπ : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    rwa [← mul_assoc, hπ, one_mul] at h
  by_cases hhalf : θ ≤ Real.pi / 2
  · have hbound := polarPrimitive_bound_interval d κ hf hM hMf
      (a := 0) (b := θ) (θ := θ) le_rfl hθ.2.le hθ.1.le hθ
      (fun x hx => Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hx.1, Real.pi_pos]) hhalf hx.2)
    have hb : |polarPoissonField d κ f θ| ≤ A * θ := by
      rw [polarPoissonField, abs_div, abs_of_pos hw, div_le_iff₀ hw]
      unfold polarPrimitive A
      simpa only [sub_zero, mul_comm, mul_left_comm, mul_assoc] using hbound
    exact hb.trans (by
      calc
        A * θ ≤ A * (Real.pi / 2 * Real.sin θ) :=
          mul_le_mul_of_nonneg_left (hle_half hθ.1.le hhalf) hA
        _ = _ := by ring)
  · have hbound := polarPrimitive_bound_interval d κ hf hM hMf
      (a := θ) (b := Real.pi) (θ := θ) hθ.1.le le_rfl hθ.2.le hθ
      (fun x hx => by
        rw [← Real.sin_pi_sub x, ← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hx.2, Real.pi_pos]) (by linarith [not_le.mp hhalf]) (by linarith [hx.1]))
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 θ) (hcont.intervalIntegrable θ Real.pi)
    have hneg : polarPrimitive d κ f θ =
        -(∫ t in θ..Real.pi, polarWeight d κ t * f t) := by
      unfold polarPrimitive at hmean ⊢
      linarith
    have hb : |polarPoissonField d κ f θ| ≤ A * (Real.pi - θ) := by
      rw [polarPoissonField, hneg, abs_div, abs_neg, abs_of_pos hw, div_le_iff₀ hw]
      unfold A
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hbound
    exact hb.trans (by
      calc
        A * (Real.pi - θ) ≤ A * (Real.pi / 2 * Real.sin (Real.pi - θ)) :=
          mul_le_mul_of_nonneg_left
            (hle_half (by linarith [hθ.2]) (by linarith [not_le.mp hhalf])) hA
        _ = _ := by rw [Real.sin_pi_sub]; ring)


theorem polarPoissonDerivative_bounded (d : ℕ) (κ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hmean : polarPrimitive d κ f Real.pi = 0) :
    ∃ C : ℝ, ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      |polarPoissonDerivative d κ f θ| ≤ C := by
  obtain ⟨C, hC, hfield⟩ := polarPoissonField_abs_le_sin d κ hf hmean
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) Real.pi)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M + (d : ℝ) * C + |κ| * C, ?_⟩
  intro θ hθ
  let u : ℝ := polarPoissonField d κ f θ
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hu : |u| ≤ C := (hfield θ hθ).trans
    (mul_le_of_le_one_right hC (Real.sin_le_one θ))
  have huDiv : |u| / Real.sin θ ≤ C := (div_le_iff₀ hs).2 (hfield θ hθ)
  have h₁ : |(d : ℝ) * (Real.cos θ / Real.sin θ) * u| ≤ (d : ℝ) * C := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (d : ℝ) by positivity),
      abs_div, abs_of_pos hs]
    calc
      _ = ((d : ℝ) * |Real.cos θ|) * (|u| / Real.sin θ) := by ring
      _ ≤ ((d : ℝ) * 1) * C := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
        huDiv (div_nonneg (abs_nonneg _) hs.le) (by positivity)
      _ = _ := by ring
  have h₂ : |κ * Real.sin θ * u| ≤ |κ| * C := by
    rw [abs_mul, abs_mul, abs_of_pos hs]
    calc
      _ ≤ (|κ| * 1) * C := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sin_le_one θ) (abs_nonneg _))
        hu (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hbu : |polarDrift d κ θ * u| ≤ (d : ℝ) * C + |κ| * C := by
    rw [polarDrift, sub_mul]
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  have hfθ : |f θ| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM θ ⟨hθ.1.le,hθ.2.le⟩
  unfold polarPoissonDerivative
  exact (abs_sub _ _).trans (by linarith [hfθ,hbu])

theorem polarPoissonField_tendsto_left (d : ℕ) (κ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hmean : polarPrimitive d κ f Real.pi = 0) :
    Tendsto (polarPoissonField d κ f) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := polarPoissonField_abs_le_sin d κ hf hmean
  have hzero : Tendsto (fun θ => C * Real.sin θ) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousWithinAt (fun θ : ℝ => C * Real.sin θ) (Ioi 0) 0 :=
      (continuous_const.mul Real.continuous_sin).continuousWithinAt
    change Tendsto (fun θ : ℝ => C * Real.sin θ) (𝓝[>] 0) (𝓝 (C * Real.sin 0)) at h
    simpa only [Real.sin_zero, mul_zero] using h
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds Real.pi_pos)] with θ h₀ hπ
  simpa only [Real.norm_eq_abs] using hC θ ⟨h₀,hπ⟩

theorem polarPoissonField_tendsto_right (d : ℕ) (κ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hmean : polarPrimitive d κ f Real.pi = 0) :
    Tendsto (polarPoissonField d κ f) (𝓝[<] Real.pi) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := polarPoissonField_abs_le_sin d κ hf hmean
  have hzero : Tendsto (fun θ => C * Real.sin θ) (𝓝[<] Real.pi) (𝓝 0) := by
    have h : ContinuousWithinAt (fun θ : ℝ => C * Real.sin θ) (Iio Real.pi) Real.pi :=
      (continuous_const.mul Real.continuous_sin).continuousWithinAt
    change Tendsto (fun θ : ℝ => C * Real.sin θ) (𝓝[<] Real.pi) (𝓝 (C * Real.sin Real.pi)) at h
    simpa only [Real.sin_pi, mul_zero] using h
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds Real.pi_pos)] with θ hπ h₀
  simpa only [Real.norm_eq_abs] using hC θ ⟨h₀,hπ⟩

end
end TruthMines.Core.Probability.VonMisesFisher
