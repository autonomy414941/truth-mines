/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# One-Dimensional Monotone CDF Transport and Exact Rational/Gaussian Target Integrals

Provides the parameter-free 1D inverse-CDF diffeomorphism `knothe1DMap` on `[-A, A] → [-B, B]`
together with exact closed-form limits of the 1D rational densities `(1 + u²)^{-p}`
(`p ∈ {3/2, 2, 5/2, 3, 7/2, 4}`) and 1D Gaussian moments `exp(-3 u²)`, `exp(-(9/4) u²)`
for the 4D Knothe–Rosenblatt proofs of Aubin–Talenti (`L⁴`) and Gagliardo–Nirenberg (`L³`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### 1. Clamped Target Density and Global `OrderIso ℝ ℝ` Inverse CDF -/

/-- Clamp `z : ℝ` into `[-B, B]`. -/
def clampIcc (B z : ℝ) : ℝ := max (-B) (min B z)

theorem continuous_clampIcc (B : ℝ) : Continuous (clampIcc B) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampIcc_mem (B : ℝ) (hB : 0 < B) (z : ℝ) : clampIcc B z ∈ Icc (-B) B := by
  unfold clampIcc
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampIcc_eq_self {B z : ℝ} (hz : z ∈ Icc (-B) B) : clampIcc B z = z := by
  unfold clampIcc
  rw [min_eq_right hz.2, max_eq_right hz.1]

/-- Clamped strictly positive continuous target density on all of `ℝ`. -/
def clampedDensity (B : ℝ) (σ : ℝ → ℝ) (z : ℝ) : ℝ := σ (clampIcc B z)

theorem continuous_clampedDensity (B : ℝ) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (clampedDensity B σ) :=
  hσ.comp (continuous_clampIcc B)

theorem clampedDensity_eq_on {B z : ℝ} (σ : ℝ → ℝ) (hz : z ∈ Icc (-B) B) :
    clampedDensity B σ z = σ z := by
  unfold clampedDensity; rw [clampIcc_eq_self hz]

theorem exists_pos_lower_bound_clampedDensity {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℝ, m ≤ clampedDensity B σ z := by
  have hne : (Icc (-B) B).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := isCompact_Icc.exists_isMinOn hne hσ_cont.continuousOn
  refine ⟨σ z₀, hσ_pos z₀, fun z => ?_⟩
  exact hz₀_min (clampIcc_mem B hB z)

/-- Global primitive `Ψ(z) = ∫_{-B}^z clampedDensity B σ u du`. -/
noncomputable def targetCDF (B : ℝ) (σ : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ u in (-B)..z, clampedDensity B σ u

theorem hasDerivAt_targetCDF (B : ℝ) {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (z : ℝ) :
    HasDerivAt (targetCDF B σ) (clampedDensity B σ z) z := by
  have hc := continuous_clampedDensity B hσ_cont
  exact integral_hasDerivAt_right (hc.intervalIntegrable (-B) z)
    (hc.stronglyMeasurableAtFilter volume (𝓝 z)) hc.continuousAt

theorem continuous_targetCDF (B : ℝ) {σ : ℝ → ℝ} (hσ_cont : Continuous σ) :
    Continuous (targetCDF B σ) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_targetCDF B hσ_cont z).continuousAt

theorem targetCDF_neg (B : ℝ) (σ : ℝ → ℝ) : targetCDF B σ (-B) = 0 :=
  intervalIntegral.integral_same

theorem targetCDF_top_eq {B : ℝ} (hB : 0 < B) (σ : ℝ → ℝ) :
    targetCDF B σ B = ∫ u in (-B)..B, σ u := by
  unfold targetCDF
  refine integral_congr fun u hu => ?_
  rw [uIcc_of_le (by linarith : -B ≤ B)] at hu
  exact clampedDensity_eq_on σ hu

theorem strictMono_targetCDF {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) :
    StrictMono (targetCDF B σ) := by
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_lower_bound_clampedDensity hB hσ_cont hσ_pos
  exact strictMono_of_deriv_pos (fun z => by
    rw [(hasDerivAt_targetCDF B hσ_cont z).deriv]
    exact lt_of_lt_of_le hm_pos (hm_le z))

theorem targetCDF_top_pos {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) :
    0 < targetCDF B σ B := by
  rw [← targetCDF_neg B σ]
  exact strictMono_targetCDF hB hσ_cont hσ_pos (by linarith)

theorem surjective_targetCDF {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) :
    Function.Surjective (targetCDF B σ) := by
  intro y
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_lower_bound_clampedDensity hB hσ_cont hσ_pos
  have hc := continuous_clampedDensity B hσ_cont
  -- Find `z₁ ≤ -B` with `targetCDF z₁ ≤ y` and `z₂ ≥ -B` with `y ≤ targetCDF z₂`:
  let z₁ := min (-B) (-B - (|y| + 1) / m)
  let z₂ := max (-B) (-B + (|y| + 1) / m)
  have hz₁_le : z₁ ≤ -B := min_le_left _ _
  have hz₂_ge : -B ≤ z₂ := le_max_left _ _
  have hlow : targetCDF B σ z₁ ≤ y := by
    have h1 : m * (-B - z₁) ≤ ∫ u in z₁..(-B), clampedDensity B σ u := by
      have hconst : (∫ (_ : ℝ) in z₁..(-B), m) = m * (-B - z₁) := by
        simp [intervalIntegral.integral_const, mul_comm]
      rw [← hconst]
      exact integral_mono_on hz₁_le intervalIntegrable_const
        (hc.intervalIntegrable _ _) (fun u _ => hm_le u)
    have hsym : targetCDF B σ z₁ = - ∫ u in z₁..(-B), clampedDensity B σ u := by
      unfold targetCDF; rw [intervalIntegral.integral_symm]
    have hz₁_bound : z₁ ≤ -B - (|y| + 1) / m := min_le_right _ _
    have hm_mul : |y| + 1 ≤ m * (-B - z₁) := by
      have hdiv : (|y| + 1) / m ≤ -B - z₁ := by linarith
      rwa [div_le_iff₀ hm_pos, mul_comm] at hdiv
    have hy_neg : -|y| ≤ y := neg_abs_le y
    linarith
  have hhigh : y ≤ targetCDF B σ z₂ := by
    have h1 : m * (z₂ - (-B)) ≤ targetCDF B σ z₂ := by
      unfold targetCDF
      have hconst : (∫ (_ : ℝ) in (-B)..z₂, m) = m * (z₂ - (-B)) := by
        simp [intervalIntegral.integral_const, mul_comm]
      rw [← hconst]
      exact integral_mono_on hz₂_ge intervalIntegrable_const
        (hc.intervalIntegrable _ _) (fun u _ => hm_le u)
    have hz₂_bound : -B + (|y| + 1) / m ≤ z₂ := le_max_right _ _
    have hm_mul : |y| + 1 ≤ m * (z₂ - (-B)) := by
      have hdiv : (|y| + 1) / m ≤ z₂ - (-B) := by linarith
      rwa [div_le_iff₀ hm_pos, mul_comm] at hdiv
    have hy_le : y ≤ |y| := le_abs_self y
    linarith
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (le_trans hz₁_le hz₂_ge)
    (continuous_targetCDF B hσ_cont).continuousOn ⟨hlow, hhigh⟩
  exact ⟨z, hz⟩

/-- Global `OrderIso ℝ ℝ` given by `targetCDF B σ`. -/
noncomputable def targetOrderIso {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (targetCDF B σ)
    (strictMono_targetCDF hB hσ_cont hσ_pos)
    (surjective_targetCDF hB hσ_cont hσ_pos)

theorem continuous_targetInvCDF {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) :
    Continuous (targetOrderIso hB hσ_cont hσ_pos).symm :=
  (targetOrderIso hB hσ_cont hσ_pos).symm.continuous

theorem targetOrderIso_apply {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) (z : ℝ) :
    targetOrderIso hB hσ_cont hσ_pos z = targetCDF B σ z := rfl

theorem targetInvCDF_zero {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) :
    (targetOrderIso hB hσ_cont hσ_pos).symm 0 = -B := by
  apply (targetOrderIso hB hσ_cont hσ_pos).injective
  rw [(targetOrderIso hB hσ_cont hσ_pos).apply_symm_apply, targetOrderIso_apply, targetCDF_neg]

theorem targetInvCDF_top {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) :
    (targetOrderIso hB hσ_cont hσ_pos).symm (targetCDF B σ B) = B := by
  apply (targetOrderIso hB hσ_cont hσ_pos).injective
  rw [(targetOrderIso hB hσ_cont hσ_pos).apply_symm_apply, targetOrderIso_apply]

theorem targetInvCDF_mem_Icc {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ targetCDF B σ B) :
    (targetOrderIso hB hσ_cont hσ_pos).symm y ∈ Icc (-B) B := by
  constructor
  · calc -B = (targetOrderIso hB hσ_cont hσ_pos).symm 0 :=
          (targetInvCDF_zero hB hσ_cont hσ_pos).symm
      _ ≤ (targetOrderIso hB hσ_cont hσ_pos).symm y :=
          (targetOrderIso hB hσ_cont hσ_pos).symm.monotone hy0
  · calc (targetOrderIso hB hσ_cont hσ_pos).symm y
        ≤ (targetOrderIso hB hσ_cont hσ_pos).symm (targetCDF B σ B) :=
          (targetOrderIso hB hσ_cont hσ_pos).symm.monotone hy1
      _ = B := targetInvCDF_top hB hσ_cont hσ_pos

/-! ### 2. One-Dimensional Knothe Transport Map, Derivative, and Pushforward -/

/-- 1D Knothe transport map `T : ℝ → ℝ` sending `[-A, A]` with density `ρ` onto `[-B, B]`
with density `σ`. -/
noncomputable def knothe1DMap (A : ℝ) {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (targetOrderIso hB hσ_cont hσ_pos).symm
    ((targetCDF B σ B / ∫ t in (-A)..A, ρ t) * ∫ t in (-A)..x, ρ t)

theorem knothe1DMap_neg (A : ℝ) {B : ℝ} (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z) (ρ : ℝ → ℝ) :
    knothe1DMap A hB hσ_cont hσ_pos ρ (-A) = -B := by
  unfold knothe1DMap
  rw [intervalIntegral.integral_same, mul_zero, targetInvCDF_zero]

theorem knothe1DMap_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z)
    {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ) (hρ_pos : ∀ x ∈ Icc (-A) A, 0 < ρ x) :
    0 < ∫ t in (-A)..A, ρ t ∧ knothe1DMap A hB hσ_cont hσ_pos ρ A = B := by
  have hne : (Icc (-A) A).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne hρ_cont.continuousOn
  have hm_pos : 0 < ρ x₀ := hρ_pos x₀ hx₀_mem
  have hint_pos : 0 < ∫ t in (-A)..A, ρ t := by
    have hle : ρ x₀ * (A - (-A)) ≤ ∫ t in (-A)..A, ρ t := by
      have hc : (∫ (_ : ℝ) in (-A)..A, ρ x₀) = ρ x₀ * (A - (-A)) := by
        simp [intervalIntegral.integral_const, mul_comm]
      rw [← hc]
      exact integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
        (hρ_cont.intervalIntegrable _ _) (fun t ht => hx₀_min ht)
    have h2A : 0 < ρ x₀ * (A - (-A)) := mul_pos hm_pos (by linarith)
    linarith
  refine ⟨hint_pos, ?_⟩
  unfold knothe1DMap
  rw [div_mul_cancel₀ _ (ne_of_gt hint_pos), targetInvCDF_top]

theorem knothe1DMap_mem_Icc {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z)
    {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ) (hρ_pos : ∀ x ∈ Icc (-A) A, 0 < ρ x)
    {x : ℝ} (hx : x ∈ Icc (-A) A) :
    knothe1DMap A hB hσ_cont hσ_pos ρ x ∈ Icc (-B) B := by
  have hZ := (knothe1DMap_pos hA hB hσ_cont hσ_pos hρ_cont hρ_pos).1
  have hΨB := le_of_lt (targetCDF_top_pos hB hσ_cont hσ_pos)
  have hΦ_nn : 0 ≤ ∫ t in (-A)..x, ρ t :=
    integral_nonneg hx.1 fun t ht => le_of_lt (hρ_pos t ⟨ht.1, le_trans ht.2 hx.2⟩)
  have hΦ_le : (∫ t in (-A)..x, ρ t) ≤ ∫ t in (-A)..A, ρ t := by
    rw [← integral_add_adjacent_intervals (hρ_cont.intervalIntegrable (-A) x)
      (hρ_cont.intervalIntegrable x A)]
    have hrem : 0 ≤ ∫ t in x..A, ρ t :=
      integral_nonneg hx.2 fun t ht => le_of_lt (hρ_pos t ⟨le_trans hx.1 ht.1, ht.2⟩)
    linarith
  unfold knothe1DMap
  refine targetInvCDF_mem_Icc hB hσ_cont hσ_pos (mul_nonneg (div_nonneg hΨB (le_of_lt hZ)) hΦ_nn) ?_
  calc (targetCDF B σ B / ∫ t in (-A)..A, ρ t) * (∫ t in (-A)..x, ρ t)
      ≤ (targetCDF B σ B / ∫ t in (-A)..A, ρ t) * (∫ t in (-A)..A, ρ t) :=
        mul_le_mul_of_nonneg_left hΦ_le (div_nonneg hΨB (le_of_lt hZ))
    _ = targetCDF B σ B := div_mul_cancel₀ _ (ne_of_gt hZ)

theorem hasDerivAt_knothe1DMap {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z)
    {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ) (hρ_pos : ∀ x ∈ Icc (-A) A, 0 < ρ x)
    {x : ℝ} (hx : x ∈ Icc (-A) A) :
    HasDerivAt (knothe1DMap A hB hσ_cont hσ_pos ρ)
      (((targetCDF B σ B / ∫ t in (-A)..A, ρ t) * ρ x) /
        σ (knothe1DMap A hB hσ_cont hσ_pos ρ x)) x := by
  let h (u : ℝ) : ℝ := (targetCDF B σ B / ∫ t in (-A)..A, ρ t) * ∫ t in (-A)..u, ρ t
  have hh_cont : Continuous h :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun u =>
      (integral_hasDerivAt_right (hρ_cont.intervalIntegrable (-A) u)
        (hρ_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hρ_cont.continuousAt).continuousAt)
  have hT_cont : Continuous (knothe1DMap A hB hσ_cont hσ_pos ρ) :=
    (continuous_targetInvCDF hB hσ_cont hσ_pos).comp hh_cont
  have hmem := knothe1DMap_mem_Icc hA hB hσ_cont hσ_pos hρ_cont hρ_pos hx
  have hcl : clampedDensity B σ (knothe1DMap A hB hσ_cont hσ_pos ρ x) =
      σ (knothe1DMap A hB hσ_cont hσ_pos ρ x) := clampedDensity_eq_on σ hmem
  have hf : HasDerivAt (targetCDF B σ) (σ (knothe1DMap A hB hσ_cont hσ_pos ρ x))
      (knothe1DMap A hB hσ_cont hσ_pos ρ x) := by
    rw [← hcl]; exact hasDerivAt_targetCDF B hσ_cont _
  have hh_deriv : HasDerivAt h ((targetCDF B σ B / ∫ t in (-A)..A, ρ t) * ρ x) x :=
    (integral_hasDerivAt_right (hρ_cont.intervalIntegrable (-A) x)
      (hρ_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hρ_cont.continuousAt).const_mul _
  have hcomp : (targetCDF B σ) ∘ (knothe1DMap A hB hσ_cont hσ_pos ρ) =ᶠ[𝓝 x] h :=
    Eventually.of_forall fun u =>
      (targetOrderIso hB hσ_cont hσ_pos).apply_symm_apply (h u)
  exact HasDerivAt.of_comp_left hT_cont.continuousAt hf hh_deriv
    (ne_of_gt (hσ_pos _)) hcomp

/-- **1D Knothe Change-of-Variables Formula**:
`∫_{-A}^A f(T(x)) ρ(x) dx = ((∫_{-A}^A ρ) / (∫_{-B}^B σ)) * ∫_{-B}^B f(u) σ(u) du`. -/
theorem integral_knothe1DMap_pushforward {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_pos : ∀ z : ℝ, 0 < σ z)
    {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ) (hρ_pos : ∀ x ∈ Icc (-A) A, 0 < ρ x)
    {f : ℝ → ℝ} (hf_cont : Continuous f) :
    (∫ x in (-A)..A, f (knothe1DMap A hB hσ_cont hσ_pos ρ x) * ρ x) =
      ((∫ t in (-A)..A, ρ t) / (∫ u in (-B)..B, σ u)) *
        ∫ u in (-B)..B, f u * σ u := by
  let T := knothe1DMap A hB hσ_cont hσ_pos ρ
  let c := targetCDF B σ B / ∫ t in (-A)..A, ρ t
  have hZ := (knothe1DMap_pos hA hB hσ_cont hσ_pos hρ_cont hρ_pos).1
  have hΨ_pos := targetCDF_top_pos hB hσ_cont hσ_pos
  have hc_pos : 0 < c := div_pos hΨ_pos hZ
  have hT_cont : Continuous T := by
    refine (continuous_targetInvCDF hB hσ_cont hσ_pos).comp (continuous_const.mul ?_)
    exact continuous_iff_continuousAt.mpr fun u =>
      (integral_hasDerivAt_right (hρ_cont.intervalIntegrable (-A) u)
        (hρ_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hρ_cont.continuousAt).continuousAt
  let T' (x : ℝ) : ℝ := (c * ρ x) / σ (T x)
  have hT_deriv : ∀ x ∈ uIcc (-A) A, HasDerivAt T (T' x) x := by
    rw [uIcc_of_le (by linarith : -A ≤ A)]
    exact fun x hx => hasDerivAt_knothe1DMap hA hB hσ_cont hσ_pos hρ_cont hρ_pos hx
  have hT'_cont : Continuous T' :=
    (continuous_const.mul hρ_cont).div (hσ_cont.comp hT_cont) (fun x => ne_of_gt (hσ_pos _))
  have hcov := intervalIntegral.integral_comp_mul_deriv (g := fun u => f u * σ u)
    hT_deriv hT'_cont.continuousOn (hf_cont.mul hσ_cont)
  have hTA_neg : T (-A) = -B := knothe1DMap_neg A hB hσ_cont hσ_pos ρ
  have hTA_pos : T A = B := (knothe1DMap_pos hA hB hσ_cont hσ_pos hρ_cont hρ_pos).2
  rw [hTA_neg, hTA_pos] at hcov
  have hrew : (∫ x in (-A)..A, ((fun u => f u * σ u) ∘ T) x * T' x) =
      c * ∫ x in (-A)..A, f (T x) * ρ x := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun x _ => ?_
    dsimp only [Function.comp, T']
    have hσ_ne : σ (T x) ≠ 0 := ne_of_gt (hσ_pos (T x))
    field_simp [hσ_ne]
  change (∫ x in (-A)..A, ((fun u => f u * σ u) ∘ T) x * T' x) =
    ∫ x in (-B)..B, f x * σ x at hcov
  rw [hrew] at hcov
  have hc_inv : c⁻¹ = (∫ t in (-A)..A, ρ t) / (∫ u in (-B)..B, σ u) := by
    dsimp only [c]
    rw [inv_div, targetCDF_top_eq hB σ]
  calc (∫ x in (-A)..A, f (T x) * ρ x)
      = c⁻¹ * (c * ∫ x in (-A)..A, f (T x) * ρ x) := by
          rw [inv_mul_cancel_left₀ (ne_of_gt hc_pos)]
    _ = ((∫ t in (-A)..A, ρ t) / (∫ u in (-B)..B, σ u)) * ∫ u in (-B)..B, f u * σ u := by
          rw [hc_inv, hcov]

/-! ### 3. Closed-Form 1D Rational and Gaussian Target Integral Limits -/

/-- One-step reduction for `∫_{-B}^B (1 + u²)^{-(m + 1)} du` via exact FTC on `u * (1 + u²)^{-m}`. -/
private theorem inv_one_add_sq_step {m : ℝ} (hm : 1 ≤ 2 * m) :
    ∀ B : ℝ,
      (∫ u in (-B)..B, (1 + u ^ 2) ^ (-(m + 1))) =
        ((2 * m - 1) / (2 * m)) * (∫ u in (-B)..B, (1 + u ^ 2) ^ (-m)) +
          B / (m * (1 + B ^ 2) ^ m) := by
  intro B
  have hm_ne : (2 * m : ℝ) ≠ 0 := by linarith
  have hm_ne1 : m ≠ 0 := by linarith
  let F (u : ℝ) : ℝ := u * (1 + u ^ 2) ^ (-m)
  let F' (u : ℝ) : ℝ := (1 - 2 * m) * (1 + u ^ 2) ^ (-m) + 2 * m * (1 + u ^ 2) ^ (-(m + 1))
  have hpos : ∀ u : ℝ, 0 < 1 + u ^ 2 := fun u => by positivity
  have hderiv : ∀ u ∈ uIcc (-B) B, HasDerivAt F (F' u) u := by
    intro u _
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add 1
    have hd2 := hd1.rpow_const (p := -m) (Or.inl (ne_of_gt (hpos u)))
    have hd3 := (hasDerivAt_id u).mul hd2
    refine hd3.congr_deriv ?_
    dsimp only [id, F']
    have hpow1 : (1 + u ^ 2) ^ (-m) = (1 + u ^ 2) * (1 + u ^ 2) ^ (-(m + 1)) := by
      rw [← Real.rpow_one_add' (le_of_lt (hpos u)) (by linarith)]
      congr 1; ring
    have hsub : -m - 1 = -(m + 1) := by ring
    rw [hsub, one_mul, hpow1]
    ring
  have hF'_cont : Continuous F' := by
    refine ((continuous_const.mul ?_).add (continuous_const.mul ?_))
    · exact Continuous.rpow_const (continuous_const.add (continuous_pow 2))
        (fun u => Or.inl (ne_of_gt (hpos u)))
    · exact Continuous.rpow_const (continuous_const.add (continuous_pow 2))
        (fun u => Or.inl (ne_of_gt (hpos u)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hF'_cont.intervalIntegrable _ _)
  have hFB : F B - F (-B) = 2 * B / (1 + B ^ 2) ^ m := by
    dsimp only [F]
    rw [neg_sq, Real.rpow_neg (le_of_lt (hpos B)), div_eq_mul_inv]
    ring
  have hlin : (∫ u in (-B)..B, F' u) =
      (1 - 2 * m) * (∫ u in (-B)..B, (1 + u ^ 2) ^ (-m)) +
        (2 * m) * (∫ u in (-B)..B, (1 + u ^ 2) ^ (-(m + 1))) := by
    have hc1 : Continuous (fun u : ℝ => (1 + u ^ 2) ^ (-m)) :=
      Continuous.rpow_const (continuous_const.add (continuous_pow 2))
        (fun u => Or.inl (ne_of_gt (hpos u)))
    have hc2 : Continuous (fun u : ℝ => (1 + u ^ 2) ^ (-(m + 1))) :=
      Continuous.rpow_const (continuous_const.add (continuous_pow 2))
        (fun u => Or.inl (ne_of_gt (hpos u)))
    dsimp only [F']
    rw [intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
        ((hc2.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hFB, hlin] at hftc
  have hsolve : (∫ u in (-B)..B, (1 + u ^ 2) ^ (-(m + 1))) =
      ((2 * m - 1) / (2 * m)) * (∫ u in (-B)..B, (1 + u ^ 2) ^ (-m)) +
        (2 * B / (1 + B ^ 2) ^ m) / (2 * m) := by
    field_simp [hm_ne] at hftc ⊢
    linarith
  rw [hsolve]
  congr 1
  field_simp [hm_ne, hm_ne1]

private theorem tendsto_boundary_zero {m : ℝ} (hm : 1 ≤ m) :
    Tendsto (fun B : ℝ => B / (m * (1 + B ^ 2) ^ m)) atTop (𝓝 0) := by
  have hm_pos : 0 < m := by linarith
  refine squeeze_zero_norm' (a := fun B : ℝ => (1 / m) * B⁻¹) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    have h1B : 1 ≤ 1 + B ^ 2 := by nlinarith
    have hrpow : 1 + B ^ 2 ≤ (1 + B ^ 2) ^ m := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1B hm
    rw [Real.norm_of_nonneg (div_nonneg (le_of_lt hB_pos)
      (mul_nonneg (le_of_lt hm_pos) (Real.rpow_nonneg (by positivity) m)))]
    have hden : m * B ^ 2 ≤ m * (1 + B ^ 2) ^ m :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hm_pos)
    calc B / (m * (1 + B ^ 2) ^ m)
        ≤ B / (m * B ^ 2) := div_le_div_of_nonneg_left (le_of_lt hB_pos)
            (mul_pos hm_pos (sq_pos_of_pos hB_pos)) hden
      _ = (1 / m) * B⁻¹ := by field_simp [ne_of_gt hB_pos, ne_of_gt hm_pos]
  · simpa using tendsto_inv_atTop_zero.const_mul (1 / m)

theorem tendsto_int_inv_one_add_sq_pow1 :
    Tendsto (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(1 : ℝ))) atTop (𝓝 Real.pi) := by
  have heq : (fun u : ℝ => (1 + u ^ 2) ^ (-(1 : ℝ))) = fun u : ℝ => (1 + u ^ 2)⁻¹ := by
    funext u; exact Real.rpow_neg_one (1 + u ^ 2)
  simp_rw [heq]
  have hint : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq
  rw [← integral_univ_inv_one_add_sq]
  exact intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id

theorem tendsto_int_inv_one_add_sq_pow2 :
    Tendsto (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(2 : ℝ))) atTop
      (𝓝 (Real.pi / 2)) := by
  have hstep : (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(2 : ℝ))) =
      fun B : ℝ => ((2 * (1 : ℝ) - 1) / (2 * 1)) * (∫ u in (-B)..B, (1 + u ^ 2) ^ (-(1 : ℝ))) +
        B / ((1 : ℝ) * (1 + B ^ 2) ^ (1 : ℝ)) := by
    funext B
    simpa [show (-(2 : ℝ)) = -((1 : ℝ) + 1) by norm_num] using
      inv_one_add_sq_step (m := 1) (by norm_num) B
  rw [hstep, show Real.pi / 2 = ((2 * (1 : ℝ) - 1) / (2 * 1)) * Real.pi + 0 by ring]
  exact (tendsto_int_inv_one_add_sq_pow1.const_mul _).add (tendsto_boundary_zero (by norm_num))

theorem tendsto_int_inv_one_add_sq_pow3 :
    Tendsto (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(3 : ℝ))) atTop
      (𝓝 (3 * Real.pi / 8)) := by
  have hstep : (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(3 : ℝ))) =
      fun B : ℝ => ((2 * (2 : ℝ) - 1) / (2 * 2)) * (∫ u in (-B)..B, (1 + u ^ 2) ^ (-(2 : ℝ))) +
        B / ((2 : ℝ) * (1 + B ^ 2) ^ (2 : ℝ)) := by
    funext B
    simpa [show (-(3 : ℝ)) = -((2 : ℝ) + 1) by norm_num] using
      inv_one_add_sq_step (m := 2) (by norm_num) B
  rw [hstep, show 3 * Real.pi / 8 = ((2 * (2 : ℝ) - 1) / (2 * 2)) * (Real.pi / 2) + 0 by ring]
  exact (tendsto_int_inv_one_add_sq_pow2.const_mul _).add (tendsto_boundary_zero (by norm_num))

theorem tendsto_int_inv_one_add_sq_pow4 :
    Tendsto (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(4 : ℝ))) atTop
      (𝓝 (5 * Real.pi / 16)) := by
  have hstep : (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(4 : ℝ))) =
      fun B : ℝ => ((2 * (3 : ℝ) - 1) / (2 * 3)) * (∫ u in (-B)..B, (1 + u ^ 2) ^ (-(3 : ℝ))) +
        B / ((3 : ℝ) * (1 + B ^ 2) ^ (3 : ℝ)) := by
    funext B
    simpa [show (-(4 : ℝ)) = -((3 : ℝ) + 1) by norm_num] using
      inv_one_add_sq_step (m := 3) (by norm_num) B
  rw [hstep, show 5 * Real.pi / 16 = ((2 * (3 : ℝ) - 1) / (2 * 3)) * (3 * Real.pi / 8) + 0 by ring]
  exact (tendsto_int_inv_one_add_sq_pow3.const_mul _).add (tendsto_boundary_zero (by norm_num))

theorem tendsto_int_inv_one_add_sq_pow3_2 :
    Tendsto (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(3 / 2 : ℝ))) atTop (𝓝 2) := by
  have hstep : ∀ B : ℝ,
      (∫ u in (-B)..B, (1 + u ^ 2) ^ (-(3 / 2 : ℝ))) =
        2 * B / (1 + B ^ 2) ^ (1 / 2 : ℝ) := by
    intro B
    have h := inv_one_add_sq_step (m := (1 / 2 : ℝ)) (by norm_num) B
    rw [show -((1 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) by norm_num,
        show (2 * (1 / 2 : ℝ) - 1) / (2 * (1 / 2 : ℝ)) = 0 by norm_num, zero_mul, zero_add] at h
    rw [h]; field_simp
  simp_rw [hstep]
  have hlim : Tendsto (fun B : ℝ => 2 / (B⁻¹ ^ 2 + 1) ^ (1 / 2 : ℝ)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun B : ℝ => (B⁻¹ ^ 2 + 1) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
      have ha : Tendsto (fun B : ℝ => B⁻¹ ^ 2 + (1 : ℝ)) atTop (𝓝 (0 ^ 2 + 1)) :=
        (tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds
      rw [show (0 : ℝ) ^ 2 + 1 = 1 by norm_num] at ha
      simpa using ha.rpow_const (Or.inl one_ne_zero)
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (2 : ℝ))).div h1 one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hrew : 1 + B ^ 2 = B ^ 2 * (B⁻¹ ^ 2 + 1) := by field_simp [hB_ne]
  rw [hrew, Real.mul_rpow (sq_nonneg B) (by positivity),
      ← Real.rpow_natCast B 2, ← Real.rpow_mul (le_of_lt hB)]
  norm_num
  field_simp [hB_ne]

theorem tendsto_int_inv_one_add_sq_pow5_2 :
    Tendsto (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(5 / 2 : ℝ))) atTop
      (𝓝 (4 / 3)) := by
  have hstep : (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(5 / 2 : ℝ))) =
      fun B : ℝ => ((2 * (3 / 2 : ℝ) - 1) / (2 * (3 / 2 : ℝ))) *
        (∫ u in (-B)..B, (1 + u ^ 2) ^ (-(3 / 2 : ℝ))) +
        B / ((3 / 2 : ℝ) * (1 + B ^ 2) ^ (3 / 2 : ℝ)) := by
    funext B
    simpa [show (-(5 / 2 : ℝ)) = -((3 / 2 : ℝ) + 1) by norm_num] using
      inv_one_add_sq_step (m := (3 / 2 : ℝ)) (by norm_num) B
  rw [hstep, show (4 / 3 : ℝ) = ((2 * (3 / 2 : ℝ) - 1) / (2 * (3 / 2 : ℝ))) * 2 + 0 by norm_num]
  exact (tendsto_int_inv_one_add_sq_pow3_2.const_mul _).add (tendsto_boundary_zero (by norm_num))

theorem tendsto_int_inv_one_add_sq_pow7_2 :
    Tendsto (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(7 / 2 : ℝ))) atTop
      (𝓝 (16 / 15)) := by
  have hstep : (fun B : ℝ => ∫ u in (-B)..B, (1 + u ^ 2) ^ (-(7 / 2 : ℝ))) =
      fun B : ℝ => ((2 * (5 / 2 : ℝ) - 1) / (2 * (5 / 2 : ℝ))) *
        (∫ u in (-B)..B, (1 + u ^ 2) ^ (-(5 / 2 : ℝ))) +
        B / ((5 / 2 : ℝ) * (1 + B ^ 2) ^ (5 / 2 : ℝ)) := by
    funext B
    simpa [show (-(7 / 2 : ℝ)) = -((5 / 2 : ℝ) + 1) by norm_num] using
      inv_one_add_sq_step (m := (5 / 2 : ℝ)) (by norm_num) B
  rw [hstep,
      show (16 / 15 : ℝ) = ((2 * (5 / 2 : ℝ) - 1) / (2 * (5 / 2 : ℝ))) * (4 / 3) + 0 by norm_num]
  exact (tendsto_int_inv_one_add_sq_pow5_2.const_mul _).add (tendsto_boundary_zero (by norm_num))

/-! ### 4. 1D Gaussian Limits and Moment Upper Bounds on `[-B, B]` -/

theorem tendsto_int_gaussian_1d {b : ℝ} (hb : 0 < b) :
    Tendsto (fun B : ℝ => ∫ u in (-B)..B, Real.exp (-b * u ^ 2)) atTop
      (𝓝 (Real.sqrt (Real.pi / b))) := by
  rw [← integral_gaussian b]
  exact intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq hb)
    tendsto_neg_atTop_atBot tendsto_id

theorem int_gaussian_moment2_le {B : ℝ} (hB : 0 < B) :
    (∫ u in (-B)..B, u ^ 2 * Real.exp (-3 * u ^ 2)) ≤
      (1 / 6 : ℝ) * ∫ u in (-B)..B, Real.exp (-3 * u ^ 2) := by
  let F (u : ℝ) : ℝ := -(1 / 6 : ℝ) * u * Real.exp (-3 * u ^ 2)
  let F' (u : ℝ) : ℝ := -(1 / 6 : ℝ) * Real.exp (-3 * u ^ 2) + u ^ 2 * Real.exp (-3 * u ^ 2)
  have hderiv : ∀ u ∈ uIcc (-B) B, HasDerivAt F (F' u) u := by
    intro u _
    have hexp := ((hasDerivAt_pow 2 u).const_mul (-3)).exp
    have hmul := ((hasDerivAt_id u).const_mul (-(1 / 6 : ℝ))).mul hexp
    refine hmul.congr_deriv ?_
    dsimp only [id, F']; push_cast; ring
  have hc1 : Continuous (fun u : ℝ => Real.exp (-3 * u ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hc2 : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-3 * u ^ 2)) :=
    (continuous_pow 2).mul hc1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hc1.const_mul _).add hc2).intervalIntegrable _ _)
  have hlin : (∫ u in (-B)..B, F' u) =
      -(1 / 6 : ℝ) * (∫ u in (-B)..B, Real.exp (-3 * u ^ 2)) +
        (∫ u in (-B)..B, u ^ 2 * Real.exp (-3 * u ^ 2)) := by
    dsimp only [F']
    rw [intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hFB : F B - F (-B) ≤ 0 := by
    dsimp only [F]; rw [neg_sq]
    have hexp_pos : 0 < Real.exp (-3 * B ^ 2) := Real.exp_pos _
    nlinarith
  linarith

theorem int_gaussian_moment4_le {B : ℝ} (hB : 0 < B) :
    (∫ u in (-B)..B, u ^ 4 * Real.exp (-3 * u ^ 2)) ≤
      (1 / 12 : ℝ) * ∫ u in (-B)..B, Real.exp (-3 * u ^ 2) := by
  let F (u : ℝ) : ℝ := -(1 / 6 : ℝ) * u ^ 3 * Real.exp (-3 * u ^ 2)
  let F' (u : ℝ) : ℝ := -(1 / 2 : ℝ) * (u ^ 2 * Real.exp (-3 * u ^ 2)) +
    u ^ 4 * Real.exp (-3 * u ^ 2)
  have hderiv : ∀ u ∈ uIcc (-B) B, HasDerivAt F (F' u) u := by
    intro u _
    have hexp := ((hasDerivAt_pow 2 u).const_mul (-3)).exp
    have hmul := ((hasDerivAt_pow 3 u).const_mul (-(1 / 6 : ℝ))).mul hexp
    refine hmul.congr_deriv ?_
    dsimp only [F']; push_cast; ring
  have hc1 : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-3 * u ^ 2)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hc2 : Continuous (fun u : ℝ => u ^ 4 * Real.exp (-3 * u ^ 2)) :=
    (continuous_pow 4).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hc1.const_mul _).add hc2).intervalIntegrable _ _)
  have hlin : (∫ u in (-B)..B, F' u) =
      -(1 / 2 : ℝ) * (∫ u in (-B)..B, u ^ 2 * Real.exp (-3 * u ^ 2)) +
        (∫ u in (-B)..B, u ^ 4 * Real.exp (-3 * u ^ 2)) := by
    dsimp only [F']
    rw [intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hFB : F B - F (-B) ≤ 0 := by
    dsimp only [F]
    have hneg3 : (-B) ^ 3 = -(B ^ 3) := by ring
    rw [hneg3, neg_sq]
    have hexp_pos : 0 < Real.exp (-3 * B ^ 2) := Real.exp_pos _
    have hB3_pos : 0 < B ^ 3 := pow_pos hB 3
    nlinarith
  have hm2 := int_gaussian_moment2_le hB
  linarith

end TruthMines.Results.YangMills4DStationaryGap

