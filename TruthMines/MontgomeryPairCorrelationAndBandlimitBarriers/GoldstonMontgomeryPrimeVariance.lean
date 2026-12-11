import TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers.GueKernelAndIntervalEquivalence

/-!
# Goldston–Montgomery Short-Interval Prime-Variance Regimes, Tail Uniqueness, and the `|α| ≤ 1` Bandlimit Indeterminacy Barrier

This module formalizes the spectral transfer linking Montgomery's pair-correlation form factor
`F(α)` to the Fejér-smoothed variance of primes in short intervals `(x, x + κ log x]`
(cf. Goldston & Montgomery 1987, *Pair correlation of zeros and primes in short intervals*;
Montgomery & Soundararajan 2002):

1. **Normalized Short-Interval Fejér Spectral Functional**
   (`goldstonMontgomeryWeight`, `goldstonMontgomeryVariance`,
    `goldstonMontgomeryWeight_unit_mass`):
   for logarithmic window ratio `κ > 0` (bandwidth `1 / κ`), the spectral weight
   `W_κ(α) = κ * max (1 - κ * |α|) 0` has unit `L¹` mass `∫_{-1/κ}^{1/κ} W_κ(α) dα = 1` and pairs
   against any form factor `F : ℝ → ℝ` via
   `V_κ(F) = ∫ α in (-1 / κ)..(1 / κ), F α * κ * (1 - κ * |α|)`.
2. **Exact Two-Regime GUE Prime-Variance Law & Smooth `κ = 1` Phase Transition**
   (`goldstonMontgomeryVariance_determined_on_long_intervals`,
    `goldstonMontgomeryVariance_gue_short_intervals`,
    `goldstonMontgomeryVariance_gue_tendsto_one`):
   - **Macroscopic PNT regime (`1 ≤ κ`, bandwidth `1 / κ ≤ 1`)**: every form factor `F` satisfying
     `F(α) = |α|` on `[-1, 1]` yields the identical exact variance `V_κ(F) = 1 / (3 * κ)`.
   - **Short-interval regime (`0 < κ ≤ 1`, bandwidth `1 / κ ≥ 1`)**: under `gueFormFactor`
     (`min |α| 1`), `V_κ(gueFormFactor) = 1 - κ + κ² / 3`, matching `1 / (3 * κ)` at `κ = 1` and
     converging to the Goldston–Montgomery / Cramér unit variance constant `1` as `κ → 0⁺`.
3. **Asymptotic Tail Recovery & Short-Interval Bandlimit Indeterminacy Barrier**
   (`goldstonMontgomeryVariance_constant_tail_formula`,
    `goldstonMontgomeryVariance_bandlimit_indeterminacy_barrier`):
   - For any form factor agreeing with `|α|` on `[-1, 1]` and taking constant value `c` on
     `1 < |α|`, `V_κ(F) = c * (1 - κ)² + κ - 2 * κ² / 3` on `0 < κ ≤ 1`, so `lim_{κ → 0⁺} V_κ(F) = c`
     uniquely recovers the off-band tail constant `c = 1`.
   - Conversely, knowing `F(α) = |α|` **only** on `[-1, 1]` leaves `V_κ(F)` strictly indeterminate
     for **every** `0 < κ < 1`: two non-negative even form factors `bandlimitCutoffForm` and
     `doubleTailRampForm` (`0 ≤ F ≤ 2`, with `doubleTailRampForm` continuous on all of `ℝ`) coincide
     identically with `gueFormFactor` throughout `[-1, 1]` (hence share `V_κ = 1 / (3 * κ)` for all
     `κ ≥ 1`), yet satisfy `V_κ(gueFormFactor) - V_κ(bandlimitCutoffForm) = (1 - κ)² > 0` for all
     `0 < κ < 1` and `V_κ(doubleTailRampForm) - V_κ(gueFormFactor) = 1 - 3 * κ + 7 * κ² / 3 > 0`
     for all `0 < κ ≤ 1 / 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private lemma ite_true_gm {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_gm {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs
  rfl

/-- Normalized Fejér spectral weight `W_κ(α) = κ * max (1 - κ * |α|) 0` of bandwidth `1 / κ`. -/
def goldstonMontgomeryWeight (κ α : ℝ) : ℝ :=
  κ * max (1 - κ * |α|) 0

/-- Goldston–Montgomery short-interval prime-variance functional
`V_κ(F) = ∫ α in (-1 / κ)..(1 / κ), F α * (κ * (1 - κ * |α|))`. -/
def goldstonMontgomeryVariance (F : ℝ → ℝ) (κ : ℝ) : ℝ :=
  ∫ α in (-1 / κ)..(1 / κ), F α * (κ * (1 - κ * |α|))

/-- Unit spectral normalization `∫_{-1/κ}^{1/κ} κ (1 - κ |α|) dα = 1` for every `κ > 0`. -/
theorem goldstonMontgomeryWeight_unit_mass {κ : ℝ} (hκ : 0 < κ) :
    goldstonMontgomeryVariance (fun _ => 1) κ = 1 := by
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  unfold goldstonMontgomeryVariance
  have hcont : Continuous (fun α : ℝ => (1 : ℝ) * (κ * (1 - κ * |α|))) := by continuity
  have hsp :
      (∫ α in (-1 / κ)..(1 / κ), (1 : ℝ) * (κ * (1 - κ * |α|))) =
        (∫ α in (-1 / κ)..0, (1 : ℝ) * (κ * (1 - κ * |α|))) +
        (∫ α in (0 : ℝ)..(1 / κ), (1 : ℝ) * (κ * (1 - κ * |α|))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1 / κ) 0)
      (hcont.intervalIntegrable (μ := volume) 0 (1 / κ))).symm
  have hsym :
      (∫ α in (-1 / κ)..0, (1 : ℝ) * (κ * (1 - κ * |α|))) =
        ∫ α in (0 : ℝ)..(1 / κ), (1 : ℝ) * (κ * (1 - κ * |α|)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun α : ℝ => (1 : ℝ) * (κ * (1 - κ * |α|))) (a := (0 : ℝ)) (b := 1 / κ)
    have hneg_div : -(1 / κ) = -1 / κ := (neg_div κ 1).symm
    simp only [neg_zero, abs_neg] at hcomp
    rw [hneg_div] at hcomp
    exact hcomp.symm
  have hpos :
      (∫ α in (0 : ℝ)..(1 / κ), (1 : ℝ) * (κ * (1 - κ * |α|))) =
        ∫ α in (0 : ℝ)..(1 / κ), (κ - κ ^ 2 * α) := by
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [Set.uIcc_of_le (le_of_lt (div_pos zero_lt_one hκ))] at hα
    rw [abs_of_nonneg hα.1]
    ring
  let F_anti : ℝ → ℝ := fun α => κ * α - κ ^ 2 * (α ^ 2 / 2)
  have hd : ∀ α ∈ Set.uIcc (0 : ℝ) (1 / κ), HasDerivAt F_anti (κ - κ ^ 2 * α) α := by
    intro α _
    convert ((hasDerivAt_id' α).const_mul κ).sub
      (((hasDerivAt_pow 2 α).div_const 2).const_mul (κ ^ 2)) using 1
    ring
  rw [hsp, hsym, hpos,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  dsimp [F_anti]
  field_simp [hκ_ne]
  ring

/-- **Macroscopic Uniqueness Theorem (`1 ≤ κ`)**:
for every `κ ≥ 1` (interval length `≥ log X`, spectral bandwidth `1 / κ ≤ 1`), **every** form
factor `F : ℝ → ℝ` satisfying `F α = |α|` on `[-1, 1]` evaluates to the exact variance
`goldstonMontgomeryVariance F κ = 1 / (3 * κ)` (including `gueFormFactor`). -/
theorem goldstonMontgomeryVariance_determined_on_long_intervals
    {F : ℝ → ℝ} (hF_band : ∀ α ∈ Set.Icc (-1 : ℝ) 1, F α = |α|)
    {κ : ℝ} (hκ : 1 ≤ κ) :
    goldstonMontgomeryVariance F κ = 1 / (3 * κ) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ_pos
  have hinv_le : 1 / κ ≤ 1 := div_le_one_of_le₀ hκ (le_of_lt hκ_pos)
  unfold goldstonMontgomeryVariance
  have hcongr :
      (∫ α in (-1 / κ)..(1 / κ), F α * (κ * (1 - κ * |α|))) =
        ∫ α in (-1 / κ)..(1 / κ), |α| * (κ * (1 - κ * |α|)) := by
    refine intervalIntegral.integral_congr fun α hα => ?_
    have hneg_div : -1 / κ = -(1 / κ) := neg_div _ _
    rw [hneg_div, Set.uIcc_of_le (by linarith [div_pos zero_lt_one hκ_pos])] at hα
    rw [hF_band α ⟨by linarith [hα.1], by linarith [hα.2]⟩]
  rw [hcongr]
  have hcont : Continuous (fun α : ℝ => |α| * (κ * (1 - κ * |α|))) := by continuity
  have hsp := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / κ) 0)
    (hcont.intervalIntegrable (μ := volume) 0 (1 / κ))).symm
  have hsym :
      (∫ α in (-1 / κ)..0, |α| * (κ * (1 - κ * |α|))) =
        ∫ α in (0 : ℝ)..(1 / κ), |α| * (κ * (1 - κ * |α|)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun α : ℝ => |α| * (κ * (1 - κ * |α|))) (a := (0 : ℝ)) (b := 1 / κ)
    have hneg_div : -(1 / κ) = -1 / κ := (neg_div κ 1).symm
    simp only [neg_zero, abs_neg] at hcomp
    rw [hneg_div] at hcomp
    exact hcomp.symm
  have hpos :
      (∫ α in (0 : ℝ)..(1 / κ), |α| * (κ * (1 - κ * |α|))) =
        ∫ α in (0 : ℝ)..(1 / κ), (κ * α - κ ^ 2 * α ^ 2) := by
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [Set.uIcc_of_le (le_of_lt (div_pos zero_lt_one hκ_pos))] at hα
    rw [abs_of_nonneg hα.1]
    ring
  let F_anti : ℝ → ℝ := fun α => κ * (α ^ 2 / 2) - κ ^ 2 * (α ^ 3 / 3)
  have hd : ∀ α ∈ Set.uIcc (0 : ℝ) (1 / κ),
      HasDerivAt F_anti (κ * α - κ ^ 2 * α ^ 2) α := by
    intro α _
    convert (((hasDerivAt_pow 2 α).div_const 2).const_mul κ).sub
      (((hasDerivAt_pow 3 α).div_const 3).const_mul (κ ^ 2)) using 1
    ring
  rw [hsp, hsym, hpos,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _)]
  dsimp [F_anti]
  field_simp [hκ_ne]
  ring

/-- **Constant-Tail Short-Interval Formula (`0 < κ ≤ 1`)**:
for any form factor `F : ℝ → ℝ` satisfying `F α = |α|` on `[-1, 1]` and `F α = c` for `1 < |α|`,
and every `0 < κ ≤ 1` (spectral bandwidth `1 / κ ≥ 1`),
`goldstonMontgomeryVariance F κ = c * (1 - κ)² + κ - 2 * κ² / 3`. -/
theorem goldstonMontgomeryVariance_constant_tail_formula
    {F : ℝ → ℝ} {c : ℝ}
    (hF_band : ∀ α ∈ Set.Icc (-1 : ℝ) 1, F α = |α|)
    (hF_tail : ∀ α : ℝ, 1 < |α| → F α = c)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1) :
    goldstonMontgomeryVariance F κ = c * (1 - κ) ^ 2 + κ - 2 * κ ^ 2 / 3 := by
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ_pos
  have hinv_ge : 1 ≤ 1 / κ := (one_le_div hκ_pos).mpr hκ_le
  let model : ℝ → ℝ := fun α =>
    (if |α| ≤ 1 then |α| else c) * (κ * (1 - κ * |α|))
  have hcongr_model :
      goldstonMontgomeryVariance F κ = ∫ α in (-1 / κ)..(1 / κ), model α := by
    unfold goldstonMontgomeryVariance
    refine intervalIntegral.integral_congr fun α _ => ?_
    dsimp [model]
    by_cases h1 : |α| ≤ 1
    · rw [ite_true_gm h1, hF_band α (abs_le.mp h1)]
    · rw [ite_false_gm h1, hF_tail α (lt_of_not_ge h1)]
  rw [hcongr_model]
  have hneg_le : -1 / κ ≤ -1 := by rw [neg_div]; linarith
  -- Segment 1: [-1/κ, -1] (equals c * κ * (1 + κ * α) on Ioo (-1/κ) (-1), hence a.e. on uIoc)
  have hae_seg1 :
      (fun α : ℝ => c * (κ * (1 + κ * α))) =ᶠ[ae (volume.restrict (Set.Ioc (-1 / κ) (-1)))]
        model := by
    change ∀ᵐ α ∂volume.restrict (Set.Ioc (-1 / κ) (-1)), c * (κ * (1 + κ * α)) = model α
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne_ae : ∀ᵐ α : ℝ ∂volume, α ≠ (-1 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [hne_ae] with α hne hα
    dsimp [model]
    have hlt_neg1 : α < -1 := lt_of_le_of_ne hα.2 hne
    have habs : |α| = -α := abs_of_neg (by linarith)
    have hnot : ¬ |α| ≤ 1 := by rw [habs]; linarith
    rw [ite_false_gm hnot, habs]; ring
  have hint_seg1 : IntervalIntegrable model volume (-1 / κ) (-1) := by
    have hi : IntervalIntegrable (fun α : ℝ => c * (κ * (1 + κ * α))) volume (-1 / κ) (-1) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hneg_le] at hi ⊢
    exact hi.congr hae_seg1
  have hint_seg2 : IntervalIntegrable model volume (-1) 0 := by
    have heq : EqOn (fun α : ℝ => -α * (κ * (1 + κ * α))) model (Set.Icc (-1) 0) := by
      intro α hα
      dsimp [model]
      have habs : |α| = -α := abs_of_nonpos hα.2
      have hle : |α| ≤ 1 := by rw [habs]; linarith [hα.1]
      rw [ite_true_gm hle, habs]; ring
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact (by continuity : Continuous _).continuousOn.congr heq.symm
  have hint_seg3 : IntervalIntegrable model volume 0 1 := by
    have heq : EqOn (fun α : ℝ => α * (κ * (1 - κ * α))) model (Set.Icc 0 1) := by
      intro α hα
      dsimp [model]
      have habs : |α| = α := abs_of_nonneg hα.1
      have hle : |α| ≤ 1 := by rw [habs]; exact hα.2
      rw [ite_true_gm hle, habs]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (by continuity : Continuous _).continuousOn.congr heq.symm
  have hint_seg4 : IntervalIntegrable model volume 1 (1 / κ) := by
    have heq : EqOn (fun α : ℝ => c * (κ * (1 - κ * α))) model (Set.Ioc 1 (1 / κ)) := by
      intro α hα
      dsimp [model]
      have habs : |α| = α := abs_of_nonneg (by linarith [hα.1])
      have hgt : ¬ |α| ≤ 1 := by rw [habs]; linarith [hα.1]
      rw [ite_false_gm hgt, habs]
    have hi : IntervalIntegrable (fun α : ℝ => c * (κ * (1 - κ * α))) volume 1 (1 / κ) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hinv_ge] at hi ⊢
    exact hi.congr_fun heq measurableSet_Ioc
  have hsplit4 :
      (∫ α in (-1 / κ)..(1 / κ), model α) =
        (∫ α in (-1 / κ)..(-1), model α) + (∫ α in (-1 : ℝ)..0, model α) +
        (∫ α in (0 : ℝ)..1, model α) + (∫ α in (1 : ℝ)..(1 / κ), model α) := by
    have h12 := (intervalIntegral.integral_add_adjacent_intervals hint_seg1 hint_seg2).symm
    have h123 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_seg1.trans hint_seg2) hint_seg3).symm
    have h1234 := (intervalIntegral.integral_add_adjacent_intervals
      ((hint_seg1.trans hint_seg2).trans hint_seg3) hint_seg4).symm
    linarith
  have hmodel_even : ∀ α : ℝ, model (-α) = model α := by
    intro α; dsimp [model]; simp [abs_neg]
  have hseg1_eq_4 : (∫ α in (-1 / κ)..(-1), model α) = ∫ α in (1 : ℝ)..(1 / κ), model α := by
    have hcomp := intervalIntegral.integral_comp_neg model (a := (1 : ℝ)) (b := 1 / κ)
    have hneg_div : -(1 / κ) = -1 / κ := (neg_div κ 1).symm
    simp only [hmodel_even] at hcomp
    rw [hneg_div] at hcomp
    exact hcomp.symm
  have hseg2_eq_3 : (∫ α in (-1 : ℝ)..0, model α) = ∫ α in (0 : ℝ)..1, model α := by
    have hcomp := intervalIntegral.integral_comp_neg model (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero, hmodel_even] at hcomp
    exact hcomp.symm
  have hseg3_val : (∫ α in (0 : ℝ)..1, model α) = κ / 2 - κ ^ 2 / 3 := by
    have hc3 : (∫ α in (0 : ℝ)..1, model α) = ∫ α in (0 : ℝ)..1, (κ * α - κ ^ 2 * α ^ 2) := by
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      dsimp [model]
      have habs : |α| = α := abs_of_nonneg hα.1
      have hle : |α| ≤ 1 := by rw [habs]; exact hα.2
      rw [ite_true_gm hle, habs]; ring
    let F3 : ℝ → ℝ := fun α => κ * (α ^ 2 / 2) - κ ^ 2 * (α ^ 3 / 3)
    have hd3 : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F3 (κ * α - κ ^ 2 * α ^ 2) α := by
      intro α _
      convert (((hasDerivAt_pow 2 α).div_const 2).const_mul κ).sub
        (((hasDerivAt_pow 3 α).div_const 3).const_mul (κ ^ 2)) using 1
      ring
    rw [hc3, intervalIntegral.integral_eq_sub_of_hasDerivAt hd3
      ((by continuity : Continuous _).intervalIntegrable _ _)]
    dsimp [F3]; ring
  have hseg4_val : (∫ α in (1 : ℝ)..(1 / κ), model α) = c * (1 - κ) ^ 2 / 2 := by
    have hc4 :
        (∫ α in (1 : ℝ)..(1 / κ), model α) =
          ∫ α in (1 : ℝ)..(1 / κ), (c * κ - c * κ ^ 2 * α) := by
      rw [intervalIntegral.integral_of_le hinv_ge, intervalIntegral.integral_of_le hinv_ge]
      refine setIntegral_congr_fun measurableSet_Ioc fun α hα => ?_
      dsimp [model]
      have habs : |α| = α := abs_of_nonneg (by linarith [hα.1])
      have hgt : ¬ |α| ≤ 1 := by rw [habs]; linarith [hα.1]
      rw [ite_false_gm hgt, habs]; ring
    let F4 : ℝ → ℝ := fun α => c * κ * α - c * κ ^ 2 * (α ^ 2 / 2)
    have hd4 : ∀ α ∈ Set.uIcc (1 : ℝ) (1 / κ), HasDerivAt F4 (c * κ - c * κ ^ 2 * α) α := by
      intro α _
      convert ((hasDerivAt_id' α).const_mul (c * κ)).sub
        (((hasDerivAt_pow 2 α).div_const 2).const_mul (c * κ ^ 2)) using 1
      ring
    rw [hc4, intervalIntegral.integral_eq_sub_of_hasDerivAt hd4
      ((by continuity : Continuous _).intervalIntegrable _ _)]
    dsimp [F4]
    field_simp [hκ_ne]
    ring
  rw [hsplit4, hseg1_eq_4, hseg2_eq_3, hseg3_val, hseg4_val]
  ring

/-- **GUE Short-Interval Prime-Variance Law (`0 < κ ≤ 1`)**:
for `gueFormFactor α = min |α| 1`,
`goldstonMontgomeryVariance gueFormFactor κ = 1 - κ + κ² / 3` on `0 < κ ≤ 1`. -/
theorem goldstonMontgomeryVariance_gue_short_intervals
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1) :
    goldstonMontgomeryVariance gueFormFactor κ = 1 - κ + κ ^ 2 / 3 := by
  have h := goldstonMontgomeryVariance_constant_tail_formula
    (F := gueFormFactor) (c := 1)
    (fun α hα => by unfold gueFormFactor; exact min_eq_left (abs_le.mpr hα))
    (fun α hα => by unfold gueFormFactor; exact min_eq_right (le_of_lt hα))
    hκ_pos hκ_le
  linarith

/-- **Goldston–Montgomery / Cramér Unit-Variance Limit (`κ → 0⁺`)**:
as the short-interval logarithmic ratio `κ → 0⁺`, `goldstonMontgomeryVariance gueFormFactor κ → 1`. -/
theorem goldstonMontgomeryVariance_gue_tendsto_one :
    Tendsto (goldstonMontgomeryVariance gueFormFactor) (𝓝[>] 0) (nhds 1) := by
  have hpoly : Tendsto (fun κ : ℝ => 1 - κ + κ ^ 2 / 3) (𝓝[>] 0) (nhds 1) := by
    have hc : Continuous (fun κ : ℝ => 1 - κ + κ ^ 2 / 3) := by continuity
    have h0 : (1 : ℝ) - 0 + 0 ^ 2 / 3 = 1 := by norm_num
    simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hpoly.congr' ?_
  rw [eventuallyEq_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with κ hball hκ_pos
  rw [mem_Ioi] at hκ_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hκ_pos] at hball
  exact (goldstonMontgomeryVariance_gue_short_intervals hκ_pos (le_of_lt hball)).symm

/-- Off-band zero-cutoff form factor `F_cut(α) = if |α| ≤ 1 then |α| else 0`. -/
def bandlimitCutoffForm (α : ℝ) : ℝ :=
  if |α| ≤ 1 then |α| else 0

/-- Continuous non-negative upper-envelope form factor `F_double(α) = min |α| 2`, agreeing
identically with `gueFormFactor α = |α|` throughout `[-1, 1]` while saturating at `2` for `|α| ≥ 2`. -/
def doubleTailRampForm (α : ℝ) : ℝ :=
  min |α| 2

lemma doubleTailRampForm_eq_two_mul_gue_half (α : ℝ) :
    doubleTailRampForm α = 2 * gueFormFactor (α / 2) := by
  unfold doubleTailRampForm gueFormFactor
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rcases le_total |α| 2 with hle | hge
  · rw [min_eq_left hle, min_eq_left (by linarith)]
    ring
  · rw [min_eq_right hge, min_eq_right (by linarith)]
    ring

/-- **Short-Interval Bandlimit Indeterminacy Barrier**:
1. `bandlimitCutoffForm`, `gueFormFactor`, and `doubleTailRampForm` are non-negative, even, and
   **coincide identically** (`= |α|`) throughout Montgomery's `[-1, 1]` band, so all three have
   identical macroscopic variance `1 / (3 * κ)` for every `κ ≥ 1`.
2. For **every** short-interval ratio `0 < κ < 1`,
   `goldstonMontgomeryVariance gueFormFactor κ - goldstonMontgomeryVariance bandlimitCutoffForm κ = (1 - κ)² > 0`.
3. For every `0 < κ ≤ 1 / 2`, `doubleTailRampForm` (continuous on all of `ℝ` with `0 ≤ F ≤ 2`)
   exceeds `goldstonMontgomeryVariance gueFormFactor κ` by `1 - 3 * κ + 7 * κ² / 3 > 0`. -/
theorem goldstonMontgomeryVariance_bandlimit_indeterminacy_barrier :
    (∀ α ∈ Set.Icc (-1 : ℝ) 1,
      bandlimitCutoffForm α = gueFormFactor α ∧ doubleTailRampForm α = gueFormFactor α) ∧
    (∀ α : ℝ, 0 ≤ bandlimitCutoffForm α ∧ 0 ≤ doubleTailRampForm α ∧
      doubleTailRampForm α ≤ 2) ∧
    Continuous doubleTailRampForm ∧
    (∀ κ : ℝ, 1 ≤ κ →
      goldstonMontgomeryVariance bandlimitCutoffForm κ = 1 / (3 * κ) ∧
      goldstonMontgomeryVariance gueFormFactor κ = 1 / (3 * κ) ∧
      goldstonMontgomeryVariance doubleTailRampForm κ = 1 / (3 * κ)) ∧
    (∀ κ : ℝ, 0 < κ → κ < 1 →
      goldstonMontgomeryVariance gueFormFactor κ -
        goldstonMontgomeryVariance bandlimitCutoffForm κ = (1 - κ) ^ 2 ∧
      0 < goldstonMontgomeryVariance gueFormFactor κ -
        goldstonMontgomeryVariance bandlimitCutoffForm κ) ∧
    (∀ κ : ℝ, 0 < κ → κ ≤ 1 / 2 →
      goldstonMontgomeryVariance doubleTailRampForm κ -
        goldstonMontgomeryVariance gueFormFactor κ = 1 - 3 * κ + 7 * κ ^ 2 / 3 ∧
      0 < goldstonMontgomeryVariance doubleTailRampForm κ -
        goldstonMontgomeryVariance gueFormFactor κ) := by
  have hband_cut : ∀ α ∈ Set.Icc (-1 : ℝ) 1, bandlimitCutoffForm α = |α| := by
    intro α hα
    unfold bandlimitCutoffForm
    exact ite_true_gm (abs_le.mpr hα) _ _
  have hband_gue : ∀ α ∈ Set.Icc (-1 : ℝ) 1, gueFormFactor α = |α| := by
    intro α hα
    unfold gueFormFactor
    exact min_eq_left (abs_le.mpr hα)
  have hband_dbl : ∀ α ∈ Set.Icc (-1 : ℝ) 1, doubleTailRampForm α = |α| := by
    intro α hα
    unfold doubleTailRampForm
    have habs : |α| ≤ 1 := abs_le.mpr hα
    exact min_eq_left (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    rw [hband_cut α hα, hband_gue α hα, hband_dbl α hα]
    exact ⟨rfl, rfl⟩
  · intro α
    refine ⟨?_, ?_, ?_⟩
    · unfold bandlimitCutoffForm
      split_ifs
      · exact abs_nonneg α
      · norm_num
    · unfold doubleTailRampForm
      exact le_min (abs_nonneg α) (by norm_num)
    · unfold doubleTailRampForm
      exact min_le_right _ _
  · unfold doubleTailRampForm
    continuity
  · intro κ hκ
    exact ⟨goldstonMontgomeryVariance_determined_on_long_intervals hband_cut hκ,
           goldstonMontgomeryVariance_determined_on_long_intervals hband_gue hκ,
           goldstonMontgomeryVariance_determined_on_long_intervals hband_dbl hκ⟩
  · intro κ hκ_pos hκ_lt
    have hgue := goldstonMontgomeryVariance_gue_short_intervals hκ_pos (le_of_lt hκ_lt)
    have hcut := goldstonMontgomeryVariance_constant_tail_formula
      (F := bandlimitCutoffForm) (c := 0) hband_cut
      (fun α hα => by
        unfold bandlimitCutoffForm
        exact ite_false_gm (not_le.mpr hα) _ _)
      hκ_pos (le_of_lt hκ_lt)
    have hdiff :
        goldstonMontgomeryVariance gueFormFactor κ -
          goldstonMontgomeryVariance bandlimitCutoffForm κ = (1 - κ) ^ 2 := by
      rw [hgue, hcut]; ring
    refine ⟨hdiff, ?_⟩
    rw [hdiff]
    exact sq_pos_of_pos (by linarith)
  · intro κ hκ_pos hκ_half
    have hgue := goldstonMontgomeryVariance_gue_short_intervals hκ_pos (by linarith)
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ_pos
    -- Change variable β = α / 2 (α = 2 * β) to relate V_κ(doubleTailRampForm) = 2 * V_{2κ}(gueFormFactor)
    have hdbl_scale :
        goldstonMontgomeryVariance doubleTailRampForm κ =
          2 * goldstonMontgomeryVariance gueFormFactor (2 * κ) := by
      unfold goldstonMontgomeryVariance
      have hcomp := intervalIntegral.integral_comp_mul_right
        (fun β : ℝ => gueFormFactor β * ((2 * κ) * (1 - (2 * κ) * |β|)))
        (by norm_num : (1 / 2 : ℝ) ≠ 0) (a := -1 / κ) (b := 1 / κ)
      -- smul_eq_mul gives (1/2)⁻¹ * ∫ in (-1/κ)..(1/κ) = ∫ in ((-1/κ)*(1/2))..((1/κ)*(1/2))
      rw [smul_eq_mul] at hcomp
      have h_lo : (-1 / κ) * (1 / 2 : ℝ) = -1 / (2 * κ) := by field_simp [hκ_ne]
      have h_hi : (1 / κ) * (1 / 2 : ℝ) = 1 / (2 * κ) := by field_simp [hκ_ne]
      have h_inv : ((1 / 2 : ℝ)⁻¹) = 2 := by norm_num
      rw [h_lo, h_hi, h_inv] at hcomp
      have hint_eq :
          (∫ α in (-1 / κ)..(1 / κ), doubleTailRampForm α * (κ * (1 - κ * |α|))) =
            ∫ x in (-1 / κ)..(1 / κ),
              gueFormFactor (x * (1 / 2)) * (2 * κ * (1 - 2 * κ * |x * (1 / 2)|)) := by
        refine intervalIntegral.integral_congr fun α _ => ?_
        rw [doubleTailRampForm_eq_two_mul_gue_half]
        have harg : α * (1 / 2 : ℝ) = α / 2 := by ring
        have habs : |α / 2| = |α| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [harg, habs]
        ring
      rw [hint_eq, hcomp]
    have hgue_two := goldstonMontgomeryVariance_gue_short_intervals
      (by linarith : 0 < 2 * κ) (by linarith : 2 * κ ≤ 1)
    have hdiff :
        goldstonMontgomeryVariance doubleTailRampForm κ -
          goldstonMontgomeryVariance gueFormFactor κ = 1 - 3 * κ + 7 * κ ^ 2 / 3 := by
      rw [hdbl_scale, hgue_two, hgue]; ring
    refine ⟨hdiff, ?_⟩
    rw [hdiff]
    have hsq : 1 - 3 * κ + 7 * κ ^ 2 / 3 = (1 - (3 / 2 : ℝ) * κ) ^ 2 + (1 / 12 : ℝ) * κ ^ 2 := by
      ring
    rw [hsq]
    nlinarith [sq_nonneg (1 - (3 / 2 : ℝ) * κ), sq_pos_of_pos hκ_pos]

end

end TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers
