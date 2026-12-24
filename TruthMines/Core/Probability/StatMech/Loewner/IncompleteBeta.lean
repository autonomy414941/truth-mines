module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The incomplete beta integral

For real `a`, `b` and `w ∈ [0, 1]` we write `incompleteBeta a b w = ∫₀ʷ uᵃ (1 - u)ᵇ du`. The
probabilities that real points are swallowed by SLE in a given order are quotients of such integrals.
We prove the facts about this function which are used there: its derivatives, its monotonicity, its
continuity at the ends of `[0, 1]` when it is finite there, and its divergence at `1` for `b ≤ -1`.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory

variable {a b w x y : ℝ}

/-- The incomplete beta integral `∫₀ʷ uᵃ (1 - u)ᵇ du`. -/
noncomputable def incompleteBeta (a b w : ℝ) : ℝ := ∫ u in (0 : ℝ)..w, u ^ a * (1 - u) ^ b

@[simp]
theorem incompleteBeta_zero (a b : ℝ) : incompleteBeta a b 0 = 0 :=
  intervalIntegral.integral_same

theorem intervalIntegrable_beta_of_lt (ha : -1 < a) (b : ℝ) (hw0 : 0 ≤ w) (hw : w < 1) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ a * (1 - u) ^ b) volume 0 w := by
  refine (intervalIntegral.intervalIntegrable_rpow' ha).mul_continuousOn ?_
  refine (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦ Or.inl ?_
  rw [uIcc_of_le hw0] at hu
  have := hu.2
  simp only [Pi.sub_apply, id]
  linarith

theorem intervalIntegrable_beta (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ a * (1 - u) ^ b) volume 0 1 := by
  have h1 := intervalIntegrable_beta_of_lt ha b (w := 1 / 2) (by norm_num) (by norm_num)
  have h2 := (intervalIntegrable_beta_of_lt hb a (w := 1 / 2) (by norm_num)
    (by norm_num)).comp_sub_left 1
  refine h1.trans ?_
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [sub_zero, h3] at h2
  refine h2.symm.congr fun u _ ↦ ?_
  simp only [sub_sub_cancel]
  ring

/-- The integrand is integrable on `[0, y]` if `y < 1`, or if `y = 1` and `b > -1`. -/
theorem intervalIntegrable_beta_of_le (ha : -1 < a) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hy : y < 1 ∨ -1 < b) : IntervalIntegrable (fun u : ℝ ↦ u ^ a * (1 - u) ^ b) volume 0 y := by
  rcases hy with hy | hy
  · exact intervalIntegrable_beta_of_lt ha b hy0 hy
  · refine (intervalIntegrable_beta ha hy).mono_set ?_
    rw [uIcc_of_le hy0, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hy1

theorem incompleteBeta_sub (ha : -1 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hy : y < 1 ∨ -1 < b) :
    incompleteBeta a b y - incompleteBeta a b x = ∫ u in x..y, u ^ a * (1 - u) ^ b := by
  have h1 := intervalIntegrable_beta_of_le ha (hx.trans hxy) hy1 hy
  refine intervalIntegral.integral_interval_sub_left h1 (h1.mono_set ?_)
  rw [uIcc_of_le hx, uIcc_of_le (hx.trans hxy)]
  exact Icc_subset_Icc_right hxy

theorem incompleteBeta_lt (ha : -1 < a) (hx : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1)
    (hy : y < 1 ∨ -1 < b) : incompleteBeta a b x < incompleteBeta a b y := by
  rw [← sub_pos, incompleteBeta_sub ha hx hxy.le hy1 hy]
  have h1 := intervalIntegrable_beta_of_le ha (hx.trans hxy.le) hy1 hy
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (h1.mono_set ?_) (fun u hu ↦ ?_) hxy
  · rw [uIcc_of_le hxy.le, uIcc_of_le (hx.trans hxy.le)]
    exact Icc_subset_Icc_left hx
  · exact mul_pos (Real.rpow_pos_of_pos (hx.trans_lt hu.1) _)
      (Real.rpow_pos_of_pos (by linarith [hu.2]) _)

theorem incompleteBeta_pos (ha : -1 < a) (hy0 : 0 < y) (hy1 : y ≤ 1) (hy : y < 1 ∨ -1 < b) :
    0 < incompleteBeta a b y := by
  simpa using incompleteBeta_lt ha le_rfl hy0 hy1 hy

theorem incompleteBeta_nonneg (ha : -1 < a) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hy : y < 1 ∨ -1 < b) :
    0 ≤ incompleteBeta a b y := by
  rcases hy0.eq_or_lt with rfl | hy0
  · simp
  · exact (incompleteBeta_pos ha hy0 hy1 hy).le

theorem incompleteBeta_le (ha : -1 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hy : y < 1 ∨ -1 < b) : incompleteBeta a b x ≤ incompleteBeta a b y := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  · exact (incompleteBeta_lt ha hx hxy hy1 hy).le

theorem hasDerivAt_beta (a b : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ u ^ a * (1 - u) ^ b)
      (w ^ a * (1 - w) ^ b * (a / w - b / (1 - w))) w := by
  have h0 : w ≠ 0 := hw.1.ne'
  have h1 : 1 - w ≠ 0 := (sub_pos.2 hw.2).ne'
  have h2 := (Real.hasDerivAt_rpow_const (p := a) (Or.inl h0)).fun_mul
    (((hasDerivAt_id' w).const_sub 1).rpow_const (p := b) (Or.inl h1))
  refine h2.congr_deriv ?_
  rw [Real.rpow_sub_one h0, Real.rpow_sub_one h1]
  field_simp
  ring

theorem hasDerivAt_incompleteBeta (ha : -1 < a) (b : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (incompleteBeta a b) (w ^ a * (1 - w) ^ b) w := by
  have hc : ContinuousOn (fun u : ℝ ↦ u ^ a * (1 - u) ^ b) (Ioo 0 1) :=
    fun u hu ↦ (hasDerivAt_beta a b hu).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_beta_of_lt ha b hw.1.le hw.2)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo w hw) (hasDerivAt_beta a b hw).continuousAt

theorem contDiffOn_incompleteBeta (ha : -1 < a) (b : ℝ) :
    ContDiffOn ℝ 3 (incompleteBeta a b) (Ioo 0 1) := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun w hw ↦ (hasDerivAt_incompleteBeta ha b hw).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  refine ContDiffOn.congr (f := fun u : ℝ ↦ u ^ a * (1 - u) ^ b) (fun w hw ↦ ?_)
    fun w hw ↦ (hasDerivAt_incompleteBeta ha b hw).deriv
  exact ((contDiffAt_id.rpow_const_of_ne hw.1.ne').mul
    ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne
      (sub_pos.2 hw.2).ne')).contDiffWithinAt

theorem continuousOn_incompleteBeta (ha : -1 < a) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hy : y < 1 ∨ -1 < b) : ContinuousOn (incompleteBeta a b) (Icc 0 y) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_beta_of_le ha hy0 hy1 hy) left_mem_uIcc
  rwa [uIcc_of_le hy0] at h1

/-- For `b ≤ -1`, the incomplete beta integral diverges at `1`. -/
theorem neg_log_le_incompleteBeta (ha : -1 < a) (ha0 : a ≤ 0) (hb : b ≤ -1) (hw0 : 0 ≤ w)
    (hw : w < 1) : -Real.log (1 - w) ≤ incompleteBeta a b w := by
  have h1 : ∫ u in (0 : ℝ)..w, (1 - u)⁻¹ = -Real.log (1 - w) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) 1, sub_zero,
      integral_inv_of_pos (sub_pos.2 hw) one_pos, one_div, Real.log_inv]
  rw [← h1]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hw0 ?_
    (intervalIntegrable_beta_of_lt ha b hw0 hw) fun u hu ↦ ?_
  · refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
    rw [uIcc_of_le hw0] at hu
    exact ((continuousAt_const.sub continuousAt_id).inv₀
      (by simp only [Pi.sub_apply, id]; linarith [hu.2])).continuousWithinAt
  · have hu0 : 0 < 1 - u := by linarith [hu.2]
    have h2 : 1 ≤ u ^ a :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu.1 (hu.2.le.trans hw.le) ha0
    have h3 : (1 - u)⁻¹ ≤ (1 - u) ^ b := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith [hu.1]) hb
    calc (1 - u)⁻¹ ≤ (1 - u) ^ b := h3
      _ ≤ u ^ a * (1 - u) ^ b := le_mul_of_one_le_left (Real.rpow_nonneg hu0.le _) h2

/-- The reflection `u ↦ 1 - u`. -/
theorem incompleteBeta_one_sub (ha : -1 < a) (hw0 : 0 ≤ w) (hw : w ≤ 1) :
    incompleteBeta a a (1 - w) = incompleteBeta a a 1 - incompleteBeta a a w := by
  rw [incompleteBeta_sub ha hw0 hw le_rfl (Or.inr ha), incompleteBeta]
  have h1 := intervalIntegral.integral_comp_sub_left (a := w) (b := 1)
    (fun u : ℝ ↦ u ^ a * (1 - u) ^ a) 1
  rw [sub_self] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [sub_sub_cancel]
  ring

end TruthMines.Core.Probability.StatMech
