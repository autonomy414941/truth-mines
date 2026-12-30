module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.ShortFormalVieta
public import Mathlib.Analysis.Normed.Ring.Ultra
import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.UltrametricUnits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Ultrametric formal disc addition and Lutz--Vieta torsion bounds

The existing sharp radius-five error estimate for integral short
Weierstrass models over arbitrary ultrametric normed fields of
characteristic zero, with its multiplication and torsion consequences.
No completeness or algebraic-closure embedding is assumed.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve (norm_one_sub_eq_one_of_lt_one)
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem ultrametric_norm_y_le_one_of_norm_x_le_one {A B x y : K}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (heq : (shortWeierstrassCurve A B).toAffine.Equation x y) (hx : ‖x‖ ≤ 1) :
    ‖y‖ ≤ 1 := by
  have hcurve := shortCurve_eq_of_affine heq
  have hx3 : ‖x ^ 3‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx
  have hAx : ‖A * x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hA hx (norm_nonneg x) zero_le_one).trans_eq (one_mul 1)
  have hysq : ‖y‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, hcurve]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hB)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx3 hAx)
  nlinarith [norm_nonneg y]

theorem ultrametric_norm_y_sq_eq_cube_of_one_lt {A B x y : K}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (heq : (shortWeierstrassCurve A B).toAffine.Equation x y) (hx : 1 < ‖x‖) :
    ‖y‖ ^ 2 = ‖x‖ ^ 3 ∧ x ≠ 0 ∧ y ≠ 0 ∧
      ‖-x / y‖ ^ 2 = ‖x‖⁻¹ ∧ 0 < ‖-x / y‖ ∧ ‖-x / y‖ < 1 ∧ ‖-1 / y‖ = ‖-x / y‖ ^ 3 := by
  have hcurve := shortCurve_eq_of_affine heq
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hrem : ‖A * x + B‖ < ‖x ^ 3‖ := by
    have hAx : ‖A * x‖ ≤ ‖x‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg x) hA
    have hle : ‖A * x + B‖ ≤ ‖x‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hAx (hB.trans hx.le))
    have hlt : ‖x‖ < ‖x‖ ^ 3 := by
      calc ‖x‖ = ‖x‖ * 1 := (mul_one _).symm
        _ < ‖x‖ * ‖x‖ ^ 2 := mul_lt_mul_of_pos_left (one_lt_pow₀ hx (by omega)) hx_pos
        _ = ‖x‖ ^ 3 := by ring
    rw [norm_pow]
    exact hle.trans_lt hlt
  have hysq : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
    rw [← norm_pow, hcurve, add_assoc]
    exact ((IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrem.ne').trans
      (max_eq_left hrem.le)).trans (norm_pow x 3)
  have hy_pos : 0 < ‖y‖ := by
    by_contra hy0
    have h0 : ‖y‖ = 0 := le_antisymm (not_lt.mp hy0) (norm_nonneg y)
    have hx3_pos : 0 < ‖x‖ ^ 3 := pow_pos hx_pos 3
    rw [← hysq, h0] at hx3_pos
    norm_num at hx3_pos
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hz_sq : ‖-x / y‖ ^ 2 = ‖x‖⁻¹ := by
    rw [norm_div, norm_neg, div_pow, hysq]
    field_simp [hx_pos.ne']
  have hz_pos : 0 < ‖-x / y‖ := by
    rw [norm_div, norm_neg]
    exact div_pos hx_pos hy_pos
  have hz_lt : ‖-x / y‖ < 1 := by
    have hinv_lt : ‖x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    rw [← hz_sq] at hinv_lt
    nlinarith [hz_pos]
  have hw_eq : ‖-1 / y‖ = ‖-x / y‖ ^ 3 := by
    have hsq : ‖-1 / y‖ ^ 2 = (‖-x / y‖ ^ 3) ^ 2 := by
      rw [norm_div, norm_neg, norm_one, div_pow, one_pow, hysq]
      have hpow : (‖-x / y‖ ^ 3) ^ 2 = (‖-x / y‖ ^ 2) ^ 3 := by ring
      rw [hpow, hz_sq, inv_pow]
      field_simp [hx_pos.ne']
    nlinarith [norm_nonneg (-1 / y), pow_nonneg (norm_nonneg (-x / y)) 3, hsq]
  exact ⟨hysq, hx_ne, hy_ne, hz_sq, hz_pos, hz_lt, hw_eq⟩

/-- Ultrametric formal disk of radius `r` around infinity on `y² = x³ + A x + B`. -/
def inUltrametricFormalDisk (A B : K) (r : ℝ)
    (P : (shortWeierstrassCurve A B).toAffine.Point) : Prop :=
  P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧ 1 < ‖x‖ ∧ ‖nativeZ _ P‖ ≤ r

theorem ultrametricFormalDisk_add [DecidableEq K] [CharZero K] {A B : K} {r : ℝ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {P₁ P₂ : (shortWeierstrassCurve A B).toAffine.Point}
    (hP₁ : inUltrametricFormalDisk A B r P₁) (hP₂ : inUltrametricFormalDisk A B r P₂) :
    inUltrametricFormalDisk A B r (P₁ + P₂) ∧
      ‖nativeZ _ (P₁ + P₂) - (nativeZ _ P₁ + nativeZ _ P₂)‖ ≤ r ^ 5 := by
  rcases hP₁ with rfl | ⟨x₁, y₁, h₁, rfl, hx₁_gt, hz₁_le⟩
  · simp [hP₂, pow_nonneg hr0]
  rcases hP₂ with rfl | ⟨x₂, y₂, h₂, rfl, hx₂_gt, hz₂_le⟩
  · refine ⟨Or.inr ⟨x₁, y₁, h₁, by simp, hx₁_gt, by simpa using hz₁_le⟩, ?_⟩
    simp [pow_nonneg hr0]
  obtain ⟨_, hx₁_ne, hy₁_ne, _, _, _, hw₁_eq⟩ :=
    ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB h₁.1 hx₁_gt
  obtain ⟨_, hx₂_ne, hy₂_ne, _, _, _, hw₂_eq⟩ :=
    ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB h₂.1 hx₂_gt
  set z₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  have hz₁_r : ‖z₁‖ ≤ r := by simpa only [nativeZ_some] using hz₁_le
  have hz₂_r : ‖z₂‖ ≤ r := by simpa only [nativeZ_some] using hz₂_le
  have hw₁_r : ‖w₁‖ ≤ r ^ 3 := by
    rw [hw₁_eq]
    exact pow_le_pow_left₀ (norm_nonneg z₁) hz₁_r 3
  have hw₂_r : ‖w₂‖ ≤ r ^ 3 := by
    rw [hw₂_eq]
    exact pow_le_pow_left₀ (norm_nonneg z₂) hz₂_r 3
  have hr_pow_lt : ∀ {n : ℕ}, 1 ≤ n → r ^ n < 1 := fun {n} hn ↦
    pow_lt_one₀ hr0 hr1 (by omega)
  have hr6_le_r4 : r ^ 6 ≤ r ^ 4 := by
    have hr2 : r ^ 2 ≤ 1 := (hr_pow_lt (by omega : 1 ≤ 2)).le
    calc r ^ 6 = r ^ 4 * r ^ 2 := by ring
      _ ≤ r ^ 4 * 1 := mul_le_mul_of_nonneg_left hr2 (pow_nonneg hr0 4)
      _ = r ^ 4 := mul_one _
  have hr6_le_r2 : r ^ 6 ≤ r ^ 2 := by
    have hr4 : r ^ 4 ≤ 1 := (hr_pow_lt (by omega : 1 ≤ 4)).le
    calc r ^ 6 = r ^ 2 * r ^ 4 := by ring
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hr4 (pow_nonneg hr0 2)
      _ = r ^ 2 := mul_one _
  have hr7_le_r5 : r ^ 7 ≤ r ^ 5 := by
    have hr2 : r ^ 2 ≤ 1 := (hr_pow_lt (by omega : 1 ≤ 2)).le
    calc r ^ 7 = r ^ 5 * r ^ 2 := by ring
      _ ≤ r ^ 5 * 1 := mul_le_mul_of_nonneg_left hr2 (pow_nonneg hr0 5)
      _ = r ^ 5 := mul_one _
  have hr5_le_r : r ^ 5 ≤ r := by
    have hr4 : r ^ 4 ≤ 1 := (hr_pow_lt (by omega : 1 ≤ 4)).le
    calc r ^ 5 = r * r ^ 4 := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr4 hr0
      _ = r := mul_one _
  -- Bound `den_lam = 1 - A z₁ (w₂ + w₁) - B (w₂² + w₂ w₁ + w₁²)`.
  have hden_rem : ‖A * z₁ * (w₂ + w₁) + B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ < 1 := by
    have h1 : ‖A * z₁ * (w₂ + w₁)‖ ≤ r ^ 4 := by
      rw [norm_mul, norm_mul]
      have hw_sum : ‖w₂ + w₁‖ ≤ r ^ 3 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw₂_r hw₁_r)
      calc ‖A‖ * ‖z₁‖ * ‖w₂ + w₁‖
          ≤ 1 * r * r ^ 3 := mul_le_mul
            (mul_le_mul hA hz₁_r (norm_nonneg z₁) zero_le_one) hw_sum
            (norm_nonneg _) (by positivity)
        _ = r ^ 4 := by ring
    have h2 : ‖B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ ≤ r ^ 6 := by
      rw [norm_mul]
      have hw_q : ‖w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2‖ ≤ r ^ 6 := by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_pow]
            exact (pow_le_pow_left₀ (norm_nonneg w₂) hw₂_r 2).trans_eq (by ring)
          · rw [norm_mul]
            exact (mul_le_mul hw₂_r hw₁_r (norm_nonneg w₁) (pow_nonneg hr0 3)).trans_eq (by ring)
        · rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg w₁) hw₁_r 2).trans_eq (by ring)
      calc ‖B‖ * ‖w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2‖
          ≤ 1 * r ^ 6 := mul_le_mul hB hw_q (norm_nonneg _) zero_le_one
        _ = r ^ 6 := one_mul _
    exact ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le h1 (h2.trans hr6_le_r4))).trans_lt (hr_pow_lt (by omega : 1 ≤ 4))
  have hden_lam_norm : ‖1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ = 1 := by
    have hrew : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) =
        1 - (A * z₁ * (w₂ + w₁) + B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) := by ring
    rw [hrew]
    exact norm_one_sub_eq_one_of_lt_one hden_rem
  have hden_lam_ne : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hden_lam_norm
    norm_num at hden_lam_norm
  set lam := vietaSlope A B z₁ w₁ z₂ w₂
  set nu := vietaIntercept A B z₁ w₁ z₂ w₂
  have hlam_le : ‖lam‖ ≤ r ^ 2 := by
    change ‖(z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
      (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2))‖ ≤ r ^ 2
    rw [norm_div, hden_lam_norm, div_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z₂) hz₂_r 2
        · rw [norm_mul]; exact (mul_le_mul hz₂_r hz₁_r (norm_nonneg z₁) hr0).trans_eq (by ring)
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z₁) hz₁_r 2
    · rw [norm_mul, norm_pow]
      have hw2_sq : ‖w₂‖ ^ 2 ≤ r ^ 6 :=
        (pow_le_pow_left₀ (norm_nonneg w₂) hw₂_r 2).trans_eq (by ring)
      exact (mul_le_mul hA hw2_sq (by positivity) zero_le_one).trans (by linarith)
  have hc3_rem : ‖A * lam ^ 2 + B * lam ^ 3‖ < 1 := by
    have h1 : ‖A * lam ^ 2‖ ≤ r ^ 4 := by
      rw [norm_mul, norm_pow]
      have hl2 : ‖lam‖ ^ 2 ≤ r ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2).trans_eq (by ring)
      exact (mul_le_mul hA hl2 (by positivity) zero_le_one).trans_eq (one_mul _)
    have h2 : ‖B * lam ^ 3‖ ≤ r ^ 6 := by
      rw [norm_mul, norm_pow]
      have hl3 : ‖lam‖ ^ 3 ≤ r ^ 6 :=
        (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 3).trans_eq (by ring)
      exact (mul_le_mul hB hl3 (by positivity) zero_le_one).trans_eq (one_mul _)
    exact ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le h1 (h2.trans hr6_le_r4))).trans_lt (hr_pow_lt (by omega : 1 ≤ 4))
  have hc3_norm : ‖1 + A * lam ^ 2 + B * lam ^ 3‖ = 1 := by
    rw [add_assoc]
    simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one
      (v := -(A * lam ^ 2 + B * lam ^ 3)) (by simpa only [norm_neg] using hc3_rem))
  have hc3_ne : 1 + A * lam ^ 2 + B * lam ^ 3 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc3_norm; norm_num at hc3_norm
  have hnu_le : ‖nu‖ ≤ r ^ 3 := by
    change ‖w₁ - lam * z₁‖ ≤ r ^ 3
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw₁_r ?_)
    rw [norm_neg, norm_mul]
    exact (mul_le_mul hlam_le hz₁_r (norm_nonneg z₁) (pow_nonneg hr0 2)).trans_eq (by ring)
  have hnu_unit_ne : 1 - B * nu ^ 2 ≠ 0 := by
    have hrem : ‖B * nu ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hn2 : ‖nu‖ ^ 2 ≤ r ^ 6 :=
        (pow_le_pow_left₀ (norm_nonneg nu) hnu_le 2).trans_eq (by ring)
      exact ((mul_le_mul hB hn2 (by positivity) zero_le_one).trans_eq (one_mul _)).trans_lt
        (hr_pow_lt (by omega : 1 ≤ 6))
    have hn1 : ‖1 - B * nu ^ 2‖ = 1 := by
      exact norm_one_sub_eq_one_of_lt_one hrem
    intro h0; rw [h0, norm_zero] at hn1; norm_num at hn1
  obtain ⟨herr_eq, hw3_eq, hne_zw⟩ :=
    shortPointZW_add_vieta h₁ h₂ hx₁_ne hx₂_ne hy₁_ne hy₂_ne hden_lam_ne hc3_ne hnu_unit_ne
  set P₃ := Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂
  have herr_le : ‖nativeZ _ P₃ - (z₁ + z₂)‖ ≤ r ^ 5 := by
    rw [herr_eq, norm_div, hc3_norm, div_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_mul, norm_mul]
      have h2 : ‖(2 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
      have h2A : ‖(2 : K)‖ * ‖A‖ ≤ 1 :=
        (mul_le_mul h2 hA (norm_nonneg A) zero_le_one).trans_eq (one_mul 1)
      have h2Al : ‖(2 : K)‖ * ‖A‖ * ‖lam‖ ≤ r ^ 2 :=
        (mul_le_mul h2A hlam_le (norm_nonneg lam) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul h2Al hnu_le (norm_nonneg nu) (pow_nonneg hr0 2)).trans_eq (by ring)
    · rw [norm_mul, norm_mul, norm_mul, norm_pow]
      have h3 : ‖(3 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 3
      have h3B : ‖(3 : K)‖ * ‖B‖ ≤ 1 :=
        (mul_le_mul h3 hB (norm_nonneg B) zero_le_one).trans_eq (one_mul 1)
      have hl2 : ‖lam‖ ^ 2 ≤ r ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2).trans_eq (by ring)
      have h3Bl2 : ‖(3 : K)‖ * ‖B‖ * ‖lam‖ ^ 2 ≤ r ^ 4 :=
        (mul_le_mul h3B hl2 (by positivity) zero_le_one).trans_eq (one_mul _)
      exact ((mul_le_mul h3Bl2 hnu_le (norm_nonneg nu) (pow_nonneg hr0 4)).trans_eq
        (by ring)).trans hr7_le_r5
  have hz3_le : ‖nativeZ _ P₃‖ ≤ r := by
    have hsplit : nativeZ _ P₃ = (nativeZ _ P₃ - (z₁ + z₂)) + (z₁ + z₂) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (herr_le.trans hr5_le_r) ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz₁_r hz₂_r)
  have hw3_le : ‖nativeW _ P₃‖ ≤ r ^ 3 := by
    rw [hw3_eq, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul hlam_le hz3_le (norm_nonneg _) (pow_nonneg hr0 2)).trans_eq (by ring)
    · rw [norm_neg]; exact hnu_le
  refine ⟨?_, by simpa only [nativeZ_some] using herr_le⟩
  cases hP₃ : P₃ with
  | zero => exact Or.inl rfl
  | some x₃ y₃ h₃ =>
    right
    refine ⟨x₃, y₃, h₃, rfl, ?_, ?_⟩
    · have hne0 : P₃ ≠ 0 := by rw [hP₃]; intro h0; cases h0
      have hw3_ne : nativeW _ P₃ ≠ 0 := (hne_zw hne0).2
      rw [hP₃] at hw3_ne hw3_le
      simp only [nativeW_some] at hw3_ne hw3_le
      have hy3_ne : y₃ ≠ 0 := by
        intro hy0; rw [hy0, div_zero] at hw3_ne; exact hw3_ne rfl
      have hw3_lt1 : ‖-1 / y₃‖ < 1 := hw3_le.trans_lt (hr_pow_lt (by omega : 1 ≤ 3))
      rw [norm_div, norm_neg, norm_one] at hw3_lt1
      have hy3_pos : 0 < ‖y₃‖ := norm_pos_iff.mpr hy3_ne
      have hy3_gt1 : 1 < ‖y₃‖ := by
        have h1 : (1 : ℝ) < 1 * ‖y₃‖ := (div_lt_iff₀ hy3_pos).mp hw3_lt1
        linarith
      by_contra hx3_le1
      exact not_le_of_gt hy3_gt1
        (ultrametric_norm_y_le_one_of_norm_x_le_one hA hB h₃.1 (not_lt.mp hx3_le1))
    · rw [← hP₃]
      exact hz3_le

theorem ultrametricFormalDisk_nsmul [DecidableEq K] [CharZero K] {A B : K} {r : ℝ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {P : (shortWeierstrassCurve A B).toAffine.Point}
    (hP : inUltrametricFormalDisk A B r P) (k : ℕ) :
    inUltrametricFormalDisk A B r (k • P) ∧
      ‖nativeZ _ (k • P) - (k : K) * nativeZ _ P‖ ≤ r ^ 5 := by
  induction k with
  | zero =>
    refine ⟨Or.inl (zero_nsmul P), ?_⟩
    simp [pow_nonneg hr0]
  | succ k ih =>
    rw [succ_nsmul]
    obtain ⟨hdisk, herr⟩ := ultrametricFormalDisk_add hA hB hr0 hr1 ih.1 hP
    refine ⟨hdisk, ?_⟩
    have hsplit : nativeZ _ (k • P + P) - ((k + 1 : ℕ) : K) * nativeZ _ P =
        (nativeZ _ (k • P + P) - (nativeZ _ (k • P) + nativeZ _ P)) +
          (nativeZ _ (k • P) - (k : K) * nativeZ _ P) := by
      push_cast
      ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le herr ih.2)

/-- **Unified Ultrametric Lutz–Vieta Torsion Inequality**:
On `y² = x³ + A x + B` over any ultrametric normed field `K` (`[CharZero K]`) with `‖A‖ ≤ 1` and
`‖B‖ ≤ 1`, every point `P = (x, y)` satisfying `1 < ‖x‖` and `ℓ • P = 0` (`ℓ : ℕ`) obeys
`‖x‖ ^ 2 * ‖(ℓ : K)‖ ≤ 1`. -/
theorem ultrametric_torsion_norm_sq_mul_natCast_le_one [DecidableEq K] [CharZero K]
    {A B x y : K} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : 1 < ‖x‖) {ℓ : ℕ} (htors : ℓ • Affine.Point.some x y h = 0) :
    ‖x‖ ^ 2 * ‖(ℓ : K)‖ ≤ 1 := by
  obtain ⟨_, _, _, hz_sq, hz_pos, hz_lt, _⟩ :=
    ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB h.1 hx
  set P := Affine.Point.some x y h
  set r := ‖nativeZ _ P‖
  have hr_eq : r = ‖-x / y‖ := by simp only [r,P,nativeZ_some]
  have hr_pos : 0 < r := by rw [hr_eq]; exact hz_pos
  have hr_lt : r < 1 := by rw [hr_eq]; exact hz_lt
  have hdisk : inUltrametricFormalDisk A B r P :=
    Or.inr ⟨x, y, h, rfl, hx, le_rfl⟩
  have hnsmul := (ultrametricFormalDisk_nsmul hA hB hr_pos.le hr_lt hdisk ℓ).2
  rw [htors, nativeZ_zero, zero_sub, norm_neg, norm_mul] at hnsmul
  have hl_le : ‖(ℓ : K)‖ ≤ r ^ 4 := by
    have hmul : ‖(ℓ : K)‖ * r ≤ r ^ 4 * r := by
      calc ‖(ℓ : K)‖ * r ≤ r ^ 5 := hnsmul
        _ = r ^ 4 * r := by ring
    exact le_of_mul_le_mul_right hmul hr_pos
  have hr4 : r ^ 4 = (‖x‖ ^ 2)⁻¹ := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (‖x‖⁻¹) ^ 2 := by rw [hr_eq, hz_sq]
      _ = (‖x‖ ^ 2)⁻¹ := by rw [inv_pow]
  rw [hr4] at hl_le
  have hx2_pos : 0 < ‖x‖ ^ 2 := pow_pos (zero_lt_one.trans hx) 2
  calc ‖x‖ ^ 2 * ‖(ℓ : K)‖
      ≤ ‖x‖ ^ 2 * (‖x‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hl_le hx2_pos.le
    _ = 1 := mul_inv_cancel₀ hx2_pos.ne'

/-- **Ultrametric `ℓ`-Torsion Integrality Away from `ℓ` (`‖(ℓ : K)‖ = 1`)**:
Whenever `‖A‖ ≤ 1`, `‖B‖ ≤ 1`, and `‖(ℓ : K)‖ = 1`, every affine `ℓ`-torsion point `P = (x, y)`
on `y² = x³ + A x + B` satisfies `‖x‖ ≤ 1` and `‖y‖ ≤ 1`. -/
theorem ultrametric_torsion_norm_le_one_of_norm_natCast_eq_one [DecidableEq K] [CharZero K]
    {A B x y : K} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    {ℓ : ℕ} (hℓ : ‖(ℓ : K)‖ = 1) (htors : ℓ • Affine.Point.some x y h = 0) :
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
  have hx_le : ‖x‖ ≤ 1 := by
    by_contra hx_gt
    have hx1 : 1 < ‖x‖ := not_le.mp hx_gt
    have hbound := ultrametric_torsion_norm_sq_mul_natCast_le_one hA hB h hx1 htors
    rw [hℓ, mul_one] at hbound
    nlinarith
  exact ⟨hx_le, ultrametric_norm_y_le_one_of_norm_x_le_one hA hB h.1 hx_le⟩

/-- **Ultrametric `ℓ`-adic Lutz Torsion Bound (`‖(ℓ : K)‖ = ℓ⁻¹`)**:
Whenever `‖A‖ ≤ 1`, `‖B‖ ≤ 1`, `1 ≤ ℓ`, and `‖(ℓ : K)‖ = (ℓ : ℝ)⁻¹` (as in `ℂ_[ℓ]`), every affine
`ℓ`-torsion point `P = (x, y)` on `y² = x³ + A x + B` satisfies `‖x‖ ^ 2 ≤ (ℓ : ℝ)` and
`‖y‖ ^ 4 ≤ (ℓ : ℝ) ^ 3`. -/
theorem ultrametric_torsion_norm_bound_of_norm_natCast_inv [DecidableEq K] [CharZero K]
    {A B x y : K} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ_norm : ‖(ℓ : K)‖ = ((ℓ : ℝ))⁻¹)
    (htors : ℓ • Affine.Point.some x y h = 0) :
    ‖x‖ ^ 2 ≤ (ℓ : ℝ) ∧ ‖y‖ ^ 4 ≤ (ℓ : ℝ) ^ 3 := by
  have hℓ_real1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := zero_lt_one.trans_le hℓ_real1
  by_cases hx1 : 1 < ‖x‖
  · have hbound := ultrametric_torsion_norm_sq_mul_natCast_le_one hA hB h hx1 htors
    rw [hℓ_norm] at hbound
    have hx2 : ‖x‖ ^ 2 ≤ (ℓ : ℝ) := by
      calc ‖x‖ ^ 2 = (‖x‖ ^ 2 * ((ℓ : ℝ))⁻¹) * (ℓ : ℝ) := by field_simp [hℓ_pos.ne']
        _ ≤ 1 * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hbound hℓ_pos.le
        _ = (ℓ : ℝ) := one_mul _
    obtain ⟨hysq, _, _, _, _, _, _⟩ :=
      ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB h.1 hx1
    have hy4 : ‖y‖ ^ 4 ≤ (ℓ : ℝ) ^ 3 := by
      calc ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 := by ring
        _ = (‖x‖ ^ 3) ^ 2 := by rw [hysq]
        _ = (‖x‖ ^ 2) ^ 3 := by ring
        _ ≤ (ℓ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hx2 3
    exact ⟨hx2, hy4⟩
  · have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx1
    have hy_le1 : ‖y‖ ≤ 1 := ultrametric_norm_y_le_one_of_norm_x_le_one hA hB h.1 hx_le1
    refine ⟨(pow_le_one₀ (norm_nonneg x) hx_le1).trans hℓ_real1,
      (pow_le_one₀ (norm_nonneg y) hy_le1).trans (one_le_pow₀ hℓ_real1)⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
