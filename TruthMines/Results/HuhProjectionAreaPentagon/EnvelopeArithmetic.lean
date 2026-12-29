/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-! The exact rational estimate for the mixed term in the full-width projection proof. -/

@[expose] public section

namespace TruthMines.Results.HuhProjectionAreaPentagon

/-- The integral of the decreasing cap, divided by the length of the terminal interval. -/
noncomputable def envelopePsi (a m : ℝ) : ℝ :=
  if 1 - 2 * a ≤ m then (1 - m) / 2 else 2 * a - 2 * a ^ 2 / (1 - m)

theorem envelopePsi_le_half (a m : ℝ) (hm : m < 1) :
    envelopePsi a m ≤ (1 - m) / 2 := by
  unfold envelopePsi
  split_ifs with h
  · rfl
  · have hd : 0 < 1 - m := sub_pos.mpr hm
    have heq :
        (1 - m) / 2 - (2 * a - 2 * a ^ 2 / (1 - m)) =
          ((1 - m) - 2 * a) ^ 2 / (2 * (1 - m)) := by
      field_simp [ne_of_gt hd]
      ring
    rw [← sub_nonneg, heq]
    exact div_nonneg (sq_nonneg _) (by positivity)

theorem envelopePsi_le_linear (a m : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    (hm' : m < 1) :
    envelopePsi a m ≤ 2 * a * (1 - a) - 2 * a ^ 2 * m := by
  unfold envelopePsi
  split_ifs with h
  · have hfac : 0 ≤ 1 / 2 - 2 * a ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 1 / 2 + a by linarith)]
    have heq :
        (2 * a * (1 - a) - 2 * a ^ 2 * m) - (1 - m) / 2 =
          a * (1 - 2 * a) ^ 2 + (m - (1 - 2 * a)) * (1 / 2 - 2 * a ^ 2) := by ring
    rw [← sub_nonneg, heq]
    exact add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr h) hfac)
  · have hd : 0 < 1 - m := sub_pos.mpr hm'
    have heq :
        (2 * a * (1 - a) - 2 * a ^ 2 * m) -
            (2 * a - 2 * a ^ 2 / (1 - m)) = 2 * a ^ 2 * m ^ 2 / (1 - m) := by
      field_simp [ne_of_gt hd]
      ring
    rw [← sub_nonneg, heq]
    exact div_nonneg (by positivity) hd.le

/-- The scalar bound on the mixed term, in the orientation in which the first integral
is at least the second. Reflection interchanges the two integrals in the geometric proof. -/
theorem envelope_mixed_bound {I J m M : ℝ}
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hIJ : J ≤ I) (hm : 0 ≤ m) (hm' : m < 1)
    (hM : 0 ≤ M) (hMm : M ≤ m) (hMJ : M ≤ 2 * J) :
    M * envelopePsi I m ≤ (3 / 10 : ℝ) * (I + J) := by
  let u := I + J
  have hu : 0 ≤ u := add_nonneg hI hJ
  by_cases hbig : (5 / 12 : ℝ) ≤ u
  · have hmhalf : 0 ≤ (1 - m) / 2 := by linarith
    calc
      M * envelopePsi I m ≤ M * ((1 - m) / 2) :=
        mul_le_mul_of_nonneg_left (envelopePsi_le_half I m hm') hM
      _ ≤ m * ((1 - m) / 2) := mul_le_mul_of_nonneg_right hMm hmhalf
      _ ≤ 1 / 8 := by nlinarith [sq_nonneg (m - 1 / 2)]
      _ ≤ (3 / 10 : ℝ) * u := by linarith
  · have hsmall : u < 5 / 12 := lt_of_not_ge hbig
    have hIhalf : I ≤ 1 / 2 := by dsimp [u] at hsmall; linarith
    have hu2 : u ^ 2 ≤ (5 / 12 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsmall.le) (show 0 ≤ 5 / 12 + u by linarith)]
    have hIu : I ≤ u := by dsimp [u]; linarith
    have hp0 : 0 ≤ I * J := mul_nonneg hI hJ
    have hp : I * J ≤ u ^ 2 / 4 := by dsimp [u]; nlinarith [sq_nonneg (I - J)]
    have hsmall1 : I + 4 * I * J < 1 := by linarith [show 4 * (I * J) ≤ u ^ 2 by linarith]
    have hsmall2 : 1 - u / 2 - u ^ 2 > 0 := by linarith
    have hMlin : 2 * I * (1 - I) - 2 * I ^ 2 * m ≤
        2 * I * (1 - I) - 2 * I ^ 2 * M := by
      nlinarith [mul_le_mul_of_nonneg_left hMm (sq_nonneg I)]
    have hfac : 0 ≤ 1 - I - I * (M + 2 * J) := by
      have h := mul_le_mul_of_nonneg_left (show M + 2 * J ≤ 4 * J by linarith) hI
      linarith [show I + 4 * I * J < 1 from hsmall1]
    have hincr : M * (2 * I * (1 - I) - 2 * I ^ 2 * M) ≤
        (2 * J) * (2 * I * (1 - I) - 2 * I ^ 2 * (2 * J)) := by
      rw [← sub_nonneg]
      convert mul_nonneg (sub_nonneg.mpr hMJ) (mul_nonneg (by positivity : 0 ≤ 2 * I) hfac) using 1
      ring
    have hIu' : u / 2 ≤ I := by dsimp [u]; linarith
    have hstep : 4 * (I * J) * (1 - I - 2 * (I * J)) ≤
        4 * (I * J) * (1 - u / 2 - 2 * (I * J)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hfac' : 0 ≤ 1 - u / 2 - 2 * (u ^ 2 / 4 + I * J) := by linarith
    have hprod : 4 * (I * J) * (1 - u / 2 - 2 * (I * J)) ≤
        4 * (u ^ 2 / 4) * (1 - u / 2 - 2 * (u ^ 2 / 4)) := by
      rw [← sub_nonneg]
      convert mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr hp)) hfac' using 1
      ring
    have hcert :
        (3 / 10 : ℝ) - (u - u ^ 2 / 2 - u ^ 3 / 2) =
          109 / 17280 + (31 / 96) * (5 / 12 - u) +
            (11 / 12) * (5 / 12 - u) ^ 2 + (1 / 2) * u * (5 / 12 - u) ^ 2 := by ring
    have hpoly : u - u ^ 2 / 2 - u ^ 3 / 2 ≤ (3 / 10 : ℝ) := by
      have hd : 0 ≤ 5 / 12 - u := sub_nonneg.mpr hsmall.le
      rw [← sub_nonneg, hcert]
      positivity
    calc
      M * envelopePsi I m ≤ M * (2 * I * (1 - I) - 2 * I ^ 2 * m) :=
        mul_le_mul_of_nonneg_left (envelopePsi_le_linear I m hI hIhalf hm') hM
      _ ≤ M * (2 * I * (1 - I) - 2 * I ^ 2 * M) := mul_le_mul_of_nonneg_left hMlin hM
      _ ≤ (2 * J) * (2 * I * (1 - I) - 2 * I ^ 2 * (2 * J)) := hincr
      _ = 4 * (I * J) * (1 - I - 2 * (I * J)) := by ring
      _ ≤ 4 * (I * J) * (1 - u / 2 - 2 * (I * J)) := hstep
      _ ≤ 4 * (u ^ 2 / 4) * (1 - u / 2 - 2 * (u ^ 2 / 4)) := hprod
      _ = u * (u - u ^ 2 / 2 - u ^ 3 / 2) := by ring
      _ ≤ u * (3 / 10 : ℝ) := mul_le_mul_of_nonneg_left hpoly hu
      _ = (3 / 10 : ℝ) * (I + J) := by ring

end TruthMines.Results.HuhProjectionAreaPentagon
