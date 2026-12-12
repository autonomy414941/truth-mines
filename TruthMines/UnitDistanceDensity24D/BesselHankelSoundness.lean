import TruthMines.UnitDistanceDensity24D.Spherical24DProfile
import TruthMines.UnitDistanceDensity24D.IntervalChecker
import TruthMines.Core.TrigHornerSoundness

/-!
# Modular Large-Argument Hankel `M = 3` WKB Step Soundness in `ℝ⁶`

Establishes step-by-step fixed-point `SInt` and `Nat` error bounds on `[16, ∞)` for the reciprocal
powers, `P`/`Q` Hankel polynomials, oscillatory combinations `H₁`/`H₂`, and scaled outputs
`(J₁, J₂, Ω₄, Ω₆)` used by `evalHankelLarge6D`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.UnitDistanceDensity4D
open TruthMines.KernelFixedPoint

noncomputable section

private theorem bilinear_err {x X y Y ex ey bx by_ : ℝ}
    (hx : |x - X| ≤ ex) (hy : |y - Y| ≤ ey) (hby : |y| ≤ by_) (hbX : |X| ≤ bx) :
    |x * y - X * Y| ≤ ex * by_ + bx * ey := by
  have hid : x * y - X * Y = (x - X) * y + X * (y - Y) := by ring
  rw [hid]
  calc |(x - X) * y + X * (y - Y)|
    _ ≤ |(x - X) * y| + |X * (y - Y)| := abs_add_le _ _
    _ = |x - X| * |y| + |X| * |y - Y| := by rw [abs_mul, abs_mul]
    _ ≤ ex * by_ + bx * ey :=
        add_le_add (mul_le_mul hx hby (abs_nonneg _) ((abs_nonneg _).trans hx))
                   (mul_le_mul hbX hy (abs_nonneg _) ((abs_nonneg _).trans hbX))

theorem inv_powers_sound {n dy : Nat} (hdy : 1 ≤ dy) (h40 : 40 * dy ≤ n) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let invY : Nat := (B_EVAL * dy) / n
    let invY2 : Nat := (invY * invY) / B_EVAL
    let invY3 : Nat := (invY2 * invY) / B_EVAL
    let invY4 : Nat := (invY2 * invY2) / B_EVAL
    let invY5 : Nat := (invY4 * invY) / B_EVAL
    let invSqrtY : Nat := Nat.sqrt (((B_EVAL * B_EVAL) * dy) / n)
    40 ≤ y ∧ 16 ≤ y ∧ 4 ≤ Real.sqrt y ∧
    (invY : ℝ) ≤ (B_EVAL : ℝ) / y ∧ (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1 ∧ (invY : ℝ) ≤ (B_EVAL : ℝ) / 16 ∧
    (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2 ∧ (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2 ∧ (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256 ∧
    (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600 ∧
    (invY3 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3 ∧ (B_EVAL : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2 ∧
    (invY4 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4 ∧ (B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2 ∧
    (invY5 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5 ∧ (B_EVAL : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2 ∧
    (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y ∧
    (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1 ∧
    (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4 := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hdy)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hy40 : 40 ≤ (n : ℝ) / (dy : ℝ) := by
    rw [le_div_iff₀ hdy_pos]; exact_mod_cast h40
  have hy16 : 16 ≤ (n : ℝ) / (dy : ℝ) := by linarith
  have hd1 := nat_div_sub_le_one (B_EVAL * dy) n hn1
  have hid1 : ((B_EVAL * dy : Nat) : ℝ) / (n : ℝ) = (B_EVAL : ℝ) / ((n : ℝ) / (dy : ℝ)) := by
    push_cast; field_simp [hdy_pos.ne', hn_pos.ne']
  rw [hid1] at hd1
  have hd_sq := nat_div_sub_le_one ((B_EVAL * B_EVAL) * dy) n hn1
  have hy_pos0 : 0 < (n : ℝ) / (dy : ℝ) := lt_of_lt_of_le (by norm_num) hy16
  have hid_sq : ((((B_EVAL * B_EVAL) * dy : Nat) : ℝ) / (n : ℝ)) =
      ((B_EVAL : ℝ) / Real.sqrt ((n : ℝ) / (dy : ℝ))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hy_pos0.le]
    push_cast; field_simp [hdy_pos.ne', hn_pos.ne']
  rw [hid_sq] at hd_sq
  generalize hy_eq : (n : ℝ) / (dy : ℝ) = y at hy40 hy16 hy_pos0 hd1 hd_sq ⊢
  generalize hiy1_eq : (B_EVAL * dy) / n = invY at hd1 ⊢
  generalize hmsq_eq : ((B_EVAL * B_EVAL) * dy) / n = M_sq at hd_sq ⊢
  have hsq4 : 4 ≤ Real.sqrt y := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y := by linarith [hd1.1]
  have hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1 := hd1.2
  have hBy_16 : (B_EVAL : ℝ) / y ≤ (B_EVAL : ℝ) / 16 :=
    div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy16
  have hiy_16 : (invY : ℝ) ≤ (B_EVAL : ℝ) / 16 := hiy_hi.trans hBy_16
  have hd2 := nat_div_sub_le_one (invY * invY) B_EVAL hBLO_nat
  generalize hiy2_eq : (invY * invY) / B_EVAL = invY2 at hd2 ⊢
  simp only [Nat.cast_mul] at hd2
  have hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2 := by
    have hmul : (invY : ℝ) * (invY : ℝ) ≤ ((B_EVAL : ℝ) / y) * ((B_EVAL : ℝ) / y) :=
      mul_le_mul hiy_hi hiy_hi (Nat.cast_nonneg _) (div_nonneg hBLO_pos.le hy_pos0.le)
    have hq : ((invY : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2 := by
      calc ((invY : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ)
        _ ≤ (((B_EVAL : ℝ) / y) * ((B_EVAL : ℝ) / y)) / (B_EVAL : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_EVAL : ℝ) / y ^ 2 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd2.1, hq]
  have hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2 := by
    have hq : (B_EVAL : ℝ) / y ^ 2 - ((invY : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ 1 := by
      have hrew : (B_EVAL : ℝ) / y ^ 2 - ((invY : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) =
          (((B_EVAL : ℝ) / y - (invY : ℝ)) * ((B_EVAL : ℝ) / y + (invY : ℝ))) / (B_EVAL : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      nlinarith [hd1.1, hd1.2]
    linarith [hd2.2, hq]
  have hy2_ge : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hBy2_256 : (B_EVAL : ℝ) / y ^ 2 ≤ (B_EVAL : ℝ) / 256 :=
    div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy2_ge
  have hiy2_256 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256 := hiy2_hi.trans hBy2_256
  have hd3 := nat_div_sub_le_one (invY2 * invY) B_EVAL hBLO_nat
  generalize hiy3_eq : (invY2 * invY) / B_EVAL = invY3 at hd3 ⊢
  simp only [Nat.cast_mul] at hd3
  have hiy3_hi : (invY3 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3 := by
    have hmul : (invY2 : ℝ) * (invY : ℝ) ≤ ((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / y) :=
      mul_le_mul hiy2_hi hiy_hi (Nat.cast_nonneg _) (by positivity)
    have hq : ((invY2 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3 := by
      calc ((invY2 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ)
        _ ≤ (((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / y)) / (B_EVAL : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_EVAL : ℝ) / y ^ 3 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd3.1, hq]
  have hiy3_lo : (B_EVAL : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2 := by
    have hq : (B_EVAL : ℝ) / y ^ 3 - ((invY2 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ 1 := by
      have hrew : (B_EVAL : ℝ) / y ^ 3 - ((invY2 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) =
          (((B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_EVAL : ℝ) / y) +
            (invY2 : ℝ) * ((B_EVAL : ℝ) / y - (invY : ℝ))) / (B_EVAL : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      have ht1 : ((B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_EVAL : ℝ) / y) ≤ 2 * ((B_EVAL : ℝ) / 16) :=
        mul_le_mul hiy2_lo hBy_16 (by positivity) (by norm_num)
      have ht2 : (invY2 : ℝ) * ((B_EVAL : ℝ) / y - (invY : ℝ)) ≤ ((B_EVAL : ℝ) / 256) * 1 :=
        mul_le_mul hiy2_256 hiy_lo (by linarith) (by positivity)
      linarith
    linarith [hd3.2, hq]
  have hd4 := nat_div_sub_le_one (invY2 * invY2) B_EVAL hBLO_nat
  generalize hiy4_eq : (invY2 * invY2) / B_EVAL = invY4 at hd4 ⊢
  simp only [Nat.cast_mul] at hd4
  have hiy4_hi : (invY4 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4 := by
    have hmul : (invY2 : ℝ) * (invY2 : ℝ) ≤ ((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / y ^ 2) :=
      mul_le_mul hiy2_hi hiy2_hi (Nat.cast_nonneg _) (by positivity)
    have hq : ((invY2 : ℝ) * (invY2 : ℝ)) / (B_EVAL : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4 := by
      calc ((invY2 : ℝ) * (invY2 : ℝ)) / (B_EVAL : ℝ)
        _ ≤ (((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_EVAL : ℝ) / y ^ 4 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd4.1, hq]
  have hiy4_lo : (B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2 := by
    have hq : (B_EVAL : ℝ) / y ^ 4 - ((invY2 : ℝ) * (invY2 : ℝ)) / (B_EVAL : ℝ) ≤ 1 := by
      have hrew : (B_EVAL : ℝ) / y ^ 4 - ((invY2 : ℝ) * (invY2 : ℝ)) / (B_EVAL : ℝ) =
          (((B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_EVAL : ℝ) / y ^ 2 + (invY2 : ℝ))) / (B_EVAL : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      have hsum : (B_EVAL : ℝ) / y ^ 2 + (invY2 : ℝ) ≤ 2 * ((B_EVAL : ℝ) / 256) := by linarith
      have ht : ((B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ)) * ((B_EVAL : ℝ) / y ^ 2 + (invY2 : ℝ)) ≤
          2 * (2 * ((B_EVAL : ℝ) / 256)) :=
        mul_le_mul hiy2_lo hsum (by positivity) (by norm_num)
      linarith
    linarith [hd4.2, hq]
  have hBy4 : (B_EVAL : ℝ) / y ^ 4 ≤ (B_EVAL : ℝ) / 256 := by
    refine div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) ?_
    have : (16 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy16 4
    linarith
  have hiy4_256 : (invY4 : ℝ) ≤ (B_EVAL : ℝ) / 256 := hiy4_hi.trans hBy4
  have hd5 := nat_div_sub_le_one (invY4 * invY) B_EVAL hBLO_nat
  generalize hiy5_eq : (invY4 * invY) / B_EVAL = invY5 at hd5 ⊢
  simp only [Nat.cast_mul] at hd5
  have hiy5_hi : (invY5 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5 := by
    have hmul : (invY4 : ℝ) * (invY : ℝ) ≤ ((B_EVAL : ℝ) / y ^ 4) * ((B_EVAL : ℝ) / y) :=
      mul_le_mul hiy4_hi hiy_hi (Nat.cast_nonneg _) (by positivity)
    have hq : ((invY4 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5 := by
      calc ((invY4 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ)
        _ ≤ (((B_EVAL : ℝ) / y ^ 4) * ((B_EVAL : ℝ) / y)) / (B_EVAL : ℝ) :=
            div_le_div_of_nonneg_right hmul hBLO_pos.le
        _ = (B_EVAL : ℝ) / y ^ 5 := by field_simp [hBLO_pos.ne', hy_pos0.ne']
    linarith [hd5.1, hq]
  have hiy5_lo : (B_EVAL : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2 := by
    have hq : (B_EVAL : ℝ) / y ^ 5 - ((invY4 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) ≤ 1 := by
      have hrew : (B_EVAL : ℝ) / y ^ 5 - ((invY4 : ℝ) * (invY : ℝ)) / (B_EVAL : ℝ) =
          (((B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ)) * ((B_EVAL : ℝ) / y) +
            (invY4 : ℝ) * ((B_EVAL : ℝ) / y - (invY : ℝ))) / (B_EVAL : ℝ) := by
        field_simp [hBLO_pos.ne', hy_pos0.ne']; ring
      rw [hrew, div_le_iff₀ hBLO_pos]
      have ht1 : ((B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ)) * ((B_EVAL : ℝ) / y) ≤ 2 * ((B_EVAL : ℝ) / 16) :=
        mul_le_mul hiy4_lo hBy_16 (by positivity) (by norm_num)
      have ht2 : (invY4 : ℝ) * ((B_EVAL : ℝ) / y - (invY : ℝ)) ≤ ((B_EVAL : ℝ) / 256) * 1 :=
        mul_le_mul hiy4_256 hiy_lo (by linarith) (by positivity)
      linarith
    linarith [hd5.2, hq]
  have hsq_le_nat : Nat.sqrt M_sq * Nat.sqrt M_sq ≤ M_sq := Nat.sqrt_le M_sq
  have hsq_lt_nat : M_sq + 1 ≤ (Nat.sqrt M_sq + 1) * (Nat.sqrt M_sq + 1) :=
    Nat.succ_le_of_lt (Nat.lt_succ_sqrt M_sq)
  generalize hisq_eq : Nat.sqrt M_sq = invSqrtY at hsq_le_nat hsq_lt_nat ⊢
  have hsq_le_real : (invSqrtY : ℝ) ^ 2 ≤ ((B_EVAL : ℝ) / Real.sqrt y) ^ 2 := by
    have h1 : (invSqrtY : ℝ) ^ 2 ≤ (M_sq : ℝ) := by rw [sq]; exact_mod_cast hsq_le_nat
    linarith [hd_sq.1]
  have hsq_ge_real : ((B_EVAL : ℝ) / Real.sqrt y) ^ 2 ≤ ((invSqrtY : ℝ) + 1) ^ 2 := by
    have h1 : (M_sq : ℝ) + 1 ≤ ((invSqrtY : ℝ) + 1) ^ 2 := by rw [sq]; exact_mod_cast hsq_lt_nat
    linarith [hd_sq.2]
  have hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y :=
    (abs_le_of_sq_le_sq' hsq_le_real (div_nonneg hBLO_pos.le hsq_pos.le)).2
  have hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1 := by
    have h : (B_EVAL : ℝ) / Real.sqrt y ≤ (invSqrtY : ℝ) + 1 :=
      (abs_le_of_sq_le_sq' hsq_ge_real (by positivity)).2
    linarith
  have hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4 :=
    hisq_hi.trans (div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hsq4)
  have hy2_1600 : (1600 : ℝ) ≤ y ^ 2 := by
    calc (1600 : ℝ) = 40 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy40 2
  have hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600 :=
    hiy2_hi.trans (div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy2_1600)
  exact ⟨hy40, hy16, hsq4, hiy_hi, hiy_lo, hiy_16, hiy2_hi, hiy2_lo, hiy2_256, hiy2_1600,
    hiy3_hi, hiy3_lo, hiy4_hi, hiy4_lo, hiy5_hi, hiy5_lo, hisq_hi, hisq_lo, hisq_4⟩

theorem hankelPQ_sInt_sound {invY invY2 invY3 invY4 invY5 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y) (hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2) (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy3_hi : (invY3 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3) (hiy3_lo : (B_EVAL : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2)
    (hiy4_hi : (invY4 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4) (hiy4_lo : (B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2)
    (hiy5_hi : (invY5 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5) (hiy5_lo : (B_EVAL : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2) :
    |(sAdd (sOfNat (B_EVAL + (15 * invY2) / 128))
           (sNeg (sOfNat ((4725 * invY4) / 32768)))).toReal -
      (B_EVAL : ℝ) * hankelP1 y| ≤ 2 ∧
    |(sAdd (sOfNat ((3 * invY) / 8 + (72765 * invY5) / 262144))
           (sNeg (sOfNat ((105 * invY3) / 1024)))).toReal -
      (B_EVAL : ℝ) * hankelQ1 y| ≤ 3 ∧
    |(sAdd (sOfNat (B_EVAL + (10395 * invY4) / 32768))
           (sNeg (sOfNat ((105 * invY2) / 128)))).toReal -
      (B_EVAL : ℝ) * hankelP2 y| ≤ 3 ∧
    |(sAdd (sOfNat ((15 * invY) / 8 + (315 * invY3) / 1024))
           (sNeg (sOfNat ((135135 * invY5) / 262144)))).toReal -
      (B_EVAL : ℝ) * hankelQ2 y| ≤ 5 ∧
    |hankelP1 y| ≤ 17 / 16 ∧ |hankelQ1 y| ≤ 1 / 32 ∧
    |hankelP2 y| ≤ 17 / 16 ∧ |hankelQ2 y| ≤ 1 / 8 := by
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hy3 : (4096 : ℝ) ≤ y ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy16 3
  have hy4 : (65536 : ℝ) ≤ y ^ 4 := by
    calc (65536 : ℝ) = 16 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy16 4
  have hy5 : (1048576 : ℝ) ≤ y ^ 5 := by
    calc (1048576 : ℝ) = 16 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy16 5
  have hp1 :
      |(sAdd (sOfNat (B_EVAL + (15 * invY2) / 128))
             (sNeg (sOfNat ((4725 * invY4) / 32768)))).toReal -
        (B_EVAL : ℝ) * hankelP1 y| ≤ 2 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelP1
    have hd_a := nat_div_sub_le_one (15 * invY2) 128 (by omega)
    have hd_b := nat_div_sub_le_one (4725 * invY4) 32768 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b
    have hexp : (B_EVAL : ℝ) * (1 + 15 / (128 * y ^ 2) - 4725 / (32768 * y ^ 4)) =
        (B_EVAL : ℝ) + (15 / 128) * ((B_EVAL : ℝ) / y ^ 2) -
          (4725 / 32768) * ((B_EVAL : ℝ) / y ^ 4) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hq1 :
      |(sAdd (sOfNat ((3 * invY) / 8 + (72765 * invY5) / 262144))
             (sNeg (sOfNat ((105 * invY3) / 1024)))).toReal -
        (B_EVAL : ℝ) * hankelQ1 y| ≤ 3 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelQ1
    have hd_a := nat_div_sub_le_one (3 * invY) 8 (by omega)
    have hd_b := nat_div_sub_le_one (72765 * invY5) 262144 (by omega)
    have hd_c := nat_div_sub_le_one (105 * invY3) 1024 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b hd_c
    have hexp : (B_EVAL : ℝ) * (3 / (8 * y) - 105 / (1024 * y ^ 3) + 72765 / (262144 * y ^ 5)) =
        (3 / 8) * ((B_EVAL : ℝ) / y) + (72765 / 262144) * ((B_EVAL : ℝ) / y ^ 5) -
          (105 / 1024) * ((B_EVAL : ℝ) / y ^ 3) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hp2 :
      |(sAdd (sOfNat (B_EVAL + (10395 * invY4) / 32768))
             (sNeg (sOfNat ((105 * invY2) / 128)))).toReal -
        (B_EVAL : ℝ) * hankelP2 y| ≤ 3 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelP2
    have hd_a := nat_div_sub_le_one (10395 * invY4) 32768 (by omega)
    have hd_b := nat_div_sub_le_one (105 * invY2) 128 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b
    have hexp : (B_EVAL : ℝ) * (1 - 105 / (128 * y ^ 2) + 10395 / (32768 * y ^ 4)) =
        (B_EVAL : ℝ) + (10395 / 32768) * ((B_EVAL : ℝ) / y ^ 4) -
          (105 / 128) * ((B_EVAL : ℝ) / y ^ 2) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hq2 :
      |(sAdd (sOfNat ((15 * invY) / 8 + (315 * invY3) / 1024))
             (sNeg (sOfNat ((135135 * invY5) / 262144)))).toReal -
        (B_EVAL : ℝ) * hankelQ2 y| ≤ 5 := by
    simp only [sAdd_toReal, sNeg_toReal, sOfNat_toReal, Nat.cast_add]
    unfold hankelQ2
    have hd_a := nat_div_sub_le_one (15 * invY) 8 (by omega)
    have hd_b := nat_div_sub_le_one (315 * invY3) 1024 (by omega)
    have hd_c := nat_div_sub_le_one (135135 * invY5) 262144 (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd_a hd_b hd_c
    have hexp : (B_EVAL : ℝ) * (15 / (8 * y) + 315 / (1024 * y ^ 3) - 135135 / (262144 * y ^ 5)) =
        (15 / 8) * ((B_EVAL : ℝ) / y) + (315 / 1024) * ((B_EVAL : ℝ) / y ^ 3) -
          (135135 / 262144) * ((B_EVAL : ℝ) / y ^ 5) := by ring
    rw [hexp, abs_le]; exact ⟨by linarith, by linarith⟩
  have hp1_abs : |hankelP1 y| ≤ 17 / 16 := by
    unfold hankelP1
    have h1 : 0 ≤ 15 / (128 * y ^ 2) := by positivity
    have h2 : 15 / (128 * y ^ 2) ≤ 15 / (128 * 256) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 0 ≤ 4725 / (32768 * y ^ 4) := by positivity
    have h4 : 4725 / (32768 * y ^ 4) ≤ 4725 / (32768 * 65536) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hq1_abs : |hankelQ1 y| ≤ 1 / 32 := by
    unfold hankelQ1
    have h1 : 0 ≤ 3 / (8 * y) := by positivity
    have h2 : 3 / (8 * y) ≤ 3 / (8 * 16) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 0 ≤ 105 / (1024 * y ^ 3) := by positivity
    have h4 : 105 / (1024 * y ^ 3) ≤ 105 / (1024 * 4096) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h5 : 0 ≤ 72765 / (262144 * y ^ 5) := by positivity
    have h6 : 72765 / (262144 * y ^ 5) ≤ 72765 / (262144 * 1048576) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hp2_abs : |hankelP2 y| ≤ 17 / 16 := by
    unfold hankelP2
    have h1 : 0 ≤ 105 / (128 * y ^ 2) := by positivity
    have h2 : 105 / (128 * y ^ 2) ≤ 105 / (128 * 256) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 0 ≤ 10395 / (32768 * y ^ 4) := by positivity
    have h4 : 10395 / (32768 * y ^ 4) ≤ 10395 / (32768 * 65536) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hq2_abs : |hankelQ2 y| ≤ 1 / 8 := by
    unfold hankelQ2
    have h1 : 0 ≤ 15 / (8 * y) := by positivity
    have h2 : 15 / (8 * y) ≤ 15 / (8 * 16) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 0 ≤ 315 / (1024 * y ^ 3) := by positivity
    have h4 : 315 / (1024 * y ^ 3) ≤ 315 / (1024 * 4096) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h5 : 0 ≤ 135135 / (262144 * y ^ 5) := by positivity
    have h6 : 135135 / (262144 * y ^ 5) ≤ 135135 / (262144 * 1048576) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [abs_le]; constructor <;> linarith
  exact ⟨hp1, hq1, hp2, hq2, hp1_abs, hq1_abs, hp2_abs, hq2_abs⟩

theorem hankelH1_sInt_sound {p1 q1 sVal cVal : SInt} {y : ℝ}
    (hp1_err : |p1.toReal - (B_EVAL : ℝ) * hankelP1 y| ≤ 2)
    (hq1_err : |q1.toReal - (B_EVAL : ℝ) * hankelQ1 y| ≤ 3)
    (hp1_abs : |hankelP1 y| ≤ 17 / 16) (hq1_abs : |hankelQ1 y| ≤ 1 / 32)
    (hsVal_abs : |sVal.toReal| ≤ (B_EVAL : ℝ)) (hcVal_abs : |cVal.toReal| ≤ (B_EVAL : ℝ))
    (hsin_err : |sVal.toReal - (B_EVAL : ℝ) * Real.sin y| ≤ 2560)
    (hcos_err : |cVal.toReal - (B_EVAL : ℝ) * Real.cos y| ≤ 2560) :
    |(sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal))
                        HANKEL_AMP_HI) (B_HI * B_EVAL)).toReal -
      (B_EVAL : ℝ) * hankelH1 y| ≤ 3424 ∧
    |hankelH1 y| ≤ 2 := by
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hBHI_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hamp_eq : ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) = hankelAmp := by
    unfold HANKEL_AMP_HI B_HI hankelAmp; norm_num
  have hamp_le : hankelAmp ≤ 3 / 5 := by unfold hankelAmp; norm_num
  have hamp_pos : 0 < hankelAmp := by unfold hankelAmp; norm_num
  have ha_err : |(-p1.toReal + q1.toReal) - (B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y)| ≤ 5 := by
    have h : (-p1.toReal + q1.toReal) - (B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y) =
        -(p1.toReal - (B_EVAL : ℝ) * hankelP1 y) + (q1.toReal - (B_EVAL : ℝ) * hankelQ1 y) := by ring
    rw [h]; linarith [abs_add_le (-(p1.toReal - (B_EVAL : ℝ) * hankelP1 y))
      (q1.toReal - (B_EVAL : ℝ) * hankelQ1 y), abs_neg (p1.toReal - (B_EVAL : ℝ) * hankelP1 y)]
  have hb_err : |(p1.toReal + q1.toReal) - (B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y)| ≤ 5 := by
    have h : (p1.toReal + q1.toReal) - (B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y) =
        (p1.toReal - (B_EVAL : ℝ) * hankelP1 y) + (q1.toReal - (B_EVAL : ℝ) * hankelQ1 y) := by ring
    rw [h]; linarith [abs_add_le (p1.toReal - (B_EVAL : ℝ) * hankelP1 y)
      (q1.toReal - (B_EVAL : ℝ) * hankelQ1 y)]
  have ha_raw : |-hankelP1 y + hankelQ1 y| ≤ 35 / 32 := by
    linarith [abs_add_le (-hankelP1 y) (hankelQ1 y), abs_neg (hankelP1 y)]
  have hb_raw : |hankelP1 y + hankelQ1 y| ≤ 35 / 32 := by
    linarith [abs_add_le (hankelP1 y) (hankelQ1 y)]
  have ha_abs : |(B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y)| ≤ (35 / 32) * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hb_abs : |(B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y)| ≤ (35 / 32) * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hm1 := bilinear_err ha_err hcos_err hcVal_abs ha_abs
  have hm2 := bilinear_err hb_err hsin_err hsVal_abs hb_abs
  generalize hh1I_eq : sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal) = h1Inner
  have hh1Inner_err :
      |h1Inner.toReal - (B_EVAL : ℝ) ^ 2 *
        ((-hankelP1 y + hankelQ1 y) * Real.cos y + (hankelP1 y + hankelQ1 y) * Real.sin y)| ≤
      5610 * (B_EVAL : ℝ) := by
    rw [← hh1I_eq]
    simp only [sAdd_toReal, sMul_toReal, sNeg_toReal]
    have hrew :
        (-p1.toReal + q1.toReal) * cVal.toReal + (p1.toReal + q1.toReal) * sVal.toReal -
          (B_EVAL : ℝ) ^ 2 *
            ((-hankelP1 y + hankelQ1 y) * Real.cos y + (hankelP1 y + hankelQ1 y) * Real.sin y) =
        ((-p1.toReal + q1.toReal) * cVal.toReal -
          ((B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y)) * ((B_EVAL : ℝ) * Real.cos y)) +
        ((p1.toReal + q1.toReal) * sVal.toReal -
          ((B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y)) * ((B_EVAL : ℝ) * Real.sin y)) := by ring
    rw [hrew]
    have hsum := abs_add_le
      ((-p1.toReal + q1.toReal) * cVal.toReal -
        ((B_EVAL : ℝ) * (-hankelP1 y + hankelQ1 y)) * ((B_EVAL : ℝ) * Real.cos y))
      ((p1.toReal + q1.toReal) * sVal.toReal -
        ((B_EVAL : ℝ) * (hankelP1 y + hankelQ1 y)) * ((B_EVAL : ℝ) * Real.sin y))
    linarith
  have hBHIBLO_nat : 1 ≤ B_HI * B_EVAL := by unfold B_HI B_EVAL; omega
  have ht := abs_sTdivNat_sub_div_le (sMulNat h1Inner HANKEL_AMP_HI) hBHIBLO_nat
  rw [sMulNat_toReal, Nat.cast_mul] at ht
  have hq :
      |(h1Inner.toReal * (HANKEL_AMP_HI : ℝ)) / ((B_HI : ℝ) * (B_EVAL : ℝ)) -
        (B_EVAL : ℝ) * hankelH1 y| ≤ 3366 := by
    unfold hankelH1
    have hrew :
        (h1Inner.toReal * (HANKEL_AMP_HI : ℝ)) / ((B_HI : ℝ) * (B_EVAL : ℝ)) -
          (B_EVAL : ℝ) * (hankelAmp *
            ((-hankelP1 y + hankelQ1 y) * Real.cos y + (hankelP1 y + hankelQ1 y) * Real.sin y)) =
        hankelAmp *
          ((h1Inner.toReal - (B_EVAL : ℝ) ^ 2 *
            ((-hankelP1 y + hankelQ1 y) * Real.cos y + (hankelP1 y + hankelQ1 y) * Real.sin y)) /
            (B_EVAL : ℝ)) := by
      rw [← hamp_eq]; field_simp [hBHI_pos.ne', hBLO_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hamp_pos, abs_div, abs_of_pos hBLO_pos]
    have hdiv := (div_le_iff₀ hBLO_pos).mpr hh1Inner_err
    nlinarith
  have hH1_abs : |hankelH1 y| ≤ 2 := by
    unfold hankelH1
    rw [abs_mul, abs_of_pos hamp_pos]
    have h1 : |(-hankelP1 y + hankelQ1 y) * Real.cos y| ≤ 35 / 32 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one y)).trans ha_raw
    have h2 : |(hankelP1 y + hankelQ1 y) * Real.sin y| ≤ 35 / 32 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one y)).trans hb_raw
    have h12 := abs_add_le ((-hankelP1 y + hankelQ1 y) * Real.cos y)
                           ((hankelP1 y + hankelQ1 y) * Real.sin y)
    nlinarith
  exact ⟨((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num), hH1_abs⟩

theorem hankelH2_sInt_sound {p2 q2 sVal cVal : SInt} {y : ℝ}
    (hp2_err : |p2.toReal - (B_EVAL : ℝ) * hankelP2 y| ≤ 3)
    (hq2_err : |q2.toReal - (B_EVAL : ℝ) * hankelQ2 y| ≤ 5)
    (hp2_abs : |hankelP2 y| ≤ 17 / 16) (hq2_abs : |hankelQ2 y| ≤ 1 / 8)
    (hsVal_abs : |sVal.toReal| ≤ (B_EVAL : ℝ)) (hcVal_abs : |cVal.toReal| ≤ (B_EVAL : ℝ))
    (hsin_err : |sVal.toReal - (B_EVAL : ℝ) * Real.sin y| ≤ 2560)
    (hcos_err : |cVal.toReal - (B_EVAL : ℝ) * Real.cos y| ≤ 2560) :
    |(sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal))
                        HANKEL_AMP_HI) (B_HI * B_EVAL)).toReal -
      (B_EVAL : ℝ) * hankelH2 y| ≤ 3744 ∧
    |hankelH2 y| ≤ 2 := by
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hBHI_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hamp_eq : ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) = hankelAmp := by
    unfold HANKEL_AMP_HI B_HI hankelAmp; norm_num
  have hamp_le : hankelAmp ≤ 3 / 5 := by unfold hankelAmp; norm_num
  have hamp_pos : 0 < hankelAmp := by unfold hankelAmp; norm_num
  have ha_err : |(-p2.toReal + -q2.toReal) - (B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y)| ≤ 8 := by
    have h : (-p2.toReal + -q2.toReal) - (B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y) =
        -(p2.toReal - (B_EVAL : ℝ) * hankelP2 y) - (q2.toReal - (B_EVAL : ℝ) * hankelQ2 y) := by ring
    rw [h]; linarith [abs_sub (-(p2.toReal - (B_EVAL : ℝ) * hankelP2 y))
      (q2.toReal - (B_EVAL : ℝ) * hankelQ2 y), abs_neg (p2.toReal - (B_EVAL : ℝ) * hankelP2 y)]
  have hb_err : |(-p2.toReal + q2.toReal) - (B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y)| ≤ 8 := by
    have h : (-p2.toReal + q2.toReal) - (B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y) =
        -(p2.toReal - (B_EVAL : ℝ) * hankelP2 y) + (q2.toReal - (B_EVAL : ℝ) * hankelQ2 y) := by ring
    rw [h]; linarith [abs_add_le (-(p2.toReal - (B_EVAL : ℝ) * hankelP2 y))
      (q2.toReal - (B_EVAL : ℝ) * hankelQ2 y), abs_neg (p2.toReal - (B_EVAL : ℝ) * hankelP2 y)]
  have ha_raw : |-hankelP2 y - hankelQ2 y| ≤ 19 / 16 := by
    linarith [abs_sub (-hankelP2 y) (hankelQ2 y), abs_neg (hankelP2 y)]
  have hb_raw : |-hankelP2 y + hankelQ2 y| ≤ 19 / 16 := by
    linarith [abs_add_le (-hankelP2 y) (hankelQ2 y), abs_neg (hankelP2 y)]
  have ha_abs : |(B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y)| ≤ (19 / 16) * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hb_abs : |(B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y)| ≤ (19 / 16) * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hm1 := bilinear_err ha_err hcos_err hcVal_abs ha_abs
  have hm2 := bilinear_err hb_err hsin_err hsVal_abs hb_abs
  generalize hh2I_eq : sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal) = h2Inner
  have hh2Inner_err :
      |h2Inner.toReal - (B_EVAL : ℝ) ^ 2 *
        ((-hankelP2 y - hankelQ2 y) * Real.cos y + (-hankelP2 y + hankelQ2 y) * Real.sin y)| ≤
      6096 * (B_EVAL : ℝ) := by
    rw [← hh2I_eq]
    simp only [sAdd_toReal, sMul_toReal, sNeg_toReal]
    have hrew :
        (-p2.toReal + -q2.toReal) * cVal.toReal + (-p2.toReal + q2.toReal) * sVal.toReal -
          (B_EVAL : ℝ) ^ 2 *
            ((-hankelP2 y - hankelQ2 y) * Real.cos y + (-hankelP2 y + hankelQ2 y) * Real.sin y) =
        ((-p2.toReal + -q2.toReal) * cVal.toReal -
          ((B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y)) * ((B_EVAL : ℝ) * Real.cos y)) +
        ((-p2.toReal + q2.toReal) * sVal.toReal -
          ((B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y)) * ((B_EVAL : ℝ) * Real.sin y)) := by ring
    rw [hrew]
    have hsum := abs_add_le
      ((-p2.toReal + -q2.toReal) * cVal.toReal -
        ((B_EVAL : ℝ) * (-hankelP2 y - hankelQ2 y)) * ((B_EVAL : ℝ) * Real.cos y))
      ((-p2.toReal + q2.toReal) * sVal.toReal -
        ((B_EVAL : ℝ) * (-hankelP2 y + hankelQ2 y)) * ((B_EVAL : ℝ) * Real.sin y))
    linarith
  have hBHIBLO_nat : 1 ≤ B_HI * B_EVAL := by unfold B_HI B_EVAL; omega
  have ht := abs_sTdivNat_sub_div_le (sMulNat h2Inner HANKEL_AMP_HI) hBHIBLO_nat
  rw [sMulNat_toReal, Nat.cast_mul] at ht
  have hq :
      |(h2Inner.toReal * (HANKEL_AMP_HI : ℝ)) / ((B_HI : ℝ) * (B_EVAL : ℝ)) -
        (B_EVAL : ℝ) * hankelH2 y| ≤ 18288 / 5 := by
    unfold hankelH2
    have hrew :
        (h2Inner.toReal * (HANKEL_AMP_HI : ℝ)) / ((B_HI : ℝ) * (B_EVAL : ℝ)) -
          (B_EVAL : ℝ) * (hankelAmp *
            ((-hankelP2 y - hankelQ2 y) * Real.cos y + (-hankelP2 y + hankelQ2 y) * Real.sin y)) =
        hankelAmp *
          ((h2Inner.toReal - (B_EVAL : ℝ) ^ 2 *
            ((-hankelP2 y - hankelQ2 y) * Real.cos y + (-hankelP2 y + hankelQ2 y) * Real.sin y)) /
            (B_EVAL : ℝ)) := by
      rw [← hamp_eq]; field_simp [hBHI_pos.ne', hBLO_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hamp_pos, abs_div, abs_of_pos hBLO_pos]
    have hdiv := (div_le_iff₀ hBLO_pos).mpr hh2Inner_err
    nlinarith
  have hH2_abs : |hankelH2 y| ≤ 2 := by
    unfold hankelH2
    rw [abs_mul, abs_of_pos hamp_pos]
    have h1 : |(-hankelP2 y - hankelQ2 y) * Real.cos y| ≤ 19 / 16 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one y)).trans ha_raw
    have h2 : |(-hankelP2 y + hankelQ2 y) * Real.sin y| ≤ 19 / 16 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one y)).trans hb_raw
    have h12 := abs_add_le ((-hankelP2 y - hankelQ2 y) * Real.cos y)
                           ((-hankelP2 y + hankelQ2 y) * Real.sin y)
    nlinarith
  exact ⟨((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num), hH2_abs⟩

theorem hankelOut_j1_sound {h1 : SInt} {invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_EVAL : ℝ) * hankelH1 y| ≤ 3424)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h1 invSqrtY) B_EVAL).toReal - (B_EVAL : ℝ) * besselJ 1 y| ≤ 84000 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hisq_err : |(invSqrtY : ℝ) - (B_EVAL : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBH1_abs : |(B_EVAL : ℝ) * hankelH1 y| ≤ 2 * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have ht := abs_sTdivNat_sub_div_le (sMulNat h1 invSqrtY) hBLO_nat
  rw [sMulNat_toReal] at ht
  have hbi := bilinear_err hh1_err hisq_err hisq_abs hBH1_abs
  have hq :
      |(h1.toReal * (invSqrtY : ℝ)) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * (hankelH1 y / Real.sqrt y)| ≤ 858 := by
    have hrew :
        (h1.toReal * (invSqrtY : ℝ)) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (hankelH1 y / Real.sqrt y) =
        (h1.toReal * (invSqrtY : ℝ) -
          ((B_EVAL : ℝ) * hankelH1 y) * ((B_EVAL : ℝ) / Real.sqrt y)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  have hwkb :
      |(B_EVAL : ℝ) * (hankelH1 y / Real.sqrt y) - (B_EVAL : ℝ) * besselJ 1 y| ≤ 82464 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hsq_eq : besselJ 1 y - hankelH1 y / Real.sqrt y =
        (Real.sqrt y * besselJ 1 y - hankelH1 y) / Real.sqrt y := by
      field_simp [hsq_pos.ne']
    have hb : |besselJ 1 y - hankelH1 y / Real.sqrt y| ≤ 3 / (20000000 * 4) := by
      rw [hsq_eq, abs_div, abs_of_pos hsq_pos]
      exact (div_le_div_of_nonneg_right (abs_sqrt_mul_besselJ_one_sub_hankelH1_le hy16) hsq_pos.le).trans
        (by rw [div_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    calc (B_EVAL : ℝ) * |besselJ 1 y - hankelH1 y / Real.sqrt y|
      _ ≤ (B_EVAL : ℝ) * (3 / (20000000 * 4)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 82464 := by unfold B_EVAL; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_j2_sound {h2 : SInt} {invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh2_err : |h2.toReal - (B_EVAL : ℝ) * hankelH2 y| ≤ 3744)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h2 invSqrtY) B_EVAL).toReal - (B_EVAL : ℝ) * besselJ 2 y| ≤ 448000 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hisq_err : |(invSqrtY : ℝ) - (B_EVAL : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBH2_abs : |(B_EVAL : ℝ) * hankelH2 y| ≤ 2 * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have ht := abs_sTdivNat_sub_div_le (sMulNat h2 invSqrtY) hBLO_nat
  rw [sMulNat_toReal] at ht
  have hbi := bilinear_err hh2_err hisq_err hisq_abs hBH2_abs
  have hq :
      |(h2.toReal * (invSqrtY : ℝ)) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * (hankelH2 y / Real.sqrt y)| ≤ 938 := by
    have hrew :
        (h2.toReal * (invSqrtY : ℝ)) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (hankelH2 y / Real.sqrt y) =
        (h2.toReal * (invSqrtY : ℝ) -
          ((B_EVAL : ℝ) * hankelH2 y) * ((B_EVAL : ℝ) / Real.sqrt y)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  have hwkb :
      |(B_EVAL : ℝ) * (hankelH2 y / Real.sqrt y) - (B_EVAL : ℝ) * besselJ 2 y| ≤ 439808 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hsq_eq : besselJ 2 y - hankelH2 y / Real.sqrt y =
        (Real.sqrt y * besselJ 2 y - hankelH2 y) / Real.sqrt y := by
      field_simp [hsq_pos.ne']
    have hb : |besselJ 2 y - hankelH2 y / Real.sqrt y| ≤ 1 / (5000000 * 4) := by
      rw [hsq_eq, abs_div, abs_of_pos hsq_pos]
      exact (div_le_div_of_nonneg_right (abs_sqrt_mul_besselJ_two_sub_hankelH2_le hy16) hsq_pos.le).trans
        (by rw [div_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    calc (B_EVAL : ℝ) * |besselJ 2 y - hankelH2 y / Real.sqrt y|
      _ ≤ (B_EVAL : ℝ) * (1 / (5000000 * 4)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 439808 := by unfold B_EVAL; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_om4_sound {h1 : SInt} {invY invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_EVAL : ℝ) * hankelH1 y| ≤ 3424)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y) (hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy_16 : (invY : ℝ) ≤ (B_EVAL : ℝ) / 16)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h1 (2 * (invY * invSqrtY))) (B_EVAL * B_EVAL)).toReal -
      (B_EVAL : ℝ) * omega4 y| ≤ 5440 := by
  have hBLO2_nat : 1 ≤ B_EVAL * B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have ht := abs_sTdivNat_sub_div_le (sMulNat h1 (2 * (invY * invSqrtY))) hBLO2_nat
  rw [sMulNat_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hiy_err : |(invY : ℝ) - (B_EVAL : ℝ) / y| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_err : |(invSqrtY : ℝ) - (B_EVAL : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBy_abs : |(B_EVAL : ℝ) / y| ≤ (B_EVAL : ℝ) / 16 := by
    rw [abs_of_pos (div_pos hBLO_pos hy_pos)]
    exact div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy16
  have hprod1_err :
      |(invY : ℝ) * (invSqrtY : ℝ) - ((B_EVAL : ℝ) / y) * ((B_EVAL : ℝ) / Real.sqrt y)| ≤ (B_EVAL : ℝ) := by
    have hb := bilinear_err hiy_err hisq_err hisq_abs hBy_abs
    linarith
  have hprod1_abs : |(invY : ℝ) * (invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) ^ 2 / 64 := by
    rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul hiy_16 hisq_4 (Nat.cast_nonneg _) (by positivity)
    linarith
  have hBH1_abs : |(B_EVAL : ℝ) * hankelH1 y| ≤ 2 * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hbi := bilinear_err hh1_err hprod1_err hprod1_abs hBH1_abs
  have hq :
      |(h1.toReal * (2 * ((invY : ℝ) * (invSqrtY : ℝ)))) / ((B_EVAL : ℝ) * (B_EVAL : ℝ)) -
        (B_EVAL : ℝ) * (2 * hankelH1 y / (y * Real.sqrt y))| ≤ 112 := by
    have hrew :
        (h1.toReal * (2 * ((invY : ℝ) * (invSqrtY : ℝ)))) / ((B_EVAL : ℝ) * (B_EVAL : ℝ)) -
          (B_EVAL : ℝ) * (2 * hankelH1 y / (y * Real.sqrt y)) =
        2 * (h1.toReal * ((invY : ℝ) * (invSqrtY : ℝ)) -
          ((B_EVAL : ℝ) * hankelH1 y) * (((B_EVAL : ℝ) / y) * ((B_EVAL : ℝ) / Real.sqrt y))) /
          ((B_EVAL : ℝ) ^ 2) := by
      field_simp [hBLO_pos.ne', hy_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (sq_pos_of_pos hBLO_pos), div_le_iff₀ (sq_pos_of_pos hBLO_pos)]
    nlinarith [sq_pos_of_pos hBLO_pos]
  have hy_sq_64 : (64 : ℝ) ≤ y * Real.sqrt y := by
    calc (64 : ℝ) = 16 * 4 := by norm_num
      _ ≤ y * Real.sqrt y := mul_le_mul hy16 hsq4 (by norm_num) hy_pos.le
  have hden64 : (10000000 : ℝ) * 64 ≤ 10000000 * y * Real.sqrt y := by
    calc (10000000 : ℝ) * 64 ≤ 10000000 * (y * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hy_sq_64 (by norm_num)
      _ = 10000000 * y * Real.sqrt y := by ring
  have hwkb :
      |(B_EVAL : ℝ) * (2 * hankelH1 y / (y * Real.sqrt y)) - (B_EVAL : ℝ) * omega4 y| ≤ 5154 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hb := (abs_omega4_sub_two_hankelH1_div_le hy16).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden64)
    calc (B_EVAL : ℝ) * |omega4 y - 2 * hankelH1 y / (y * Real.sqrt y)|
      _ ≤ (B_EVAL : ℝ) * (3 / (10000000 * 64)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 5154 := by unfold B_EVAL; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_om6_sound {h2 : SInt} {invY2 invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh2_err : |h2.toReal - (B_EVAL : ℝ) * hankelH2 y| ≤ 3744)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2) (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h2 (8 * (invY2 * invSqrtY))) (B_EVAL * B_EVAL)).toReal -
      (B_EVAL : ℝ) * omega6 y| ≤ 2000 := by
  have hBLO2_nat : 1 ≤ B_EVAL * B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hsq_pos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq4
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have ht := abs_sTdivNat_sub_div_le (sMulNat h2 (8 * (invY2 * invSqrtY))) hBLO2_nat
  rw [sMulNat_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_err : |(invSqrtY : ℝ) - (B_EVAL : ℝ) / Real.sqrt y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hisq_abs : |(invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) / 4 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hisq_4
  have hBy2_abs : |(B_EVAL : ℝ) / y ^ 2| ≤ (B_EVAL : ℝ) / 256 := by
    rw [abs_of_pos (div_pos hBLO_pos (sq_pos_of_pos hy_pos))]
    exact div_le_div_of_nonneg_left hBLO_pos.le (by norm_num) hy2
  have hprod2_err :
      |(invY2 : ℝ) * (invSqrtY : ℝ) - ((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / Real.sqrt y)| ≤
        (B_EVAL : ℝ) := by
    have hb := bilinear_err hiy2_err hisq_err hisq_abs hBy2_abs
    linarith
  have hprod2_abs : |(invY2 : ℝ) * (invSqrtY : ℝ)| ≤ (B_EVAL : ℝ) ^ 2 / 1024 := by
    rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul hiy2_256 hisq_4 (Nat.cast_nonneg _) (by positivity)
    linarith
  have hBH2_abs : |(B_EVAL : ℝ) * hankelH2 y| ≤ 2 * (B_EVAL : ℝ) := by
    rw [abs_mul, abs_of_pos hBLO_pos]; nlinarith
  have hbi := bilinear_err hh2_err hprod2_err hprod2_abs hBH2_abs
  have hq :
      |(h2.toReal * (8 * ((invY2 : ℝ) * (invSqrtY : ℝ)))) / ((B_EVAL : ℝ) * (B_EVAL : ℝ)) -
        (B_EVAL : ℝ) * (8 * hankelH2 y / (y ^ 2 * Real.sqrt y))| ≤ 46 := by
    have hrew :
        (h2.toReal * (8 * ((invY2 : ℝ) * (invSqrtY : ℝ)))) / ((B_EVAL : ℝ) * (B_EVAL : ℝ)) -
          (B_EVAL : ℝ) * (8 * hankelH2 y / (y ^ 2 * Real.sqrt y)) =
        8 * (h2.toReal * ((invY2 : ℝ) * (invSqrtY : ℝ)) -
          ((B_EVAL : ℝ) * hankelH2 y) * (((B_EVAL : ℝ) / y ^ 2) * ((B_EVAL : ℝ) / Real.sqrt y))) /
          ((B_EVAL : ℝ) ^ 2) := by
      field_simp [hBLO_pos.ne', hy_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (sq_pos_of_pos hBLO_pos), div_le_iff₀ (sq_pos_of_pos hBLO_pos)]
    nlinarith [sq_pos_of_pos hBLO_pos]
  have hy2_sq_1024 : (1024 : ℝ) ≤ y ^ 2 * Real.sqrt y := by
    calc (1024 : ℝ) = 256 * 4 := by norm_num
      _ ≤ y ^ 2 * Real.sqrt y := mul_le_mul hy2 hsq4 (by norm_num) (sq_nonneg y)
  have hden1024 : (5000000 : ℝ) * 1024 ≤ 5000000 * y ^ 2 * Real.sqrt y := by
    calc (5000000 : ℝ) * 1024 ≤ 5000000 * (y ^ 2 * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hy2_sq_1024 (by norm_num)
      _ = 5000000 * y ^ 2 * Real.sqrt y := by ring
  have hwkb :
      |(B_EVAL : ℝ) * (8 * hankelH2 y / (y ^ 2 * Real.sqrt y)) - (B_EVAL : ℝ) * omega6 y| ≤ 1718 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    have hb := (abs_omega6_sub_8_hankelH2_div_le hy16).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden1024)
    calc (B_EVAL : ℝ) * |omega6 y - 8 * hankelH2 y / (y ^ 2 * Real.sqrt y)|
      _ ≤ (B_EVAL : ℝ) * (8 / (5000000 * 1024)) := mul_le_mul_of_nonneg_left hb hBLO_pos.le
      _ ≤ 1718 := by unfold B_EVAL; norm_num
  exact (((abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)).trans
    (add_le_add ht (add_le_add hq hwkb))).trans (by norm_num)

theorem hankelOut_om8_sound {om6 om4 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom6_err : |om6.toReal - (B_EVAL : ℝ) * omega6 y| ≤ 2000)
    (hom4_err : |om4.toReal - (B_EVAL : ℝ) * omega4 y| ≤ 5440)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (24 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega8 y| ≤ 120 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hy16 : 16 ≤ y := by linarith
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hy_sq_64 : (64 : ℝ) ≤ y * Real.sqrt y := by
    calc (64 : ℝ) = 16 * 4 := by norm_num
      _ ≤ y * Real.sqrt y := mul_le_mul hy16 hsq4 (by norm_num) hy_pos.le
  have hy2_sq_1024 : (1024 : ℝ) ≤ y ^ 2 * Real.sqrt y := by
    calc (1024 : ℝ) = 256 * 4 := by norm_num
      _ ≤ y ^ 2 * Real.sqrt y := mul_le_mul hy2 hsq4 (by norm_num) (sq_nonneg y)
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om6 (sNeg om4)) (24 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom6_decay : |omega6 y| ≤ 8 / 1024 :=
    (abs_omega6_le_8_div_sq_sqrt hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy2_sq_1024)
  have hom4_decay : |omega4 y| ≤ 2 / 64 :=
    (abs_omega4_le_two_div_x_sqrt hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy_sq_64)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega6 y - omega4 y)| ≤ (B_EVAL : ℝ) / 16 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega6 y - omega4 y| ≤ 1 / 16 := by linarith [abs_sub (omega6 y) (omega4 y)]
    nlinarith
  have hdiff_err : |(om6.toReal + -om4.toReal) - (B_EVAL : ℝ) * (omega6 y - omega4 y)| ≤ 7440 := by
    have h : (om6.toReal + -om4.toReal) - (B_EVAL : ℝ) * (omega6 y - omega4 y) =
        (om6.toReal - (B_EVAL : ℝ) * omega6 y) - (om4.toReal - (B_EVAL : ℝ) * omega4 y) := by ring
    rw [h]
    linarith [abs_sub (om6.toReal - (B_EVAL : ℝ) * omega6 y) (om4.toReal - (B_EVAL : ℝ) * omega4 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 1600 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_1600
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom8_id : omega8 y = 24 * (omega6 y - omega4 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega8_eq_sub]
  have hq :
      |((om6.toReal + -om4.toReal) * (24 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega8 y| ≤ 115 := by
    rw [hom8_id]
    have hrew :
        ((om6.toReal + -om4.toReal) * (24 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (24 * (omega6 y - omega4 y) / y ^ 2) =
        24 * ((om6.toReal + -om4.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega6 y - omega4 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om10_sound {om8 om6 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom8_err : |om8.toReal - (B_EVAL : ℝ) * omega8 y| ≤ 120)
    (hom6_err : |om6.toReal - (B_EVAL : ℝ) * omega6 y| ≤ 2000)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (48 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega10 y| ≤ 70 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hy16 : 16 ≤ y := by linarith
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hy3 : (4096 : ℝ) ≤ y ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy16 3
  have hy2_sq_1024 : (1024 : ℝ) ≤ y ^ 2 * Real.sqrt y := by
    calc (1024 : ℝ) = 256 * 4 := by norm_num
      _ ≤ y ^ 2 * Real.sqrt y := mul_le_mul hy2 hsq4 (by norm_num) (sq_nonneg y)
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om8 (sNeg om6)) (48 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom8_decay : |omega8 y| ≤ 24 / 4096 :=
    (abs_omega8_le_24_div_cube hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy3)
  have hom6_decay : |omega6 y| ≤ 8 / 1024 :=
    (abs_omega6_le_8_div_sq_sqrt hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy2_sq_1024)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega8 y - omega6 y)| ≤ (B_EVAL : ℝ) / 64 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega8 y - omega6 y| ≤ 1 / 64 := by linarith [abs_sub (omega8 y) (omega6 y)]
    nlinarith
  have hdiff_err : |(om8.toReal + -om6.toReal) - (B_EVAL : ℝ) * (omega8 y - omega6 y)| ≤ 2120 := by
    have h : (om8.toReal + -om6.toReal) - (B_EVAL : ℝ) * (omega8 y - omega6 y) =
        (om8.toReal - (B_EVAL : ℝ) * omega8 y) - (om6.toReal - (B_EVAL : ℝ) * omega6 y) := by ring
    rw [h]
    linarith [abs_sub (om8.toReal - (B_EVAL : ℝ) * omega8 y) (om6.toReal - (B_EVAL : ℝ) * omega6 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 1600 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_1600
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom10_id : omega10 y = 48 * (omega8 y - omega6 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega10_eq_sub]
  have hq :
      |((om8.toReal + -om6.toReal) * (48 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega10 y| ≤ 66 := by
    rw [hom10_id]
    have hrew :
        ((om8.toReal + -om6.toReal) * (48 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (48 * (omega8 y - omega6 y) / y ^ 2) =
        48 * ((om8.toReal + -om6.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega8 y - omega6 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om12_sound {om10 om8 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom10_err : |om10.toReal - (B_EVAL : ℝ) * omega10 y| ≤ 70)
    (hom8_err : |om8.toReal - (B_EVAL : ℝ) * omega8 y| ≤ 120)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (80 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega12 y| ≤ 16 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (2560000 : ℝ) ≤ y ^ 4 := by
    calc (2560000 : ℝ) = 40 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy40 4
  have hyp2 : (64000 : ℝ) ≤ y ^ 3 := by
    calc (64000 : ℝ) = 40 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy40 3
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om10 (sNeg om8)) (80 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom10_decay : |omega10 y| ≤ 384 / 2560000 :=
    (abs_omega10_le_div_pow_4 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom8_decay : |omega8 y| ≤ 24 / 64000 :=
    (abs_omega8_le_24_div_cube hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega10 y - omega8 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega10 y - omega8 y| ≤ 1 / 1000 := by linarith [abs_sub (omega10 y) (omega8 y)]
    nlinarith
  have hdiff_err : |(om10.toReal + -om8.toReal) - (B_EVAL : ℝ) * (omega10 y - omega8 y)| ≤ 190 := by
    have h : (om10.toReal + -om8.toReal) - (B_EVAL : ℝ) * (omega10 y - omega8 y) =
        (om10.toReal - (B_EVAL : ℝ) * omega10 y) - (om8.toReal - (B_EVAL : ℝ) * omega8 y) := by ring
    rw [h]
    linarith [abs_sub (om10.toReal - (B_EVAL : ℝ) * omega10 y) (om8.toReal - (B_EVAL : ℝ) * omega8 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 1600 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_1600
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom12_id : omega12 y = 80 * (omega10 y - omega8 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega12_eq_sub]
  have hq :
      |((om10.toReal + -om8.toReal) * (80 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega12 y| ≤ 11 := by
    rw [hom12_id]
    have hrew :
        ((om10.toReal + -om8.toReal) * (80 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (80 * (omega10 y - omega8 y) / y ^ 2) =
        80 * ((om10.toReal + -om8.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega10 y - omega8 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 80),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om14_sound {om12 om10 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom12_err : |om12.toReal - (B_EVAL : ℝ) * omega12 y| ≤ 16)
    (hom10_err : |om10.toReal - (B_EVAL : ℝ) * omega10 y| ≤ 70)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om12 (sNeg om10)) (120 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega14 y| ≤ 12 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (102400000 : ℝ) ≤ y ^ 5 := by
    calc (102400000 : ℝ) = 40 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy40 5
  have hyp2 : (2560000 : ℝ) ≤ y ^ 4 := by
    calc (2560000 : ℝ) = 40 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy40 4
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om12 (sNeg om10)) (120 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom12_decay : |omega12 y| ≤ 3840 / 102400000 :=
    (abs_omega12_le_div_pow_five hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom10_decay : |omega10 y| ≤ 384 / 2560000 :=
    (abs_omega10_le_div_pow_4 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega12 y - omega10 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega12 y - omega10 y| ≤ 1 / 1000 := by linarith [abs_sub (omega12 y) (omega10 y)]
    nlinarith
  have hdiff_err : |(om12.toReal + -om10.toReal) - (B_EVAL : ℝ) * (omega12 y - omega10 y)| ≤ 86 := by
    have h : (om12.toReal + -om10.toReal) - (B_EVAL : ℝ) * (omega12 y - omega10 y) =
        (om12.toReal - (B_EVAL : ℝ) * omega12 y) - (om10.toReal - (B_EVAL : ℝ) * omega10 y) := by ring
    rw [h]
    linarith [abs_sub (om12.toReal - (B_EVAL : ℝ) * omega12 y) (om10.toReal - (B_EVAL : ℝ) * omega10 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 1600 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_1600
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom14_id : omega14 y = 120 * (omega12 y - omega10 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega14_eq_sub]
  have hq :
      |((om12.toReal + -om10.toReal) * (120 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega14 y| ≤ 8 := by
    rw [hom14_id]
    have hrew :
        ((om12.toReal + -om10.toReal) * (120 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (120 * (omega12 y - omega10 y) / y ^ 2) =
        120 * ((om12.toReal + -om10.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega12 y - omega10 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 120),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om16_sound {om14 om12 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom14_err : |om14.toReal - (B_EVAL : ℝ) * omega14 y| ≤ 12)
    (hom12_err : |om12.toReal - (B_EVAL : ℝ) * omega12 y| ≤ 16)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om14 (sNeg om12)) (168 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega16 y| ≤ 8 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (4096000000 : ℝ) ≤ y ^ 6 := by
    calc (4096000000 : ℝ) = 40 ^ 6 := by norm_num
      _ ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy40 6
  have hyp2 : (102400000 : ℝ) ≤ y ^ 5 := by
    calc (102400000 : ℝ) = 40 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy40 5
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om14 (sNeg om12)) (168 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom14_decay : |omega14 y| ≤ 46080 / 4096000000 :=
    (abs_omega14_le_div_pow_6 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom12_decay : |omega12 y| ≤ 3840 / 102400000 :=
    (abs_omega12_le_div_pow_five hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega14 y - omega12 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega14 y - omega12 y| ≤ 1 / 1000 := by linarith [abs_sub (omega14 y) (omega12 y)]
    nlinarith
  have hdiff_err : |(om14.toReal + -om12.toReal) - (B_EVAL : ℝ) * (omega14 y - omega12 y)| ≤ 28 := by
    have h : (om14.toReal + -om12.toReal) - (B_EVAL : ℝ) * (omega14 y - omega12 y) =
        (om14.toReal - (B_EVAL : ℝ) * omega14 y) - (om12.toReal - (B_EVAL : ℝ) * omega12 y) := by ring
    rw [h]
    linarith [abs_sub (om14.toReal - (B_EVAL : ℝ) * omega14 y) (om12.toReal - (B_EVAL : ℝ) * omega12 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 1600 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_1600
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom16_id : omega16 y = 168 * (omega14 y - omega12 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega16_eq_sub]
  have hq :
      |((om14.toReal + -om12.toReal) * (168 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega16 y| ≤ 5 := by
    rw [hom16_id]
    have hrew :
        ((om14.toReal + -om12.toReal) * (168 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (168 * (omega14 y - omega12 y) / y ^ 2) =
        168 * ((om14.toReal + -om12.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega14 y - omega12 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 168),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om18_sound {om16 om14 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom16_err : |om16.toReal - (B_EVAL : ℝ) * omega16 y| ≤ 8)
    (hom14_err : |om14.toReal - (B_EVAL : ℝ) * omega14 y| ≤ 12)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om16 (sNeg om14)) (224 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega18 y| ≤ 8 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (163840000000 : ℝ) ≤ y ^ 7 := by
    calc (163840000000 : ℝ) = 40 ^ 7 := by norm_num
      _ ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy40 7
  have hyp2 : (4096000000 : ℝ) ≤ y ^ 6 := by
    calc (4096000000 : ℝ) = 40 ^ 6 := by norm_num
      _ ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy40 6
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om16 (sNeg om14)) (224 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom16_decay : |omega16 y| ≤ 645120 / 163840000000 :=
    (abs_omega16_le_div_pow_seven hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom14_decay : |omega14 y| ≤ 46080 / 4096000000 :=
    (abs_omega14_le_div_pow_6 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega16 y - omega14 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega16 y - omega14 y| ≤ 1 / 1000 := by linarith [abs_sub (omega16 y) (omega14 y)]
    nlinarith
  have hdiff_err : |(om16.toReal + -om14.toReal) - (B_EVAL : ℝ) * (omega16 y - omega14 y)| ≤ 20 := by
    have h : (om16.toReal + -om14.toReal) - (B_EVAL : ℝ) * (omega16 y - omega14 y) =
        (om16.toReal - (B_EVAL : ℝ) * omega16 y) - (om14.toReal - (B_EVAL : ℝ) * omega14 y) := by ring
    rw [h]
    linarith [abs_sub (om16.toReal - (B_EVAL : ℝ) * omega16 y) (om14.toReal - (B_EVAL : ℝ) * omega14 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 1600 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_1600
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom18_id : omega18 y = 224 * (omega16 y - omega14 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega18_eq_sub]
  have hq :
      |((om16.toReal + -om14.toReal) * (224 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega18 y| ≤ 5 := by
    rw [hom18_id]
    have hrew :
        ((om16.toReal + -om14.toReal) * (224 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (224 * (omega16 y - omega14 y) / y ^ 2) =
        224 * ((om16.toReal + -om14.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega16 y - omega14 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 224),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om20_sound {om18 om16 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom18_err : |om18.toReal - (B_EVAL : ℝ) * omega18 y| ≤ 8)
    (hom16_err : |om16.toReal - (B_EVAL : ℝ) * omega16 y| ≤ 8)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om18 (sNeg om16)) (288 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega20 y| ≤ 8 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (6553600000000 : ℝ) ≤ y ^ 8 := by
    calc (6553600000000 : ℝ) = 40 ^ 8 := by norm_num
      _ ≤ y ^ 8 := pow_le_pow_left₀ (by norm_num) hy40 8
  have hyp2 : (163840000000 : ℝ) ≤ y ^ 7 := by
    calc (163840000000 : ℝ) = 40 ^ 7 := by norm_num
      _ ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy40 7
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om18 (sNeg om16)) (288 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom18_decay : |omega18 y| ≤ 10321920 / 6553600000000 :=
    (abs_omega18_le_div_pow_8 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom16_decay : |omega16 y| ≤ 645120 / 163840000000 :=
    (abs_omega16_le_div_pow_seven hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega18 y - omega16 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega18 y - omega16 y| ≤ 1 / 1000 := by linarith [abs_sub (omega18 y) (omega16 y)]
    nlinarith
  have hdiff_err : |(om18.toReal + -om16.toReal) - (B_EVAL : ℝ) * (omega18 y - omega16 y)| ≤ 16 := by
    have h : (om18.toReal + -om16.toReal) - (B_EVAL : ℝ) * (omega18 y - omega16 y) =
        (om18.toReal - (B_EVAL : ℝ) * omega18 y) - (om16.toReal - (B_EVAL : ℝ) * omega16 y) := by ring
    rw [h]
    linarith [abs_sub (om18.toReal - (B_EVAL : ℝ) * omega18 y) (om16.toReal - (B_EVAL : ℝ) * omega16 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 1600 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_1600
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom20_id : omega20 y = 288 * (omega18 y - omega16 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega20_eq_sub]
  have hq :
      |((om18.toReal + -om16.toReal) * (288 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega20 y| ≤ 5 := by
    rw [hom20_id]
    have hrew :
        ((om18.toReal + -om16.toReal) * (288 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (288 * (omega18 y - omega16 y) / y ^ 2) =
        288 * ((om18.toReal + -om16.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega18 y - omega16 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 288),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om22_sound {om20 om18 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom20_err : |om20.toReal - (B_EVAL : ℝ) * omega20 y| ≤ 8)
    (hom18_err : |om18.toReal - (B_EVAL : ℝ) * omega18 y| ≤ 8)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om20 (sNeg om18)) (360 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega22 y| ≤ 8 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (262144000000000 : ℝ) ≤ y ^ 9 := by
    calc (262144000000000 : ℝ) = 40 ^ 9 := by norm_num
      _ ≤ y ^ 9 := pow_le_pow_left₀ (by norm_num) hy40 9
  have hyp2 : (6553600000000 : ℝ) ≤ y ^ 8 := by
    calc (6553600000000 : ℝ) = 40 ^ 8 := by norm_num
      _ ≤ y ^ 8 := pow_le_pow_left₀ (by norm_num) hy40 8
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om20 (sNeg om18)) (360 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom20_decay : |omega20 y| ≤ 185794560 / 262144000000000 :=
    (abs_omega20_le_div_pow_nine hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom18_decay : |omega18 y| ≤ 10321920 / 6553600000000 :=
    (abs_omega18_le_div_pow_8 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega20 y - omega18 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega20 y - omega18 y| ≤ 1 / 1000 := by linarith [abs_sub (omega20 y) (omega18 y)]
    nlinarith
  have hdiff_err : |(om20.toReal + -om18.toReal) - (B_EVAL : ℝ) * (omega20 y - omega18 y)| ≤ 16 := by
    have h : (om20.toReal + -om18.toReal) - (B_EVAL : ℝ) * (omega20 y - omega18 y) =
        (om20.toReal - (B_EVAL : ℝ) * omega20 y) - (om18.toReal - (B_EVAL : ℝ) * omega18 y) := by ring
    rw [h]
    linarith [abs_sub (om20.toReal - (B_EVAL : ℝ) * omega20 y) (om18.toReal - (B_EVAL : ℝ) * omega18 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 1600 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_1600
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom22_id : omega22 y = 360 * (omega20 y - omega18 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega22_eq_sub]
  have hq :
      |((om20.toReal + -om18.toReal) * (360 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega22 y| ≤ 6 := by
    rw [hom22_id]
    have hrew :
        ((om20.toReal + -om18.toReal) * (360 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (360 * (omega20 y - omega18 y) / y ^ 2) =
        360 * ((om20.toReal + -om18.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega20 y - omega18 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 360),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om24_sound {om22 om20 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom22_err : |om22.toReal - (B_EVAL : ℝ) * omega22 y| ≤ 8)
    (hom20_err : |om20.toReal - (B_EVAL : ℝ) * omega20 y| ≤ 8)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om22 (sNeg om20)) (440 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega24 y| ≤ 8 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (10485760000000000 : ℝ) ≤ y ^ 10 := by
    calc (10485760000000000 : ℝ) = 40 ^ 10 := by norm_num
      _ ≤ y ^ 10 := pow_le_pow_left₀ (by norm_num) hy40 10
  have hyp2 : (262144000000000 : ℝ) ≤ y ^ 9 := by
    calc (262144000000000 : ℝ) = 40 ^ 9 := by norm_num
      _ ≤ y ^ 9 := pow_le_pow_left₀ (by norm_num) hy40 9
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om22 (sNeg om20)) (440 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom22_decay : |omega22 y| ≤ 3715891200 / 10485760000000000 :=
    (abs_omega22_le_div_pow_10 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom20_decay : |omega20 y| ≤ 185794560 / 262144000000000 :=
    (abs_omega20_le_div_pow_nine hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega22 y - omega20 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega22 y - omega20 y| ≤ 1 / 1000 := by linarith [abs_sub (omega22 y) (omega20 y)]
    nlinarith
  have hdiff_err : |(om22.toReal + -om20.toReal) - (B_EVAL : ℝ) * (omega22 y - omega20 y)| ≤ 16 := by
    have h : (om22.toReal + -om20.toReal) - (B_EVAL : ℝ) * (omega22 y - omega20 y) =
        (om22.toReal - (B_EVAL : ℝ) * omega22 y) - (om20.toReal - (B_EVAL : ℝ) * omega20 y) := by ring
    rw [h]
    linarith [abs_sub (om22.toReal - (B_EVAL : ℝ) * omega22 y) (om20.toReal - (B_EVAL : ℝ) * omega20 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 1600 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_1600
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom24_id : omega24 y = 440 * (omega22 y - omega20 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega24_eq_sub]
  have hq :
      |((om22.toReal + -om20.toReal) * (440 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega24 y| ≤ 6 := by
    rw [hom24_id]
    have hrew :
        ((om22.toReal + -om20.toReal) * (440 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (440 * (omega22 y - omega20 y) / y ^ 2) =
        440 * ((om22.toReal + -om20.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega22 y - omega20 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 440),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

end

end TruthMines.UnitDistanceDensity24D
