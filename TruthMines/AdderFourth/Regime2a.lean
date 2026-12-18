module

public import TruthMines.AdderFourth.Param
public import TruthMines.AdderFourth.Affine
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalities

/-!
# Gu's Conjecture 5.4 for h = 4 in Regime 2a: a ∈ [61/50, 4/3]

Proves Gu's Conjecture 5.4 for `h = 4`, all `n ≥ 1`, and all `a ∈ [61/50, 4/3]`
(`b = a - 1 ∈ [11/50, 1/3]`, dual exponent `q = 1 + 1/b ∈ [4, 61/11]`) by combining:
1. The pointwise Young bound `t^(2+s) ≤ (1 - s/2) t^2 + (s/2) t^4` (`s = q - 4 ∈ [0, 2]`),
   which eliminates all fractional powers from the second-derivative inequality in
   `Param.bounded_of_second_deriv`.
2. Exact rational moment formulas up to order 6 (zero fractional powers, zero square roots)
   and a sum-of-squares quartic reduction with Bernstein upper bounds over `u² + w² = 1`.
3. A kernel-checked fixed-point affine arithmetic certificate (`IAff`, `D = 300`, 34 steps
   `k = 66..99`) verified by `decide`.
-/

@[expose] public section

namespace TruthMines.AdderFourth

open Finset Function Real
open scoped Classical

open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

namespace Regime2a

/-! ### 1. Pointwise Young bound for `t^(2+s)` on `s ∈ [0, 2]` -/

/-- Pointwise Young bound `t^(2+s) ≤ (1 - s/2) t^2 + (s/2) t^4` for `s ∈ [0, 2]` and `t ≥ 0`. -/
theorem rpow_two_add_le_quartic {s t : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (ht : 0 ≤ t) :
    t ^ (2 + s) ≤ (1 - s / 2) * t ^ 2 + (s / 2) * t ^ 4 := by
  have hw1 : 0 ≤ 1 - s / 2 := by linarith
  have hw2 : 0 ≤ s / 2 := by linarith
  have hwsum : (1 - s / 2) + s / 2 = 1 := by ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (sq_nonneg t) (by positivity : (0 : ℝ) ≤ t ^ 4) hwsum
  have hlhs : (t ^ 2) ^ (1 - s / 2) * (t ^ 4) ^ (s / 2) = t ^ (2 + s) := by
    rw [← rpow_natCast t 2, ← rpow_natCast t 4, ← rpow_mul ht, ← rpow_mul ht]
    by_cases ht0 : t = 0
    · subst ht0
      have h2s : (2 : ℝ) + s ≠ 0 := by linarith
      have h1 : (2 : ℝ) * (1 - s / 2) + (4 : ℝ) * (s / 2) = 2 + s := by ring
      by_cases hs0' : s = 0
      · subst hs0'; simp
      · by_cases hs2' : s = 2
        · subst hs2'; simp
        · have hs0lt : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0')
          have hs2lt : s < 2 := lt_of_le_of_ne hs2 hs2'
          have he1 : (2 : ℝ) * (1 - s / 2) ≠ 0 := by linarith
          have he2 : (4 : ℝ) * (s / 2) ≠ 0 := by linarith
          rw [zero_rpow (by exact_mod_cast he1), zero_rpow (by exact_mod_cast he2),
            mul_zero, zero_rpow h2s]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      rw [← rpow_add htpos]
      congr 1; push_cast; ring
  rw [hlhs] at ham
  exact ham

/-! ### 2. Exact rational moment identities up to order 6 -/

noncomputable section

def tVec (v : Param) : Count 4 → ℝ := ![1, v.t1, v.t2, v.t1, 1]

private theorem tVec_pos (v : Param) (k : Count 4) : 0 < tVec v k := by
  fin_cases k <;> simp [tVec] <;> positivity [v.t1_pos, v.t2_pos]

private theorem g_eq_c_mul_tVec (v : Param) (k : Count 4) : v.g k = v.c * tVec v k := by
  fin_cases k <;> simp [Param.g, tVec]

private theorem g_rpow_q_sub_one (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 1) = v.c ^ (v.q - 1) * (ways k : ℝ) := by
  have h4 : v.t1 ^ (v.q - 1) = 4 := by
    unfold Param.t1
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_comm, v.q_sub_one_mul_b, rpow_one]
  have h6 : v.t2 ^ (v.q - 1) = 6 := by
    unfold Param.t2
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 6), mul_comm, v.q_sub_one_mul_b, rpow_one]
  fin_cases k <;> simp [Param.g, ways, Nat.choose] <;>
    rw [mul_rpow v.c_pos.le (by positivity [v.t1_pos, v.t2_pos])] <;>
    simp [h4, h6]

private theorem g_rpow_q_sub_nat (v : Param) (k : Count 4) (m : ℕ) :
    v.g k ^ (v.q - ((m + 1 : ℕ) : ℝ)) / v.G0 =
      (ways k : ℝ) * v.Z ^ m / ((16 : ℝ) ^ (m + 1) * (tVec v k) ^ m) := by
  have hsub : v.q - ((m + 1 : ℕ) : ℝ) = (v.q - 1) - (m : ℝ) := by push_cast; ring
  rw [hsub, rpow_sub (v.g_pos k), rpow_natCast, g_rpow_q_sub_one, g_eq_c_mul_tVec,
    mul_pow, v.G0_eq]
  have hc1 : v.c ^ (v.q - 1) = v.c ^ v.q / v.c := by
    rw [rpow_sub v.c_pos, rpow_one]
  rw [hc1]
  have hcq : v.c ^ v.q ≠ 0 := (rpow_pos_of_pos v.c_pos _).ne'
  have hc : v.c ≠ 0 := v.c_pos.ne'
  have hZ : v.Z ≠ 0 := v.Z_pos.ne'
  have ht : tVec v k ≠ 0 := (tVec_pos v k).ne'
  have hcdef : v.c = 16 / v.Z := rfl
  have hcm : (16 / v.Z) ^ m * v.Z ^ m = (16 : ℝ) ^ m := by
    rw [← mul_pow, div_mul_cancel₀ _ hZ]
  rw [hcdef] at hcq ⊢
  field_simp [hcq, hZ, ht]
  rw [pow_succ', mul_assoc (16 * (ways k : ℝ)), hcm]
  ring

theorem g_rpow_q_sub_2 (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 2) / v.G0 = (ways k : ℝ) * (v.Z / 16) / (16 * tVec v k) := by
  have h := g_rpow_q_sub_nat v k 1
  norm_num at h
  rw [h]; ring

theorem g_rpow_q_sub_3 (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 3) / v.G0 = (ways k : ℝ) * (v.Z / 16) ^ 2 / (16 * tVec v k ^ 2) := by
  have h := g_rpow_q_sub_nat v k 2
  norm_num at h
  rw [h]; ring

theorem g_rpow_q_sub_4 (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 4) / v.G0 = (ways k : ℝ) * (v.Z / 16) ^ 3 / (16 * tVec v k ^ 3) := by
  have h := g_rpow_q_sub_nat v k 3
  norm_num at h
  rw [h]; ring

theorem g_rpow_q_sub_5 (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 5) / v.G0 = (ways k : ℝ) * (v.Z / 16) ^ 4 / (16 * tVec v k ^ 4) := by
  have h := g_rpow_q_sub_nat v k 4
  norm_num at h
  rw [h]; ring

theorem g_rpow_q_sub_6 (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 6) / v.G0 = (ways k : ℝ) * (v.Z / 16) ^ 5 / (16 * tVec v k ^ 5) := by
  have h := g_rpow_q_sub_nat v k 5
  norm_num at h
  rw [h]; ring

def e0 (v : Param) : ℝ := -6 * v.r2 + v.r2 ^ 2
def e1 (v : Param) : ℝ := -v.r2 ^ 2
def e2 (v : Param) : ℝ := 2 * v.r2 + v.r2 ^ 2
def o0Sq (v : Param) : ℝ := 16 * v.r2 * (1 - v.r2) ^ 2
def o1Sq (v : Param) : ℝ := 4 * v.r2 * (1 + v.r2) ^ 2

def z16 (v : Param) : ℝ := v.Z / 16

def E2 (v : Param) : ℝ :=
  v.p0 * v.p1 * (z16 v / 16) * (2 * e0 v ^ 2 + 8 * e1 v ^ 2 / v.t1 + 6 * e2 v ^ 2 / v.t2)

def O2 (v : Param) : ℝ :=
  v.p1 * (z16 v / 16) * (2 * o0Sq v + 8 * o1Sq v / v.t1)

def E3raw (v : Param) : ℝ :=
  v.p0 * v.p1 * (z16 v ^ 2 / 16) *
    (2 * e0 v ^ 3 + 8 * e1 v ^ 3 / v.t1 ^ 2 + 6 * e2 v ^ 3 / v.t2 ^ 2)

def M3raw (v : Param) : ℝ :=
  3 * v.p1 * (z16 v ^ 2 / 16) *
    (2 * e0 v * o0Sq v + 8 * e1 v * o1Sq v / v.t1 ^ 2)

def E4 (v : Param) : ℝ :=
  (v.p0 * v.p1) ^ 2 * (z16 v ^ 3 / 16) *
    (2 * e0 v ^ 4 + 8 * e1 v ^ 4 / v.t1 ^ 3 + 6 * e2 v ^ 4 / v.t2 ^ 3)

def M4e (v : Param) : ℝ :=
  6 * v.p0 * v.p1 ^ 2 * (z16 v ^ 3 / 16) *
    (2 * e0 v ^ 2 * o0Sq v + 8 * e1 v ^ 2 * o1Sq v / v.t1 ^ 3)

def O4 (v : Param) : ℝ :=
  v.p1 ^ 2 * (z16 v ^ 3 / 16) *
    (2 * o0Sq v ^ 2 + 8 * o1Sq v ^ 2 / v.t1 ^ 3)

def E5raw (v : Param) : ℝ :=
  (v.p0 * v.p1) ^ 2 * (z16 v ^ 4 / 16) *
    (2 * e0 v ^ 5 + 8 * e1 v ^ 5 / v.t1 ^ 4 + 6 * e2 v ^ 5 / v.t2 ^ 4)

def M5aRaw (v : Param) : ℝ :=
  10 * v.p0 * v.p1 ^ 2 * (z16 v ^ 4 / 16) *
    (2 * e0 v ^ 3 * o0Sq v + 8 * e1 v ^ 3 * o1Sq v / v.t1 ^ 4)

def M5bRaw (v : Param) : ℝ :=
  5 * v.p1 ^ 2 * (z16 v ^ 4 / 16) *
    (2 * e0 v * o0Sq v ^ 2 + 8 * e1 v * o1Sq v ^ 2 / v.t1 ^ 4)

def E6 (v : Param) : ℝ :=
  (v.p0 * v.p1) ^ 3 * (z16 v ^ 5 / 16) *
    (2 * e0 v ^ 6 + 8 * e1 v ^ 6 / v.t1 ^ 5 + 6 * e2 v ^ 6 / v.t2 ^ 5)

def M6a (v : Param) : ℝ :=
  15 * (v.p0 * v.p1) ^ 2 * v.p1 * (z16 v ^ 5 / 16) *
    (2 * e0 v ^ 4 * o0Sq v + 8 * e1 v ^ 4 * o1Sq v / v.t1 ^ 5)

def M6b (v : Param) : ℝ :=
  15 * (v.p0 * v.p1) * v.p1 ^ 2 * (z16 v ^ 5 / 16) *
    (2 * e0 v ^ 2 * o0Sq v ^ 2 + 8 * e1 v ^ 2 * o1Sq v ^ 2 / v.t1 ^ 5)

def O6 (v : Param) : ℝ :=
  v.p1 ^ 3 * (z16 v ^ 5 / 16) *
    (2 * o0Sq v ^ 3 + 8 * o1Sq v ^ 3 / v.t1 ^ 5)

private theorem moment2_eq (v : Param) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0) (u w : ℝ) :
    (∑ k : Count 4, (u * v.he k + w * v.ho k) ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) =
      E2 v * u ^ 2 + O2 v * w ^ 2 := by
  have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
  have hr2 : 0 ≤ v.r2 := div_nonneg hm4.le v.neg_m2_pos.le
  have hsp : Real.sqrt (v.p0 * v.p1) ^ 2 = v.p0 * v.p1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
  have hs1 : Real.sqrt v.p1 ^ 2 = v.p1 := Real.sq_sqrt hp1
  have hrad : v.rad ^ 2 = v.r2 := Real.sq_sqrt hr2
  simp_rw [g_rpow_q_sub_2]
  rw [Fin.sum_univ_five]
  simp only [Param.he, Param.ho, ways, tVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.choose]
  unfold E2 O2 z16 e0 e1 e2 o0Sq o1Sq
  norm_num
  have ht1 : v.t1 ≠ 0 := v.t1_pos.ne'
  have ht2 : v.t2 ≠ 0 := v.t2_pos.ne'
  field_simp [ht1, ht2]
  linear_combination
    (2 * u ^ 2 * (-6 * v.r2 + v.r2 ^ 2) ^ 2 * v.Z * v.t1 * v.t2 +
     8 * u ^ 2 * (-v.r2 ^ 2) ^ 2 * v.Z * v.t2 +
     6 * u ^ 2 * (2 * v.r2 + v.r2 ^ 2) ^ 2 * v.Z * v.t1) * hsp +
    (32 * w ^ 2 * (1 - v.r2) ^ 2 * v.Z * v.t1 * v.t2 * v.rad ^ 2 +
     32 * w ^ 2 * (1 + v.r2) ^ 2 * v.Z * v.t2 * v.rad ^ 2) * hs1 +
    (32 * w ^ 2 * (1 - v.r2) ^ 2 * v.Z * v.t1 * v.t2 * v.p1 +
     32 * w ^ 2 * (1 + v.r2) ^ 2 * v.Z * v.t2 * v.p1) * hrad

private theorem moment3_eq (v : Param) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0) (u w : ℝ) :
    (∑ k : Count 4, (u * v.he k + w * v.ho k) ^ 3 * (v.g k ^ (v.q - 3) / v.G0)) =
      u * Real.sqrt (v.p0 * v.p1) * (E3raw v * u ^ 2 + M3raw v * w ^ 2) := by
  have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
  have hr2 : 0 ≤ v.r2 := div_nonneg hm4.le v.neg_m2_pos.le
  have hsp : Real.sqrt (v.p0 * v.p1) ^ 2 = v.p0 * v.p1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
  have hsp3 : Real.sqrt (v.p0 * v.p1) ^ 3 = Real.sqrt (v.p0 * v.p1) * (v.p0 * v.p1) := by
    rw [pow_succ, hsp]; ring
  have hs1 : Real.sqrt v.p1 ^ 2 = v.p1 := Real.sq_sqrt hp1
  have hrad : v.rad ^ 2 = v.r2 := Real.sq_sqrt hr2
  simp_rw [g_rpow_q_sub_3]
  rw [Fin.sum_univ_five]
  simp only [Param.he, Param.ho, ways, tVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.choose]
  unfold E3raw M3raw z16 e0 e1 e2 o0Sq o1Sq
  norm_num
  have ht1 : v.t1 ≠ 0 := v.t1_pos.ne'
  have ht2 : v.t2 ≠ 0 := v.t2_pos.ne'
  field_simp [ht1, ht2]
  linear_combination
    (2 * u ^ 3 * (-6 * v.r2 + v.r2 ^ 2) ^ 3 * v.Z ^ 2 * v.t1 ^ 2 * v.t2 ^ 2 +
     8 * u ^ 3 * (-v.r2 ^ 2) ^ 3 * v.Z ^ 2 * v.t2 ^ 2 +
     6 * u ^ 3 * (2 * v.r2 + v.r2 ^ 2) ^ 3 * v.Z ^ 2 * v.t1 ^ 2) * hsp3 +
    (96 * u * w ^ 2 * Real.sqrt (v.p0 * v.p1) * (-6 * v.r2 + v.r2 ^ 2) * (1 - v.r2) ^ 2 *
        v.Z ^ 2 * v.t1 ^ 2 * v.t2 ^ 2 * v.rad ^ 2 +
     96 * u * w ^ 2 * Real.sqrt (v.p0 * v.p1) * (-v.r2 ^ 2) * (1 + v.r2) ^ 2 *
        v.Z ^ 2 * v.t2 ^ 2 * v.rad ^ 2) * hs1 +
    (96 * u * w ^ 2 * Real.sqrt (v.p0 * v.p1) * (-6 * v.r2 + v.r2 ^ 2) * (1 - v.r2) ^ 2 *
        v.Z ^ 2 * v.t1 ^ 2 * v.t2 ^ 2 * v.p1 +
     96 * u * w ^ 2 * Real.sqrt (v.p0 * v.p1) * (-v.r2 ^ 2) * (1 + v.r2) ^ 2 *
        v.Z ^ 2 * v.t2 ^ 2 * v.p1) * hrad

private theorem moment4_eq (v : Param) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0) (u w : ℝ) :
    (∑ k : Count 4, (u * v.he k + w * v.ho k) ^ 4 * (v.g k ^ (v.q - 4) / v.G0)) =
      E4 v * u ^ 4 + M4e v * u ^ 2 * w ^ 2 + O4 v * w ^ 4 := by
  have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
  have hr2 : 0 ≤ v.r2 := div_nonneg hm4.le v.neg_m2_pos.le
  have hsp : Real.sqrt (v.p0 * v.p1) ^ 2 = v.p0 * v.p1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
  have hsp4 : Real.sqrt (v.p0 * v.p1) ^ 4 = (v.p0 * v.p1) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsp]
  have hs1 : Real.sqrt v.p1 ^ 2 = v.p1 := Real.sq_sqrt hp1
  have hs14 : Real.sqrt v.p1 ^ 4 = v.p1 ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs1]
  have hrad : v.rad ^ 2 = v.r2 := Real.sq_sqrt hr2
  have hrad4 : v.rad ^ 4 = v.r2 ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hrad]
  simp_rw [g_rpow_q_sub_4]
  rw [Fin.sum_univ_five]
  simp only [Param.he, Param.ho, ways, tVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.choose]
  unfold E4 M4e O4 z16 e0 e1 e2 o0Sq o1Sq
  norm_num
  have ht1 : v.t1 ≠ 0 := v.t1_pos.ne'
  have ht2 : v.t2 ≠ 0 := v.t2_pos.ne'
  field_simp [ht1, ht2]
  have he0 : v.he 0 ^ 4 = (v.p0 * v.p1) ^ 2 * (-6 * v.r2 + v.r2 ^ 2) ^ 4 := by
    simp only [Param.he, Matrix.cons_val_zero]; rw [mul_pow, hsp4]
  -- Direct polynomial identity after substituting square roots:
  linear_combination
    (2 * u ^ 4 * (-6 * v.r2 + v.r2 ^ 2) ^ 4 * v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 +
     8 * u ^ 4 * (-v.r2 ^ 2) ^ 4 * v.Z ^ 3 * v.t2 ^ 3 +
     6 * u ^ 4 * (2 * v.r2 + v.r2 ^ 2) ^ 4 * v.Z ^ 3 * v.t1 ^ 3) * hsp4 +
    (192 * u ^ 2 * w ^ 2 * (-6 * v.r2 + v.r2 ^ 2) ^ 2 * (1 - v.r2) ^ 2 * v.Z ^ 3 *
        v.t1 ^ 3 * v.t2 ^ 3 * Real.sqrt v.p1 ^ 2 * v.rad ^ 2 +
     192 * u ^ 2 * w ^ 2 * (-v.r2 ^ 2) ^ 2 * (1 + v.r2) ^ 2 * v.Z ^ 3 *
        v.t2 ^ 3 * Real.sqrt v.p1 ^ 2 * v.rad ^ 2) * hsp +
    (192 * u ^ 2 * w ^ 2 * (v.p0 * v.p1) * (-6 * v.r2 + v.r2 ^ 2) ^ 2 * (1 - v.r2) ^ 2 *
        v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 * v.rad ^ 2 +
     192 * u ^ 2 * w ^ 2 * (v.p0 * v.p1) * (-v.r2 ^ 2) ^ 2 * (1 + v.r2) ^ 2 *
        v.Z ^ 3 * v.t2 ^ 3 * v.rad ^ 2) * hs1 +
    (192 * u ^ 2 * w ^ 2 * (v.p0 * v.p1) * v.p1 * (-6 * v.r2 + v.r2 ^ 2) ^ 2 * (1 - v.r2) ^ 2 *
        v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 +
     192 * u ^ 2 * w ^ 2 * (v.p0 * v.p1) * v.p1 * (-v.r2 ^ 2) ^ 2 * (1 + v.r2) ^ 2 *
        v.Z ^ 3 * v.t2 ^ 3) * hrad +
    (512 * w ^ 4 * (1 - v.r2) ^ 4 * v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 * v.rad ^ 4 +
     128 * w ^ 4 * (1 + v.r2) ^ 4 * v.Z ^ 3 * v.t2 ^ 3 * v.rad ^ 4) * hs14 +
    (512 * w ^ 4 * (1 - v.r2) ^ 4 * v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 * v.p1 ^ 2 +
     128 * w ^ 4 * (1 + v.r2) ^ 4 * v.Z ^ 3 * v.t2 ^ 3 * v.p1 ^ 2) * hrad4

private theorem moment5_eq (v : Param) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0) (u w : ℝ) :
    (∑ k : Count 4, (u * v.he k + w * v.ho k) ^ 5 * (v.g k ^ (v.q - 5) / v.G0)) =
      u * Real.sqrt (v.p0 * v.p1) *
        (E5raw v * u ^ 4 + M5aRaw v * u ^ 2 * w ^ 2 + M5bRaw v * w ^ 4) := by
  have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
  have hr2 : 0 ≤ v.r2 := div_nonneg hm4.le v.neg_m2_pos.le
  have hsp : Real.sqrt (v.p0 * v.p1) ^ 2 = v.p0 * v.p1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
  have hsp3 : Real.sqrt (v.p0 * v.p1) ^ 3 = Real.sqrt (v.p0 * v.p1) * (v.p0 * v.p1) := by
    rw [pow_succ, hsp]; ring
  have hsp5 : Real.sqrt (v.p0 * v.p1) ^ 5 = Real.sqrt (v.p0 * v.p1) * (v.p0 * v.p1) ^ 2 := by
    rw [show (5 : ℕ) = 1 + 2 * 2 by rfl, pow_add, pow_one, pow_mul, hsp]
  have hs1 : Real.sqrt v.p1 ^ 2 = v.p1 := Real.sq_sqrt hp1
  have hs14 : Real.sqrt v.p1 ^ 4 = v.p1 ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs1]
  have hrad : v.rad ^ 2 = v.r2 := Real.sq_sqrt hr2
  have hrad4 : v.rad ^ 4 = v.r2 ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hrad]
  -- Simplify each term's powers of he and ho cleanly via calc
  have hodd_cancel (A B : ℝ) :
      (u * A + w * (-B)) ^ 5 + (u * A + w * B) ^ 5 =
        2 * u * A * (u ^ 4 * A ^ 4 + 10 * u ^ 2 * w ^ 2 * A ^ 2 * B ^ 2 + 5 * w ^ 4 * B ^ 4) := by
    ring
  simp_rw [g_rpow_q_sub_5]
  rw [Fin.sum_univ_five]
  simp only [Param.he, Param.ho, ways, tVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.choose]
  have ht1 : v.t1 ≠ 0 := v.t1_pos.ne'
  have ht2 : v.t2 ≠ 0 := v.t2_pos.ne'
  set sp := Real.sqrt (v.p0 * v.p1)
  set s1 := Real.sqrt v.p1
  have h04 : (u * (sp * e0 v) + w * (s1 * (-4 * v.rad * (1 - v.r2)))) ^ 5 +
      (u * (sp * e0 v) + w * (s1 * (4 * v.rad * (1 - v.r2)))) ^ 5 =
      2 * u * sp * (e0 v ^ 5 * (v.p0 * v.p1) ^ 2 * u ^ 4 +
        10 * e0 v ^ 3 * o0Sq v * (v.p0 * v.p1) * v.p1 * u ^ 2 * w ^ 2 +
        5 * e0 v * o0Sq v ^ 2 * v.p1 ^ 2 * w ^ 4) := by
    have h1 := hodd_cancel (sp * e0 v) (s1 * (4 * v.rad * (1 - v.r2)))
    have heq : u * (sp * e0 v) + w * (s1 * (-4 * v.rad * (1 - v.r2))) =
        u * (sp * e0 v) + w * -(s1 * (4 * v.rad * (1 - v.r2))) := by ring
    rw [heq, h1]
    have hB2 : (s1 * (4 * v.rad * (1 - v.r2))) ^ 2 = v.p1 * o0Sq v := by
      unfold o0Sq; rw [mul_pow, hs1]; linear_combination 16 * v.p1 * (1 - v.r2) ^ 2 * hrad
    have hB4 : (s1 * (4 * v.rad * (1 - v.r2))) ^ 4 = v.p1 ^ 2 * o0Sq v ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hB2, mul_pow]
    have hA2 : (sp * e0 v) ^ 2 = (v.p0 * v.p1) * e0 v ^ 2 := by rw [mul_pow, hsp]
    have hA4 : (sp * e0 v) ^ 4 = (v.p0 * v.p1) ^ 2 * e0 v ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2, mul_pow]; ring
    rw [hA4, hA2, hB2, hB4]; ring
  have h13 : (u * (sp * e1 v) + w * (s1 * (-2 * v.rad * (1 + v.r2)))) ^ 5 +
      (u * (sp * e1 v) + w * (s1 * (2 * v.rad * (1 + v.r2)))) ^ 5 =
      2 * u * sp * (e1 v ^ 5 * (v.p0 * v.p1) ^ 2 * u ^ 4 +
        10 * e1 v ^ 3 * o1Sq v * (v.p0 * v.p1) * v.p1 * u ^ 2 * w ^ 2 +
        5 * e1 v * o1Sq v ^ 2 * v.p1 ^ 2 * w ^ 4) := by
    have h1 := hodd_cancel (sp * e1 v) (s1 * (2 * v.rad * (1 + v.r2)))
    have heq : u * (sp * e1 v) + w * (s1 * (-2 * v.rad * (1 + v.r2))) =
        u * (sp * e1 v) + w * -(s1 * (2 * v.rad * (1 + v.r2))) := by ring
    rw [heq, h1]
    have hB2 : (s1 * (2 * v.rad * (1 + v.r2))) ^ 2 = v.p1 * o1Sq v := by
      unfold o1Sq; rw [mul_pow, hs1]; linear_combination 4 * v.p1 * (1 + v.r2) ^ 2 * hrad
    have hB4 : (s1 * (2 * v.rad * (1 + v.r2))) ^ 4 = v.p1 ^ 2 * o1Sq v ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hB2, mul_pow]
    have hA2 : (sp * e1 v) ^ 2 = (v.p0 * v.p1) * e1 v ^ 2 := by rw [mul_pow, hsp]
    have hA4 : (sp * e1 v) ^ 4 = (v.p0 * v.p1) ^ 2 * e1 v ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2, mul_pow]; ring
    rw [hA4, hA2, hB2, hB4]; ring
  have h2 : (u * (sp * e2 v) + w * 0) ^ 5 = u * sp * (e2 v ^ 5 * (v.p0 * v.p1) ^ 2 * u ^ 4) := by
    rw [mul_zero, add_zero, mul_pow, mul_pow, hsp5]; ring
  have hnorm : ∀ (a0 a1 a2 a3 a4 : ℝ),
      a0 * ((1 : ℝ) * (v.Z / 16) ^ 4 / (16 * 1 ^ 4)) +
      a1 * ((4 : ℝ) * (v.Z / 16) ^ 4 / (16 * v.t1 ^ 4)) +
      a2 * ((6 : ℝ) * (v.Z / 16) ^ 4 / (16 * v.t2 ^ 4)) +
      a3 * ((4 : ℝ) * (v.Z / 16) ^ 4 / (16 * v.t1 ^ 4)) +
      a4 * ((1 : ℝ) * (v.Z / 16) ^ 4 / (16 * 1 ^ 4)) =
      (z16 v ^ 4 / 16) * ((a0 + a4) + 4 * (a1 + a3) / v.t1 ^ 4 + 6 * a2 / v.t2 ^ 4) := by
    intro a0 a1 a2 a3 a4; unfold z16; ring
  have hrew :
      (u * (sp * (-6 * v.r2 + v.r2 ^ 2)) + w * (s1 * (-4 * v.rad * (1 - v.r2)))) ^ 5 *
        (((1 : ℕ) : ℝ) * (v.Z / 16) ^ 4 / (16 * (1 : ℝ) ^ 4)) +
      (u * (sp * (-v.r2 ^ 2)) + w * (s1 * (-2 * v.rad * (1 + v.r2)))) ^ 5 *
        (((4 : ℕ) : ℝ) * (v.Z / 16) ^ 4 / (16 * v.t1 ^ 4)) +
      (u * (sp * (2 * v.r2 + v.r2 ^ 2)) + w * 0) ^ 5 *
        (((6 : ℕ) : ℝ) * (v.Z / 16) ^ 4 / (16 * v.t2 ^ 4)) +
      (u * (sp * (-v.r2 ^ 2)) + w * (s1 * (2 * v.rad * (1 + v.r2)))) ^ 5 *
        (((4 : ℕ) : ℝ) * (v.Z / 16) ^ 4 / (16 * v.t1 ^ 4)) +
      (u * (sp * (-6 * v.r2 + v.r2 ^ 2)) + w * (s1 * (4 * v.rad * (1 - v.r2)))) ^ 5 *
        (((1 : ℕ) : ℝ) * (v.Z / 16) ^ 4 / (16 * (1 : ℝ) ^ 4)) =
      (z16 v ^ 4 / 16) *
        (((u * (sp * e0 v) + w * (s1 * (-4 * v.rad * (1 - v.r2)))) ^ 5 +
          (u * (sp * e0 v) + w * (s1 * (4 * v.rad * (1 - v.r2)))) ^ 5) +
         4 * ((u * (sp * e1 v) + w * (s1 * (-2 * v.rad * (1 + v.r2)))) ^ 5 +
              (u * (sp * e1 v) + w * (s1 * (2 * v.rad * (1 + v.r2)))) ^ 5) / v.t1 ^ 4 +
         6 * (u * (sp * e2 v) + w * 0) ^ 5 / v.t2 ^ 4) := by
    unfold z16 e0 e1 e2; push_cast; ring
  rw [hrew, h04, h13, h2]
  unfold E5raw M5aRaw M5bRaw
  ring

private theorem moment6_eq (v : Param) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0) (u w : ℝ) :
    (∑ k : Count 4, (u * v.he k + w * v.ho k) ^ 6 * (v.g k ^ (v.q - 6) / v.G0)) =
      E6 v * u ^ 6 + M6a v * u ^ 4 * w ^ 2 + M6b v * u ^ 2 * w ^ 4 + O6 v * w ^ 6 := by
  have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
  have hr2 : 0 ≤ v.r2 := div_nonneg hm4.le v.neg_m2_pos.le
  have hsp : Real.sqrt (v.p0 * v.p1) ^ 2 = v.p0 * v.p1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
  have hs1 : Real.sqrt v.p1 ^ 2 = v.p1 := Real.sq_sqrt hp1
  have hrad : v.rad ^ 2 = v.r2 := Real.sq_sqrt hr2
  have heven_cancel (A B : ℝ) :
      (u * A + w * (-B)) ^ 6 + (u * A + w * B) ^ 6 =
        2 * (u ^ 6 * A ^ 6 + 15 * u ^ 4 * w ^ 2 * A ^ 4 * B ^ 2 +
          15 * u ^ 2 * w ^ 4 * A ^ 2 * B ^ 4 + w ^ 6 * B ^ 6) := by
    ring
  simp_rw [g_rpow_q_sub_6]
  rw [Fin.sum_univ_five]
  simp only [Param.he, Param.ho, ways, tVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.choose]
  set sp := Real.sqrt (v.p0 * v.p1)
  set s1 := Real.sqrt v.p1
  have h04 : (u * (sp * e0 v) + w * (s1 * (-4 * v.rad * (1 - v.r2)))) ^ 6 +
      (u * (sp * e0 v) + w * (s1 * (4 * v.rad * (1 - v.r2)))) ^ 6 =
      2 * (e0 v ^ 6 * (v.p0 * v.p1) ^ 3 * u ^ 6 +
        15 * e0 v ^ 4 * o0Sq v * (v.p0 * v.p1) ^ 2 * v.p1 * u ^ 4 * w ^ 2 +
        15 * e0 v ^ 2 * o0Sq v ^ 2 * (v.p0 * v.p1) * v.p1 ^ 2 * u ^ 2 * w ^ 4 +
        o0Sq v ^ 3 * v.p1 ^ 3 * w ^ 6) := by
    have h1 := heven_cancel (sp * e0 v) (s1 * (4 * v.rad * (1 - v.r2)))
    have heq : u * (sp * e0 v) + w * (s1 * (-4 * v.rad * (1 - v.r2))) =
        u * (sp * e0 v) + w * -(s1 * (4 * v.rad * (1 - v.r2))) := by ring
    rw [heq, h1]
    have hB2 : (s1 * (4 * v.rad * (1 - v.r2))) ^ 2 = v.p1 * o0Sq v := by
      unfold o0Sq; rw [mul_pow, hs1]; linear_combination 16 * v.p1 * (1 - v.r2) ^ 2 * hrad
    have hB4 : (s1 * (4 * v.rad * (1 - v.r2))) ^ 4 = v.p1 ^ 2 * o0Sq v ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hB2, mul_pow]
    have hB6 : (s1 * (4 * v.rad * (1 - v.r2))) ^ 6 = v.p1 ^ 3 * o0Sq v ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hB2, mul_pow]
    have hA2 : (sp * e0 v) ^ 2 = (v.p0 * v.p1) * e0 v ^ 2 := by rw [mul_pow, hsp]
    have hA4 : (sp * e0 v) ^ 4 = (v.p0 * v.p1) ^ 2 * e0 v ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2, mul_pow]; ring
    have hA6 : (sp * e0 v) ^ 6 = (v.p0 * v.p1) ^ 3 * e0 v ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hA2, mul_pow]; ring
    rw [hA6, hA4, hA2, hB2, hB4, hB6]; ring
  have h13 : (u * (sp * e1 v) + w * (s1 * (-2 * v.rad * (1 + v.r2)))) ^ 6 +
      (u * (sp * e1 v) + w * (s1 * (2 * v.rad * (1 + v.r2)))) ^ 6 =
      2 * (e1 v ^ 6 * (v.p0 * v.p1) ^ 3 * u ^ 6 +
        15 * e1 v ^ 4 * o1Sq v * (v.p0 * v.p1) ^ 2 * v.p1 * u ^ 4 * w ^ 2 +
        15 * e1 v ^ 2 * o1Sq v ^ 2 * (v.p0 * v.p1) * v.p1 ^ 2 * u ^ 2 * w ^ 4 +
        o1Sq v ^ 3 * v.p1 ^ 3 * w ^ 6) := by
    have h1 := heven_cancel (sp * e1 v) (s1 * (2 * v.rad * (1 + v.r2)))
    have heq : u * (sp * e1 v) + w * (s1 * (-2 * v.rad * (1 + v.r2))) =
        u * (sp * e1 v) + w * -(s1 * (2 * v.rad * (1 + v.r2))) := by ring
    rw [heq, h1]
    have hB2 : (s1 * (2 * v.rad * (1 + v.r2))) ^ 2 = v.p1 * o1Sq v := by
      unfold o1Sq; rw [mul_pow, hs1]; linear_combination 4 * v.p1 * (1 + v.r2) ^ 2 * hrad
    have hB4 : (s1 * (2 * v.rad * (1 + v.r2))) ^ 4 = v.p1 ^ 2 * o1Sq v ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hB2, mul_pow]
    have hB6 : (s1 * (2 * v.rad * (1 + v.r2))) ^ 6 = v.p1 ^ 3 * o1Sq v ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hB2, mul_pow]
    have hA2 : (sp * e1 v) ^ 2 = (v.p0 * v.p1) * e1 v ^ 2 := by rw [mul_pow, hsp]
    have hA4 : (sp * e1 v) ^ 4 = (v.p0 * v.p1) ^ 2 * e1 v ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2, mul_pow]; ring
    have hA6 : (sp * e1 v) ^ 6 = (v.p0 * v.p1) ^ 3 * e1 v ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hA2, mul_pow]; ring
    rw [hA6, hA4, hA2, hB2, hB4, hB6]; ring
  have h2 : (u * (sp * e2 v) + w * 0) ^ 6 = e2 v ^ 6 * (v.p0 * v.p1) ^ 3 * u ^ 6 := by
    rw [mul_zero, add_zero, mul_pow, mul_pow, show sp ^ 6 = (sp ^ 2) ^ 3 by ring, hsp]; ring
  have hrew :
      (u * (sp * (-6 * v.r2 + v.r2 ^ 2)) + w * (s1 * (-4 * v.rad * (1 - v.r2)))) ^ 6 *
        (((1 : ℕ) : ℝ) * (v.Z / 16) ^ 5 / (16 * (1 : ℝ) ^ 5)) +
      (u * (sp * (-v.r2 ^ 2)) + w * (s1 * (-2 * v.rad * (1 + v.r2)))) ^ 6 *
        (((4 : ℕ) : ℝ) * (v.Z / 16) ^ 5 / (16 * v.t1 ^ 5)) +
      (u * (sp * (2 * v.r2 + v.r2 ^ 2)) + w * 0) ^ 6 *
        (((6 : ℕ) : ℝ) * (v.Z / 16) ^ 5 / (16 * v.t2 ^ 5)) +
      (u * (sp * (-v.r2 ^ 2)) + w * (s1 * (2 * v.rad * (1 + v.r2)))) ^ 6 *
        (((4 : ℕ) : ℝ) * (v.Z / 16) ^ 5 / (16 * v.t1 ^ 5)) +
      (u * (sp * (-6 * v.r2 + v.r2 ^ 2)) + w * (s1 * (4 * v.rad * (1 - v.r2)))) ^ 6 *
        (((1 : ℕ) : ℝ) * (v.Z / 16) ^ 5 / (16 * (1 : ℝ) ^ 5)) =
      (z16 v ^ 5 / 16) *
        (((u * (sp * e0 v) + w * (s1 * (-4 * v.rad * (1 - v.r2)))) ^ 6 +
          (u * (sp * e0 v) + w * (s1 * (4 * v.rad * (1 - v.r2)))) ^ 6) +
         4 * ((u * (sp * e1 v) + w * (s1 * (-2 * v.rad * (1 + v.r2)))) ^ 6 +
              (u * (sp * e1 v) + w * (s1 * (2 * v.rad * (1 + v.r2)))) ^ 6) / v.t1 ^ 5 +
         6 * (u * (sp * e2 v) + w * 0) ^ 6 / v.t2 ^ 5) := by
    unfold z16 e0 e1 e2; push_cast; ring
  rw [hrew, h04, h13, h2]
  unfold E6 M6a M6b O6
  ring

/-! ### 3. Quartic SOS reduction to scalar bounds -/

def sParam (v : Param) : ℝ := v.q - 4
def w2Param (v : Param) : ℝ := (v.q - 1) * (sParam v / 2)
def w1Param (v : Param) : ℝ := (v.q - 1) - w2Param v
def c4_0 (v : Param) : ℝ := 1 - (v.q - 1) * O2 v
def c4_1 (v : Param) : ℝ := 1 - (v.q - 1) * E2 v

set_option maxHeartbeats 400000 in
/-- Reduction of `v.kernel3.Bounded v.a v.C` to scalar Bernstein bounds on `b ∈ [11/50, 1/3]`. -/
theorem bounded_of_quartic_sos (v : Param)
    (hb_lo : (11 / 50 : ℝ) ≤ v.b) (hb_hi : v.b ≤ 1 / 3)
    (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0)
    (M2hi M4hi M6hi E3hi E5hi c4_1Lo c0Lo c2Lo B3rHi B1rHi p01Hi : ℝ)
    (hM2 : O2 v ≤ M2hi ∧ E2 v ≤ M2hi)
    (hM4 : O4 v ≤ M4hi ∧ M4e v / 2 ≤ M4hi ∧ E4 v ≤ M4hi)
    (hM6 : O6 v ≤ M6hi ∧ M6b v / 3 ≤ M6hi ∧ M6a v / 3 ≤ M6hi ∧ E6 v ≤ M6hi)
    (hE3 : |E3raw v| ≤ E3hi ∧ |M3raw v| ≤ E3hi)
    (hE5 : |E5raw v| ≤ E5hi ∧ |M5aRaw v / 2| ≤ E5hi ∧ |M5bRaw v| ≤ E5hi)
    (hc4_0 : 0 ≤ c4_0 v)
    (hc4_1 : 0 < c4_1Lo ∧ c4_1Lo ≤ c4_1 v)
    (hc0 : 0 < c0Lo ∧ c0Lo ≤ (v.q - 1) - w1Param v * M4hi - w2Param v * M6hi)
    (hc2 : c2Lo ≤ v.q - w1Param v * (M2hi + M4hi) - 6 * w2Param v * M4hi)
    (hB3r : (2 * w1Param v + 4 * w2Param v) * E3hi ≤ B3rHi)
    (hB1r : 2 * w1Param v * E3hi + 4 * w2Param v * E5hi ≤ B1rHi)
    (hp01 : v.p0 * v.p1 ≤ p01Hi)
    (_hB3r0 : 0 ≤ B3rHi) (_hB1r0 : 0 ≤ B1rHi)
    (hSOS : c0Lo * (p01Hi * B3rHi ^ 2) + c4_1Lo * (p01Hi * B1rHi ^ 2) ≤
      4 * c4_1Lo * c0Lo * c2Lo) :
    v.kernel3.Bounded v.a v.C := by
  have hq4 : 4 ≤ v.q := by
    unfold Param.q
    have : (3 : ℝ) ≤ v.b⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) v.hb0]; linarith
    linarith
  have hq6 : v.q ≤ 6 := by
    unfold Param.q
    have : v.b⁻¹ ≤ 5 := by
      rw [inv_le_comm₀ v.hb0 (by norm_num)]; linarith
    linarith
  have hs0 : 0 ≤ sParam v := by unfold sParam; linarith
  have hs2 : sParam v ≤ 2 := by unfold sParam; linarith
  have hq1_pos : 0 < v.q - 1 := by linarith
  have hw1_nonneg : 0 ≤ w1Param v := by
    unfold w1Param w2Param
    have : w2Param v = (v.q - 1) * (sParam v / 2) := rfl
    nlinarith
  have hw2_nonneg : 0 ≤ w2Param v := by
    unfold w2Param; positivity
  have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
  have hp01_nn : 0 ≤ v.p0 * v.p1 := mul_nonneg hp0 hp1
  refine v.bounded_of_second_deriv (by linarith) hm4 hp0 fun u w x y huw hxy ↦ ?_
  set h : Count 4 → ℝ := fun k ↦ u * v.he k + w * v.ho k
  -- Step 1: apply pointwise Young bound to each summand
  have hterm (k : Count 4) :
      |x * v.g k + y * h k| ^ (v.q - 2) * h k ^ 2 / v.G0 ≤
        (1 - sParam v / 2) *
          (x ^ 2 * (h k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
           2 * x * y * (h k ^ 3 * (v.g k ^ (v.q - 3) / v.G0)) +
           y ^ 2 * (h k ^ 4 * (v.g k ^ (v.q - 4) / v.G0))) +
        (sParam v / 2) *
          (x ^ 4 * (h k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
           4 * x ^ 3 * y * (h k ^ 3 * (v.g k ^ (v.q - 3) / v.G0)) +
           6 * x ^ 2 * y ^ 2 * (h k ^ 4 * (v.g k ^ (v.q - 4) / v.G0)) +
           4 * x * y ^ 3 * (h k ^ 5 * (v.g k ^ (v.q - 5) / v.G0)) +
           y ^ 4 * (h k ^ 6 * (v.g k ^ (v.q - 6) / v.G0))) := by
    have hgk : 0 < v.g k := v.g_pos k
    set t : ℝ := |x + y * (h k / v.g k)|
    have ht0 : 0 ≤ t := abs_nonneg _
    have hfac : |x * v.g k + y * h k| ^ (v.q - 2) = v.g k ^ (v.q - 2) * t ^ (2 + sParam v) := by
      have h1 : x * v.g k + y * h k = v.g k * (x + y * (h k / v.g k)) := by
        field_simp [hgk.ne']
      rw [h1, abs_mul, abs_of_pos hgk, mul_rpow hgk.le ht0,
        show v.q - 2 = 2 + sParam v by unfold sParam; ring]
    have hyoung := rpow_two_add_le_quartic hs0 hs2 ht0
    have htsq : t ^ 2 = (x + y * (h k / v.g k)) ^ 2 := sq_abs _
    have ht4 : t ^ 4 = (x + y * (h k / v.g k)) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, htsq, ← pow_mul]
    rw [htsq, ht4] at hyoung
    have hcoef : 0 ≤ v.g k ^ (v.q - 2) * h k ^ 2 / v.G0 := by
      have := rpow_pos_of_pos hgk (v.q - 2)
      have := v.G0_pos
      positivity
    have hmul := mul_le_mul_of_nonneg_left hyoung hcoef
    rw [hfac]
    have hq3 : v.g k ^ (v.q - 2) / v.g k = v.g k ^ (v.q - 3) := by
      rw [show v.q - 2 = (v.q - 3) + 1 by ring, rpow_add hgk, rpow_one]
      field_simp [hgk.ne']
    have hq4' : v.g k ^ (v.q - 2) / v.g k ^ 2 = v.g k ^ (v.q - 4) := by
      rw [← rpow_natCast (v.g k) 2, ← rpow_sub hgk]; congr 1; push_cast; ring
    have hq5 : v.g k ^ (v.q - 2) / v.g k ^ 3 = v.g k ^ (v.q - 5) := by
      rw [← rpow_natCast (v.g k) 3, ← rpow_sub hgk]; congr 1; push_cast; ring
    have hq6' : v.g k ^ (v.q - 2) / v.g k ^ 4 = v.g k ^ (v.q - 6) := by
      rw [← rpow_natCast (v.g k) 4, ← rpow_sub hgk]; congr 1; push_cast; ring
    have hlhs_eq : v.g k ^ (v.q - 2) * t ^ (2 + sParam v) * h k ^ 2 / v.G0 =
        v.g k ^ (v.q - 2) * h k ^ 2 / v.G0 * t ^ (2 + sParam v) := by ring
    rw [hlhs_eq]
    refine hmul.trans_eq ?_
    have hrhs_eq :
        v.g k ^ (v.q - 2) * h k ^ 2 / v.G0 *
          ((1 - sParam v / 2) * (x + y * (h k / v.g k)) ^ 2 +
           (sParam v / 2) * (x + y * (h k / v.g k)) ^ 4) =
        (1 - sParam v / 2) *
          (x ^ 2 * (h k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
           2 * x * y * (h k ^ 3 * ((v.g k ^ (v.q - 2) / v.g k) / v.G0)) +
           y ^ 2 * (h k ^ 4 * ((v.g k ^ (v.q - 2) / v.g k ^ 2) / v.G0))) +
        (sParam v / 2) *
          (x ^ 4 * (h k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
           4 * x ^ 3 * y * (h k ^ 3 * ((v.g k ^ (v.q - 2) / v.g k) / v.G0)) +
           6 * x ^ 2 * y ^ 2 * (h k ^ 4 * ((v.g k ^ (v.q - 2) / v.g k ^ 2) / v.G0)) +
           4 * x * y ^ 3 * (h k ^ 5 * ((v.g k ^ (v.q - 2) / v.g k ^ 3) / v.G0)) +
           y ^ 4 * (h k ^ 6 * ((v.g k ^ (v.q - 2) / v.g k ^ 4) / v.G0))) := by
      field_simp [hgk.ne', v.G0_pos.ne']
      ring
    rw [hrhs_eq, hq3, hq4', hq5, hq6']
  -- Step 2: sum over k and substitute exact moments
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  rw [← Finset.sum_div] at hsum
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [moment2_eq v hm4 hp0 u w, moment3_eq v hm4 hp0 u w, moment4_eq v hm4 hp0 u w,
    moment5_eq v hm4 hp0 u w, moment6_eq v hm4 hp0 u w] at hsum
  -- Step 3: multiply by (v.q - 1) and apply quartic SOS
  have hG0 : 0 < v.G0 := v.G0_pos
  have hcomm : (∑ k : Count 4, (u * v.he k + w * v.ho k) ^ 2 *
      |x * v.g k + y * (u * v.he k + w * v.ho k)| ^ (v.q - 2)) =
      ∑ k : Count 4, |x * v.g k + y * (u * v.he k + w * v.ho k)| ^ (v.q - 2) *
        (u * v.he k + w * v.ho k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcomm, mul_comm v.G0, ← div_le_iff₀ hG0, mul_div_assoc]
  have hmul_q := mul_le_mul_of_nonneg_left hsum hq1_pos.le
  refine hmul_q.trans ?_
  set M2 := E2 v * u ^ 2 + O2 v * w ^ 2
  set M3r := E3raw v * u ^ 2 + M3raw v * w ^ 2
  set M4 := E4 v * u ^ 4 + M4e v * u ^ 2 * w ^ 2 + O4 v * w ^ 4
  set M5r := E5raw v * u ^ 4 + M5aRaw v * u ^ 2 * w ^ 2 + M5bRaw v * w ^ 4
  set M6 := E6 v * u ^ 6 + M6a v * u ^ 4 * w ^ 2 + M6b v * u ^ 2 * w ^ 4 + O6 v * w ^ 6
  set sp := Real.sqrt (v.p0 * v.p1)
  have hsp2 : sp ^ 2 = v.p0 * v.p1 := Real.sq_sqrt hp01_nn
  -- Bernstein bounds on M2, M4, M6, |M3r|, |M5r|
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hw2' : 0 ≤ w ^ 2 := sq_nonneg w
  have hM2_le : M2 ≤ M2hi := by
    have h1 : M2hi = M2hi * u ^ 2 + M2hi * w ^ 2 := by linear_combination -M2hi * huw
    have hE : E2 v * u ^ 2 ≤ M2hi * u ^ 2 := mul_le_mul_of_nonneg_right hM2.2 hu2
    have hO : O2 v * w ^ 2 ≤ M2hi * w ^ 2 := mul_le_mul_of_nonneg_right hM2.1 hw2'
    linarith [h1, hE, hO]
  have hM4_le : M4 ≤ M4hi := by
    have h1 : (u ^ 2 + w ^ 2) ^ 2 = 1 := by rw [huw, one_pow]
    have h2 : M4hi = M4hi * u ^ 4 + 2 * M4hi * (u ^ 2 * w ^ 2) + M4hi * w ^ 4 := by
      linear_combination -M4hi * h1
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hw4 : 0 ≤ w ^ 4 := by positivity
    have t1 : E4 v * u ^ 4 ≤ M4hi * u ^ 4 := mul_le_mul_of_nonneg_right hM4.2.2 hu4
    have t2 : M4e v * (u ^ 2 * w ^ 2) ≤ (2 * M4hi) * (u ^ 2 * w ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hM4.2.1]) (mul_nonneg hu2 hw2')
    have t3 : O4 v * w ^ 4 ≤ M4hi * w ^ 4 := mul_le_mul_of_nonneg_right hM4.1 hw4
    simp only [M4]; linarith [h2, t1, t2, t3]
  have hM6_le : M6 ≤ M6hi := by
    have h1 : (u ^ 2 + w ^ 2) ^ 3 = 1 := by rw [huw, one_pow]
    have h2 : M6hi = M6hi * u ^ 6 + 3 * M6hi * (u ^ 4 * w ^ 2) +
        3 * M6hi * (u ^ 2 * w ^ 4) + M6hi * w ^ 6 := by
      linear_combination -M6hi * h1
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hw4 : 0 ≤ w ^ 4 := by positivity
    have hu6 : 0 ≤ u ^ 6 := by positivity
    have hw6 : 0 ≤ w ^ 6 := by positivity
    have t1 : E6 v * u ^ 6 ≤ M6hi * u ^ 6 := mul_le_mul_of_nonneg_right hM6.2.2.2 hu6
    have t2 : M6a v * (u ^ 4 * w ^ 2) ≤ (3 * M6hi) * (u ^ 4 * w ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hM6.2.2.1]) (mul_nonneg hu4 hw2')
    have t3 : M6b v * (u ^ 2 * w ^ 4) ≤ (3 * M6hi) * (u ^ 2 * w ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith [hM6.2.1]) (mul_nonneg hu2 hw4)
    have t4 : O6 v * w ^ 6 ≤ M6hi * w ^ 6 := mul_le_mul_of_nonneg_right hM6.1 hw6
    simp only [M6]; linarith [h2, t1, t2, t3, t4]
  have hM3r_le : |M3r| ≤ E3hi := by
    have h1 : |M3r| ≤ |E3raw v| * u ^ 2 + |M3raw v| * w ^ 2 := by
      calc |E3raw v * u ^ 2 + M3raw v * w ^ 2|
          ≤ |E3raw v * u ^ 2| + |M3raw v * w ^ 2| := abs_add_le _ _
        _ = |E3raw v| * u ^ 2 + |M3raw v| * w ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu2, abs_of_nonneg hw2']
    have h2 : E3hi = E3hi * u ^ 2 + E3hi * w ^ 2 := by linear_combination -E3hi * huw
    nlinarith only [h1, h2, hE3.1, hE3.2, hu2, hw2']
  have hM5r_le : |M5r| ≤ E5hi := by
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hw4 : 0 ≤ w ^ 4 := by positivity
    have h1 : |M5r| ≤ |E5raw v| * u ^ 4 + |M5aRaw v| * (u ^ 2 * w ^ 2) + |M5bRaw v| * w ^ 4 := by
      calc |E5raw v * u ^ 4 + M5aRaw v * u ^ 2 * w ^ 2 + M5bRaw v * w ^ 4|
          ≤ |E5raw v * u ^ 4 + M5aRaw v * u ^ 2 * w ^ 2| + |M5bRaw v * w ^ 4| := abs_add_le _ _
        _ ≤ |E5raw v * u ^ 4| + |M5aRaw v * u ^ 2 * w ^ 2| + |M5bRaw v * w ^ 4| := by
            gcongr; exact abs_add_le _ _
        _ = |E5raw v| * u ^ 4 + |M5aRaw v| * (u ^ 2 * w ^ 2) + |M5bRaw v| * w ^ 4 := by
            simp only [abs_mul, abs_of_nonneg hu4, abs_of_nonneg hu2, abs_of_nonneg hw2',
              abs_of_nonneg hw4]
            ring
    have h5a : |M5aRaw v| ≤ 2 * E5hi := by
      have := hE5.2.1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith
    have hsq : (u ^ 2 + w ^ 2) ^ 2 = 1 := by rw [huw, one_pow]
    have h2 : E5hi = E5hi * u ^ 4 + 2 * E5hi * (u ^ 2 * w ^ 2) + E5hi * w ^ 4 := by linear_combination -E5hi * hsq
    nlinarith only [h1, h2, hE5.1, h5a, hE5.2.2, hu4, hw4, mul_nonneg hu2 hw2']
  -- Bounds on B3 = sp * (2*w1 + 4*w2) * M3r and B1 = sp * (2*w1*M3r + 4*w2*M5r)
  set B3 := sp * ((2 * w1Param v + 4 * w2Param v) * M3r)
  set B1 := sp * (2 * w1Param v * M3r + 4 * w2Param v * M5r)
  have hB3sq : B3 ^ 2 ≤ p01Hi * B3rHi ^ 2 := by
    have habs : |(2 * w1Param v + 4 * w2Param v) * M3r| ≤ B3rHi := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul_of_nonneg_left hM3r_le (by linarith)).trans hB3r
    have hsq : ((2 * w1Param v + 4 * w2Param v) * M3r) ^ 2 ≤ B3rHi ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hB3_eq : B3 ^ 2 = (v.p0 * v.p1) * ((2 * w1Param v + 4 * w2Param v) * M3r) ^ 2 := by
      simp only [B3]; rw [mul_pow, hsp2]
    rw [hB3_eq]
    exact mul_le_mul hp01 hsq (sq_nonneg _) (by linarith)
  have hB1sq : B1 ^ 2 ≤ p01Hi * B1rHi ^ 2 := by
    have habs : |2 * w1Param v * M3r + 4 * w2Param v * M5r| ≤ B1rHi := by
      calc |2 * w1Param v * M3r + 4 * w2Param v * M5r|
          ≤ |2 * w1Param v * M3r| + |4 * w2Param v * M5r| := abs_add_le _ _
        _ = 2 * w1Param v * |M3r| + 4 * w2Param v * |M5r| := by
            have h2w1 : 0 ≤ 2 * w1Param v := by linarith
            have h4w2 : 0 ≤ 4 * w2Param v := by linarith
            rw [abs_mul (2 * w1Param v), abs_mul (4 * w2Param v),
              abs_of_nonneg h2w1, abs_of_nonneg h4w2]
        _ ≤ 2 * w1Param v * E3hi + 4 * w2Param v * E5hi := by
            gcongr
        _ ≤ B1rHi := hB1r
    have hsq : (2 * w1Param v * M3r + 4 * w2Param v * M5r) ^ 2 ≤ B1rHi ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hB1_eq : B1 ^ 2 = (v.p0 * v.p1) * (2 * w1Param v * M3r + 4 * w2Param v * M5r) ^ 2 := by
      simp only [B1]; rw [mul_pow, hsp2]
    rw [hB1_eq]
    exact mul_le_mul hp01 hsq (sq_nonneg _) (by linarith)
  -- Coefficients of the difference quartic
  set c2 := v.q - w1Param v * (M2 + M4) - 6 * w2Param v * M4
  set c0 := (v.q - 1) - w1Param v * M4 - w2Param v * M6
  have hc2_ge : c2Lo ≤ c2 := by
    have : w1Param v * (M2 + M4) + 6 * w2Param v * M4 ≤
        w1Param v * (M2hi + M4hi) + 6 * w2Param v * M4hi := by
      nlinarith only [hw1_nonneg, hw2_nonneg, hM2_le, hM4_le]
    linarith [hc2]
  have hc0_ge : c0Lo ≤ c0 := by
    have : w1Param v * M4 + w2Param v * M6 ≤ w1Param v * M4hi + w2Param v * M6hi := by
      nlinarith only [hw1_nonneg, hw2_nonneg, hM4_le, hM6_le]
    linarith [hc0.2]
  -- Core quartic SOS identity!
  have hdiff :
      (x ^ 2 + (v.q - 1) * y ^ 2) -
        (v.q - 1) *
          ((1 - sParam v / 2) * (x ^ 2 * M2 + 2 * x * y * (u * sp * M3r) + y ^ 2 * M4) +
           (sParam v / 2) * (x ^ 4 * M2 + 4 * x ^ 3 * y * (u * sp * M3r) +
             6 * x ^ 2 * y ^ 2 * M4 + 4 * x * y ^ 3 * (u * sp * M5r) + y ^ 4 * M6)) =
      (w ^ 2 * c4_0 v + u ^ 2 * (c4_1 v - c4_1Lo)) * x ^ 4 +
      (c0 - c0Lo) * y ^ 4 +
      c4_1Lo * (u * x ^ 2 - B3 / (2 * c4_1Lo) * (x * y)) ^ 2 +
      c0Lo * (y ^ 2 - u * B1 / (2 * c0Lo) * (x * y)) ^ 2 +
      (c2 - B3 ^ 2 / (4 * c4_1Lo) - u ^ 2 * B1 ^ 2 / (4 * c0Lo)) * (x ^ 2 * y ^ 2) := by
    have hc41ne : c4_1Lo ≠ 0 := hc4_1.1.ne'
    have hc0ne : c0Lo ≠ 0 := hc0.1.ne'
    have hxy_rhs : x ^ 2 + (v.q - 1) * y ^ 2 = (x ^ 2 + (v.q - 1) * y ^ 2) * (x ^ 2 + y ^ 2) := by
      rw [hxy, mul_one]
    have hxy_w1 : (x ^ 2 * M2 + 2 * x * y * (u * sp * M3r) + y ^ 2 * M4) =
        (x ^ 2 * M2 + 2 * x * y * (u * sp * M3r) + y ^ 2 * M4) * (x ^ 2 + y ^ 2) := by
      rw [hxy, mul_one]
    have hw1_eq : (v.q - 1) * (1 - sParam v / 2) = w1Param v := by
      unfold w1Param w2Param; ring
    have hw2_eq : (v.q - 1) * (sParam v / 2) = w2Param v := rfl
    have h1_eq : 1 - (v.q - 1) * M2 = w ^ 2 * c4_0 v + u ^ 2 * c4_1 v := by
      unfold c4_0 c4_1; simp only [M2]; linear_combination -huw
    rw [hxy_rhs]
    have hrew1 :
        (v.q - 1) * ((1 - sParam v / 2) * (x ^ 2 * M2 + 2 * x * y * (u * sp * M3r) + y ^ 2 * M4) +
          (sParam v / 2) * (x ^ 4 * M2 + 4 * x ^ 3 * y * (u * sp * M3r) +
            6 * x ^ 2 * y ^ 2 * M4 + 4 * x * y ^ 3 * (u * sp * M5r) + y ^ 4 * M6)) =
        w1Param v * ((x ^ 2 * M2 + 2 * x * y * (u * sp * M3r) + y ^ 2 * M4) * (x ^ 2 + y ^ 2)) +
        w2Param v * (x ^ 4 * M2 + 4 * x ^ 3 * y * (u * sp * M3r) +
            6 * x ^ 2 * y ^ 2 * M4 + 4 * x * y ^ 3 * (u * sp * M5r) + y ^ 4 * M6) := by
      rw [← hxy_w1]
      linear_combination
        (x ^ 2 * M2 + 2 * x * y * (u * sp * M3r) + y ^ 2 * M4) * hw1_eq +
        (x ^ 4 * M2 + 4 * x ^ 3 * y * (u * sp * M3r) + 6 * x ^ 2 * y ^ 2 * M4 +
          4 * x * y ^ 3 * (u * sp * M5r) + y ^ 4 * M6) * hw2_eq
    rw [hrew1]
    have hsum_w : w1Param v + w2Param v = v.q - 1 := by unfold w1Param; ring
    field_simp [hc41ne, hc0ne]
    simp only [B3, B1, c2, c0]
    linear_combination
      16 * c4_1Lo * c0Lo * x ^ 4 * h1_eq - 16 * c4_1Lo * c0Lo * M2 * x ^ 4 * hsum_w
  have hu2_le1 : u ^ 2 ≤ 1 := by linarith [huw, hw2']
  have hmid_nn : 0 ≤ c2 - B3 ^ 2 / (4 * c4_1Lo) - u ^ 2 * B1 ^ 2 / (4 * c0Lo) := by
    have hden : 0 < 4 * c4_1Lo * c0Lo := by positivity [hc4_1.1, hc0.1]
    have h1 : B3 ^ 2 / (4 * c4_1Lo) + u ^ 2 * B1 ^ 2 / (4 * c0Lo) ≤
        (p01Hi * B3rHi ^ 2) / (4 * c4_1Lo) + (p01Hi * B1rHi ^ 2) / (4 * c0Lo) := by
      have hterm1 : B3 ^ 2 / (4 * c4_1Lo) ≤ (p01Hi * B3rHi ^ 2) / (4 * c4_1Lo) :=
        div_le_div_of_nonneg_right hB3sq (by positivity [hc4_1.1])
      have hterm2 : u ^ 2 * B1 ^ 2 / (4 * c0Lo) ≤ (p01Hi * B1rHi ^ 2) / (4 * c0Lo) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity [hc0.1])
        calc u ^ 2 * B1 ^ 2 ≤ 1 * B1 ^ 2 := mul_le_mul_of_nonneg_right hu2_le1 (sq_nonneg _)
          _ = B1 ^ 2 := one_mul _
          _ ≤ p01Hi * B1rHi ^ 2 := hB1sq
      linarith
    have h2 : (p01Hi * B3rHi ^ 2) / (4 * c4_1Lo) + (p01Hi * B1rHi ^ 2) / (4 * c0Lo) ≤ c2Lo := by
      have hc41ne : c4_1Lo ≠ 0 := hc4_1.1.ne'
      have hc0ne : c0Lo ≠ 0 := hc0.1.ne'
      rw [show (p01Hi * B3rHi ^ 2) / (4 * c4_1Lo) + (p01Hi * B1rHi ^ 2) / (4 * c0Lo) =
          (c0Lo * (p01Hi * B3rHi ^ 2) + c4_1Lo * (p01Hi * B1rHi ^ 2)) / (4 * c4_1Lo * c0Lo) by
          field_simp [hc41ne, hc0ne]]
      rw [div_le_iff₀ hden]
      linarith [hSOS]
    linarith [hc2_ge]
  have hdiff_nn : 0 ≤ (x ^ 2 + (v.q - 1) * y ^ 2) -
      (v.q - 1) *
        ((1 - sParam v / 2) * (x ^ 2 * M2 + 2 * x * y * (u * sp * M3r) + y ^ 2 * M4) +
         (sParam v / 2) * (x ^ 4 * M2 + 4 * x ^ 3 * y * (u * sp * M3r) +
           6 * x ^ 2 * y ^ 2 * M4 + 4 * x * y ^ 3 * (u * sp * M5r) + y ^ 4 * M6)) := by
    rw [hdiff]
    have t1 : 0 ≤ (w ^ 2 * c4_0 v + u ^ 2 * (c4_1 v - c4_1Lo)) * x ^ 4 := by
      have : 0 ≤ w ^ 2 * c4_0 v + u ^ 2 * (c4_1 v - c4_1Lo) :=
        add_nonneg (mul_nonneg hw2' hc4_0) (mul_nonneg hu2 (sub_nonneg.mpr hc4_1.2))
      positivity
    have t2 : 0 ≤ (c0 - c0Lo) * y ^ 4 := mul_nonneg (by linarith [hc0_ge]) (by positivity)
    have t3 : 0 ≤ c4_1Lo * (u * x ^ 2 - B3 / (2 * c4_1Lo) * (x * y)) ^ 2 :=
      mul_nonneg hc4_1.1.le (sq_nonneg _)
    have t4 : 0 ≤ c0Lo * (y ^ 2 - u * B1 / (2 * c0Lo) * (x * y)) ^ 2 :=
      mul_nonneg hc0.1.le (sq_nonneg _)
    have t5 : 0 ≤ (c2 - B3 ^ 2 / (4 * c4_1Lo) - u ^ 2 * B1 ^ 2 / (4 * c0Lo)) * (x ^ 2 * y ^ 2) :=
      mul_nonneg hmid_nn (by positivity)
    linarith
  linarith

end

/-! ### 4. Kernel-checked fixed-point affine arithmetic certificate for `b ∈ [11/50, 1/3]` -/

def gridD : ℤ := 300
def a4Step : ℤ := 1004631674
def b4Step : ℤ := 1004631675
def a6Step : ℤ := 1005990402
def b6Step : ℤ := 1005990403
def ln4Lo : ℤ := 1386294360
def ln6Lo : ℤ := 1791759468

def absHi (a : IAff) : ℤ := max a.hi a.neg.hi

structure StepRes where
  bA : IAff
  t1A : IAff
  t2A : IAff
  ZA : IAff
  numM4A : IAff
  nm2NumA : IAff
  denP1A : IAff
  p0A : IAff
  p01A : IAff
  c4_0A : IAff
  c4_1A : IAff
  c0Num : ℤ
  c2Num : ℤ
  B3rNum : ℤ
  B1rNum : ℤ

def computeStep (k : ℕ) : StepRes :=
  let bA : IAff := ⟨((k : ℤ) * iaffScale) / gridD, iaffScale / gridD, 2⟩
  let t1A := IAff.rpowStep a4Step b4Step ln4Lo gridD k
  let t2A := IAff.rpowStep a6Step b6Step ln6Lo gridD k
  let one := IAff.const 1
  let ZA := ((IAff.const 2).add (t1A.scale 8 1)).add (t2A.scale 6 1)
  let numM4A := ((IAff.const 2).add (t2A.scale 6 1)).sub (t1A.scale 8 1)
  let nm2NumA := (t2A.sub one).scale 2 1
  let r2A := numM4A.div nm2NumA
  let denP1A := numM4A.mul ZA
  let p1A := nm2NumA.sq.div denP1A
  let p0A := one.sub p1A
  let invBA := bA.inv
  let qA := one.add invBA
  let sA := invBA.sub (IAff.const 3)
  let w2A := (invBA.mul sA).scale 1 2
  let w1A := invBA.sub w2A
  let r2SqA := r2A.sq
  let e0A := r2SqA.sub (r2A.scale 6 1)
  let e1A := r2SqA.neg
  let e2A := (r2A.scale 2 1).add r2SqA
  let o0SqA := (r2A.mul (one.sub r2A).sq).scale 16 1
  let o1SqA := (r2A.mul (one.add r2A).sq).scale 4 1
  let invT1A := t1A.inv
  let invT2A := t2A.inv
  let invT1_2 := invT1A.sq
  let invT2_2 := invT2A.sq
  let invT1_3 := invT1_2.mul invT1A
  let invT2_3 := invT2_2.mul invT2A
  let invT1_4 := invT1_2.sq
  let invT2_4 := invT2_2.sq
  let invT1_5 := invT1_4.mul invT1A
  let invT2_5 := invT2_4.mul invT2A
  let p01A := p0A.mul p1A
  let p01SqA := p01A.sq
  let p01CuA := p01SqA.mul p01A
  let p1SqA := p1A.sq
  let p1CuA := p1SqA.mul p1A
  let z16A := ZA.scale 1 16
  let z16_2 := z16A.sq
  let z16_3 := z16_2.mul z16A
  let z16_4 := z16_2.sq
  let z16_5 := z16_4.mul z16A
  let f2 := z16A.scale 1 16
  let f3 := z16_2.scale 1 16
  let f4 := z16_3.scale 1 16
  let f5 := z16_4.scale 1 16
  let f6 := z16_5.scale 1 16
  let e0_2 := e0A.sq; let e1_2 := e1A.sq; let e2_2 := e2A.sq
  let e0_3 := e0_2.mul e0A; let e1_3 := e1_2.mul e1A; let e2_3 := e2_2.mul e2A
  let e0_4 := e0_2.sq; let e1_4 := e1_2.sq; let e2_4 := e2_2.sq
  let e0_5 := e0_4.mul e0A; let e1_5 := e1_4.mul e1A; let e2_5 := e2_4.mul e2A
  let e0_6 := e0_3.sq; let e1_6 := e1_3.sq; let e2_6 := e2_3.sq
  let o0_2 := o0SqA.sq; let o1_2 := o1SqA.sq
  let o0_3 := o0_2.mul o0SqA; let o1_3 := o1_2.mul o1SqA
  let E2A := (p01A.mul f2).mul
    (((e0_2.scale 2 1).add ((e1_2.mul invT1A).scale 8 1)).add ((e2_2.mul invT2A).scale 6 1))
  let O2A := (p1A.mul f2).mul
    ((o0SqA.scale 2 1).add ((o1SqA.mul invT1A).scale 8 1))
  let E3rA := (p01A.mul f3).mul
    (((e0_3.scale 2 1).add ((e1_3.mul invT1_2).scale 8 1)).add ((e2_3.mul invT2_2).scale 6 1))
  let M3rA := ((p1A.scale 3 1).mul f3).mul
    (((e0A.mul o0SqA).scale 2 1).add (((e1A.mul o1SqA).mul invT1_2).scale 8 1))
  let E4A := (p01SqA.mul f4).mul
    (((e0_4.scale 2 1).add ((e1_4.mul invT1_3).scale 8 1)).add ((e2_4.mul invT2_3).scale 6 1))
  let M4eA := (((p0A.scale 6 1).mul p1SqA).mul f4).mul
    (((e0_2.mul o0SqA).scale 2 1).add (((e1_2.mul o1SqA).mul invT1_3).scale 8 1))
  let O4A := (p1SqA.mul f4).mul
    ((o0_2.scale 2 1).add ((o1_2.mul invT1_3).scale 8 1))
  let E5rA := (p01SqA.mul f5).mul
    (((e0_5.scale 2 1).add ((e1_5.mul invT1_4).scale 8 1)).add ((e2_5.mul invT2_4).scale 6 1))
  let M5aA := (((p0A.scale 10 1).mul p1SqA).mul f5).mul
    (((e0_3.mul o0SqA).scale 2 1).add (((e1_3.mul o1SqA).mul invT1_4).scale 8 1))
  let M5bA := ((p1SqA.scale 5 1).mul f5).mul
    (((e0A.mul o0_2).scale 2 1).add (((e1A.mul o1_2).mul invT1_4).scale 8 1))
  let E6A := (p01CuA.mul f6).mul
    (((e0_6.scale 2 1).add ((e1_6.mul invT1_5).scale 8 1)).add ((e2_6.mul invT2_5).scale 6 1))
  let M6aA := (((p01SqA.scale 15 1).mul p1A).mul f6).mul
    (((e0_4.mul o0SqA).scale 2 1).add (((e1_4.mul o1SqA).mul invT1_5).scale 8 1))
  let M6bA := (((p01A.scale 15 1).mul p1SqA).mul f6).mul
    (((e0_2.mul o0_2).scale 2 1).add (((e1_2.mul o1_2).mul invT1_5).scale 8 1))
  let O6A := (p1CuA.mul f6).mul
    ((o0_3.scale 2 1).add ((o1_3.mul invT1_5).scale 8 1))
  let c4_0A := one.sub (invBA.mul O2A)
  let c4_1A := one.sub (invBA.mul E2A)
  let M2hi := max O2A.hi E2A.hi
  let M4hi := max (max O4A.hi (M4eA.scale 1 2).hi) E4A.hi
  let M6hi := max (max O6A.hi (M6bA.scale 1 3).hi) (max (M6aA.scale 1 3).hi E6A.hi)
  let E3hi := max (absHi E3rA) (absHi M3rA)
  let E5hi := max (max (absHi E5rA) (absHi (M5aA.scale 1 2))) (absHi M5bA)
  let w1hi := w1A.hi
  let w2hi := w2A.hi
  let S := iaffScale
  let c0Num := invBA.lo * S - (w1hi * M4hi + w2hi * M6hi)
  let c2Num := qA.lo * S - (w1hi * (M2hi + M4hi) + 6 * w2hi * M4hi)
  let B3rNum := (2 * w1hi + 4 * w2hi) * E3hi
  let B1rNum := 2 * w1hi * E3hi + 4 * w2hi * E5hi
  { bA, t1A, t2A, ZA, numM4A, nm2NumA, denP1A, p0A, p01A, c4_0A, c4_1A,
    c0Num, c2Num, B3rNum, B1rNum }

def checkStep (k : ℕ) : Bool :=
  let s := computeStep k
  let S := iaffScale
  let c4_1Lo := s.c4_1A.lo
  let p01Hi := s.p01A.hi
  decide (0 < s.bA.lo) &&
  decide (0 < s.t1A.lo) &&
  decide (0 < s.t2A.lo) &&
  decide (0 < s.ZA.lo) &&
  decide (0 < s.numM4A.lo) &&
  decide (0 < s.nm2NumA.lo) &&
  decide (0 < s.denP1A.lo) &&
  decide (0 < s.p0A.lo) &&
  decide (0 < s.c4_0A.lo) &&
  decide (0 < c4_1Lo) &&
  decide (0 < s.c0Num) &&
  decide (0 ≤ s.B3rNum) &&
  decide (0 ≤ s.B1rNum) &&
  decide (s.c0Num * (p01Hi * (s.B3rNum * s.B3rNum)) +
          c4_1Lo * S * (p01Hi * (s.B1rNum * s.B1rNum)) ≤
          4 * c4_1Lo * s.c0Num * s.c2Num * S * S)

def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => checkStep start && checkRange (start + 1) count

theorem checkRange_sound {start count k : ℕ} (h : checkRange start count = true)
    (hlo : start ≤ k) (hhi : k < start + count) : checkStep k = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hk : k = start
    · subst hk; exact h.1
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 8000 in
private theorem regime2a_cert_66 : checkRange 66 9 = true := by decide
set_option maxRecDepth 8000 in
private theorem regime2a_cert_75 : checkRange 75 9 = true := by decide
set_option maxRecDepth 8000 in
private theorem regime2a_cert_84 : checkRange 84 8 = true := by decide
set_option maxRecDepth 8000 in
private theorem regime2a_cert_92 : checkRange 92 8 = true := by decide

/-- Kernel-checked certificate covering all 34 steps `k ∈ [66, 99]` (`b ∈ [11/50, 1/3]`). -/
theorem regime2a_cert {k : ℕ} (hlo : 66 ≤ k) (hhi : k < 100) : checkStep k = true := by
  by_cases h1 : k < 75
  · exact checkRange_sound regime2a_cert_66 hlo h1
  · by_cases h2 : k < 84
    · exact checkRange_sound regime2a_cert_75 (by omega) h2
    · by_cases h3 : k < 92
      · exact checkRange_sound regime2a_cert_84 (by omega) h3
      · exact checkRange_sound regime2a_cert_92 (by omega) hhi

set_option exponentiation.threshold 512 in
private theorem a4_pow_le : a4Step.toNat ^ 300 ≤ 4 * iaffScale.toNat ^ 300 := by decide
set_option exponentiation.threshold 512 in
private theorem b4_pow_ge : 4 * iaffScale.toNat ^ 300 ≤ b4Step.toNat ^ 300 := by decide
set_option exponentiation.threshold 512 in
private theorem a6_pow_le : a6Step.toNat ^ 300 ≤ 6 * iaffScale.toNat ^ 300 := by decide
set_option exponentiation.threshold 512 in
private theorem b6_pow_ge : 6 * iaffScale.toNat ^ 300 ≤ b6Step.toNat ^ 300 := by decide

private theorem rpow_bound_of_nat_pow {base : ℝ} {n : ℕ} (hb : 0 ≤ base) {num : ℤ}
    (hnum : 0 ≤ num) (hpow : (num.toNat) ^ 300 ≤ n * (iaffScale.toNat) ^ 300)
    (hbn : (n : ℝ) = base) :
    (num : ℝ) / (iaffScale : ℝ) ≤ base ^ (1 / (gridD : ℝ)) := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := by unfold iaffScale; norm_num
  have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hle : ((num : ℝ) / (iaffScale : ℝ)) ^ (300 : ℕ) ≤ base := by
    rw [div_pow, div_le_iff₀ (pow_pos hS 300), ← hbn]
    have hcast : ((num.toNat : ℝ)) ^ 300 ≤ (n : ℝ) * ((iaffScale.toNat : ℝ)) ^ 300 := by
      exact_mod_cast hpow
    have h1 : (num.toNat : ℝ) = (num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    have h2 : (iaffScale.toNat : ℝ) = (iaffScale : ℝ) := by unfold iaffScale; norm_num
    rw [h1, h2] at hcast
    linarith
  have h300 : ((base ^ (1 / (gridD : ℝ))) : ℝ) ^ (300 : ℕ) = base := by
    rw [← rpow_natCast, ← rpow_mul hb]
    have : 1 / (gridD : ℝ) * (300 : ℕ) = 1 := by unfold gridD; norm_num
    rw [this, rpow_one]
  exact le_of_pow_le_pow_left₀ (by norm_num : 300 ≠ 0) (rpow_nonneg hb _) (by rw [h300]; exact hle)

private theorem rpow_bound_ge_of_nat_pow {base : ℝ} {n : ℕ} (hb : 0 ≤ base) {num : ℤ}
    (hnum : 0 ≤ num) (hpow : n * (iaffScale.toNat) ^ 300 ≤ (num.toNat) ^ 300)
    (hbn : (n : ℝ) = base) :
    base ^ (1 / (gridD : ℝ)) ≤ (num : ℝ) / (iaffScale : ℝ) := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := by unfold iaffScale; norm_num
  have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hle : base ≤ ((num : ℝ) / (iaffScale : ℝ)) ^ (300 : ℕ) := by
    rw [div_pow, le_div_iff₀ (pow_pos hS 300), ← hbn]
    have hcast : (n : ℝ) * ((iaffScale.toNat : ℝ)) ^ 300 ≤ ((num.toNat : ℝ)) ^ 300 := by
      exact_mod_cast hpow
    have h1 : (num.toNat : ℝ) = (num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    have h2 : (iaffScale.toNat : ℝ) = (iaffScale : ℝ) := by unfold iaffScale; norm_num
    rw [h1, h2] at hcast
    linarith
  have h300 : ((base ^ (1 / (gridD : ℝ))) : ℝ) ^ (300 : ℕ) = base := by
    rw [← rpow_natCast, ← rpow_mul hb]
    have : 1 / (gridD : ℝ) * (300 : ℕ) = 1 := by unfold gridD; norm_num
    rw [this, rpow_one]
  exact le_of_pow_le_pow_left₀ (by norm_num : 300 ≠ 0) (div_nonneg hnumR hS.le)
    (by rw [h300]; exact hle)

private theorem ln4_bound : (ln4Lo : ℝ) / (iaffScale : ℝ) ≤ Real.log 4 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [h4]
  have h2 := Real.log_two_gt_d9
  unfold ln4Lo iaffScale
  linarith

private theorem ln6_bound : (ln6Lo : ℝ) / (iaffScale : ℝ) ≤ Real.log 6 := by
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h6]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  unfold ln6Lo iaffScale
  linarith

private theorem mem_bA (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (IAff.mk (((k : ℤ) * iaffScale) / gridD) (iaffScale / gridD) 2).Mem t
      (((k : ℝ) + t) / (gridD : ℝ)) := by
  unfold IAff.Mem
  have hS : (0 : ℝ) < (iaffScale : ℝ) := by unfold iaffScale; norm_num
  have hD : (0 : ℤ) < gridD := by unfold gridD; norm_num
  have hDR : (0 : ℝ) < (gridD : ℝ) := Int.cast_pos.mpr hD
  have hrem (n : ℤ) : |((n / gridD : ℤ) : ℝ) - (n : ℝ) / (gridD : ℝ)| ≤ 1 := by
    have h1 : gridD * (n / gridD) ≤ n := by
      have := Int.emod_add_mul_ediv n gridD
      have hmod : 0 ≤ n % gridD := Int.emod_nonneg n hD.ne'
      omega
    have h2 : n ≤ gridD * (n / gridD) + gridD := by
      have := Int.emod_add_mul_ediv n gridD
      have hmod : n % gridD < gridD := Int.emod_lt_of_pos n hD
      omega
    have h1R : (gridD : ℝ) * ((n / gridD : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have h2R : (n : ℝ) ≤ (gridD : ℝ) * ((n / gridD : ℤ) : ℝ) + (gridD : ℝ) := by exact_mod_cast h2
    have h1d : ((n / gridD : ℤ) : ℝ) ≤ (n : ℝ) / (gridD : ℝ) :=
      (le_div_iff₀ hDR).mpr (by linarith)
    have h2d : (n : ℝ) / (gridD : ℝ) ≤ ((n / gridD : ℤ) : ℝ) + 1 :=
      (div_le_iff₀ hDR).mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have h0 := hrem ((k : ℤ) * iaffScale)
  have h1 := hrem iaffScale
  have hsplit :
      ((k : ℝ) + t) / (gridD : ℝ) -
        ((((k : ℤ) * iaffScale / gridD : ℤ) : ℝ) + ((iaffScale / gridD : ℤ) : ℝ) * t) /
          (iaffScale : ℝ) =
      (-((((k : ℤ) * iaffScale / gridD : ℤ) : ℝ) - (((k : ℤ) * iaffScale : ℤ) : ℝ) / (gridD : ℝ)) -
        (((iaffScale / gridD : ℤ) : ℝ) - (iaffScale : ℝ) / (gridD : ℝ)) * t) / (iaffScale : ℝ) := by
    push_cast; field_simp [hS.ne', hDR.ne']; ring
  rw [hsplit, abs_div, abs_of_pos hS]
  refine div_le_div_of_nonneg_right ?_ hS.le
  have htri := abs_sub (-((((k : ℤ) * iaffScale / gridD : ℤ) : ℝ) -
      (((k : ℤ) * iaffScale : ℤ) : ℝ) / (gridD : ℝ)))
    ((((iaffScale / gridD : ℤ) : ℝ) - (iaffScale : ℝ) / (gridD : ℝ)) * t)
  rw [abs_neg, abs_mul, abs_of_nonneg ht0] at htri
  have h1' : |(((iaffScale / gridD : ℤ) : ℝ) - (iaffScale : ℝ) / (gridD : ℝ))| * t ≤ 1 := by
    nlinarith [abs_nonneg (((iaffScale / gridD : ℤ) : ℝ) - (iaffScale : ℝ) / (gridD : ℝ))]
  linarith

private theorem le_hi {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) :
    x ≤ (a.hi : ℝ) / (iaffScale : ℝ) := by
  have hneg := IAff.lo_le ht0 ht1 (IAff.mem_neg ha)
  have hhi : -a.neg.lo = a.hi := by
    simp only [IAff.lo, IAff.hi, IAff.neg]; omega
  have hhiR : -((a.neg.lo : ℝ)) = (a.hi : ℝ) := by
    have : ((-a.neg.lo : ℤ) : ℝ) = (a.hi : ℝ) := by exact_mod_cast hhi
    push_cast at this; exact this
  have hdiv : (a.hi : ℝ) / (iaffScale : ℝ) = -((a.neg.lo : ℝ) / (iaffScale : ℝ)) := by
    rw [← hhiR]; ring
  linarith

private theorem abs_le_absHi {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) :
    |x| ≤ (absHi a : ℝ) / (iaffScale : ℝ) := by
  have hS : (0 : ℝ) < (iaffScale : ℝ) := by unfold iaffScale; norm_num
  have h1 := le_hi ht0 ht1 ha
  have h2 := le_hi ht0 ht1 (IAff.mem_neg ha)
  have hm1 : (a.hi : ℝ) ≤ (absHi a : ℝ) := by exact_mod_cast le_max_left a.hi a.neg.hi
  have hm2 : (a.neg.hi : ℝ) ≤ (absHi a : ℝ) := by exact_mod_cast le_max_right a.hi a.neg.hi
  rw [abs_le]
  constructor
  · have : -x ≤ (absHi a : ℝ) / (iaffScale : ℝ) := h2.trans (div_le_div_of_nonneg_right hm2 hS.le)
    linarith
  · exact h1.trans (div_le_div_of_nonneg_right hm1 hS.le)

private theorem mem_scale' {a : IAff} {t x : ℝ} (num den : ℤ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hden : 0 < den := by norm_num) :
    (a.scale num den).Mem t (x * ((num : ℝ) / (den : ℝ))) :=
  IAff.mem_scale ht0 ht1 hden ha

private theorem mem_eq {a : IAff} {t x y : ℝ} (h : a.Mem t x) (heq : x = y) : a.Mem t y :=
  heq ▸ h

private theorem int_cast_nonneg' {z : ℤ} (h : 0 ≤ z) : (0 : ℝ) ≤ (z : ℝ) := by
  exact_mod_cast h

private theorem sos_int_cast {c0 p01 b3 c41 s b1 c2 : ℤ}
    (h : c0 * (p01 * (b3 * b3)) + c41 * s * (p01 * (b1 * b1)) ≤
      4 * c41 * c0 * c2 * s * s) :
    (c0 : ℝ) * ((p01 : ℝ) * ((b3 : ℝ) * (b3 : ℝ))) +
    (c41 : ℝ) * (s : ℝ) * ((p01 : ℝ) * ((b1 : ℝ) * (b1 : ℝ))) ≤
    4 * (c41 : ℝ) * (c0 : ℝ) * (c2 : ℝ) * (s : ℝ) * (s : ℝ) := by
  exact_mod_cast h

set_option maxHeartbeats 2400000 in
/-- Soundness of `checkStep k = true` for any `v : Param` with `v.b = (k + t) / 300`, `t ∈ [0, 1]`. -/
theorem bounded_of_checkStep (v : Param) (k : ℕ) (t : ℝ)
    (hb_lo : (11 / 50 : ℝ) ≤ v.b) (hb_hi : v.b ≤ 1 / 3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb_eq : v.b = ((k : ℝ) + t) / (gridD : ℝ))
    (hcheck : checkStep k = true) :
    v.kernel3.Bounded v.a v.C ∧ 0 < v.m4 ∧ 0 ≤ v.p0 := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbPos, ht1Pos⟩, ht2Pos⟩, hZPos⟩, hm4Pos⟩, hnm2Pos⟩, hdenP1Pos⟩,
    hp0Pos⟩, hc4_0Pos⟩, hc4_1Pos⟩, hc0Pos⟩, hB3nn⟩, hB1nn⟩, hSOS_int⟩
  set S : ℝ := (iaffScale : ℝ)
  have hS : 0 < S := by simp only [S, iaffScale]; norm_num
  -- Unfold step expressions and prove membership
  let bA : IAff := ⟨((k : ℤ) * iaffScale) / gridD, iaffScale / gridD, 2⟩
  let t1A := IAff.rpowStep a4Step b4Step ln4Lo gridD k
  let t2A := IAff.rpowStep a6Step b6Step ln6Lo gridD k
  let one := IAff.const 1
  have hb_mem : bA.Mem t v.b := hb_eq ▸ mem_bA k ht0 ht1
  have ha4_le : (a4Step : ℝ) / S ≤ (4 : ℝ) ^ (1 / (gridD : ℝ)) :=
    rpow_bound_of_nat_pow (by norm_num) (by unfold a4Step; norm_num) a4_pow_le (by norm_num)
  have hb4_ge : (4 : ℝ) ^ (1 / (gridD : ℝ)) ≤ (b4Step : ℝ) / S :=
    rpow_bound_ge_of_nat_pow (by norm_num) (by unfold b4Step; norm_num) b4_pow_ge (by norm_num)
  have ha6_le : (a6Step : ℝ) / S ≤ (6 : ℝ) ^ (1 / (gridD : ℝ)) :=
    rpow_bound_of_nat_pow (by norm_num) (by unfold a6Step; norm_num) a6_pow_le (by norm_num)
  have hb6_ge : (6 : ℝ) ^ (1 / (gridD : ℝ)) ≤ (b6Step : ℝ) / S :=
    rpow_bound_ge_of_nat_pow (by norm_num) (by unfold b6Step; norm_num) b6_pow_ge (by norm_num)
  have hD : (0 : ℤ) < gridD := by unfold gridD; norm_num
  have ht1_mem : t1A.Mem t v.t1 := by
    unfold Param.t1; rw [hb_eq]
    exact IAff.mem_rpowStep (by norm_num) hD ht0 ht1 (by unfold a4Step; norm_num)
      ha4_le hb4_ge ln4_bound
  have ht2_mem : t2A.Mem t v.t2 := by
    unfold Param.t2; rw [hb_eq]
    exact IAff.mem_rpowStep (by norm_num) hD ht0 ht1 (by unfold a6Step; norm_num)
      ha6_le hb6_ge ln6_bound
  have hone_mem : one.Mem t (1 : ℝ) := by simpa [one] using IAff.mem_const 1 t
  have htwo_mem : (IAff.const 2).Mem t (2 : ℝ) := by simpa using IAff.mem_const 2 t
  let ZA := ((IAff.const 2).add (t1A.scale 8 1)).add (t2A.scale 6 1)
  have hZ_mem : ZA.Mem t v.Z := mem_eq
    (IAff.mem_add (IAff.mem_add htwo_mem (mem_scale' 8 1 ht0 ht1 ht1_mem)) (mem_scale' 6 1 ht0 ht1 ht2_mem))
    (by unfold Param.Z; ring)
  let numM4A := ((IAff.const 2).add (t2A.scale 6 1)).sub (t1A.scale 8 1)
  have hnumM4_mem : numM4A.Mem t (2 + 6 * v.t2 - 8 * v.t1) := mem_eq
    (IAff.mem_sub (IAff.mem_add htwo_mem (mem_scale' 6 1 ht0 ht1 ht2_mem)) (mem_scale' 8 1 ht0 ht1 ht1_mem))
    (by ring)
  let nm2NumA := (t2A.sub one).scale 2 1
  have hnm2Num_mem : nm2NumA.Mem t (2 * (v.t2 - 1)) := mem_eq
    (mem_scale' 2 1 ht0 ht1 (IAff.mem_sub ht2_mem hone_mem)) (by ring)
  have hnumM4_pos : 0 < 2 + 6 * v.t2 - 8 * v.t1 := IAff.lo_pos ht0 ht1 hnumM4_mem hm4Pos
  have hm4_pos : 0 < v.m4 := div_pos hnumM4_pos v.Z_pos
  let r2A := numM4A.div nm2NumA
  have hr2_mem : r2A.Mem t v.r2 := mem_eq
    (IAff.mem_div ht0 ht1 hnumM4_mem hnm2Num_mem hnm2Pos)
    (by
      unfold Param.r2 Param.m4 Param.m2
      have hne : v.t2 - 1 ≠ 0 := by linarith [v.t2_gt_one]
      have hne' : 1 - v.t2 ≠ 0 := by linarith [v.t2_gt_one]
      field_simp [v.Z_pos.ne', hne, hne']
      ring)
  let denP1A := numM4A.mul ZA
  have hdenP1_mem : denP1A.Mem t ((2 + 6 * v.t2 - 8 * v.t1) * v.Z) :=
    IAff.mem_mul ht0 ht1 hnumM4_mem hZ_mem
  let p1A := nm2NumA.sq.div denP1A
  have hp1_mem : p1A.Mem t v.p1 := mem_eq
    (IAff.mem_div ht0 ht1 (IAff.mem_sq ht0 ht1 hnm2Num_mem) hdenP1_mem hdenP1Pos)
    (by unfold Param.p1 Param.m2 Param.m4; field_simp [v.Z_pos.ne', hnumM4_pos.ne']; ring)
  let p0A := one.sub p1A
  have hp0_mem : p0A.Mem t v.p0 := mem_eq (IAff.mem_sub hone_mem hp1_mem) (by unfold Param.p0; ring)
  have hp0_pos : 0 < v.p0 := IAff.lo_pos ht0 ht1 hp0_mem hp0Pos
  let invBA := bA.inv
  have hinvB_mem : invBA.Mem t (v.q - 1) := mem_eq
    (IAff.mem_inv ht0 ht1 hb_mem hbPos) (by unfold Param.q; ring)
  let qA := one.add invBA
  have hq_mem : qA.Mem t v.q := mem_eq (IAff.mem_add hone_mem hinvB_mem) (by ring)
  let sA := invBA.sub (IAff.const 3)
  have hs_mem : sA.Mem t (sParam v) := mem_eq
    (IAff.mem_sub hinvB_mem (by simpa using IAff.mem_const 3 t)) (by unfold sParam; ring)
  let w2A := (invBA.mul sA).scale 1 2
  have hw2_mem : w2A.Mem t (w2Param v) := mem_eq
    (mem_scale' 1 2 ht0 ht1 (IAff.mem_mul ht0 ht1 hinvB_mem hs_mem)) (by unfold w2Param; ring)
  let w1A := invBA.sub w2A
  have hw1_mem : w1A.Mem t (w1Param v) := mem_eq (IAff.mem_sub hinvB_mem hw2_mem) (by unfold w1Param; ring)
  let r2SqA := r2A.sq
  have hr2Sq_mem : r2SqA.Mem t (v.r2 ^ 2) := IAff.mem_sq ht0 ht1 hr2_mem
  let e0A := r2SqA.sub (r2A.scale 6 1)
  have he0_mem : e0A.Mem t (e0 v) := mem_eq
    (IAff.mem_sub hr2Sq_mem (mem_scale' 6 1 ht0 ht1 hr2_mem)) (by unfold e0; ring)
  let e1A := r2SqA.neg
  have he1_mem : e1A.Mem t (e1 v) := mem_eq (IAff.mem_neg hr2Sq_mem) (by unfold e1; ring)
  let e2A := (r2A.scale 2 1).add r2SqA
  have he2_mem : e2A.Mem t (e2 v) := mem_eq
    (IAff.mem_add (mem_scale' 2 1 ht0 ht1 hr2_mem) hr2Sq_mem) (by unfold e2; ring)
  let o0SqA := (r2A.mul (one.sub r2A).sq).scale 16 1
  have ho0Sq_mem : o0SqA.Mem t (o0Sq v) := mem_eq
    (mem_scale' 16 1 ht0 ht1 (IAff.mem_mul ht0 ht1 hr2_mem
      (IAff.mem_sq ht0 ht1 (IAff.mem_sub hone_mem hr2_mem)))) (by unfold o0Sq; ring)
  let o1SqA := (r2A.mul (one.add r2A).sq).scale 4 1
  have ho1Sq_mem : o1SqA.Mem t (o1Sq v) := mem_eq
    (mem_scale' 4 1 ht0 ht1 (IAff.mem_mul ht0 ht1 hr2_mem
      (IAff.mem_sq ht0 ht1 (IAff.mem_add hone_mem hr2_mem)))) (by unfold o1Sq; ring)
  let invT1A := t1A.inv
  have hinvT1_mem : invT1A.Mem t v.t1⁻¹ := IAff.mem_inv ht0 ht1 ht1_mem ht1Pos
  let invT2A := t2A.inv
  have hinvT2_mem : invT2A.Mem t v.t2⁻¹ := IAff.mem_inv ht0 ht1 ht2_mem ht2Pos
  let invT1_2 := invT1A.sq
  have hinvT1_2 : invT1_2.Mem t (v.t1⁻¹ ^ 2) := IAff.mem_sq ht0 ht1 hinvT1_mem
  let invT2_2 := invT2A.sq
  have hinvT2_2 : invT2_2.Mem t (v.t2⁻¹ ^ 2) := IAff.mem_sq ht0 ht1 hinvT2_mem
  let invT1_3 := invT1_2.mul invT1A
  have hinvT1_3 : invT1_3.Mem t (v.t1⁻¹ ^ 3) := mem_eq
    (IAff.mem_mul ht0 ht1 hinvT1_2 hinvT1_mem) (by ring)
  let invT2_3 := invT2_2.mul invT2A
  have hinvT2_3 : invT2_3.Mem t (v.t2⁻¹ ^ 3) := mem_eq
    (IAff.mem_mul ht0 ht1 hinvT2_2 hinvT2_mem) (by ring)
  let invT1_4 := invT1_2.sq
  have hinvT1_4 : invT1_4.Mem t (v.t1⁻¹ ^ 4) := mem_eq (IAff.mem_sq ht0 ht1 hinvT1_2) (by ring)
  let invT2_4 := invT2_2.sq
  have hinvT2_4 : invT2_4.Mem t (v.t2⁻¹ ^ 4) := mem_eq (IAff.mem_sq ht0 ht1 hinvT2_2) (by ring)
  let invT1_5 := invT1_4.mul invT1A
  have hinvT1_5 : invT1_5.Mem t (v.t1⁻¹ ^ 5) := mem_eq
    (IAff.mem_mul ht0 ht1 hinvT1_4 hinvT1_mem) (by ring)
  let invT2_5 := invT2_4.mul invT2A
  have hinvT2_5 : invT2_5.Mem t (v.t2⁻¹ ^ 5) := mem_eq
    (IAff.mem_mul ht0 ht1 hinvT2_4 hinvT2_mem) (by ring)
  let p01A := p0A.mul p1A
  have hp01_mem : p01A.Mem t (v.p0 * v.p1) := IAff.mem_mul ht0 ht1 hp0_mem hp1_mem
  let p01SqA := p01A.sq
  have hp01Sq_mem : p01SqA.Mem t ((v.p0 * v.p1) ^ 2) := IAff.mem_sq ht0 ht1 hp01_mem
  let p01CuA := p01SqA.mul p01A
  have hp01Cu_mem : p01CuA.Mem t ((v.p0 * v.p1) ^ 3) := mem_eq
    (IAff.mem_mul ht0 ht1 hp01Sq_mem hp01_mem) (by ring)
  let p1SqA := p1A.sq
  have hp1Sq_mem : p1SqA.Mem t (v.p1 ^ 2) := IAff.mem_sq ht0 ht1 hp1_mem
  let p1CuA := p1SqA.mul p1A
  have hp1Cu_mem : p1CuA.Mem t (v.p1 ^ 3) := mem_eq
    (IAff.mem_mul ht0 ht1 hp1Sq_mem hp1_mem) (by ring)
  let z16A := ZA.scale 1 16
  have hz16_mem : z16A.Mem t (z16 v) := mem_eq (mem_scale' 1 16 ht0 ht1 hZ_mem) (by unfold z16; ring)
  let z16_2 := z16A.sq
  have hz16_2 : z16_2.Mem t (z16 v ^ 2) := IAff.mem_sq ht0 ht1 hz16_mem
  let z16_3 := z16_2.mul z16A
  have hz16_3 : z16_3.Mem t (z16 v ^ 3) := mem_eq (IAff.mem_mul ht0 ht1 hz16_2 hz16_mem) (by ring)
  let z16_4 := z16_2.sq
  have hz16_4 : z16_4.Mem t (z16 v ^ 4) := mem_eq (IAff.mem_sq ht0 ht1 hz16_2) (by ring)
  let z16_5 := z16_4.mul z16A
  have hz16_5 : z16_5.Mem t (z16 v ^ 5) := mem_eq (IAff.mem_mul ht0 ht1 hz16_4 hz16_mem) (by ring)
  let f2 := z16A.scale 1 16
  have hf2 : f2.Mem t (z16 v / 16) := mem_eq (mem_scale' 1 16 ht0 ht1 hz16_mem) (by ring)
  let f3 := z16_2.scale 1 16
  have hf3 : f3.Mem t (z16 v ^ 2 / 16) := mem_eq (mem_scale' 1 16 ht0 ht1 hz16_2) (by ring)
  let f4 := z16_3.scale 1 16
  have hf4 : f4.Mem t (z16 v ^ 3 / 16) := mem_eq (mem_scale' 1 16 ht0 ht1 hz16_3) (by ring)
  let f5 := z16_4.scale 1 16
  have hf5 : f5.Mem t (z16 v ^ 4 / 16) := mem_eq (mem_scale' 1 16 ht0 ht1 hz16_4) (by ring)
  let f6 := z16_5.scale 1 16
  have hf6 : f6.Mem t (z16 v ^ 5 / 16) := mem_eq (mem_scale' 1 16 ht0 ht1 hz16_5) (by ring)
  let e0_2 := e0A.sq; let e1_2 := e1A.sq; let e2_2 := e2A.sq
  have he0_2 : e0_2.Mem t (e0 v ^ 2) := IAff.mem_sq ht0 ht1 he0_mem
  have he1_2 : e1_2.Mem t (e1 v ^ 2) := IAff.mem_sq ht0 ht1 he1_mem
  have he2_2 : e2_2.Mem t (e2 v ^ 2) := IAff.mem_sq ht0 ht1 he2_mem
  let e0_3 := e0_2.mul e0A; let e1_3 := e1_2.mul e1A; let e2_3 := e2_2.mul e2A
  have he0_3 : e0_3.Mem t (e0 v ^ 3) := mem_eq (IAff.mem_mul ht0 ht1 he0_2 he0_mem) (by ring)
  have he1_3 : e1_3.Mem t (e1 v ^ 3) := mem_eq (IAff.mem_mul ht0 ht1 he1_2 he1_mem) (by ring)
  have he2_3 : e2_3.Mem t (e2 v ^ 3) := mem_eq (IAff.mem_mul ht0 ht1 he2_2 he2_mem) (by ring)
  let e0_4 := e0_2.sq; let e1_4 := e1_2.sq; let e2_4 := e2_2.sq
  have he0_4 : e0_4.Mem t (e0 v ^ 4) := mem_eq (IAff.mem_sq ht0 ht1 he0_2) (by ring)
  have he1_4 : e1_4.Mem t (e1 v ^ 4) := mem_eq (IAff.mem_sq ht0 ht1 he1_2) (by ring)
  have he2_4 : e2_4.Mem t (e2 v ^ 4) := mem_eq (IAff.mem_sq ht0 ht1 he2_2) (by ring)
  let e0_5 := e0_4.mul e0A; let e1_5 := e1_4.mul e1A; let e2_5 := e2_4.mul e2A
  have he0_5 : e0_5.Mem t (e0 v ^ 5) := mem_eq (IAff.mem_mul ht0 ht1 he0_4 he0_mem) (by ring)
  have he1_5 : e1_5.Mem t (e1 v ^ 5) := mem_eq (IAff.mem_mul ht0 ht1 he1_4 he1_mem) (by ring)
  have he2_5 : e2_5.Mem t (e2 v ^ 5) := mem_eq (IAff.mem_mul ht0 ht1 he2_4 he2_mem) (by ring)
  let e0_6 := e0_3.sq; let e1_6 := e1_3.sq; let e2_6 := e2_3.sq
  have he0_6 : e0_6.Mem t (e0 v ^ 6) := mem_eq (IAff.mem_sq ht0 ht1 he0_3) (by ring)
  have he1_6 : e1_6.Mem t (e1 v ^ 6) := mem_eq (IAff.mem_sq ht0 ht1 he1_3) (by ring)
  have he2_6 : e2_6.Mem t (e2 v ^ 6) := mem_eq (IAff.mem_sq ht0 ht1 he2_3) (by ring)
  let o0_2 := o0SqA.sq; let o1_2 := o1SqA.sq
  have ho0_2 : o0_2.Mem t (o0Sq v ^ 2) := IAff.mem_sq ht0 ht1 ho0Sq_mem
  have ho1_2 : o1_2.Mem t (o1Sq v ^ 2) := IAff.mem_sq ht0 ht1 ho1Sq_mem
  let o0_3 := o0_2.mul o0SqA; let o1_3 := o1_2.mul o1SqA
  have ho0_3 : o0_3.Mem t (o0Sq v ^ 3) := mem_eq (IAff.mem_mul ht0 ht1 ho0_2 ho0Sq_mem) (by ring)
  have ho1_3 : o1_3.Mem t (o1Sq v ^ 3) := mem_eq (IAff.mem_mul ht0 ht1 ho1_2 ho1Sq_mem) (by ring)
  -- Moments
  let E2A := (p01A.mul f2).mul
    (((e0_2.scale 2 1).add ((e1_2.mul invT1A).scale 8 1)).add ((e2_2.mul invT2A).scale 6 1))
  have hE2_mem : E2A.Mem t (E2 v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hp01_mem hf2)
      (IAff.mem_add (IAff.mem_add (mem_scale' 2 1 ht0 ht1 he0_2)
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he1_2 hinvT1_mem)))
        (mem_scale' 6 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he2_2 hinvT2_mem))))
    (by unfold E2; field_simp [v.t1_pos.ne', v.t2_pos.ne']; ring)
  let O2A := (p1A.mul f2).mul ((o0SqA.scale 2 1).add ((o1SqA.mul invT1A).scale 8 1))
  have hO2_mem : O2A.Mem t (O2 v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hp1_mem hf2)
      (IAff.mem_add (mem_scale' 2 1 ht0 ht1 ho0Sq_mem)
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 ho1Sq_mem hinvT1_mem))))
    (by unfold O2; field_simp [v.t1_pos.ne']; ring)
  let E3rA := (p01A.mul f3).mul
    (((e0_3.scale 2 1).add ((e1_3.mul invT1_2).scale 8 1)).add ((e2_3.mul invT2_2).scale 6 1))
  have hE3r_mem : E3rA.Mem t (E3raw v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hp01_mem hf3)
      (IAff.mem_add (IAff.mem_add (mem_scale' 2 1 ht0 ht1 he0_3)
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he1_3 hinvT1_2)))
        (mem_scale' 6 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he2_3 hinvT2_2))))
    (by unfold E3raw; field_simp [v.t1_pos.ne', v.t2_pos.ne']; ring)
  let M3rA := ((p1A.scale 3 1).mul f3).mul
    (((e0A.mul o0SqA).scale 2 1).add (((e1A.mul o1SqA).mul invT1_2).scale 8 1))
  have hM3r_mem : M3rA.Mem t (M3raw v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (mem_scale' 3 1 ht0 ht1 hp1_mem) hf3)
      (IAff.mem_add (mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he0_mem ho0Sq_mem))
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 he1_mem ho1Sq_mem) hinvT1_2))))
    (by unfold M3raw; field_simp [v.t1_pos.ne']; ring)
  let E4A := (p01SqA.mul f4).mul
    (((e0_4.scale 2 1).add ((e1_4.mul invT1_3).scale 8 1)).add ((e2_4.mul invT2_3).scale 6 1))
  have hE4_mem : E4A.Mem t (E4 v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hp01Sq_mem hf4)
      (IAff.mem_add (IAff.mem_add (mem_scale' 2 1 ht0 ht1 he0_4)
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he1_4 hinvT1_3)))
        (mem_scale' 6 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he2_4 hinvT2_3))))
    (by unfold E4; field_simp [v.t1_pos.ne', v.t2_pos.ne']; ring)
  let M4eA := (((p0A.scale 6 1).mul p1SqA).mul f4).mul
    (((e0_2.mul o0SqA).scale 2 1).add (((e1_2.mul o1SqA).mul invT1_3).scale 8 1))
  have hM4e_mem : M4eA.Mem t (M4e v) := mem_eq
    (IAff.mem_mul ht0 ht1
      (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (mem_scale' 6 1 ht0 ht1 hp0_mem) hp1Sq_mem) hf4)
      (IAff.mem_add (mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he0_2 ho0Sq_mem))
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 he1_2 ho1Sq_mem) hinvT1_3))))
    (by unfold M4e; field_simp [v.t1_pos.ne']; ring)
  let O4A := (p1SqA.mul f4).mul ((o0_2.scale 2 1).add ((o1_2.mul invT1_3).scale 8 1))
  have hO4_mem : O4A.Mem t (O4 v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hp1Sq_mem hf4)
      (IAff.mem_add (mem_scale' 2 1 ht0 ht1 ho0_2)
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 ho1_2 hinvT1_3))))
    (by unfold O4; field_simp [v.t1_pos.ne']; ring)
  let E5rA := (p01SqA.mul f5).mul
    (((e0_5.scale 2 1).add ((e1_5.mul invT1_4).scale 8 1)).add ((e2_5.mul invT2_4).scale 6 1))
  have hE5r_mem : E5rA.Mem t (E5raw v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hp01Sq_mem hf5)
      (IAff.mem_add (IAff.mem_add (mem_scale' 2 1 ht0 ht1 he0_5)
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he1_5 hinvT1_4)))
        (mem_scale' 6 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he2_5 hinvT2_4))))
    (by unfold E5raw; field_simp [v.t1_pos.ne', v.t2_pos.ne']; ring)
  let M5aA := (((p0A.scale 10 1).mul p1SqA).mul f5).mul
    (((e0_3.mul o0SqA).scale 2 1).add (((e1_3.mul o1SqA).mul invT1_4).scale 8 1))
  have hM5a_mem : M5aA.Mem t (M5aRaw v) := mem_eq
    (IAff.mem_mul ht0 ht1
      (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (mem_scale' 10 1 ht0 ht1 hp0_mem) hp1Sq_mem) hf5)
      (IAff.mem_add (mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he0_3 ho0Sq_mem))
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 he1_3 ho1Sq_mem) hinvT1_4))))
    (by unfold M5aRaw; field_simp [v.t1_pos.ne']; ring)
  let M5bA := ((p1SqA.scale 5 1).mul f5).mul
    (((e0A.mul o0_2).scale 2 1).add (((e1A.mul o1_2).mul invT1_4).scale 8 1))
  have hM5b_mem : M5bA.Mem t (M5bRaw v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (mem_scale' 5 1 ht0 ht1 hp1Sq_mem) hf5)
      (IAff.mem_add (mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he0_mem ho0_2))
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 he1_mem ho1_2) hinvT1_4))))
    (by unfold M5bRaw; field_simp [v.t1_pos.ne']; ring)
  let E6A := (p01CuA.mul f6).mul
    (((e0_6.scale 2 1).add ((e1_6.mul invT1_5).scale 8 1)).add ((e2_6.mul invT2_5).scale 6 1))
  have hE6_mem : E6A.Mem t (E6 v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hp01Cu_mem hf6)
      (IAff.mem_add (IAff.mem_add (mem_scale' 2 1 ht0 ht1 he0_6)
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he1_6 hinvT1_5)))
        (mem_scale' 6 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he2_6 hinvT2_5))))
    (by unfold E6; field_simp [v.t1_pos.ne', v.t2_pos.ne']; ring)
  let M6aA := (((p01SqA.scale 15 1).mul p1A).mul f6).mul
    (((e0_4.mul o0SqA).scale 2 1).add (((e1_4.mul o1SqA).mul invT1_5).scale 8 1))
  have hM6a_mem : M6aA.Mem t (M6a v) := mem_eq
    (IAff.mem_mul ht0 ht1
      (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (mem_scale' 15 1 ht0 ht1 hp01Sq_mem) hp1_mem) hf6)
      (IAff.mem_add (mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he0_4 ho0Sq_mem))
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 he1_4 ho1Sq_mem) hinvT1_5))))
    (by unfold M6a; field_simp [v.t1_pos.ne']; ring)
  let M6bA := (((p01A.scale 15 1).mul p1SqA).mul f6).mul
    (((e0_2.mul o0_2).scale 2 1).add (((e1_2.mul o1_2).mul invT1_5).scale 8 1))
  have hM6b_mem : M6bA.Mem t (M6b v) := mem_eq
    (IAff.mem_mul ht0 ht1
      (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (mem_scale' 15 1 ht0 ht1 hp01_mem) hp1Sq_mem) hf6)
      (IAff.mem_add (mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 he0_2 ho0_2))
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1
          (IAff.mem_mul ht0 ht1 he1_2 ho1_2) hinvT1_5))))
    (by unfold M6b; field_simp [v.t1_pos.ne']; ring)
  let O6A := (p1CuA.mul f6).mul ((o0_3.scale 2 1).add ((o1_3.mul invT1_5).scale 8 1))
  have hO6_mem : O6A.Mem t (O6 v) := mem_eq
    (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 hp1Cu_mem hf6)
      (IAff.mem_add (mem_scale' 2 1 ht0 ht1 ho0_3)
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 ho1_3 hinvT1_5))))
    (by unfold O6; field_simp [v.t1_pos.ne']; ring)
  let c4_0A := one.sub (invBA.mul O2A)
  have hc4_0_mem : c4_0A.Mem t (c4_0 v) := mem_eq
    (IAff.mem_sub hone_mem (IAff.mem_mul ht0 ht1 hinvB_mem hO2_mem)) (by unfold c4_0; ring)
  let c4_1A := one.sub (invBA.mul E2A)
  have hc4_1_mem : c4_1A.Mem t (c4_1 v) := mem_eq
    (IAff.mem_sub hone_mem (IAff.mem_mul ht0 ht1 hinvB_mem hE2_mem)) (by unfold c4_1; ring)
  -- Extract real bounds from integer bounds
  let M2hiZ := max O2A.hi E2A.hi
  let M4hiZ := max (max O4A.hi (M4eA.scale 1 2).hi) E4A.hi
  let M6hiZ := max (max O6A.hi (M6bA.scale 1 3).hi) (max (M6aA.scale 1 3).hi E6A.hi)
  let E3hiZ := max (absHi E3rA) (absHi M3rA)
  let E5hiZ := max (max (absHi E5rA) (absHi (M5aA.scale 1 2))) (absHi M5bA)
  let w1hiZ := w1A.hi
  let w2hiZ := w2A.hi
  let c0NumZ := invBA.lo * iaffScale - (w1hiZ * M4hiZ + w2hiZ * M6hiZ)
  let c2NumZ := qA.lo * iaffScale - (w1hiZ * (M2hiZ + M4hiZ) + 6 * w2hiZ * M4hiZ)
  let B3rNumZ := (2 * w1hiZ + 4 * w2hiZ) * E3hiZ
  let B1rNumZ := 2 * w1hiZ * E3hiZ + 4 * w2hiZ * E5hiZ
  have hO2_le : O2 v ≤ (M2hiZ : ℝ) / S :=
    (le_hi ht0 ht1 hO2_mem).trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hS.le)
  have hE2_le : E2 v ≤ (M2hiZ : ℝ) / S :=
    (le_hi ht0 ht1 hE2_mem).trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS.le)
  have hM4e_half : (M4eA.scale 1 2).Mem t (M4e v / 2) := mem_eq (mem_scale' 1 2 ht0 ht1 hM4e_mem) (by ring)
  have hO4_le : O4 v ≤ (M4hiZ : ℝ) / S := (le_hi ht0 ht1 hO4_mem).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)) hS.le)
  have hM4e_le : M4e v / 2 ≤ (M4hiZ : ℝ) / S := (le_hi ht0 ht1 hM4e_half).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)) hS.le)
  have hE4_le : E4 v ≤ (M4hiZ : ℝ) / S := (le_hi ht0 ht1 hE4_mem).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS.le)
  have hM6b_th : (M6bA.scale 1 3).Mem t (M6b v / 3) := mem_eq (mem_scale' 1 3 ht0 ht1 hM6b_mem) (by ring)
  have hM6a_th : (M6aA.scale 1 3).Mem t (M6a v / 3) := mem_eq (mem_scale' 1 3 ht0 ht1 hM6a_mem) (by ring)
  have hO6_le : O6 v ≤ (M6hiZ : ℝ) / S := (le_hi ht0 ht1 hO6_mem).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)) hS.le)
  have hM6b_le : M6b v / 3 ≤ (M6hiZ : ℝ) / S := (le_hi ht0 ht1 hM6b_th).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)) hS.le)
  have hM6a_le : M6a v / 3 ≤ (M6hiZ : ℝ) / S := (le_hi ht0 ht1 hM6a_th).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)) hS.le)
  have hE6_le : E6 v ≤ (M6hiZ : ℝ) / S := (le_hi ht0 ht1 hE6_mem).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)) hS.le)
  have hE3r_le : |E3raw v| ≤ (E3hiZ : ℝ) / S := (abs_le_absHi ht0 ht1 hE3r_mem).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hS.le)
  have hM3r_le : |M3raw v| ≤ (E3hiZ : ℝ) / S := (abs_le_absHi ht0 ht1 hM3r_mem).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS.le)
  have hM5a_half : (M5aA.scale 1 2).Mem t (M5aRaw v / 2) := mem_eq (mem_scale' 1 2 ht0 ht1 hM5a_mem) (by ring)
  have hE5r_le : |E5raw v| ≤ (E5hiZ : ℝ) / S := (abs_le_absHi ht0 ht1 hE5r_mem).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)) hS.le)
  have hM5a_le : |M5aRaw v / 2| ≤ (E5hiZ : ℝ) / S := (abs_le_absHi ht0 ht1 hM5a_half).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)) hS.le)
  have hM5b_le : |M5bRaw v| ≤ (E5hiZ : ℝ) / S := (abs_le_absHi ht0 ht1 hM5b_mem).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS.le)
  have hw1_le : w1Param v ≤ (w1hiZ : ℝ) / S := le_hi ht0 ht1 hw1_mem
  have hw2_le : w2Param v ≤ (w2hiZ : ℝ) / S := le_hi ht0 ht1 hw2_mem
  have hinvB_ge : (invBA.lo : ℝ) / S ≤ v.q - 1 := IAff.lo_le ht0 ht1 hinvB_mem
  have hq_ge : (qA.lo : ℝ) / S ≤ v.q := IAff.lo_le ht0 ht1 hq_mem
  have hp01_le : v.p0 * v.p1 ≤ (p01A.hi : ℝ) / S := le_hi ht0 ht1 hp01_mem
  have hc4_0_nn : 0 ≤ c4_0 v := (IAff.lo_pos ht0 ht1 hc4_0_mem hc4_0Pos).le
  have hc4_1_pos : 0 < (c4_1A.lo : ℝ) / S := div_pos (by exact_mod_cast hc4_1Pos) hS
  have hc4_1_le : (c4_1A.lo : ℝ) / S ≤ c4_1 v := IAff.lo_le ht0 ht1 hc4_1_mem
  have hM2hi_nn : 0 ≤ (M2hiZ : ℝ) / S := by
    have : 0 ≤ O2 v := by
      unfold O2 z16 o0Sq o1Sq
      have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4_pos.le
      have hr2 : 0 ≤ v.r2 := div_nonneg hm4_pos.le v.neg_m2_pos.le
      have := v.Z_pos; have := v.t1_pos
      positivity
    linarith
  have hM4hi_nn : 0 ≤ (M4hiZ : ℝ) / S := by
    have : 0 ≤ O4 v := by
      unfold O4 z16 o0Sq o1Sq
      have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4_pos.le
      have hr2 : 0 ≤ v.r2 := div_nonneg hm4_pos.le v.neg_m2_pos.le
      have := v.Z_pos; have := v.t1_pos
      positivity
    linarith
  have hM6hi_nn : 0 ≤ (M6hiZ : ℝ) / S := by
    have : 0 ≤ O6 v := by
      unfold O6 z16 o0Sq o1Sq
      have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4_pos.le
      have hr2 : 0 ≤ v.r2 := div_nonneg hm4_pos.le v.neg_m2_pos.le
      have := v.Z_pos; have := v.t1_pos
      positivity
    linarith
  have hE3hi_nn : 0 ≤ (E3hiZ : ℝ) / S := (abs_nonneg _).trans hE3r_le
  have hE5hi_nn : 0 ≤ (E5hiZ : ℝ) / S := (abs_nonneg _).trans hE5r_le
  have hc0_pos : 0 < (c0NumZ : ℝ) / S ^ 2 := div_pos (by exact_mod_cast hc0Pos) (sq_pos_of_pos hS)
  have hc0_le : (c0NumZ : ℝ) / S ^ 2 ≤
      (v.q - 1) - w1Param v * ((M4hiZ : ℝ) / S) - w2Param v * ((M6hiZ : ℝ) / S) := by
    have heq : (c0NumZ : ℝ) / S ^ 2 =
        (invBA.lo : ℝ) / S - ((w1hiZ : ℝ) / S) * ((M4hiZ : ℝ) / S) -
          ((w2hiZ : ℝ) / S) * ((M6hiZ : ℝ) / S) := by
      simp only [c0NumZ]; push_cast; field_simp [hS.ne']; ring
    rw [heq]; nlinarith [hinvB_ge, hw1_le, hw2_le, hM4hi_nn, hM6hi_nn]
  have hc2_le : (c2NumZ : ℝ) / S ^ 2 ≤
      v.q - w1Param v * ((M2hiZ : ℝ) / S + (M4hiZ : ℝ) / S) -
        6 * w2Param v * ((M4hiZ : ℝ) / S) := by
    have heq : (c2NumZ : ℝ) / S ^ 2 =
        (qA.lo : ℝ) / S - ((w1hiZ : ℝ) / S) * ((M2hiZ : ℝ) / S + (M4hiZ : ℝ) / S) -
          6 * ((w2hiZ : ℝ) / S) * ((M4hiZ : ℝ) / S) := by
      simp only [c2NumZ]; push_cast; field_simp [hS.ne']; ring
    rw [heq]; nlinarith [hq_ge, hw1_le, hw2_le, hM2hi_nn, hM4hi_nn]
  have hB3r_le : (2 * w1Param v + 4 * w2Param v) * ((E3hiZ : ℝ) / S) ≤ (B3rNumZ : ℝ) / S ^ 2 := by
    have heq : (B3rNumZ : ℝ) / S ^ 2 =
        (2 * ((w1hiZ : ℝ) / S) + 4 * ((w2hiZ : ℝ) / S)) * ((E3hiZ : ℝ) / S) := by
      simp only [B3rNumZ]; push_cast; field_simp [hS.ne']
    rw [heq]; nlinarith [hw1_le, hw2_le, hE3hi_nn]
  have hB1r_le : 2 * w1Param v * ((E3hiZ : ℝ) / S) + 4 * w2Param v * ((E5hiZ : ℝ) / S) ≤
      (B1rNumZ : ℝ) / S ^ 2 := by
    have heq : (B1rNumZ : ℝ) / S ^ 2 =
        2 * ((w1hiZ : ℝ) / S) * ((E3hiZ : ℝ) / S) + 4 * ((w2hiZ : ℝ) / S) * ((E5hiZ : ℝ) / S) := by
      simp only [B1rNumZ]; push_cast; field_simp [hS.ne']
    rw [heq]; nlinarith [hw1_le, hw2_le, hE3hi_nn, hE5hi_nn]
  have hSOS_R :
      ((c0NumZ : ℝ) / S ^ 2) * (((p01A.hi : ℝ) / S) * ((B3rNumZ : ℝ) / S ^ 2) ^ 2) +
      ((c4_1A.lo : ℝ) / S) * (((p01A.hi : ℝ) / S) * ((B1rNumZ : ℝ) / S ^ 2) ^ 2) ≤
      4 * ((c4_1A.lo : ℝ) / S) * ((c0NumZ : ℝ) / S ^ 2) * ((c2NumZ : ℝ) / S ^ 2) := by
    have hSOS_int' :
        c0NumZ * (p01A.hi * (B3rNumZ * B3rNumZ)) +
        c4_1A.lo * iaffScale * (p01A.hi * (B1rNumZ * B1rNumZ)) ≤
        4 * c4_1A.lo * c0NumZ * c2NumZ * iaffScale * iaffScale := hSOS_int
    have hcast :
        (c0NumZ : ℝ) * ((p01A.hi : ℝ) * ((B3rNumZ : ℝ) * (B3rNumZ : ℝ))) +
        (c4_1A.lo : ℝ) * S * ((p01A.hi : ℝ) * ((B1rNumZ : ℝ) * (B1rNumZ : ℝ))) ≤
        4 * (c4_1A.lo : ℝ) * (c0NumZ : ℝ) * (c2NumZ : ℝ) * S * S := by
      simpa only [S] using sos_int_cast hSOS_int'
    have hS7 : 0 < S ^ 7 := pow_pos hS 7
    have hdiv := div_le_div_of_nonneg_right hcast hS7.le
    refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
    · field_simp [hS.ne']
    · field_simp [hS.ne']
  have hB3nn' : 0 ≤ B3rNumZ := hB3nn
  have hB1nn' : 0 ≤ B1rNumZ := hB1nn
  refine ⟨bounded_of_quartic_sos v hb_lo hb_hi hm4_pos hp0_pos.le
    ((M2hiZ : ℝ) / S) ((M4hiZ : ℝ) / S) ((M6hiZ : ℝ) / S)
    ((E3hiZ : ℝ) / S) ((E5hiZ : ℝ) / S)
    ((c4_1A.lo : ℝ) / S) ((c0NumZ : ℝ) / S ^ 2) ((c2NumZ : ℝ) / S ^ 2)
    ((B3rNumZ : ℝ) / S ^ 2) ((B1rNumZ : ℝ) / S ^ 2) ((p01A.hi : ℝ) / S)
    ⟨hO2_le, hE2_le⟩ ⟨hO4_le, hM4e_le, hE4_le⟩ ⟨hO6_le, hM6b_le, hM6a_le, hE6_le⟩
    ⟨hE3r_le, hM3r_le⟩ ⟨hE5r_le, hM5a_le, hM5b_le⟩
    hc4_0_nn ⟨hc4_1_pos, hc4_1_le⟩ ⟨hc0_pos, hc0_le⟩ hc2_le
    hB3r_le hB1r_le hp01_le
    (div_nonneg (int_cast_nonneg' hB3nn') (sq_nonneg S))
    (div_nonneg (int_cast_nonneg' hB1nn') (sq_nonneg S))
    hSOS_R, hm4_pos, hp0_pos.le⟩

/-- For any `v : Param` with `v.b ∈ [11/50, 1/3]`, `v.kernel3.Bounded v.a v.C`. -/
theorem kernel3_bounded_regime2a (v : Param) (hb_lo : (11 / 50 : ℝ) ≤ v.b) (hb_hi : v.b ≤ 1 / 3) :
    v.kernel3.Bounded v.a v.C ∧ 0 < v.m4 ∧ 0 ≤ v.p0 := by
  by_cases htop : v.b = 1 / 3
  · exact bounded_of_checkStep v 99 1 hb_lo hb_hi (by norm_num) (by norm_num)
      (by unfold gridD; rw [htop]; norm_num) (regime2a_cert (by norm_num) (by norm_num))
  · have hlt : v.b < 1 / 3 := lt_of_le_of_ne hb_hi htop
    set x : ℝ := 300 * v.b
    have hx_lo : (66 : ℝ) ≤ x := by simp only [x]; linarith
    have hx_hi : x < 100 := by simp only [x]; linarith
    set k : ℕ := Nat.floor x
    have hk_lo : 66 ≤ k := by
      exact Nat.le_floor hx_lo
    have hk_hi : k < 100 := by
      exact (Nat.floor_lt (by linarith)).mpr hx_hi
    set t : ℝ := x - (k : ℝ)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (by linarith))
    have ht1 : t ≤ 1 := by
      have := Nat.lt_floor_add_one x
      simp only [t]; linarith
    have hb_eq : v.b = ((k : ℝ) + t) / (gridD : ℝ) := by
      unfold gridD; simp only [t, x]; ring
    exact bounded_of_checkStep v k t hb_lo hb_hi ht0 ht1 hb_eq (regime2a_cert hk_lo hk_hi)

/-! ### 5. Main theorem: Gu's Conjecture 5.4 for `h = 4`, all `n ≥ 1`, `a ∈ [61/50, 4/3]` -/

/-- Gu's Conjecture 5.4 for `h = 4`, all dimensions `n ≥ 1`, and all orders `a ∈ [61/50, 4/3]`:
the uniform distribution on `{0,1}ⁿ` minimizes the `a`-power sum (equivalently maximizes the
Rényi entropy `Hₐ`) of the 4-fold integer sum of i.i.d. binary vectors. -/
theorem uniform_maximizes_regime2a {n : ℕ} {a : ℝ}
    (ha_lo : (61 / 50 : ℝ) ≤ a) (ha_hi : a ≤ (4 / 3 : ℝ)) (p : Law (Word n)) :
    sumEntropy a (fun _ : Fin 4 ↦ p) ≤ sumEntropy a (fair 4 n) := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  have ⟨hb, hm4, hp0⟩ := kernel3_bounded_regime2a v (by simp [v]; linarith) (by simp [v]; linarith)
  rw [← hva]
  exact v.kernel3.uniform_maximizes_of_kernel v.a_gt_one v.a_le_two v.C_pos hb
    (v.kernel3_attains hm4 hp0) p

end Regime2a

end TruthMines.AdderFourth
