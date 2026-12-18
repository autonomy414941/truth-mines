module

public import TruthMines.AdderFourth.Param
public import TruthMines.AdderFourth.Affine
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalities

/-!
# Gu's Conjecture 5.4 for h = 4 in Regime 2b: a ∈ [4/3, 3/2]

Proves Gu's Conjecture 5.4 for `h = 4`, all `n ≥ 1`, and all `a ∈ [4/3, 3/2]`
(`b = a - 1 ∈ [1/3, 1/2]`, dual exponent `q = 1 + 1/b ∈ [3, 4]`) by combining:
1. The pointwise Young + chord bound `t^(1+s) ≤ cA(s) + cB(s) t^2` (`s = q - 3 ∈ [0, 1]`),
   which eliminates all fractional powers and odd symmetry terms from the second-derivative
   inequality in `Param.bounded_of_second_deriv`.
2. Exact rational moment formulas (zero fractional powers, zero square roots) reducing
   positivity of the resulting 2×2 quadratic form to 12 strict inequalities in `b`, `4^b`, `6^b`.
3. A kernel-checked fixed-point affine arithmetic certificate (`IAff`, `D = 300`, 50 steps
   `k = 100..149`) verified by `decide`.
-/

@[expose] public section

namespace TruthMines.AdderFourth

open Finset Function Real
open scoped Classical

open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

namespace Regime2b

/-! ### 1. Pointwise Young + chord bound -/

/-- Constant term `cA(s) = (11/20) (1 - s) (1 + s/10)` in the quadratic upper bound for `t^(1+s)`. -/
noncomputable def cA (s : ℝ) : ℝ := (11 / 20 : ℝ) * (1 - s) * (1 + s / 10)

/-- Quadratic coefficient `cB(s) = (5/11) (1 + s) (1 + s/10)` in the upper bound for `t^(1+s)`. -/
noncomputable def cB (s : ℝ) : ℝ := (5 / 11 : ℝ) * (1 + s) * (1 + s / 10)

/-- Convexity chord bound `(11/10)^s ≤ 1 + s/10` for `s ∈ [0, 1]`. -/
theorem eleven_tenths_rpow_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (11 / 10 : ℝ) ^ s ≤ 1 + s / 10 := by
  have hconv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ (11 / 10 : ℝ) ^ z) := by
    have h1 : (fun z : ℝ ↦ (11 / 10 : ℝ) ^ z) =
        (fun z : ℝ ↦ Real.exp (Real.log (11 / 10 : ℝ) * z)) := by
      ext z; rw [rpow_def_of_pos (by norm_num)]
    rw [h1]
    exact convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (Real.log (11 / 10 : ℝ)))
  have hsec := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hs1) hs0 (by ring : (1 - s) + s = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, rpow_zero, rpow_one, mul_one] at hsec
  linarith

/-- Pointwise quadratic upper bound `t^(1+s) ≤ cA(s) + cB(s) t^2` for `s ∈ [0, 1]` and `t ≥ 0`. -/
theorem rpow_one_add_le_quad {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    t ^ (1 + s) ≤ cA s + cB s * t ^ 2 := by
  set y : ℝ := t / (11 / 10 : ℝ)
  have hy : 0 ≤ y := div_nonneg ht (by norm_num)
  have hw1 : 0 ≤ (1 - s) / 2 := by linarith
  have hw2 : 0 ≤ (1 + s) / 2 := by linarith
  have hwsum : (1 - s) / 2 + (1 + s) / 2 = 1 := by ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg y) hwsum
  have hpow : (1 : ℝ) ^ ((1 - s) / 2) * (y ^ 2) ^ ((1 + s) / 2) = y ^ (1 + s) := by
    rw [one_rpow, one_mul, ← rpow_natCast y 2, ← rpow_mul hy]
    congr 1; push_cast; ring
  rw [hpow, mul_one] at ham
  have h11 : (0 : ℝ) < (11 / 10 : ℝ) ^ (1 + s) := rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_left ham h11.le
  have hlhs : (11 / 10 : ℝ) ^ (1 + s) * y ^ (1 + s) = t ^ (1 + s) := by
    rw [← mul_rpow (by norm_num) hy]
    congr 1; simp only [y]; ring
  rw [hlhs] at hmul
  have hsplit : (11 / 10 : ℝ) ^ (1 + s) = (11 / 10 : ℝ) * (11 / 10 : ℝ) ^ s := by
    rw [rpow_add (by norm_num), rpow_one]
  have hchord := eleven_tenths_rpow_le hs0 hs1
  have hrhs1 : (11 / 10 : ℝ) ^ (1 + s) * ((1 - s) / 2) ≤ cA s := by
    rw [hsplit]; unfold cA
    have h1 : 0 ≤ (11 / 20 : ℝ) * (1 - s) := by nlinarith
    nlinarith
  have hrhs2 : (11 / 10 : ℝ) ^ (1 + s) * (((1 + s) / 2) * y ^ 2) ≤ cB s * t ^ 2 := by
    rw [hsplit]; unfold cB
    have hy2 : y ^ 2 = (100 / 121 : ℝ) * t ^ 2 := by simp only [y]; ring
    rw [hy2]
    have h1 : 0 ≤ (5 / 11 : ℝ) * (1 + s) * t ^ 2 := by positivity
    nlinarith
  linarith [show (11 / 10 : ℝ) ^ (1 + s) * ((1 - s) / 2 + (1 + s) / 2 * y ^ 2) =
      (11 / 10 : ℝ) ^ (1 + s) * ((1 - s) / 2) +
      (11 / 10 : ℝ) ^ (1 + s) * (((1 + s) / 2) * y ^ 2) by ring]

/-! ### 2. Exact rational moment identities and algebraic reduction -/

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
    v.g k ^ (v.q - 2) / v.G0 = (ways k : ℝ) * v.Z / (256 * tVec v k) := by
  have h := g_rpow_q_sub_nat v k 1
  norm_num at h
  exact h

theorem g_rpow_q_sub_3 (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 3) / v.G0 = (ways k : ℝ) * v.Z ^ 2 / (4096 * tVec v k ^ 2) := by
  have h := g_rpow_q_sub_nat v k 2
  norm_num at h
  exact h

theorem g_rpow_q_sub_4 (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 4) / v.G0 = (ways k : ℝ) * v.Z ^ 3 / (65536 * tVec v k ^ 3) := by
  have h := g_rpow_q_sub_nat v k 3
  norm_num at h
  exact h

def e0 (v : Param) : ℝ := -6 * v.r2 + v.r2 ^ 2
def e1 (v : Param) : ℝ := -v.r2 ^ 2
def e2 (v : Param) : ℝ := 2 * v.r2 + v.r2 ^ 2
def o0Sq (v : Param) : ℝ := 16 * v.r2 * (1 - v.r2) ^ 2
def o1Sq (v : Param) : ℝ := 4 * v.r2 * (1 + v.r2) ^ 2

def E2 (v : Param) : ℝ :=
  v.p0 * v.p1 * (v.Z / 256) * (2 * e0 v ^ 2 + 8 * e1 v ^ 2 / v.t1 + 6 * e2 v ^ 2 / v.t2)

def O2 (v : Param) : ℝ :=
  v.p1 * (v.Z / 256) * (2 * o0Sq v + 8 * o1Sq v / v.t1)

def E3raw (v : Param) : ℝ :=
  v.p0 * v.p1 * (v.Z ^ 2 / 4096) *
    (2 * e0 v ^ 3 + 8 * e1 v ^ 3 / v.t1 ^ 2 + 6 * e2 v ^ 3 / v.t2 ^ 2)

def M3raw (v : Param) : ℝ :=
  3 * v.p1 * (v.Z ^ 2 / 4096) *
    (2 * e0 v * o0Sq v + 8 * e1 v * o1Sq v / v.t1 ^ 2)

def E4 (v : Param) : ℝ :=
  (v.p0 * v.p1) ^ 2 * (v.Z ^ 3 / 65536) *
    (2 * e0 v ^ 4 + 8 * e1 v ^ 4 / v.t1 ^ 3 + 6 * e2 v ^ 4 / v.t2 ^ 3)

def M4e (v : Param) : ℝ :=
  6 * v.p0 * v.p1 ^ 2 * (v.Z ^ 3 / 65536) *
    (2 * e0 v ^ 2 * o0Sq v + 8 * e1 v ^ 2 * o1Sq v / v.t1 ^ 3)

def O4 (v : Param) : ℝ :=
  v.p1 ^ 2 * (v.Z ^ 3 / 65536) *
    (2 * o0Sq v ^ 2 + 8 * o1Sq v ^ 2 / v.t1 ^ 3)

def sParam (v : Param) : ℝ := v.q - 3
def A0 (v : Param) : ℝ := 1 - (v.q - 1) * (cA (sParam v) + cB (sParam v)) * O2 v
def A1 (v : Param) : ℝ := 1 - (v.q - 1) * (cA (sParam v) + cB (sParam v)) * E2 v
def C0 (v : Param) : ℝ := (v.q - 1) * (1 - cA (sParam v) * O2 v - cB (sParam v) * O4 v)
def C1 (v : Param) : ℝ :=
  (v.q - 1) * (2 - cA (sParam v) * (O2 v + E2 v) - cB (sParam v) * M4e v)
def C2 (v : Param) : ℝ := (v.q - 1) * (1 - cA (sParam v) * E2 v - cB (sParam v) * E4 v)
def B0sq (v : Param) : ℝ := v.p0 * v.p1 * ((v.q - 1) * cB (sParam v) * M3raw v) ^ 2
def B01 (v : Param) : ℝ :=
  v.p0 * v.p1 * ((v.q - 1) * cB (sParam v)) ^ 2 * M3raw v * E3raw v
def B1sq (v : Param) : ℝ := v.p0 * v.p1 * ((v.q - 1) * cB (sParam v) * E3raw v) ^ 2

def d0 (v : Param) : ℝ := A0 v * C0 v
def d1 (v : Param) : ℝ := A0 v * C1 v + A1 v * C0 v - B0sq v
def d2 (v : Param) : ℝ := A0 v * C2 v + A1 v * C1 v - 2 * B01 v
def d3 (v : Param) : ℝ := A1 v * C2 v - B1sq v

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
  unfold E2 O2 e0 e1 e2 o0Sq o1Sq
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
  unfold E3raw M3raw e0 e1 e2 o0Sq o1Sq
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
  unfold E4 M4e O4 e0 e1 e2 o0Sq o1Sq
  norm_num
  have ht1 : v.t1 ≠ 0 := v.t1_pos.ne'
  have ht2 : v.t2 ≠ 0 := v.t2_pos.ne'
  field_simp [ht1, ht2]
  linear_combination
    (2 * u ^ 4 * (-6 * v.r2 + v.r2 ^ 2) ^ 4 * v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 +
     8 * u ^ 4 * (-v.r2 ^ 2) ^ 4 * v.Z ^ 3 * v.t2 ^ 3 +
     6 * u ^ 4 * (2 * v.r2 + v.r2 ^ 2) ^ 4 * v.Z ^ 3 * v.t1 ^ 3) * hsp4 +
    (192 * u ^ 2 * w ^ 2 * (-6 * v.r2 + v.r2 ^ 2) ^ 2 * (1 - v.r2) ^ 2 *
        v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 * Real.sqrt v.p1 ^ 2 * v.rad ^ 2 +
     192 * u ^ 2 * w ^ 2 * (-v.r2 ^ 2) ^ 2 * (1 + v.r2) ^ 2 *
        v.Z ^ 3 * v.t2 ^ 3 * Real.sqrt v.p1 ^ 2 * v.rad ^ 2) * hsp +
    (192 * u ^ 2 * w ^ 2 * (-6 * v.r2 + v.r2 ^ 2) ^ 2 * (1 - v.r2) ^ 2 *
        v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 * (v.p0 * v.p1) * v.rad ^ 2 +
     192 * u ^ 2 * w ^ 2 * (-v.r2 ^ 2) ^ 2 * (1 + v.r2) ^ 2 *
        v.Z ^ 3 * v.t2 ^ 3 * (v.p0 * v.p1) * v.rad ^ 2) * hs1 +
    (192 * u ^ 2 * w ^ 2 * (-6 * v.r2 + v.r2 ^ 2) ^ 2 * (1 - v.r2) ^ 2 *
        v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 * (v.p0 * v.p1) * v.p1 +
     192 * u ^ 2 * w ^ 2 * (-v.r2 ^ 2) ^ 2 * (1 + v.r2) ^ 2 *
        v.Z ^ 3 * v.t2 ^ 3 * (v.p0 * v.p1) * v.p1) * hrad +
    (512 * w ^ 4 * (1 - v.r2) ^ 4 * v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 * v.rad ^ 4 +
     128 * w ^ 4 * (1 + v.r2) ^ 4 * v.Z ^ 3 * v.t2 ^ 3 * v.rad ^ 4) * hs14 +
    (512 * w ^ 4 * (1 - v.r2) ^ 4 * v.Z ^ 3 * v.t1 ^ 3 * v.t2 ^ 3 * v.p1 ^ 2 +
     128 * w ^ 4 * (1 + v.r2) ^ 4 * v.Z ^ 3 * v.t2 ^ 3 * v.p1 ^ 2) * hrad4

/-- Algebraic reduction of `v.kernel3.Bounded v.a v.C` in Regime 2b to 8 scalar inequalities. -/
theorem bounded_of_disc_pos (v : Param)
    (hb_lo : (1 / 3 : ℝ) ≤ v.b) (hb_hi : v.b ≤ (1 / 2 : ℝ))
    (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0)
    (hA0 : 0 < A0 v) (hA1 : 0 < A1 v)
    (hd0 : 0 ≤ d0 v) (hd1 : 0 ≤ d1 v + 11 * d0 v)
    (hd2 : 0 ≤ d2 v - (121 / 4 : ℝ) * d0 v) (hd3 : 0 ≤ d3 v) :
    v.kernel3.Bounded v.a v.C := by
  have hs0 : 0 ≤ sParam v := by
    unfold sParam Param.q
    have : (2 : ℝ) ≤ v.b⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) v.hb0]; linarith
    linarith
  have hs1 : sParam v ≤ 1 := by
    unfold sParam Param.q
    have : v.b⁻¹ ≤ (3 : ℝ) := by
      rw [inv_le_comm₀ v.hb0 (by norm_num)]; linarith
    linarith
  refine v.bounded_of_second_deriv (by linarith [hb_hi]) hm4 hp0 fun u w x y huw hxy ↦ ?_
  set d : Count 4 → ℝ := fun k ↦ u * v.he k + w * v.ho k
  have hG0 : 0 < v.G0 := v.G0_pos
  have hq1 : 0 < v.q - 1 := by linarith [v.q_gt_one]
  -- Divide target inequality by G0 > 0
  suffices hdiv :
      (v.q - 1) * ∑ k : Count 4, d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2) / v.G0 ≤
        x ^ 2 + (v.q - 1) * y ^ 2 by
    have hmul := mul_le_mul_of_nonneg_left hdiv hG0.le
    refine le_trans ?_ hmul
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hq1.le
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun k _ ↦ ?_)
    simp only [d]; field_simp [hG0.ne']
  -- Apply pointwise Young + chord bound to each summand
  have hstep :
      (∑ k : Count 4, d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2) / v.G0) ≤
        cA (sParam v) * (∑ k : Count 4, d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
        cB (sParam v) * (
          x ^ 2 * (∑ k : Count 4, d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
          2 * x * y * (∑ k : Count 4, d k ^ 3 * (v.g k ^ (v.q - 3) / v.G0)) +
          y ^ 2 * (∑ k : Count 4, d k ^ 4 * (v.g k ^ (v.q - 4) / v.G0))) := by
    have hterm (k : Count 4) :
        d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2) / v.G0 ≤
          cA (sParam v) * (d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
          cB (sParam v) * (
            x ^ 2 * (d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
            2 * x * y * (d k ^ 3 * (v.g k ^ (v.q - 3) / v.G0)) +
            y ^ 2 * (d k ^ 4 * (v.g k ^ (v.q - 4) / v.G0))) := by
      have hgk : 0 < v.g k := v.g_pos k
      have hfac : |x * v.g k + y * d k| ^ (v.q - 2) =
          v.g k ^ (v.q - 2) * |x + y * (d k / v.g k)| ^ (1 + sParam v) := by
        have h1 : x * v.g k + y * d k = v.g k * (x + y * (d k / v.g k)) := by
          field_simp [hgk.ne']
        rw [h1, abs_mul, abs_of_pos hgk, mul_rpow hgk.le (abs_nonneg _)]
        congr 2; unfold sParam; ring
      have hq := rpow_one_add_le_quad hs0 hs1 (abs_nonneg (x + y * (d k / v.g k)))
      rw [sq_abs] at hq
      have hwt : 0 ≤ d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0) := by
        exact mul_nonneg (sq_nonneg _) (div_nonneg (rpow_nonneg hgk.le _) hG0.le)
      have hmul := mul_le_mul_of_nonneg_left hq hwt
      have hgk3 : v.g k ^ (v.q - 2) / v.g k = v.g k ^ (v.q - 3) := by
        symm
        calc v.g k ^ (v.q - 3) = v.g k ^ ((v.q - 2) - 1) := by congr 1; ring
          _ = v.g k ^ (v.q - 2) / v.g k ^ (1 : ℝ) := rpow_sub hgk _ _
          _ = v.g k ^ (v.q - 2) / v.g k := by rw [rpow_one]
      have hgk4 : v.g k ^ (v.q - 2) / v.g k ^ 2 = v.g k ^ (v.q - 4) := by
        symm
        calc v.g k ^ (v.q - 4) = v.g k ^ ((v.q - 2) - 2) := by congr 1; ring
          _ = v.g k ^ (v.q - 2) / v.g k ^ (2 : ℝ) := rpow_sub hgk _ _
          _ = v.g k ^ (v.q - 2) / v.g k ^ 2 := by rw [rpow_two]
      have hlhs : d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2) / v.G0 =
          d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0) * |x + y * (d k / v.g k)| ^ (1 + sParam v) := by
        rw [hfac]; ring
      have hrhs :
          d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0) *
            (cA (sParam v) + cB (sParam v) * (x + y * (d k / v.g k)) ^ 2) =
          cA (sParam v) * (d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
          cB (sParam v) * (
            x ^ 2 * (d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
            2 * x * y * (d k ^ 3 * (v.g k ^ (v.q - 3) / v.G0)) +
            y ^ 2 * (d k ^ 4 * (v.g k ^ (v.q - 4) / v.G0))) := by
        rw [← hgk3, ← hgk4]
        field_simp [hgk.ne', hG0.ne']
        ring
      linarith
    calc ∑ k : Count 4, d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2) / v.G0
        ≤ ∑ k : Count 4, (cA (sParam v) * (d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
            cB (sParam v) * (
              x ^ 2 * (d k ^ 2 * (v.g k ^ (v.q - 2) / v.G0)) +
              2 * x * y * (d k ^ 3 * (v.g k ^ (v.q - 3) / v.G0)) +
              y ^ 2 * (d k ^ 4 * (v.g k ^ (v.q - 4) / v.G0)))) := sum_le_sum fun k _ ↦ hterm k
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum]
  -- Substitute exact rational moment identities
  have hM2 := moment2_eq v hm4 hp0 u w
  have hM3 := moment3_eq v hm4 hp0 u w
  have hM4 := moment4_eq v hm4 hp0 u w
  have hmul_step := mul_le_mul_of_nonneg_left hstep hq1.le
  rw [hM2, hM3, hM4] at hmul_step
  -- Reduce to 2×2 quadratic form A x^2 - 2 B x y + C y^2 ≥ 0
  set τ : ℝ := u ^ 2
  set τb : ℝ := w ^ 2
  have hτ : 0 ≤ τ := sq_nonneg u
  have hτb : 0 ≤ τb := sq_nonneg w
  have hsumτ : τ + τb = 1 := huw
  set A : ℝ := A0 v * τb + A1 v * τ
  set B : ℝ := (v.q - 1) * cB (sParam v) * u * Real.sqrt (v.p0 * v.p1) *
    (E3raw v * τ + M3raw v * τb)
  set C : ℝ := C0 v * τb ^ 2 + C1 v * τ * τb + C2 v * τ ^ 2
  have hA_pos : 0 < A := by
    have : 0 < A0 v * τb + A1 v * τ := by
      by_cases h0 : τ = 0
      · have h1 : τb = 1 := by linarith
        rw [h0, h1]; linarith
      · have hτp : 0 < τ := lt_of_le_of_ne hτ (Ne.symm h0)
        nlinarith
    exact this
  have hBsq : B ^ 2 = τ * (B0sq v * τb ^ 2 + 2 * B01 v * τ * τb + B1sq v * τ ^ 2) := by
    have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
    have hsp : Real.sqrt (v.p0 * v.p1) ^ 2 = v.p0 * v.p1 := Real.sq_sqrt (mul_nonneg hp0 hp1)
    simp only [B, τ]
    unfold B0sq B01 B1sq
    linear_combination
      ((v.q - 1) * cB (sParam v) * u * (E3raw v * u ^ 2 + M3raw v * τb)) ^ 2 * hsp
  have hdisc : A * C - B ^ 2 =
      d0 v * τb * (τb - (11 / 2 : ℝ) * τ) ^ 2 +
      (d1 v + 11 * d0 v) * τ * τb ^ 2 +
      (d2 v - (121 / 4 : ℝ) * d0 v) * τ ^ 2 * τb +
      d3 v * τ ^ 3 := by
    rw [hBsq]
    simp only [A, C]
    unfold d0 d1 d2 d3
    ring
  have hdisc_nn : 0 ≤ A * C - B ^ 2 := by
    rw [hdisc]
    have t1 : 0 ≤ d0 v * τb * (τb - (11 / 2 : ℝ) * τ) ^ 2 := by positivity
    have t2 : 0 ≤ (d1 v + 11 * d0 v) * τ * τb ^ 2 := by positivity
    have t3 : 0 ≤ (d2 v - (121 / 4 : ℝ) * d0 v) * τ ^ 2 * τb := by positivity
    have t4 : 0 ≤ d3 v * τ ^ 3 := by positivity
    linarith
  have hquad_nn : 0 ≤ A * x ^ 2 - 2 * B * x * y + C * y ^ 2 := by
    have hmulA : 0 ≤ A * (A * x ^ 2 - 2 * B * x * y + C * y ^ 2) := by
      have hid : A * (A * x ^ 2 - 2 * B * x * y + C * y ^ 2) =
          (A * x - B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdisc_nn (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hmulA hA_pos
  have hdiff :
      (x ^ 2 + (v.q - 1) * y ^ 2) -
        (v.q - 1) * (cA (sParam v) * (E2 v * u ^ 2 + O2 v * w ^ 2) +
          cB (sParam v) * (
            x ^ 2 * (E2 v * u ^ 2 + O2 v * w ^ 2) +
            2 * x * y * (u * Real.sqrt (v.p0 * v.p1) * (E3raw v * u ^ 2 + M3raw v * w ^ 2)) +
            y ^ 2 * (E4 v * u ^ 4 + M4e v * u ^ 2 * w ^ 2 + O4 v * w ^ 4))) =
      A * x ^ 2 - 2 * B * x * y + C * y ^ 2 := by
    simp only [A, B, C, τ, τb]
    unfold A0 A1 C0 C1 C2
    linear_combination
      ((v.q - 1) * cA (sParam v) * (E2 v * u ^ 2 + O2 v * w ^ 2)) * hxy +
      (-x ^ 2 - (v.q - 1) * y ^ 2 * (1 + u ^ 2 + w ^ 2) +
       (v.q - 1) * cA (sParam v) * (E2 v * u ^ 2 + O2 v * w ^ 2) * y ^ 2) * huw
  linarith

end

/-! ### 3. Kernel-checked fixed-point affine certificate for b ∈ [1/3, 1/2] -/

def gridD : ℤ := 300
def a4Step : ℤ := 1004631674
def b4Step : ℤ := 1004631675
def ln4Lo : ℤ := 1386294360
def a6Step : ℤ := 1005990402
def b6Step : ℤ := 1005990403
def ln6Lo : ℤ := 1791759468

/-- Bundled fixed-point affine enclosures for step `k` (`b = (k + t) / 300`, `t ∈ [0, 1]`). -/
structure StepData where
  bA : IAff
  t1A : IAff
  t2A : IAff
  ZA : IAff
  numM4A : IAff
  nm2NumA : IAff
  denP1A : IAff
  p0A : IAff
  A0A : IAff
  A1A : IAff
  d0A : IAff
  d1combA : IAff
  d2combA : IAff
  d3A : IAff

def computeStep (k : ℕ) : StepData :=
  let bA : IAff := ⟨((k : ℤ) * iaffScale) / gridD, iaffScale / gridD, 2⟩
  let t1A := IAff.rpowStep a4Step b4Step ln4Lo gridD k
  let t2A := IAff.rpowStep a6Step b6Step ln6Lo gridD k
  let ZA := ((IAff.const 2).add (t1A.scale 8 1)).add (t2A.scale 6 1)
  let numM4A := ((IAff.const 2).add (t2A.scale 6 1)).sub (t1A.scale 8 1)
  let nm2NumA := (t2A.sub (IAff.const 1)).scale 2 1
  let r2A := numM4A.div nm2NumA
  let denP1A := numM4A.mul ZA
  let p1A := nm2NumA.sq.div denP1A
  let p0A := (IAff.const 1).sub p1A
  let invBA := bA.inv
  let sA := invBA.sub (IAff.const 2)
  let onePlusS10A := (IAff.const 1).add (sA.scale 1 10)
  let cAA := (((IAff.const 1).sub sA).mul onePlusS10A).scale 11 20
  let cBA := (((IAff.const 1).add sA).mul onePlusS10A).scale 5 11
  let r2SqA := r2A.sq
  let e0A := r2SqA.sub (r2A.scale 6 1)
  let e1A := r2SqA.neg
  let e2A := (r2A.scale 2 1).add r2SqA
  let o0SqA := (r2A.mul ((IAff.const 1).sub r2A).sq).scale 16 1
  let o1SqA := (r2A.mul ((IAff.const 1).add r2A).sq).scale 4 1
  let invT1A := t1A.inv
  let invT2A := t2A.inv
  let invT1SqA := invT1A.sq
  let invT2SqA := invT2A.sq
  let invT1CuA := invT1SqA.mul invT1A
  let invT2CuA := invT2SqA.mul invT2A
  let p01A := p0A.mul p1A
  let Z256A := ZA.scale 1 256
  let Z4096A := ZA.sq.scale 1 4096
  let Z65536A := (ZA.sq.mul ZA).scale 1 65536
  let E2A := (p01A.mul Z256A).mul
    (((e0A.sq.scale 2 1).add ((e1A.sq.mul invT1A).scale 8 1)).add ((e2A.sq.mul invT2A).scale 6 1))
  let O2A := (p1A.mul Z256A).mul
    ((o0SqA.scale 2 1).add ((o1SqA.mul invT1A).scale 8 1))
  let E3rawA := (p01A.mul Z4096A).mul
    ((((e0A.sq.mul e0A).scale 2 1).add (((e1A.sq.mul e1A).mul invT1SqA).scale 8 1)).add
      (((e2A.sq.mul e2A).mul invT2SqA).scale 6 1))
  let M3rawA := ((p1A.scale 3 1).mul Z4096A).mul
    (((e0A.mul o0SqA).scale 2 1).add (((e1A.mul o1SqA).mul invT1SqA).scale 8 1))
  let E4A := (p01A.sq.mul Z65536A).mul
    (((e0A.sq.sq.scale 2 1).add ((e1A.sq.sq.mul invT1CuA).scale 8 1)).add
      ((e2A.sq.sq.mul invT2CuA).scale 6 1))
  let M4eA := (((p0A.scale 6 1).mul p1A.sq).mul Z65536A).mul
    (((e0A.sq.mul o0SqA).scale 2 1).add (((e1A.sq.mul o1SqA).mul invT1CuA).scale 8 1))
  let O4A := (p1A.sq.mul Z65536A).mul
    ((o0SqA.sq.scale 2 1).add ((o1SqA.sq.mul invT1CuA).scale 8 1))
  let q1cAB := invBA.mul (cAA.add cBA)
  let A0A := (IAff.const 1).sub (q1cAB.mul O2A)
  let A1A := (IAff.const 1).sub (q1cAB.mul E2A)
  let C0A := invBA.mul (((IAff.const 1).sub (cAA.mul O2A)).sub (cBA.mul O4A))
  let C1A := invBA.mul (((IAff.const 2).sub (cAA.mul (O2A.add E2A))).sub (cBA.mul M4eA))
  let C2A := invBA.mul (((IAff.const 1).sub (cAA.mul E2A)).sub (cBA.mul E4A))
  let q1cB := invBA.mul cBA
  let B0sqA := p01A.mul (q1cB.mul M3rawA).sq
  let B01A := ((p01A.mul q1cB.sq).mul M3rawA).mul E3rawA
  let B1sqA := p01A.mul (q1cB.mul E3rawA).sq
  let d0A := A0A.mul C0A
  let d1A := ((A0A.mul C1A).add (A1A.mul C0A)).sub B0sqA
  let d2A := ((A0A.mul C2A).add (A1A.mul C1A)).sub (B01A.scale 2 1)
  let d3A := (A1A.mul C2A).sub B1sqA
  let d1combA := d1A.add (d0A.scale 11 1)
  let d2combA := d2A.sub (d0A.scale 121 4)
  { bA, t1A, t2A, ZA, numM4A, nm2NumA, denP1A, p0A, A0A, A1A, d0A, d1combA, d2combA, d3A }

def checkStep (k : ℕ) : Bool :=
  let s := computeStep k
  decide (0 < s.bA.lo) &&
  decide (0 < s.t1A.lo) &&
  decide (0 < s.t2A.lo) &&
  decide (0 < s.ZA.lo) &&
  decide (0 < s.numM4A.lo) &&
  decide (0 < s.nm2NumA.lo) &&
  decide (0 < s.denP1A.lo) &&
  decide (0 < s.p0A.lo) &&
  decide (0 < s.A0A.lo) &&
  decide (0 < s.A1A.lo) &&
  decide (0 < s.d0A.lo) &&
  decide (0 < s.d1combA.lo) &&
  decide (0 < s.d2combA.lo) &&
  decide (0 < s.d3A.lo)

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
private theorem regime2b_cert_100 : checkRange 100 10 = true := by decide
set_option maxRecDepth 8000 in
private theorem regime2b_cert_110 : checkRange 110 10 = true := by decide
set_option maxRecDepth 8000 in
private theorem regime2b_cert_120 : checkRange 120 10 = true := by decide
set_option maxRecDepth 8000 in
private theorem regime2b_cert_130 : checkRange 130 10 = true := by decide
set_option maxRecDepth 8000 in
private theorem regime2b_cert_140 : checkRange 140 10 = true := by decide

/-- Kernel-checked certificate covering all 50 steps `k ∈ [100, 149]` (`b ∈ [1/3, 1/2]`). -/
theorem regime2b_cert {k : ℕ} (hlo : 100 ≤ k) (hhi : k < 150) : checkStep k = true := by
  by_cases h1 : k < 110
  · exact checkRange_sound regime2b_cert_100 hlo h1
  · by_cases h2 : k < 120
    · exact checkRange_sound regime2b_cert_110 (by omega) h2
    · by_cases h3 : k < 130
      · exact checkRange_sound regime2b_cert_120 (by omega) h3
      · by_cases h4 : k < 140
        · exact checkRange_sound regime2b_cert_130 (by omega) h4
        · exact checkRange_sound regime2b_cert_140 (by omega) hhi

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

private theorem mem_scale' {a : IAff} {t x : ℝ} (num den : ℤ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hden : 0 < den := by norm_num) :
    (a.scale num den).Mem t (x * ((num : ℝ) / (den : ℝ))) :=
  IAff.mem_scale ht0 ht1 hden ha

private theorem mem_eq {a : IAff} {t x y : ℝ} (h : a.Mem t x) (heq : x = y) : a.Mem t y :=
  heq ▸ h

/-- Soundness of `checkStep k = true` for any `v : Param` with `v.b = (k + t) / 300`, `t ∈ [0, 1]`. -/
theorem bounded_of_checkStep (v : Param) (k : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hb_eq : v.b = ((k : ℝ) + t) / (gridD : ℝ))
    (hb_lo : (1 / 3 : ℝ) ≤ v.b) (hb_hi : v.b ≤ (1 / 2 : ℝ))
    (hchk : checkStep k = true) :
    v.kernel3.Bounded v.a v.C ∧ 0 < v.m4 ∧ 0 ≤ v.p0 := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb_pos, ht1_pos⟩, ht2_pos⟩, hZ_pos⟩, hnumM4_pos⟩, hnm2_pos⟩,
    hdenP1_pos⟩, hp0_pos⟩, hA0_pos⟩, hA1_pos⟩, hd0_pos⟩, hd1c_pos⟩, hd2c_pos⟩, hd3_pos⟩
  have hD : (0 : ℤ) < gridD := by unfold gridD; norm_num
  -- Base enclosures
  have mb : (computeStep k).bA.Mem t v.b := by
    rw [hb_eq]; exact mem_bA k ht0 ht1
  have mt1 : (computeStep k).t1A.Mem t v.t1 := by
    unfold Param.t1; rw [hb_eq]
    exact IAff.mem_rpowStep (by norm_num) hD ht0 ht1 (by unfold a4Step; norm_num)
      (rpow_bound_of_nat_pow (by norm_num) (by unfold a4Step; norm_num) a4_pow_le rfl)
      (rpow_bound_ge_of_nat_pow (by norm_num) (by unfold b4Step; norm_num) b4_pow_ge rfl)
      ln4_bound
  have mt2 : (computeStep k).t2A.Mem t v.t2 := by
    unfold Param.t2; rw [hb_eq]
    exact IAff.mem_rpowStep (by norm_num) hD ht0 ht1 (by unfold a6Step; norm_num)
      (rpow_bound_of_nat_pow (by norm_num) (by unfold a6Step; norm_num) a6_pow_le rfl)
      (rpow_bound_ge_of_nat_pow (by norm_num) (by unfold b6Step; norm_num) b6_pow_ge rfl)
      ln6_bound
  set s := computeStep k
  have mZ : s.ZA.Mem t v.Z :=
    mem_eq (IAff.mem_add (IAff.mem_add (IAff.mem_const 2 t) (mem_scale' 8 1 ht0 ht1 mt1))
      (mem_scale' 6 1 ht0 ht1 mt2)) (by unfold Param.Z; norm_num; ring)
  have mNumM4 : s.numM4A.Mem t (2 + 6 * v.t2 - 8 * v.t1) :=
    mem_eq (IAff.mem_sub (IAff.mem_add (IAff.mem_const 2 t) (mem_scale' 6 1 ht0 ht1 mt2))
      (mem_scale' 8 1 ht0 ht1 mt1)) (by norm_num; ring)
  have mNm2Num : s.nm2NumA.Mem t (2 * (v.t2 - 1)) :=
    mem_eq (mem_scale' 2 1 ht0 ht1 (IAff.mem_sub mt2 (IAff.mem_const 1 t))) (by norm_num; ring)
  have hNumM4_gt : 0 < 2 + 6 * v.t2 - 8 * v.t1 := IAff.lo_pos ht0 ht1 mNumM4 hnumM4_pos
  have hm4 : 0 < v.m4 := div_pos hNumM4_gt v.Z_pos
  have hZne : v.Z ≠ 0 := v.Z_pos.ne'
  have hnm2_ne : 2 * (v.t2 - 1) ≠ 0 := (IAff.lo_pos ht0 ht1 mNm2Num hnm2_pos).ne'
  have h1t2 : 1 - v.t2 ≠ 0 := by linarith [v.t2_gt_one]
  set r2A := s.numM4A.div s.nm2NumA
  have mr2 : r2A.Mem t v.r2 :=
    mem_eq (IAff.mem_div ht0 ht1 mNumM4 mNm2Num hnm2_pos) (by
      unfold Param.r2 Param.m4 Param.m2
      have hneg : -(2 * (1 - v.t2) / v.Z) = 2 * (v.t2 - 1) / v.Z := by ring
      rw [hneg]; field_simp [hZne, hnm2_ne])
  have mDenP1 : s.denP1A.Mem t ((2 + 6 * v.t2 - 8 * v.t1) * v.Z) :=
    IAff.mem_mul ht0 ht1 mNumM4 mZ
  set p1A := s.nm2NumA.sq.div s.denP1A
  have mp1 : p1A.Mem t v.p1 :=
    mem_eq (IAff.mem_div ht0 ht1 (IAff.mem_sq ht0 ht1 mNm2Num) mDenP1 hdenP1_pos) (by
      unfold Param.p1 Param.m4 Param.m2; field_simp [hZne, hNumM4_gt.ne']; ring)
  have mp0 : s.p0A.Mem t v.p0 :=
    mem_eq (IAff.mem_sub (IAff.mem_const 1 t) mp1) (by unfold Param.p0; norm_num)
  have hp0 : 0 ≤ v.p0 := (IAff.lo_pos ht0 ht1 mp0 hp0_pos).le
  -- Enclosures for q-1, s, cA, cB
  set invBA := s.bA.inv
  have minvB : invBA.Mem t (v.q - 1) :=
    mem_eq (IAff.mem_inv ht0 ht1 mb hb_pos) (by unfold Param.q; ring)
  set sA := invBA.sub (IAff.const 2)
  have ms : sA.Mem t (sParam v) :=
    mem_eq (IAff.mem_sub minvB (IAff.mem_const 2 t)) (by unfold sParam; norm_num; ring)
  set onePlusS10A := (IAff.const 1).add (sA.scale 1 10)
  have m1s10 : onePlusS10A.Mem t (1 + sParam v / 10) :=
    mem_eq (IAff.mem_add (IAff.mem_const 1 t) (mem_scale' 1 10 ht0 ht1 ms)) (by norm_num; ring)
  set cAA := (((IAff.const 1).sub sA).mul onePlusS10A).scale 11 20
  have mcA : cAA.Mem t (cA (sParam v)) :=
    mem_eq (mem_scale' 11 20 ht0 ht1
      (IAff.mem_mul ht0 ht1 (IAff.mem_sub (IAff.mem_const 1 t) ms) m1s10))
      (by unfold cA; norm_num; ring)
  set cBA := (((IAff.const 1).add sA).mul onePlusS10A).scale 5 11
  have mcB : cBA.Mem t (cB (sParam v)) :=
    mem_eq (mem_scale' 5 11 ht0 ht1
      (IAff.mem_mul ht0 ht1 (IAff.mem_add (IAff.mem_const 1 t) ms) m1s10))
      (by unfold cB; norm_num; ring)
  -- Enclosures for e0, e1, e2, o0Sq, o1Sq
  set r2SqA := r2A.sq
  have mr2Sq : r2SqA.Mem t (v.r2 ^ 2) := IAff.mem_sq ht0 ht1 mr2
  set e0A := r2SqA.sub (r2A.scale 6 1)
  have me0 : e0A.Mem t (e0 v) :=
    mem_eq (IAff.mem_sub mr2Sq (mem_scale' 6 1 ht0 ht1 mr2)) (by unfold e0; norm_num; ring)
  set e1A := r2SqA.neg
  have me1 : e1A.Mem t (e1 v) := IAff.mem_neg mr2Sq
  set e2A := (r2A.scale 2 1).add r2SqA
  have me2 : e2A.Mem t (e2 v) :=
    mem_eq (IAff.mem_add (mem_scale' 2 1 ht0 ht1 mr2) mr2Sq) (by unfold e2; norm_num; ring)
  set o0SqA := (r2A.mul ((IAff.const 1).sub r2A).sq).scale 16 1
  have mo0Sq : o0SqA.Mem t (o0Sq v) :=
    mem_eq (mem_scale' 16 1 ht0 ht1
      (IAff.mem_mul ht0 ht1 mr2 (IAff.mem_sq ht0 ht1 (IAff.mem_sub (IAff.mem_const 1 t) mr2))))
      (by unfold o0Sq; norm_num; ring)
  set o1SqA := (r2A.mul ((IAff.const 1).add r2A).sq).scale 4 1
  have mo1Sq : o1SqA.Mem t (o1Sq v) :=
    mem_eq (mem_scale' 4 1 ht0 ht1
      (IAff.mem_mul ht0 ht1 mr2 (IAff.mem_sq ht0 ht1 (IAff.mem_add (IAff.mem_const 1 t) mr2))))
      (by unfold o1Sq; norm_num; ring)
  -- Enclosures for inverse powers of t1, t2 and Z powers
  set invT1A := s.t1A.inv
  set invT2A := s.t2A.inv
  have minvT1 : invT1A.Mem t v.t1⁻¹ := IAff.mem_inv ht0 ht1 mt1 ht1_pos
  have minvT2 : invT2A.Mem t v.t2⁻¹ := IAff.mem_inv ht0 ht1 mt2 ht2_pos
  set invT1SqA := invT1A.sq
  set invT2SqA := invT2A.sq
  have minvT1Sq : invT1SqA.Mem t (v.t1⁻¹ ^ 2) := IAff.mem_sq ht0 ht1 minvT1
  have minvT2Sq : invT2SqA.Mem t (v.t2⁻¹ ^ 2) := IAff.mem_sq ht0 ht1 minvT2
  set invT1CuA := invT1SqA.mul invT1A
  set invT2CuA := invT2SqA.mul invT2A
  have minvT1Cu : invT1CuA.Mem t (v.t1⁻¹ ^ 2 * v.t1⁻¹) := IAff.mem_mul ht0 ht1 minvT1Sq minvT1
  have minvT2Cu : invT2CuA.Mem t (v.t2⁻¹ ^ 2 * v.t2⁻¹) := IAff.mem_mul ht0 ht1 minvT2Sq minvT2
  set p01A := s.p0A.mul p1A
  have mp01 : p01A.Mem t (v.p0 * v.p1) := IAff.mem_mul ht0 ht1 mp0 mp1
  set Z256A := s.ZA.scale 1 256
  have mZ256 : Z256A.Mem t (v.Z / 256) :=
    mem_eq (mem_scale' 1 256 ht0 ht1 mZ) (by norm_num; ring)
  set Z4096A := s.ZA.sq.scale 1 4096
  have mZ4096 : Z4096A.Mem t (v.Z ^ 2 / 4096) :=
    mem_eq (mem_scale' 1 4096 ht0 ht1 (IAff.mem_sq ht0 ht1 mZ)) (by norm_num; ring)
  set Z65536A := (s.ZA.sq.mul s.ZA).scale 1 65536
  have mZ65536 : Z65536A.Mem t (v.Z ^ 3 / 65536) :=
    mem_eq (mem_scale' 1 65536 ht0 ht1
      (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 mZ) mZ)) (by norm_num; ring)
  -- Enclosures for E2, O2, E3raw, M3raw, E4, M4e, O4
  set E2A := (p01A.mul Z256A).mul
    (((e0A.sq.scale 2 1).add ((e1A.sq.mul invT1A).scale 8 1)).add ((e2A.sq.mul invT2A).scale 6 1))
  have mE2 : E2A.Mem t (E2 v) :=
    mem_eq (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 mp01 mZ256)
      (IAff.mem_add
        (IAff.mem_add
          (mem_scale' 2 1 ht0 ht1 (IAff.mem_sq ht0 ht1 me0))
          (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 me1) minvT1)))
        (mem_scale' 6 1 ht0 ht1 (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 me2) minvT2))))
      (by unfold E2; simp only [Int.cast_ofNat, Int.cast_one, div_eq_mul_inv]; ring)
  set O2A := (p1A.mul Z256A).mul
    ((o0SqA.scale 2 1).add ((o1SqA.mul invT1A).scale 8 1))
  have mO2 : O2A.Mem t (O2 v) :=
    mem_eq (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 mp1 mZ256)
      (IAff.mem_add
        (mem_scale' 2 1 ht0 ht1 mo0Sq)
        (mem_scale' 8 1 ht0 ht1 (IAff.mem_mul ht0 ht1 mo1Sq minvT1))))
      (by unfold O2; simp only [Int.cast_ofNat, Int.cast_one, div_eq_mul_inv]; ring)
  set E3rawA := (p01A.mul Z4096A).mul
    ((((e0A.sq.mul e0A).scale 2 1).add (((e1A.sq.mul e1A).mul invT1SqA).scale 8 1)).add
      (((e2A.sq.mul e2A).mul invT2SqA).scale 6 1))
  have mE3raw : E3rawA.Mem t (E3raw v) :=
    mem_eq (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 mp01 mZ4096)
      (IAff.mem_add
        (IAff.mem_add
          (mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 me0) me0))
          (mem_scale' 8 1 ht0 ht1
            (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 me1) me1) minvT1Sq)))
        (mem_scale' 6 1 ht0 ht1
          (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 me2) me2) minvT2Sq))))
      (by unfold E3raw; simp only [Int.cast_ofNat, Int.cast_one, div_eq_mul_inv, inv_pow]; ring)
  set M3rawA := ((p1A.scale 3 1).mul Z4096A).mul
    (((e0A.mul o0SqA).scale 2 1).add (((e1A.mul o1SqA).mul invT1SqA).scale 8 1))
  have mM3raw : M3rawA.Mem t (M3raw v) :=
    mem_eq (IAff.mem_mul ht0 ht1
      (IAff.mem_mul ht0 ht1 (mem_scale' 3 1 ht0 ht1 mp1) mZ4096)
      (IAff.mem_add
        (mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 me0 mo0Sq))
        (mem_scale' 8 1 ht0 ht1
          (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 me1 mo1Sq) minvT1Sq))))
      (by unfold M3raw; simp only [Int.cast_ofNat, Int.cast_one, div_eq_mul_inv, inv_pow]; ring)
  set E4A := (p01A.sq.mul Z65536A).mul
    (((e0A.sq.sq.scale 2 1).add ((e1A.sq.sq.mul invT1CuA).scale 8 1)).add
      ((e2A.sq.sq.mul invT2CuA).scale 6 1))
  have mE4 : E4A.Mem t (E4 v) :=
    mem_eq (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 mp01) mZ65536)
      (IAff.mem_add
        (IAff.mem_add
          (mem_scale' 2 1 ht0 ht1 (IAff.mem_sq ht0 ht1 (IAff.mem_sq ht0 ht1 me0)))
          (mem_scale' 8 1 ht0 ht1
            (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 (IAff.mem_sq ht0 ht1 me1)) minvT1Cu)))
        (mem_scale' 6 1 ht0 ht1
          (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 (IAff.mem_sq ht0 ht1 me2)) minvT2Cu))))
      (by unfold E4; simp only [Int.cast_ofNat, Int.cast_one, div_eq_mul_inv, inv_pow]; ring)
  set M4eA := (((s.p0A.scale 6 1).mul p1A.sq).mul Z65536A).mul
    (((e0A.sq.mul o0SqA).scale 2 1).add (((e1A.sq.mul o1SqA).mul invT1CuA).scale 8 1))
  have mM4e : M4eA.Mem t (M4e v) :=
    mem_eq (IAff.mem_mul ht0 ht1
      (IAff.mem_mul ht0 ht1
        (IAff.mem_mul ht0 ht1 (mem_scale' 6 1 ht0 ht1 mp0) (IAff.mem_sq ht0 ht1 mp1))
        mZ65536)
      (IAff.mem_add
        (mem_scale' 2 1 ht0 ht1 (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 me0) mo0Sq))
        (mem_scale' 8 1 ht0 ht1
          (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 me1) mo1Sq) minvT1Cu))))
      (by unfold M4e; simp only [Int.cast_ofNat, Int.cast_one, div_eq_mul_inv, inv_pow]; ring)
  set O4A := (p1A.sq.mul Z65536A).mul
    ((o0SqA.sq.scale 2 1).add ((o1SqA.sq.mul invT1CuA).scale 8 1))
  have mO4 : O4A.Mem t (O4 v) :=
    mem_eq (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 mp1) mZ65536)
      (IAff.mem_add
        (mem_scale' 2 1 ht0 ht1 (IAff.mem_sq ht0 ht1 mo0Sq))
        (mem_scale' 8 1 ht0 ht1
          (IAff.mem_mul ht0 ht1 (IAff.mem_sq ht0 ht1 mo1Sq) minvT1Cu))))
      (by unfold O4; simp only [Int.cast_ofNat, Int.cast_one, div_eq_mul_inv, inv_pow]; ring)
  -- Enclosures for A0, A1, C0, C1, C2, B0sq, B01, B1sq, d0, d1, d2, d3
  set q1cAB := invBA.mul (cAA.add cBA)
  have mq1cAB : q1cAB.Mem t ((v.q - 1) * (cA (sParam v) + cB (sParam v))) :=
    IAff.mem_mul ht0 ht1 minvB (IAff.mem_add mcA mcB)
  have mA0 : s.A0A.Mem t (A0 v) :=
    mem_eq (IAff.mem_sub (IAff.mem_const 1 t) (IAff.mem_mul ht0 ht1 mq1cAB mO2))
      (by unfold A0; norm_num)
  have mA1 : s.A1A.Mem t (A1 v) :=
    mem_eq (IAff.mem_sub (IAff.mem_const 1 t) (IAff.mem_mul ht0 ht1 mq1cAB mE2))
      (by unfold A1; norm_num)
  set C0A := invBA.mul (((IAff.const 1).sub (cAA.mul O2A)).sub (cBA.mul O4A))
  have mC0 : C0A.Mem t (C0 v) :=
    mem_eq (IAff.mem_mul ht0 ht1 minvB
      (IAff.mem_sub (IAff.mem_sub (IAff.mem_const 1 t) (IAff.mem_mul ht0 ht1 mcA mO2))
        (IAff.mem_mul ht0 ht1 mcB mO4)))
      (by unfold C0; norm_num)
  set C1A := invBA.mul (((IAff.const 2).sub (cAA.mul (O2A.add E2A))).sub (cBA.mul M4eA))
  have mC1 : C1A.Mem t (C1 v) :=
    mem_eq (IAff.mem_mul ht0 ht1 minvB
      (IAff.mem_sub
        (IAff.mem_sub (IAff.mem_const 2 t) (IAff.mem_mul ht0 ht1 mcA (IAff.mem_add mO2 mE2)))
        (IAff.mem_mul ht0 ht1 mcB mM4e)))
      (by unfold C1; norm_num)
  set C2A := invBA.mul (((IAff.const 1).sub (cAA.mul E2A)).sub (cBA.mul E4A))
  have mC2 : C2A.Mem t (C2 v) :=
    mem_eq (IAff.mem_mul ht0 ht1 minvB
      (IAff.mem_sub (IAff.mem_sub (IAff.mem_const 1 t) (IAff.mem_mul ht0 ht1 mcA mE2))
        (IAff.mem_mul ht0 ht1 mcB mE4)))
      (by unfold C2; norm_num)
  set q1cB := invBA.mul cBA
  have mq1cB : q1cB.Mem t ((v.q - 1) * cB (sParam v)) := IAff.mem_mul ht0 ht1 minvB mcB
  set B0sqA := p01A.mul (q1cB.mul M3rawA).sq
  have mB0sq : B0sqA.Mem t (B0sq v) :=
    IAff.mem_mul ht0 ht1 mp01 (IAff.mem_sq ht0 ht1 (IAff.mem_mul ht0 ht1 mq1cB mM3raw))
  set B01A := ((p01A.mul q1cB.sq).mul M3rawA).mul E3rawA
  have mB01 : B01A.Mem t (B01 v) :=
    IAff.mem_mul ht0 ht1
      (IAff.mem_mul ht0 ht1 (IAff.mem_mul ht0 ht1 mp01 (IAff.mem_sq ht0 ht1 mq1cB)) mM3raw)
      mE3raw
  set B1sqA := p01A.mul (q1cB.mul E3rawA).sq
  have mB1sq : B1sqA.Mem t (B1sq v) :=
    IAff.mem_mul ht0 ht1 mp01 (IAff.mem_sq ht0 ht1 (IAff.mem_mul ht0 ht1 mq1cB mE3raw))
  have md0 : s.d0A.Mem t (d0 v) := IAff.mem_mul ht0 ht1 mA0 mC0
  set d1A := ((s.A0A.mul C1A).add (s.A1A.mul C0A)).sub B0sqA
  have md1 : d1A.Mem t (d1 v) :=
    IAff.mem_sub
      (IAff.mem_add (IAff.mem_mul ht0 ht1 mA0 mC1) (IAff.mem_mul ht0 ht1 mA1 mC0))
      mB0sq
  set d2A := ((s.A0A.mul C2A).add (s.A1A.mul C1A)).sub (B01A.scale 2 1)
  have md2 : d2A.Mem t (d2 v) :=
    mem_eq (IAff.mem_sub
      (IAff.mem_add (IAff.mem_mul ht0 ht1 mA0 mC2) (IAff.mem_mul ht0 ht1 mA1 mC1))
      (mem_scale' 2 1 ht0 ht1 mB01)) (by unfold d2; norm_num; ring)
  have md3 : s.d3A.Mem t (d3 v) :=
    IAff.mem_sub (IAff.mem_mul ht0 ht1 mA1 mC2) mB1sq
  have md1c : s.d1combA.Mem t (d1 v + 11 * d0 v) :=
    mem_eq (IAff.mem_add md1 (mem_scale' 11 1 ht0 ht1 md0)) (by norm_num; ring)
  have md2c : s.d2combA.Mem t (d2 v - (121 / 4 : ℝ) * d0 v) :=
    mem_eq (IAff.mem_sub md2 (mem_scale' 121 4 ht0 ht1 md0)) (by norm_num; ring)
  exact ⟨bounded_of_disc_pos v hb_lo hb_hi hm4 hp0
    (IAff.lo_pos ht0 ht1 mA0 hA0_pos)
    (IAff.lo_pos ht0 ht1 mA1 hA1_pos)
    (IAff.lo_pos ht0 ht1 md0 hd0_pos).le
    (IAff.lo_pos ht0 ht1 md1c hd1c_pos).le
    (IAff.lo_pos ht0 ht1 md2c hd2c_pos).le
    (IAff.lo_pos ht0 ht1 md3 hd3_pos).le, hm4, hp0⟩

/-- Boundedness and parameter validity of `v.kernel3` on `b ∈ [1/3, 1/2]`. -/
theorem kernel3_bounded_regime2b (v : Param)
    (hb_lo : (1 / 3 : ℝ) ≤ v.b) (hb_hi : v.b ≤ (1 / 2 : ℝ)) :
    v.kernel3.Bounded v.a v.C ∧ 0 < v.m4 ∧ 0 ≤ v.p0 := by
  by_cases htop : v.b = 1 / 2
  · exact bounded_of_checkStep v 149 1 (by norm_num) (by norm_num)
      (by rw [htop]; unfold gridD; norm_num) hb_lo hb_hi
      (regime2b_cert (k := 149) (by norm_num) (by norm_num))
  · have hlt : v.b < 1 / 2 := lt_of_le_of_ne hb_hi htop
    set y : ℝ := 300 * v.b
    have hy_lo : (100 : ℝ) ≤ y := by simp only [y]; linarith
    have hy_hi : y < 150 := by simp only [y]; linarith
    set k : ℕ := Nat.floor y
    have hk_lo : 100 ≤ k := Nat.le_floor hy_lo
    have hk_hi : k < 150 := (Nat.floor_lt (by linarith)).mpr hy_hi
    set t : ℝ := y - (k : ℝ)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (by linarith))
    have ht1 : t ≤ 1 := by linarith [Nat.lt_floor_add_one y]
    have hb_eq : v.b = ((k : ℝ) + t) / (gridD : ℝ) := by
      simp only [t, y]; unfold gridD; ring
    exact bounded_of_checkStep v k t ht0 ht1 hb_eq hb_lo hb_hi (regime2b_cert hk_lo hk_hi)

/-- **Gu's Conjecture 5.4 for `h = 4`, all `n ≥ 1`, and all `a ∈ [4/3, 3/2]`.** -/
theorem uniform_maximizes_regime2b {n : ℕ} {a : ℝ}
    (ha_lo : (4 / 3 : ℝ) ≤ a) (ha_hi : a ≤ (3 / 2 : ℝ)) (p : Law (Word n)) :
    sumEntropy a (fun _ : Fin 4 ↦ p) ≤ sumEntropy a (fair 4 n) := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  have ⟨hb, hm4, hp0⟩ := kernel3_bounded_regime2b v (by simp [v]; linarith) (by simp [v]; linarith)
  rw [← hva]
  exact v.kernel3.uniform_maximizes_of_kernel v.a_gt_one v.a_le_two v.C_pos hb
    (v.kernel3_attains hm4 hp0) p

end Regime2b

end TruthMines.AdderFourth
