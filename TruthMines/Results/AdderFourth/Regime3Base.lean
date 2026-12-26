module

public import TruthMines.Results.AdderFourth.Param
public import TruthMines.Results.AdderFourth.Regime2cBase

/-!
# Gu's Conjecture 5.4 for `h = 4` in Regime 3: `a ∈ [17/10, 2]` (`b ∈ [7/10, 1]`)

Constructs the 6th-roots-of-unity factored PSD kernel `κ6 : Kernel 3 6 6` via `imagKernel 3 3`
at radii `0, 1/√3, √3`, proves exact attainment on the fair binomial `bin (1/2)`, closes the
upper endpoint `a = 2` (`b = 1`) by an explicit sum-of-squares identity, and reduces `b ∈ [7/10, 1)`
via orthonormal rotation, second-derivative comparison, and rational stereographic parameterization
to a non-singular shifted quadratic/tangent gap certified in `Regime3Check.lean`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderFourth.Regime3

open Finset Function Real Filter Topology
open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

/-! ### 1. The 6th-roots-of-unity PSD kernel `κ6` and fair attainment -/

def p0R3 (v : Param) : ℝ := v.c * (2 + v.t2) / 3
def p1R3 (v : Param) : ℝ := 16 * v.c * (v.t1 - 1) / 9
def p2R3 (v : Param) : ℝ := 16 * v.c * (1 - 3 * v.t1 + 2 * v.t2) / 3

def q0R3 (v : Param) : ℝ := p0R3 v
def q1R3 (v : Param) : ℝ := (81 / 256 : ℝ) * p1R3 v
def q2R3 (v : Param) : ℝ := (1 / 256 : ℝ) * p2R3 v

theorem p0R3_pos (v : Param) : 0 < p0R3 v := by
  unfold p0R3; positivity [v.c_pos, v.t2_pos]

theorem qR3_sum (v : Param) : q0R3 v + q1R3 v + q2R3 v = 1 := by
  unfold q0R3 q1R3 q2R3 p0R3 p1R3 p2R3 Param.c
  have hZ : v.Z ≠ 0 := v.Z_pos.ne'
  have hZdef : v.Z = 2 + 8 * v.t1 + 6 * v.t2 := rfl
  field_simp [hZ]
  linarith [hZdef]

def rowR0 : Count 4 → ℝ := ![1, 1, 1, 1, 1]
def rowR1 : Count 4 → ℝ := ![-1 / 2, 1 / 2, 1, 1 / 2, -1 / 2]
def rowR2 : Count 4 → ℝ := ![-1 / 2, -1 / 2, 1, -1 / 2, -1 / 2]
def rowI1 : Count 4 → ℝ :=
  ![-(Real.sqrt 3 / 2), -(Real.sqrt 3 / 2), 0, Real.sqrt 3 / 2, Real.sqrt 3 / 2]
def rowI2 : Count 4 → ℝ :=
  ![Real.sqrt 3 / 2, -(Real.sqrt 3 / 2), 0, Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)]

/-- The 6th-roots-of-unity PSD kernel `z ∈ {1, e^{± i π/3}, e^{± 2i π/3}}`,
realized via `imagKernel 3 3` at imaginary radii `0, 1/√3, √3`. -/
def κ6 (v : Param) : Kernel 3 6 6 :=
  imagKernel 3 3 ![q0R3 v, q1R3 v, q2R3 v] ![0, (Real.sqrt 3)⁻¹, Real.sqrt 3]

private theorem sum_count4 (f : Count 4 → ℝ) :
    ∑ k : Count 4, f k = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

private theorem imagPhi3_at_radii (k : Count 4) :
    (imagPhi 3 0 k).re = rowR0 k ∧
    (imagPhi 3 0 k).im = 0 ∧
    (imagPhi 3 (Real.sqrt 3)⁻¹ k).re = (16 / 9 : ℝ) * rowR1 k ∧
    (imagPhi 3 (Real.sqrt 3)⁻¹ k).im = (16 / 9 : ℝ) * rowI1 k ∧
    (imagPhi 3 (Real.sqrt 3) k).re = 16 * rowR2 k ∧
    (imagPhi 3 (Real.sqrt 3) k).im = 16 * rowI2 k := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hs3]; norm_num
  have hi2 : ((Real.sqrt 3)⁻¹) ^ 2 = (1 / 3 : ℝ) := by rw [inv_pow, hs3]; ring
  have hi4 : ((Real.sqrt 3)⁻¹) ^ 4 = (1 / 9 : ℝ) := by rw [inv_pow, hs3_4]; ring
  have hi_mul : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
    have hmul : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq, hs3]
    field_simp [hs3_ne]; linarith
  rw [congrFun (Param.imagPhi3_re 0) k, congrFun (Param.imagPhi3_im 0) k,
    congrFun (Param.imagPhi3_re (Real.sqrt 3)⁻¹) k, congrFun (Param.imagPhi3_im (Real.sqrt 3)⁻¹) k,
    congrFun (Param.imagPhi3_re (Real.sqrt 3)) k, congrFun (Param.imagPhi3_im (Real.sqrt 3)) k]
  fin_cases k <;> dsimp [rowR0, rowR1, rowR2, rowI1, rowI2]
  all_goals
    try rw [hi2]
    try rw [hi4]
    try rw [hs3]
    try rw [hs3_4]
    try rw [hi_mul]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem κ6_W_apply (v : Param) (_hp1 : 0 ≤ p1R3 v) (_hp2 : 0 ≤ p2R3 v) (k : Count 4) :
    (κ6 v).W 0 k = Real.sqrt (p0R3 v) * rowR0 k ∧
    (κ6 v).W 1 k = Real.sqrt (p1R3 v) * rowR1 k ∧
    (κ6 v).W 2 k = Real.sqrt (p2R3 v) * rowR2 k ∧
    (κ6 v).W 3 k = 0 ∧
    (κ6 v).W 4 k = Real.sqrt (p1R3 v) * rowI1 k ∧
    (κ6 v).W 5 k = Real.sqrt (p2R3 v) * rowI2 k := by
  have ⟨h0r, h0i, h1r, h1i, h2r, h2i⟩ := imagPhi3_at_radii k
  have hq1 : Real.sqrt (q1R3 v) = (9 / 16 : ℝ) * Real.sqrt (p1R3 v) := by
    unfold q1R3
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt (81 / 256 : ℝ) = 9 / 16 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  have hq2 : Real.sqrt (q2R3 v) = (1 / 16 : ℝ) * Real.sqrt (p2R3 v) := by
    unfold q2R3
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 256 : ℝ) = 1 / 16 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  have w0 : (κ6 v).W 0 k = Real.sqrt (q0R3 v) * (imagPhi 3 0 k).re := by simp [κ6, imagKernel]
  have w1 : (κ6 v).W 1 k = Real.sqrt (q1R3 v) * (imagPhi 3 (Real.sqrt 3)⁻¹ k).re := by simp [κ6, imagKernel]
  have w2 : (κ6 v).W 2 k = Real.sqrt (q2R3 v) * (imagPhi 3 (Real.sqrt 3) k).re := by simp [κ6, imagKernel]
  have w3 : (κ6 v).W 3 k = Real.sqrt (q0R3 v) * (imagPhi 3 0 k).im := by simp [κ6, imagKernel]
  have w4 : (κ6 v).W 4 k = Real.sqrt (q1R3 v) * (imagPhi 3 (Real.sqrt 3)⁻¹ k).im := by simp [κ6, imagKernel]
  have w5 : (κ6 v).W 5 k = Real.sqrt (q2R3 v) * (imagPhi 3 (Real.sqrt 3) k).im := by simp [κ6, imagKernel]
  rw [w0, w1, w2, w3, w4, w5, h0r, h0i, h1r, h1i, h2r, h2i, hq1, hq2]
  unfold q0R3
  refine ⟨rfl, by ring, by ring, by ring, by ring, by ring⟩

theorem κ6_attains (v : Param) (hp1 : 0 ≤ p1R3 v) (hp2 : 0 ≤ p2R3 v) :
    (κ6 v).Attains v.a v.C := by
  have hq0 : 0 ≤ q0R3 v := (p0R3_pos v).le
  have hq1 : 0 ≤ q1R3 v := by unfold q1R3; positivity
  have hq2 : 0 ≤ q2R3 v := by unfold q2R3; positivity
  unfold Kernel.Attains
  have hrhs : v.C ^ 2 * lp v.a (fun i : Count 4 ↦ bin (1 / 2) i) ^ 2 = 1 := by
    have hlp : 0 < lp v.a (fun i : Count 4 ↦ bin (1 / 2) i) :=
      rpow_pos_of_pos (binPowers_pos 4 v.a (by norm_num) (by norm_num)) _
    unfold Param.C
    rw [← mul_pow, inv_mul_cancel₀ hlp.ne', one_pow]
  rw [hrhs]
  have hre_bin (r : ℝ) : (∑ i : Count 4, (imagPhi 3 r i).re * bin (1 / 2) i) = 1 := by
    rw [sum_count4]
    simp only [congrFun (Param.imagPhi3_re r) 0, congrFun (Param.imagPhi3_re r) 1,
      congrFun (Param.imagPhi3_re r) 2, congrFun (Param.imagPhi3_re r) 3,
      congrFun (Param.imagPhi3_re r) 4, bin, ways, term,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Nat.choose]; ring
  have him_bin (r : ℝ) : (∑ i : Count 4, (imagPhi 3 r i).im * bin (1 / 2) i) = 0 := by
    rw [sum_count4]
    simp only [congrFun (Param.imagPhi3_im r) 0, congrFun (Param.imagPhi3_im r) 1,
      congrFun (Param.imagPhi3_im r) 2, congrFun (Param.imagPhi3_im r) 3,
      congrFun (Param.imagPhi3_im r) 4, bin, ways, term,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Nat.choose]
  rw [Fin.sum_univ_six]
  dsimp only [κ6, imagKernel]
  norm_num
  simp_rw [mul_assoc, ← mul_sum, hre_bin, him_bin, mul_one, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0), add_zero,
    Real.sq_sqrt hq0, Real.sq_sqrt hq1, Real.sq_sqrt hq2]
  exact qR3_sum v

/-! ### 2. Exact upper endpoint `a = 2` (`b = 1`) via sum of squares -/

theorem κ6_at_two (v : Param) (hb1 : v.b = 1) :
    (κ6 v).Bounded v.a v.C ∧ (κ6 v).Attains v.a v.C := by
  have hq2 : v.q = 2 := by unfold Param.q; rw [hb1]; norm_num
  have ht1 : v.t1 = 4 := by unfold Param.t1; rw [hb1, rpow_one]
  have ht2 : v.t2 = 6 := by unfold Param.t2; rw [hb1, rpow_one]
  have hZ : v.Z = 70 := by unfold Param.Z; rw [ht1, ht2]; norm_num
  have hc : v.c = 8 / 35 := by unfold Param.c; rw [hZ]; norm_num
  have hG0 : v.G0 = 128 / 35 := by rw [v.G0_eq, hc, hZ, hq2]; norm_num
  have hp0 : p0R3 v = 64 / 105 := by unfold p0R3; rw [hc, ht2]; norm_num
  have hp1 : p1R3 v = 128 / 105 := by unfold p1R3; rw [hc, ht1]; norm_num
  have hp2 : p2R3 v = 128 / 105 := by unfold p2R3; rw [hc, ht1, ht2]; norm_num
  have hp1_nn : 0 ≤ p1R3 v := by rw [hp1]; norm_num
  have hp2_nn : 0 ≤ p2R3 v := by rw [hp2]; norm_num
  refine ⟨?_, κ6_attains v hp1_nn hp2_nn⟩
  refine (κ6 v).bounded_of_dual v.a_gt_one v.q_gt_one v.holder_conj v.C_pos.le fun w ↦ ?_
  rw [v.C_rpow_q, hq2, hG0]
  have hrpow2 (z : ℝ) : |z| ^ (2 : ℝ) = z ^ 2 := by rw [rpow_two, sq_abs]
  simp_rw [hrpow2]
  have hrhs1 : (∑ c : Fin 6, w c ^ 2) ^ ((2 : ℝ) / 2) = ∑ c : Fin 6, w c ^ 2 := by norm_num
  rw [hrhs1, Fin.sum_univ_six, sum_count4]
  simp only [Fin.sum_univ_six, (κ6_W_apply v hp1_nn hp2_nn _).1,
    (κ6_W_apply v hp1_nn hp2_nn _).2.1, (κ6_W_apply v hp1_nn hp2_nn _).2.2.1,
    (κ6_W_apply v hp1_nn hp2_nn _).2.2.2.1, (κ6_W_apply v hp1_nn hp2_nn _).2.2.2.2.1,
    (κ6_W_apply v hp1_nn hp2_nn _).2.2.2.2.2, hp0, hp1, hp2]
  dsimp [rowR0, rowR1, rowR2, rowI1, rowI2]
  have hs128 : Real.sqrt (128 / 105 : ℝ) = Real.sqrt 2 * Real.sqrt (64 / 105 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; norm_num
  rw [hs128]
  set r64 := Real.sqrt (64 / 105 : ℝ)
  set r2 := Real.sqrt 2
  set r3 := Real.sqrt 3
  have hr64 : r64 ^ 2 = 64 / 105 := Real.sq_sqrt (by norm_num)
  have hr2 : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr3 : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsos :
      (128 / 35 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2) -
      ((r64 * 1 * w 0 + r2 * r64 * (-1 / 2) * w 1 + r2 * r64 * (-1 / 2) * w 2 + 0 * w 3 +
          r2 * r64 * -(r3 / 2) * w 4 + r2 * r64 * (r3 / 2) * w 5) ^ 2 +
       (r64 * 1 * w 0 + r2 * r64 * (1 / 2) * w 1 + r2 * r64 * (-1 / 2) * w 2 + 0 * w 3 +
          r2 * r64 * -(r3 / 2) * w 4 + r2 * r64 * -(r3 / 2) * w 5) ^ 2 +
       (r64 * 1 * w 0 + r2 * r64 * 1 * w 1 + r2 * r64 * 1 * w 2 + 0 * w 3 +
          r2 * r64 * 0 * w 4 + r2 * r64 * 0 * w 5) ^ 2 +
       (r64 * 1 * w 0 + r2 * r64 * (1 / 2) * w 1 + r2 * r64 * (-1 / 2) * w 2 + 0 * w 3 +
          r2 * r64 * (r3 / 2) * w 4 + r2 * r64 * (r3 / 2) * w 5) ^ 2 +
       (r64 * 1 * w 0 + r2 * r64 * (-1 / 2) * w 1 + r2 * r64 * (-1 / 2) * w 2 + 0 * w 3 +
          r2 * r64 * (r3 / 2) * w 4 + r2 * r64 * -(r3 / 2) * w 5) ^ 2) =
      (64 / 105 : ℝ) * ((w 0 - r2 * w 1 + r2 * w 2) ^ 2 + 6 * w 3 ^ 2) := by
    ring_nf; rw [hr64, hr2, hr3]; ring
  have hnn : 0 ≤ (64 / 105 : ℝ) * ((w 0 - r2 * w 1 + r2 * w 2) ^ 2 + 6 * w 3 ^ 2) := by positivity
  linarith

/-! ### 3. Orthonormal rotation, second-derivative reduction, and stereographic surjectivity -/

def Dpoly (v : Param) : ℝ := v.t2 ^ 2 + v.t2 - 2 * v.t1 ^ 2
def DR3 (v : Param) : ℝ := (128 / 9 : ℝ) * v.c ^ 2 * Dpoly v
def sig1 (v : Param) : ℝ := Real.sqrt (p0R3 v * p1R3 v * p2R3 v / DR3 v)

def h1 (v : Param) : Count 4 → ℝ :=
  ![sig1 v, -sig1 v, sig1 v, -sig1 v, sig1 v]

def h2Poly (v : Param) : Count 4 → ℝ :=
  ![9 * (v.t2 ^ 2 + v.t2) - 16 * v.t1 ^ 2 - 2,
    9 * (v.t2 ^ 2 + v.t2) - 20 * v.t1 ^ 2 + 2,
    32 * v.t1 ^ 2 - 15 * (v.t2 ^ 2 + v.t2) - 2,
    9 * (v.t2 ^ 2 + v.t2) - 20 * v.t1 ^ 2 + 2,
    9 * (v.t2 ^ 2 + v.t2) - 16 * v.t1 ^ 2 - 2]

def h2 (v : Param) : Count 4 → ℝ :=
  fun k ↦ (v.c / (6 * Real.sqrt (2 * Dpoly v))) * h2Poly v k

def h3 (v : Param) : Count 4 → ℝ :=
  fun k ↦ Real.sqrt (p1R3 v) * rowI1 k

def h4 (v : Param) : Count 4 → ℝ :=
  fun k ↦ Real.sqrt (p2R3 v) * rowI2 k

theorem DR3_eq (v : Param) :
    DR3 v = p1R3 v * p2R3 v + 4 * p0R3 v * p2R3 v + 4 * p0R3 v * p1R3 v := by
  unfold DR3 Dpoly p0R3 p1R3 p2R3; ring

private theorem g_q_sub_one (v : Param) (k : Count 4) :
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

theorem sum_g_h1 (v : Param) : ∑ k : Count 4, v.g k ^ (v.q - 1) * h1 v k = 0 := by
  simp_rw [g_q_sub_one v]; rw [sum_count4]
  simp only [ways, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [Nat.choose]; ring

theorem sum_g_h2 (v : Param) : ∑ k : Count 4, v.g k ^ (v.q - 1) * h2 v k = 0 := by
  simp_rw [g_q_sub_one v]; rw [sum_count4]
  simp only [ways, h2, h2Poly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [Nat.choose]; ring

theorem sum_g_h3 (v : Param) : ∑ k : Count 4, v.g k ^ (v.q - 1) * h3 v k = 0 := by
  rw [sum_count4]
  simp only [Param.g, h3, rowI1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem sum_g_h4 (v : Param) : ∑ k : Count 4, v.g k ^ (v.q - 1) * h4 v k = 0 := by
  rw [sum_count4]
  simp only [Param.g, h4, rowI2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem h1_sq (v : Param) (k : Count 4) : h1 v k ^ 2 = sig1 v ^ 2 := by
  fin_cases k <;> simp [h1]

theorem h1_abs (v : Param) (k : Count 4) : |h1 v k| = sig1 v := by
  have hs0 : 0 ≤ sig1 v := Real.sqrt_nonneg _
  fin_cases k <;> simp [h1, abs_of_nonneg hs0]

private theorem e0_W_row (v : Param) (k : Count 4) :
    p0R3 v * rowR0 k + (9 / 16 : ℝ) * p1R3 v * rowR1 k + (1 / 16 : ℝ) * p2R3 v * rowR2 k = v.g k := by
  fin_cases k <;> dsimp [p0R3, p1R3, p2R3, Param.g, rowR0, rowR1, rowR2] <;> ring

private theorem e1_W_row (s : ℝ) (k : Count 4) :
    s * rowR0 k - 2 * s * rowR1 k + 2 * s * rowR2 k = ![s, -s, s, -s, s] k := by
  fin_cases k <;> dsimp [rowR0, rowR1, rowR2] <;> ring

private theorem h2_cross_row (v : Param) (hDp : 0 < Dpoly v) (k : Count 4) :
    let s2Dp := Real.sqrt (2 * Dpoly v)
    let sD := (8 / 3 : ℝ) * v.c * s2Dp
    ((18 * p1R3 v + 2 * p2R3 v) * p0R3 v / (16 * sD)) * rowR0 k +
      ((p2R3 v - 32 * p0R3 v) * p1R3 v / (16 * sD)) * rowR1 k +
      (-(32 * p0R3 v + 9 * p1R3 v) * p2R3 v / (16 * sD)) * rowR2 k = h2 v k := by
  dsimp only
  have hc_ne : v.c ≠ 0 := v.c_pos.ne'
  have hs2Dp_ne : Real.sqrt (2 * Dpoly v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold h2
  fin_cases k <;>
    dsimp [p0R3, p1R3, p2R3, h2Poly, rowR0, rowR1, rowR2] <;>
    field_simp [hc_ne, hs2Dp_ne] <;> ring

/-- Orthonormal rotation of `κ6.Wᵀ w` into `g` and `h₁, h₂, h₃, h₄`. -/
theorem κ6_dual_entry (v : Param) (hp1 : 0 < p1R3 v) (hp2 : 0 < p2R3 v) (hDp : 0 < Dpoly v)
    (w : Fin 6 → ℝ) :
    ∃ s0 a1 a2 a3 a4 : ℝ,
      s0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 ≤ ∑ c : Fin 6, w c ^ 2 ∧
      ∀ k : Count 4, (∑ c : Fin 6, (κ6 v).W c k * w c) =
        s0 * v.g k + a1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k := by
  have hp0 : 0 < p0R3 v := p0R3_pos v
  have hD : 0 < DR3 v := by unfold DR3; positivity [v.c_pos]
  set sp0 := Real.sqrt (p0R3 v)
  set sp1 := Real.sqrt (p1R3 v)
  set sp2 := Real.sqrt (p2R3 v)
  set s2Dp := Real.sqrt (2 * Dpoly v)
  have hsp0 : sp0 ^ 2 = p0R3 v := Real.sq_sqrt hp0.le
  have hsp1 : sp1 ^ 2 = p1R3 v := Real.sq_sqrt hp1.le
  have hsp2 : sp2 ^ 2 = p2R3 v := Real.sq_sqrt hp2.le
  have hs2Dp : s2Dp ^ 2 = 2 * Dpoly v := Real.sq_sqrt (by positivity)
  have hs2Dp_pos : 0 < s2Dp := Real.sqrt_pos.mpr (by positivity)
  set sD := (8 / 3 : ℝ) * v.c * s2Dp
  have hsD_pos : 0 < sD := by positivity [v.c_pos]
  have hD_ne : sD ≠ 0 := hsD_pos.ne'
  have hsD_sq : sD ^ 2 = DR3 v := by
    simp only [sD]; rw [mul_pow, mul_pow, hs2Dp]; unfold DR3; ring
  have hsD_eq : Real.sqrt (DR3 v) = sD :=
    (Real.sqrt_eq_iff_eq_sq hD.le hsD_pos.le).mpr hsD_sq.symm
  have hsig1_eq : sig1 v = sp0 * sp1 * sp2 / sD := by
    unfold sig1
    rw [Real.sqrt_div (by positivity), hsD_eq,
      Real.sqrt_mul (mul_nonneg hp0.le hp1.le), Real.sqrt_mul hp0.le]
  let e00 := sp0
  let e01 := (9 / 16 : ℝ) * sp1
  let e02 := (1 / 16 : ℝ) * sp2
  let e10 := sp1 * sp2 / sD
  let e11 := -2 * sp0 * sp2 / sD
  let e12 := 2 * sp0 * sp1 / sD
  let e20 := e01 * e12 - e02 * e11
  let e21 := e02 * e10 - e00 * e12
  let e22 := e00 * e11 - e01 * e10
  have he0_norm : e00 ^ 2 + e01 ^ 2 + e02 ^ 2 = 1 := by
    dsimp only [e00, e01, e02]
    rw [hsp0, mul_pow, mul_pow, hsp1, hsp2]
    have hq := qR3_sum v; unfold q0R3 q1R3 q2R3 at hq; linarith
  have he1_norm : e10 ^ 2 + e11 ^ 2 + e12 ^ 2 = 1 := by
    dsimp only [e10, e11, e12]
    field_simp [hD_ne]
    rw [hsD_sq, DR3_eq]
    ring_nf; rw [hsp0, hsp1, hsp2]; ring
  have he01_orth : e00 * e10 + e01 * e11 + e02 * e12 = 0 := by
    dsimp only [e00, e01, e02, e10, e11, e12]; ring
  let s0 := e00 * w 0 + e01 * w 1 + e02 * w 2
  let a1 := e10 * w 0 + e11 * w 1 + e12 * w 2
  let a2 := e20 * w 0 + e21 * w 1 + e22 * w 2
  have hlag_norm :
      s0 ^ 2 * (e10 ^ 2 + e11 ^ 2 + e12 ^ 2) +
      a1 ^ 2 * (e00 ^ 2 + e01 ^ 2 + e02 ^ 2) -
      2 * (e00 * e10 + e01 * e11 + e02 * e12) * s0 * a1 + a2 ^ 2 =
      ((e00 ^ 2 + e01 ^ 2 + e02 ^ 2) * (e10 ^ 2 + e11 ^ 2 + e12 ^ 2) -
        (e00 * e10 + e01 * e11 + e02 * e12) ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    dsimp only [s0, a1, a2, e20, e21, e22]; ring
  rw [he0_norm, he1_norm, he01_orth] at hlag_norm
  have hw_rec :
      w 0 = s0 * e00 + a1 * e10 + a2 * e20 ∧
      w 1 = s0 * e01 + a1 * e11 + a2 * e21 ∧
      w 2 = s0 * e02 + a1 * e12 + a2 * e22 := by
    have hrec0 :
        s0 * (e10 ^ 2 + e11 ^ 2 + e12 ^ 2) * e00 +
        a1 * (e00 ^ 2 + e01 ^ 2 + e02 ^ 2) * e10 -
        (e00 * e10 + e01 * e11 + e02 * e12) * (s0 * e10 + a1 * e00) + a2 * e20 =
        ((e00 ^ 2 + e01 ^ 2 + e02 ^ 2) * (e10 ^ 2 + e11 ^ 2 + e12 ^ 2) -
          (e00 * e10 + e01 * e11 + e02 * e12) ^ 2) * w 0 := by
      dsimp only [s0, a1, a2, e20, e21, e22]; ring
    have hrec1 :
        s0 * (e10 ^ 2 + e11 ^ 2 + e12 ^ 2) * e01 +
        a1 * (e00 ^ 2 + e01 ^ 2 + e02 ^ 2) * e11 -
        (e00 * e10 + e01 * e11 + e02 * e12) * (s0 * e11 + a1 * e01) + a2 * e21 =
        ((e00 ^ 2 + e01 ^ 2 + e02 ^ 2) * (e10 ^ 2 + e11 ^ 2 + e12 ^ 2) -
          (e00 * e10 + e01 * e11 + e02 * e12) ^ 2) * w 1 := by
      dsimp only [s0, a1, a2, e20, e21, e22]; ring
    have hrec2 :
        s0 * (e10 ^ 2 + e11 ^ 2 + e12 ^ 2) * e02 +
        a1 * (e00 ^ 2 + e01 ^ 2 + e02 ^ 2) * e12 -
        (e00 * e10 + e01 * e11 + e02 * e12) * (s0 * e12 + a1 * e02) + a2 * e22 =
        ((e00 ^ 2 + e01 ^ 2 + e02 ^ 2) * (e10 ^ 2 + e11 ^ 2 + e12 ^ 2) -
          (e00 * e10 + e01 * e11 + e02 * e12) ^ 2) * w 2 := by
      dsimp only [s0, a1, a2, e20, e21, e22]; ring
    rw [he0_norm, he1_norm, he01_orth] at hrec0 hrec1 hrec2
    exact ⟨by linarith, by linarith, by linarith⟩
  have he20_eq : e20 * sp0 = (18 * p1R3 v + 2 * p2R3 v) * p0R3 v / (16 * sD) := by
    dsimp only [e20, e01, e02, e11, e12]; field_simp [hD_ne]; ring_nf; rw [hsp0, hsp1, hsp2]; ring
  have he21_eq : e21 * sp1 = (p2R3 v - 32 * p0R3 v) * p1R3 v / (16 * sD) := by
    dsimp only [e21, e02, e00, e10, e12]; field_simp [hD_ne]; ring_nf; rw [hsp0, hsp1, hsp2]; ring
  have he22_eq : e22 * sp2 = -(32 * p0R3 v + 9 * p1R3 v) * p2R3 v / (16 * sD) := by
    dsimp only [e22, e00, e01, e11, e10]; field_simp [hD_ne]; ring_nf; rw [hsp0, hsp1, hsp2]; ring
  refine ⟨s0, a1, a2, w 4, w 5, ?_, ?_⟩
  · rw [Fin.sum_univ_six]
    have hw3_nn : 0 ≤ w 3 ^ 2 := sq_nonneg (w 3)
    linarith only [hlag_norm, hw3_nn]
  · intro k
    have ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := κ6_W_apply v hp1.le hp2.le k
    have hsum6 : (∑ c : Fin 6, (κ6 v).W c k * w c) =
        (sp0 * rowR0 k) * w 0 + (sp1 * rowR1 k) * w 1 + (sp2 * rowR2 k) * w 2 +
          0 * w 3 + (sp1 * rowI1 k) * w 4 + (sp2 * rowI2 k) * w 5 := by
      rw [Fin.sum_univ_six, hw0, hw1, hw2, hw3, hw4, hw5]
    rw [hsum6, hw_rec.1, hw_rec.2.1, hw_rec.2.2]
    have he0W : e00 * (sp0 * rowR0 k) + e01 * (sp1 * rowR1 k) + e02 * (sp2 * rowR2 k) = v.g k := by
      have hsq : e00 * (sp0 * rowR0 k) + e01 * (sp1 * rowR1 k) + e02 * (sp2 * rowR2 k) =
          p0R3 v * rowR0 k + (9 / 16 : ℝ) * p1R3 v * rowR1 k + (1 / 16 : ℝ) * p2R3 v * rowR2 k := by
        dsimp only [e00, e01, e02]
        have r0 := rowR0 k; have r1 := rowR1 k; have r2 := rowR2 k
        generalize rowR0 k = x0, rowR1 k = x1, rowR2 k = x2
        generalize p0R3 v = P0, p1R3 v = P1, p2R3 v = P2 at hsp0 hsp1 hsp2 ⊢
        linear_combination x0 * hsp0 + (9 / 16 : ℝ) * x1 * hsp1 + (1 / 16 : ℝ) * x2 * hsp2
      rw [hsq]; exact e0_W_row v k
    have he1W : e10 * (sp0 * rowR0 k) + e11 * (sp1 * rowR1 k) + e12 * (sp2 * rowR2 k) = h1 v k := by
      have hlin : e10 * (sp0 * rowR0 k) + e11 * (sp1 * rowR1 k) + e12 * (sp2 * rowR2 k) =
          (sp0 * sp1 * sp2 / sD) * rowR0 k - 2 * (sp0 * sp1 * sp2 / sD) * rowR1 k +
            2 * (sp0 * sp1 * sp2 / sD) * rowR2 k := by
        dsimp only [e10, e11, e12]
        generalize rowR0 k = x0, rowR1 k = x1, rowR2 k = x2
        ring
      rw [hlin, ← hsig1_eq, e1_W_row]; rfl
    have he2W : e20 * (sp0 * rowR0 k) + e21 * (sp1 * rowR1 k) + e22 * (sp2 * rowR2 k) = h2 v k := by
      have hmul3 : e20 * (sp0 * rowR0 k) + e21 * (sp1 * rowR1 k) + e22 * (sp2 * rowR2 k) =
          (e20 * sp0) * rowR0 k + (e21 * sp1) * rowR1 k + (e22 * sp2) * rowR2 k := by
        generalize rowR0 k = x0, rowR1 k = x1, rowR2 k = x2; ring
      rw [hmul3, he20_eq, he21_eq, he22_eq]; exact h2_cross_row v hDp k
    have h3_def : sp1 * rowI1 k = h3 v k := rfl
    have h4_def : sp2 * rowI2 k = h4 v k := rfl
    rw [h3_def, h4_def]
    generalize v.g k = gk, h1 v k = h1k, h2 v k = h2k, h3 v k = h3k, h4 v k = h4k at he0W he1W he2W ⊢
    generalize rowR0 k = x0, rowR1 k = x1, rowR2 k = x2 at he0W he1W he2W ⊢
    generalize e00 = E00, e01 = E01, e02 = E02, e10 = E10, e11 = E11, e12 = E12,
      e20 = E20, e21 = E21, e22 = E22 at he0W he1W he2W ⊢
    generalize s0 = S0, a1 = A1, a2 = A2
    linear_combination S0 * he0W + A1 * he1W + A2 * he2W

private theorem diff_grad_gt_two {q : ℝ} (hq : 2 < q) (x : ℝ) :
    HasDerivAt (AdderCube.grad q) ((q - 1) * |x| ^ (q - 2)) x := by
  by_cases hx : x = 0
  · subst x
    have hp : 0 < (q - 2) / 2 := by linarith
    have h : Continuous (fun z : ℝ ↦ (z ^ 2) ^ ((q - 2) / 2)) := by fun_prop
    rw [hasDerivAt_iff_tendsto_slope_zero, abs_zero, zero_rpow (by linarith : q - 2 ≠ 0),
      mul_zero]
    have ht := (h.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    simp only [zero_pow (by decide : 2 ≠ 0), zero_rpow hp.ne'] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    simp [AdderCube.grad, smul_eq_mul, hn]
  have hp : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have he : x ^ 2 * (x ^ 2) ^ ((q - 2) / 2 - 1) = (x ^ 2) ^ ((q - 2) / 2) := by
    rw [mul_comm, ← rpow_add_one hp.ne', sub_add_cancel]
  rw [← AdderSquare.sq_power]
  convert (hasDerivAt_id' x).mul (((hasDerivAt_id' x).pow 2).rpow_const
    (p := (q - 2) / 2) (.inl hp.ne')) using 1
  · rfl
  norm_num
  linear_combination -(q - 2) * he

/-- Homogeneous second-derivative criterion on `S³ × S¹` for `κ6.Bounded v.a v.C` (`b < 1`). -/
theorem bounded_of_κ6_second_deriv (v : Param) (hb_lt : v.b < 1)
    (hp1 : 0 < p1R3 v) (hp2 : 0 < p2R3 v) (hDp : 0 < Dpoly v)
    (hsec : ∀ u1 u2 u3 u4 x y : ℝ,
      u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = 1 → x ^ 2 + y ^ 2 = 1 → 0 ≤ x → 0 ≤ y →
      (v.q - 1) * ∑ k : Count 4,
        (u1 * h1 v k + u2 * h2 v k + u3 * h3 v k + u4 * h4 v k) ^ 2 *
        |x * v.g k + y * (u1 * h1 v k + u2 * h2 v k + u3 * h3 v k + u4 * h4 v k)| ^ (v.q - 2) ≤
      v.G0 * (x ^ 2 + (v.q - 1) * y ^ 2)) :
    (κ6 v).Bounded v.a v.C := by
  have hq_gt2 : 2 < v.q := by
    unfold Param.q
    have : 1 < v.b⁻¹ := one_lt_inv₀ v.hb0 |>.mpr hb_lt
    linarith
  have h2_full : ∀ u1 u2 u3 u4 x y : ℝ,
      u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = 1 → x ^ 2 + y ^ 2 = 1 →
      (v.q - 1) * ∑ k : Count 4,
        (u1 * h1 v k + u2 * h2 v k + u3 * h3 v k + u4 * h4 v k) ^ 2 *
        |x * v.g k + y * (u1 * h1 v k + u2 * h2 v k + u3 * h3 v k + u4 * h4 v k)| ^ (v.q - 2) ≤
      v.G0 * (x ^ 2 + (v.q - 1) * y ^ 2) := by
    intro u1 u2 u3 u4 x y hu hxy
    have h_xnn : ∀ u1 u2 u3 u4 x y : ℝ,
        u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = 1 → x ^ 2 + y ^ 2 = 1 → 0 ≤ x →
        (v.q - 1) * ∑ k : Count 4,
          (u1 * h1 v k + u2 * h2 v k + u3 * h3 v k + u4 * h4 v k) ^ 2 *
          |x * v.g k + y * (u1 * h1 v k + u2 * h2 v k + u3 * h3 v k + u4 * h4 v k)| ^ (v.q - 2) ≤
        v.G0 * (x ^ 2 + (v.q - 1) * y ^ 2) := by
      intro a1 a2 a3 a4 x0 y0 ha hxy0 hx0
      rcases le_total 0 y0 with hy0 | hy0
      · exact hsec a1 a2 a3 a4 x0 y0 ha hxy0 hx0 hy0
      · have hstep := hsec (-a1) (-a2) (-a3) (-a4) x0 (-y0)
          (by linarith) (by linarith) hx0 (by linarith)
        refine le_trans (le_of_eq ?_) (hstep.trans_eq (by ring))
        congr 1; refine sum_congr rfl fun k _ ↦ ?_
        congr 1
        · ring
        · congr 1; rw [show x0 * v.g k + -y0 * (-a1 * h1 v k + -a2 * h2 v k + -a3 * h3 v k + -a4 * h4 v k) =
            x0 * v.g k + y0 * (a1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k) by ring]
    rcases le_total 0 x with hx0 | hx0
    · exact h_xnn u1 u2 u3 u4 x y hu hxy hx0
    · have hstep := h_xnn u1 u2 u3 u4 (-x) (-y) hu (by linarith) (by linarith)
      refine le_trans (le_of_eq ?_) (hstep.trans_eq (by ring))
      congr 1; refine sum_congr rfl fun k _ ↦ ?_
      congr 1; rw [← abs_neg]; congr 2; ring
  have hline_one : ∀ (u1 u2 u3 u4 t : ℝ), u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = 1 →
      (∑ k : Count 4, |v.g k + t * (u1 * h1 v k + u2 * h2 v k + u3 * h3 v k + u4 * h4 v k)| ^ v.q) ≤
        v.G0 * (1 + t ^ 2) ^ (v.q / 2) := by
    intro u1 u2 u3 u4 t hu
    let d (k : Count 4) : ℝ := u1 * h1 v k + u2 * h2 v k + u3 * h3 v k + u4 * h4 v k
    let F (z : ℝ) : ℝ := ∑ k : Count 4, |v.g k + z * d k| ^ v.q
    let F' (z : ℝ) : ℝ := v.q * ∑ k : Count 4, d k * AdderCube.grad v.q (v.g k + z * d k)
    let F'' (z : ℝ) : ℝ := v.q * (v.q - 1) * ∑ k : Count 4, d k ^ 2 * |v.g k + z * d k| ^ (v.q - 2)
    let G (z : ℝ) : ℝ := v.G0 * (1 + z ^ 2) ^ (v.q / 2)
    let G' (z : ℝ) : ℝ := v.q * v.G0 * z * (1 + z ^ 2) ^ (v.q / 2 - 1)
    let G'' (z : ℝ) : ℝ := v.q * v.G0 * (1 + z ^ 2) ^ (v.q / 2 - 2) * (1 + (v.q - 1) * z ^ 2)
    have hF : ∀ z, HasDerivAt F (F' z) z := by
      intro z
      have hterm (k : Count 4) :
          HasDerivAt (fun r : ℝ ↦ |v.g k + r * d k| ^ v.q)
            (v.q * (d k * AdderCube.grad v.q (v.g k + z * d k))) z := by
        have hd1 := AdderCube.diff_abs hq_gt2.le (v.g k + z * d k)
        have hd2 : HasDerivAt (fun r : ℝ ↦ v.g k + r * d k) (d k) z := by
          simpa using ((hasDerivAt_id' z).mul_const (d k)).const_add (v.g k)
        convert hd1.comp z hd2 using 1
        · ext r; rfl
        · simp only [AdderCube.grad, AdderSquare.sq_power]; ring
      convert HasDerivAt.fun_sum (u := univ) (fun k _ ↦ hterm k) using 1
      simp only [F', mul_sum]
    have hF' : ∀ z, HasDerivAt F' (F'' z) z := by
      intro z
      have hterm (k : Count 4) :
          HasDerivAt (fun r : ℝ ↦ d k * AdderCube.grad v.q (v.g k + r * d k))
            ((v.q - 1) * (d k ^ 2 * |v.g k + z * d k| ^ (v.q - 2))) z := by
        have hd1 := diff_grad_gt_two hq_gt2 (v.g k + z * d k)
        have hd2 : HasDerivAt (fun r : ℝ ↦ v.g k + r * d k) (d k) z := by
          simpa using ((hasDerivAt_id' z).mul_const (d k)).const_add (v.g k)
        convert (hd1.comp z hd2).const_mul (d k) using 1
        · ext r; rfl
        · ring
      convert (HasDerivAt.fun_sum (u := univ) (fun k _ ↦ hterm k)).const_mul v.q using 1
      simp only [F'', mul_sum, mul_assoc]
    have hG : ∀ z, HasDerivAt G (G' z) z := by
      intro z
      have hp : 0 < 1 + z ^ 2 := by positivity
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * z) z := by
        simpa using ((hasDerivAt_id' z).pow 2).const_add (1 : ℝ)
      convert (hd1.rpow_const (p := v.q / 2) (.inl hp.ne')).const_mul v.G0 using 1
      simp only [G']; ring
    have hG' : ∀ z, HasDerivAt G' (G'' z) z := by
      intro z
      have hp : 0 < 1 + z ^ 2 := by positivity
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * z) z := by
        simpa using ((hasDerivAt_id' z).pow 2).const_add (1 : ℝ)
      have hd2 := hd1.rpow_const (p := v.q / 2 - 1) (.inl hp.ne')
      have hd3 := (hasDerivAt_id' z).mul hd2
      convert hd3.const_mul (v.q * v.G0) using 1
      · ext r; simp only [G', Pi.mul_apply]; ring
      · have hexp : (1 + z ^ 2) ^ (v.q / 2 - 1) = (1 + z ^ 2) ^ (v.q / 2 - 2) * (1 + z ^ 2) := by
          rw [← rpow_add_one hp.ne']; congr 1; ring
        have hexp2 : (v.q / 2 - 1) - 1 = v.q / 2 - 2 := by ring
        rw [hexp2, hexp]; simp only [G'']; ring
    have h0 : F 0 = G 0 := by
      simp only [F, G, Param.G0, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_rpow, mul_one]
      exact sum_congr rfl fun k _ ↦ by rw [abs_of_pos (v.g_pos k)]
    have h0' : F' 0 = G' 0 := by
      simp only [F', G', zero_mul, add_zero, mul_zero]
      have hgrad (k : Count 4) : AdderCube.grad v.q (v.g k) = v.g k ^ (v.q - 1) := by
        unfold AdderCube.grad
        rw [AdderSquare.sq_power, abs_of_pos (v.g_pos k), ← rpow_one_add' (v.g_pos k).le (by linarith)]
        congr 1; ring
      have hsum : ∑ k : Count 4, d k * AdderCube.grad v.q (v.g k) = 0 := by
        simp_rw [hgrad, d, add_mul, mul_assoc]
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
          ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
        have s1 : ∑ k : Count 4, h1 v k * v.g k ^ (v.q - 1) = 0 := by simpa [mul_comm] using sum_g_h1 v
        have s2 : ∑ k : Count 4, h2 v k * v.g k ^ (v.q - 1) = 0 := by simpa [mul_comm] using sum_g_h2 v
        have s3 : ∑ k : Count 4, h3 v k * v.g k ^ (v.q - 1) = 0 := by simpa [mul_comm] using sum_g_h3 v
        have s4 : ∑ k : Count 4, h4 v k * v.g k ^ (v.q - 1) = 0 := by simpa [mul_comm] using sum_g_h4 v
        rw [s1, s2, s3, s4]; ring
      rw [hsum, mul_zero]
    have h2z : ∀ z, F'' z ≤ G'' z := by
      intro z
      have hp : 0 < 1 + z ^ 2 := by positivity
      set R := Real.sqrt (1 + z ^ 2)
      have hR : 0 < R := Real.sqrt_pos.mpr hp
      have hR2 : R ^ 2 = 1 + z ^ 2 := Real.sq_sqrt hp.le
      let x := 1 / R
      let y := z / R
      have hxy : x ^ 2 + y ^ 2 = 1 := by
        simp only [x, y, div_pow, one_pow, ← add_div, hR2, div_self hp.ne']
      have hstep := h2_full u1 u2 u3 u4 x y hu hxy
      have hscale : 0 < v.q * R ^ (v.q - 2) := mul_pos v.q_pos (rpow_pos_of_pos hR _)
      have hmul := mul_le_mul_of_nonneg_left hstep hscale.le
      have hlhs :
          v.q * R ^ (v.q - 2) *
            ((v.q - 1) * ∑ k : Count 4, d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2)) =
            F'' z := by
        simp only [F'']
        rw [show v.q * R ^ (v.q - 2) * ((v.q - 1) * ∑ k : Count 4, d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2)) =
            v.q * (v.q - 1) * ∑ k : Count 4, d k ^ 2 * (R ^ (v.q - 2) * |x * v.g k + y * d k| ^ (v.q - 2)) by
          rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ by ring]
        congr 1; refine sum_congr rfl fun k _ ↦ ?_
        congr 1; rw [← mul_rpow hR.le (abs_nonneg _), ← abs_of_pos hR, ← abs_mul]
        congr 2; simp only [x, y]; field_simp [hR.ne']
      have hrhs :
          v.q * R ^ (v.q - 2) * (v.G0 * (x ^ 2 + (v.q - 1) * y ^ 2)) = G'' z := by
        have hRq : R ^ (v.q - 2) = (1 + z ^ 2) ^ (v.q / 2 - 1) := by
          rw [show R = (1 + z ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← rpow_mul hp.le]
          congr 1; ring
        have hexp : (1 + z ^ 2) ^ (v.q / 2 - 1) = (1 + z ^ 2) ^ (v.q / 2 - 2) * (1 + z ^ 2) := by
          rw [← rpow_add_one hp.ne']; congr 1; ring
        have hxy2 : x ^ 2 + (v.q - 1) * y ^ 2 = (1 + (v.q - 1) * z ^ 2) / (1 + z ^ 2) := by
          simp only [x, y, div_pow, one_pow, hR2]; field_simp [hp.ne']
        rw [hRq, hexp, hxy2]; simp only [G'']; field_simp [hp.ne']
      linarith only [hmul, hlhs, hrhs]
    exact le_of_second_deriv_le hF hG hF' hG' h0 h0' h2z t
  have hline : ∀ (s0 a1 a2 a3 a4 : ℝ),
      (∑ k : Count 4, |s0 * v.g k + a1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k| ^ v.q) ≤
        v.G0 * (s0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) ^ (v.q / 2) := by
    have hline_ne : ∀ (s0 a1 a2 a3 a4 : ℝ), s0 ≠ 0 →
        (∑ k : Count 4, |s0 * v.g k + a1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k| ^ v.q) ≤
          v.G0 * (s0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) ^ (v.q / 2) := by
      intro s0 a1 a2 a3 a4 hs
      by_cases ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = 0
      · have ha1 : a1 = 0 := by nlinarith [sq_nonneg a2, sq_nonneg a3, sq_nonneg a4]
        have ha2 : a2 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a3, sq_nonneg a4]
        have ha3 : a3 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a4]
        have ha4 : a4 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
        subst ha1 ha2 ha3 ha4
        simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
        have hl : (∑ k : Count 4, |s0 * v.g k| ^ v.q) = |s0| ^ v.q * v.G0 := by
          simp_rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_sum]
          congr 1; exact sum_congr rfl fun k _ ↦ by rw [abs_of_pos (v.g_pos k)]
        rw [hl, ← AdderSquare.sq_power, mul_comm]
      · set r := Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2)
        have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm ha))
        have hr2 : r ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 := Real.sq_sqrt (by positivity)
        have hu : (a1 / r) ^ 2 + (a2 / r) ^ 2 + (a3 / r) ^ 2 + (a4 / r) ^ 2 = 1 := by
          rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, hr2,
            div_self (by positivity : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 ≠ 0)]
        have hstep := hline_one (a1 / r) (a2 / r) (a3 / r) (a4 / r) (r / s0) hu
        have hs_pos : 0 < |s0| ^ v.q := rpow_pos_of_pos (abs_pos.mpr hs) _
        have hmul := mul_le_mul_of_nonneg_left hstep hs_pos.le
        have hlhs :
            |s0| ^ v.q * (∑ k : Count 4,
              |v.g k + r / s0 * (a1 / r * h1 v k + a2 / r * h2 v k + a3 / r * h3 v k + a4 / r * h4 v k)| ^ v.q) =
            ∑ k : Count 4, |s0 * v.g k + a1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k| ^ v.q := by
          rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
          rw [← mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
          congr 2; field_simp [hs, hr.ne']; ring
        have hrhs :
            |s0| ^ v.q * (v.G0 * (1 + (r / s0) ^ 2) ^ (v.q / 2)) =
              v.G0 * (s0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) ^ (v.q / 2) := by
          have hs2 : 0 < s0 ^ 2 := sq_pos_of_ne_zero hs
          rw [← AdderSquare.sq_power, mul_left_comm, ← mul_rpow hs2.le (by positivity)]
          congr 2; rw [div_pow, hr2]; field_simp [hs2.ne']; ring
        linarith only [hmul, hlhs, hrhs]
    intro s0 a1 a2 a3 a4
    by_cases hs : s0 = 0
    · subst hs
      have hcontL : Continuous (fun z : ℝ ↦
          ∑ k : Count 4, |z * v.g k + a1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k| ^ v.q) := by
        refine continuous_finsetSum _ fun k _ ↦ ?_
        exact Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr v.q_pos.le)
      have hcontR : Continuous (fun z : ℝ ↦ v.G0 * (z ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) ^ (v.q / 2)) := by
        refine continuous_const.mul ?_
        exact Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr (by positivity [v.q_pos]))
      have hL : Tendsto (fun z : ℝ ↦
          ∑ k : Count 4, |z * v.g k + a1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k| ^ v.q)
          (𝓝[≠] (0 : ℝ))
          (𝓝 (∑ k : Count 4, |0 * v.g k + a1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k| ^ v.q)) :=
        hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hR : Tendsto (fun z : ℝ ↦ v.G0 * (z ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) ^ (v.q / 2))
          (𝓝[≠] (0 : ℝ))
          (𝓝 (v.G0 * (0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) ^ (v.q / 2))) :=
        hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hL hR
        (eventually_nhdsWithin_of_forall fun z hz ↦ hline_ne z a1 a2 a3 a4 hz)
    · exact hline_ne s0 a1 a2 a3 a4 hs
  refine (κ6 v).bounded_of_dual v.a_gt_one v.q_gt_one v.holder_conj v.C_pos.le fun w ↦ ?_
  obtain ⟨s0, a1, a2, a3, a4, hnorm, hentry⟩ := κ6_dual_entry v hp1 hp2 hDp w
  simp_rw [hentry]
  rw [v.C_rpow_q]
  exact (hline s0 a1 a2 a3 a4).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hnorm (by positivity [v.q_pos])) v.G0_pos.le)

/-! ### 4. Rational stereographic parameterization, shifted matrix `N`, and 3-band gap bounds -/

def stereoF (u : ℝ) : ℝ := 2 * u / (1 + u ^ 2)
def stereoG (u : ℝ) : ℝ := (1 - u ^ 2) / (1 + u ^ 2)

theorem stereo_sq_sum (u : ℝ) : stereoF u ^ 2 + stereoG u ^ 2 = 1 := by
  unfold stereoF stereoG
  have h : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp [h]; ring

theorem exists_stereo_semi {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) :
    ∃ u : ℝ, -1 ≤ u ∧ u ≤ 1 ∧ (0 ≤ s → 0 ≤ u) ∧ c = stereoG u ∧ s = stereoF u := by
  have h1c : 0 < 1 + c := by linarith
  let u := s / (1 + c)
  have hs_le : |s| ≤ 1 + c := by
    have : s ^ 2 ≤ (1 + c) ^ 2 := by nlinarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' this h1c.le)
  have hu_abs : |u| ≤ 1 := by
    dsimp only [u]; rw [abs_div, abs_of_pos h1c]; exact (div_le_one h1c).mpr hs_le
  have h1u2 : 1 + u ^ 2 = 2 / (1 + c) := by
    dsimp only [u]; field_simp [h1c.ne']; linarith
  refine ⟨u, (abs_le.mp hu_abs).1, (abs_le.mp hu_abs).2,
    fun hs ↦ div_nonneg hs h1c.le, ?_, ?_⟩
  · unfold stereoG; rw [h1u2]; dsimp only [u]; field_simp [h1c.ne']; linarith
  · unfold stereoF; rw [h1u2]; dsimp only [u]; field_simp [h1c.ne']

theorem exists_stereo_S2_half {v2 v3 v4 : ℝ} (hv : v2 ^ 2 + v3 ^ 2 + v4 ^ 2 = 1) (hv3 : 0 ≤ v3) :
    ∃ w z : ℝ, -1 ≤ w ∧ w ≤ 1 ∧ -1 ≤ z ∧ z ≤ 1 ∧
      v2 = stereoF w ∧ v3 = stereoG w * stereoG z ∧ v4 = stereoG w * stereoF z := by
  set ρw := Real.sqrt (v3 ^ 2 + v4 ^ 2)
  have hρw0 : 0 ≤ ρw := Real.sqrt_nonneg _
  have hρw2 : ρw ^ 2 = v3 ^ 2 + v4 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨w, hwL, hwR, _, hgw, hfw⟩ := exists_stereo_semi (c := ρw) (s := v2) (by linarith) hρw0
  by_cases h0 : ρw = 0
  · have hv34 : v3 ^ 2 + v4 ^ 2 = 0 := by rw [← hρw2, h0, zero_pow (by norm_num)]
    have hv3_0 : v3 = 0 := by nlinarith [sq_nonneg v4]
    have hv4_0 : v4 = 0 := by nlinarith [sq_nonneg v3]
    refine ⟨w, 0, hwL, hwR, by norm_num, by norm_num, hfw, ?_, ?_⟩
    · rw [← hgw, h0, hv3_0, zero_mul]
    · rw [← hgw, h0, hv4_0, zero_mul]
  · have hρw_pos : 0 < ρw := lt_of_le_of_ne hρw0 (Ne.symm h0)
    have hunit : (v3 / ρw) ^ 2 + (v4 / ρw) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hρw2, div_self (pow_ne_zero 2 hρw_pos.ne')]
    obtain ⟨z, hzL, hzR, _, hgz, hfz⟩ := exists_stereo_semi hunit (div_nonneg hv3 hρw_pos.le)
    refine ⟨w, z, hwL, hwR, hzL, hzR, hfw, ?_, ?_⟩
    · rw [← hgw, ← hgz, mul_div_cancel₀ _ hρw_pos.ne']
    · rw [← hgw, ← hfz, mul_div_cancel₀ _ hρw_pos.ne']

/-- Weight `wtR3 v k = (ways k : ℝ) / (16 * v.g k) = Regime2c.gsG0 v k`. -/
def wtR3 (v : Param) (k : Count 4) : ℝ := (ways k : ℝ) / (16 * v.g k)

theorem wtR3_eq_gsG0 (v : Param) (k : Count 4) : wtR3 v k = Regime2c.gsG0 v k := by
  have hZ : v.Z ≠ 0 := v.Z_pos.ne'
  have ht1 : v.t1 ≠ 0 := v.t1_pos.ne'
  have ht2 : v.t2 ≠ 0 := v.t2_pos.ne'
  fin_cases k <;>
    dsimp [wtR3, Regime2c.gsG0, Param.g, Param.c, ways, Nat.choose] <;>
    field_simp [hZ, ht1, ht2] <;> ring

theorem wtR3_pos (v : Param) (k : Count 4) : 0 < wtR3 v k := by
  unfold wtR3
  have hg : 0 < v.g k := v.g_pos k
  have hw : (0 : ℝ) < (ways k : ℝ) := by
    fin_cases k <;> simp [ways, Nat.choose]
  positivity

/-- Stereographic + `k ↔ 4 - k` symmetry reduction of `κ6.Bounded v.a v.C` for `b < 1`. -/
theorem bounded_of_κ6_stereo (v : Param) (hb_lt : v.b < 1)
    (hp1 : 0 < p1R3 v) (hp2 : 0 < p2R3 v) (hDp : 0 < Dpoly v)
    (hst : ∀ (u1 ρ w z t : ℝ),
      u1 ^ 2 + ρ ^ 2 = 1 → 0 ≤ ρ → -1 ≤ w → w ≤ 1 → -1 ≤ z → z ≤ 1 → 0 ≤ t → t ≤ 1 →
      let s := (1 - v.b) / v.b
      let v2 := stereoF w
      let v3 := stereoG w * stereoG z
      let v4 := stereoG w * stereoF z
      let x := stereoG t
      let y := stereoF t
      let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
      (1 + s) * ∑ k : Count 4, wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s ≤
        1 + s * y ^ 2) :
    (κ6 v).Bounded v.a v.C := by
  have hs_eq : v.q - 2 = (1 - v.b) / v.b := by
    have hb0 : v.b ≠ 0 := v.hb0.ne'
    have hbq := v.b_mul_q
    field_simp [hb0]; linarith
  have h1s_eq : v.q - 1 = 1 + (1 - v.b) / v.b := by linarith
  refine bounded_of_κ6_second_deriv v hb_lt hp1 hp2 hDp fun u1 u2 u3 u4 x y hu hxy hx0 hy0 ↦ ?_
  -- First reduce to u3 ≥ 0 by `k ↔ k.rev` reflection `(u3, u4) ↦ (-u3, -u4)`:
  have h_u3nn : ∀ a2 a3 a4 : ℝ, u1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = 1 → 0 ≤ a3 →
      (v.q - 1) * ∑ k : Count 4,
        (u1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k) ^ 2 *
        |x * v.g k + y * (u1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k)| ^ (v.q - 2) ≤
      v.G0 * (x ^ 2 + (v.q - 1) * y ^ 2) := by
    intro a2 a3 a4 ha ha3
    set ρ := Real.sqrt (a2 ^ 2 + a3 ^ 2 + a4 ^ 2)
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ2 : ρ ^ 2 = a2 ^ 2 + a3 ^ 2 + a4 ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨t, _, ht1, htnn, hxt, hyt⟩ := exists_stereo_semi hxy hx0
    have ht0 : 0 ≤ t := htnn hy0
    obtain ⟨v2, v3, v4, hv_unit, hv3_nn, ha2_eq, ha3_eq, ha4_eq⟩ :
        ∃ v2 v3 v4 : ℝ, v2 ^ 2 + v3 ^ 2 + v4 ^ 2 = 1 ∧ 0 ≤ v3 ∧
          a2 = ρ * v2 ∧ a3 = ρ * v3 ∧ a4 = ρ * v4 := by
      by_cases hρz : ρ = 0
      · have hsq0 : a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = 0 := by rw [← hρ2, hρz, zero_pow (by norm_num)]
        exact ⟨1, 0, 0, by norm_num, by norm_num,
          by nlinarith [sq_nonneg a3, sq_nonneg a4],
          by nlinarith [sq_nonneg a2, sq_nonneg a4],
          by nlinarith [sq_nonneg a2, sq_nonneg a3]⟩
      · have hρp : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
        refine ⟨a2 / ρ, a3 / ρ, a4 / ρ, ?_, div_nonneg ha3 hρp.le,
          (mul_div_cancel₀ _ hρp.ne').symm, (mul_div_cancel₀ _ hρp.ne').symm,
          (mul_div_cancel₀ _ hρp.ne').symm⟩
        rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hρ2, div_self (pow_ne_zero 2 hρp.ne')]
    obtain ⟨w, z, hwL, hwR, hzL, hzR, hv2, hv3, hv4⟩ := exists_stereo_S2_half hv_unit hv3_nn
    have hmain := hst u1 ρ w z t (by linarith) hρ0 hwL hwR hzL hzR ht0 ht1
    dsimp only at hmain
    rw [← hv2, ← hv3, ← hv4, ← hxt, ← hyt] at hmain
    have hd_eq (k : Count 4) :
        u1 * h1 v k + a2 * h2 v k + a3 * h3 v k + a4 * h4 v k =
        u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) := by
      rw [ha2_eq, ha3_eq, ha4_eq]; ring
    simp_rw [hd_eq]
    set d : Count 4 → ℝ := fun k ↦ u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
    have hG0 : 0 < v.G0 := v.G0_pos
    have hmul := mul_le_mul_of_nonneg_left hmain hG0.le
    have hrhs_eq : v.G0 * (1 + (1 - v.b) / v.b * y ^ 2) = v.G0 * (x ^ 2 + (v.q - 1) * y ^ 2) := by
      congr 1; rw [h1s_eq]; linarith
    have hlhs_eq :
        v.G0 * ((1 + (1 - v.b) / v.b) * ∑ k : Count 4, wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ ((1 - v.b) / v.b)) =
        (v.q - 1) * ∑ k : Count 4, d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2) := by
      rw [← hs_eq, show 1 + (v.q - 2) = v.q - 1 by ring, mul_left_comm v.G0 (v.q - 1), mul_sum]
      congr 1; refine sum_congr rfl fun k _ ↦ ?_
      have hgk : 0 < v.g k := v.g_pos k
      have hwt : v.G0 * wtR3 v k = v.g k ^ (v.q - 2) := by
        rw [wtR3_eq_gsG0, ← Regime2c.gsG0_eq]; field_simp [v.G0_pos.ne']
      calc v.G0 * (wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ (v.q - 2))
          = d k ^ 2 * (v.g k ^ (v.q - 2) * |x + y * (d k / v.g k)| ^ (v.q - 2)) := by
            rw [← hwt]; ring
        _ = d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2) := by
            congr 1
            rw [← abs_of_pos hgk, ← mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
            rw [abs_of_pos hgk]; congr 2; field_simp [hgk.ne']
    linarith only [hmul, hlhs_eq, hrhs_eq]
  rcases le_total 0 u3 with hu3 | hu3
  · exact h_u3nn u2 u3 u4 hu hu3
  · have hstep := h_u3nn u2 (-u3) (-u4) (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) hstep
    congr 1
    simp only [sum_count4, Param.g, h1, h2, h2Poly, h3, h4, rowI1, rowI2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e04 :
        u1 * sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (9 * (v.t2 ^ 2 + v.t2) - 16 * v.t1 ^ 2 - 2)) +
          u3 * (Real.sqrt (p1R3 v) * -(Real.sqrt 3 / 2)) + u4 * (Real.sqrt (p2R3 v) * (Real.sqrt 3 / 2)) =
        u1 * sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (9 * (v.t2 ^ 2 + v.t2) - 16 * v.t1 ^ 2 - 2)) +
          -u3 * (Real.sqrt (p1R3 v) * (Real.sqrt 3 / 2)) + -u4 * (Real.sqrt (p2R3 v) * -(Real.sqrt 3 / 2)) := by ring
    have e13 :
        u1 * -sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (9 * (v.t2 ^ 2 + v.t2) - 20 * v.t1 ^ 2 + 2)) +
          u3 * (Real.sqrt (p1R3 v) * -(Real.sqrt 3 / 2)) + u4 * (Real.sqrt (p2R3 v) * -(Real.sqrt 3 / 2)) =
        u1 * -sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (9 * (v.t2 ^ 2 + v.t2) - 20 * v.t1 ^ 2 + 2)) +
          -u3 * (Real.sqrt (p1R3 v) * (Real.sqrt 3 / 2)) + -u4 * (Real.sqrt (p2R3 v) * (Real.sqrt 3 / 2)) := by ring
    have e22 :
        u1 * sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (32 * v.t1 ^ 2 - 15 * (v.t2 ^ 2 + v.t2) - 2)) +
          u3 * (Real.sqrt (p1R3 v) * 0) + u4 * (Real.sqrt (p2R3 v) * 0) =
        u1 * sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (32 * v.t1 ^ 2 - 15 * (v.t2 ^ 2 + v.t2) - 2)) +
          -u3 * (Real.sqrt (p1R3 v) * 0) + -u4 * (Real.sqrt (p2R3 v) * 0) := by ring
    have e31 :
        u1 * -sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (9 * (v.t2 ^ 2 + v.t2) - 20 * v.t1 ^ 2 + 2)) +
          u3 * (Real.sqrt (p1R3 v) * (Real.sqrt 3 / 2)) + u4 * (Real.sqrt (p2R3 v) * (Real.sqrt 3 / 2)) =
        u1 * -sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (9 * (v.t2 ^ 2 + v.t2) - 20 * v.t1 ^ 2 + 2)) +
          -u3 * (Real.sqrt (p1R3 v) * -(Real.sqrt 3 / 2)) + -u4 * (Real.sqrt (p2R3 v) * -(Real.sqrt 3 / 2)) := by ring
    have e40 :
        u1 * sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (9 * (v.t2 ^ 2 + v.t2) - 16 * v.t1 ^ 2 - 2)) +
          u3 * (Real.sqrt (p1R3 v) * (Real.sqrt 3 / 2)) + u4 * (Real.sqrt (p2R3 v) * -(Real.sqrt 3 / 2)) =
        u1 * sig1 v + u2 * (v.c / (6 * Real.sqrt (2 * Dpoly v)) * (9 * (v.t2 ^ 2 + v.t2) - 16 * v.t1 ^ 2 - 2)) +
          -u3 * (Real.sqrt (p1R3 v) * -(Real.sqrt 3 / 2)) + -u4 * (Real.sqrt (p2R3 v) * (Real.sqrt 3 / 2)) := by ring
    rw [e04, e13, e22, e31, e40]
    ring

/-! ### 5. Exact non-singular shifted matrix `N`, exponential tangent gap, and 3-band bounds -/

def Gmat (v : Param) (f1 f2 : Count 4 → ℝ) : ℝ :=
  ∑ k : Count 4, wtR3 v k * f1 k * f2 k

def N00 (v : Param) : ℝ :=
  (1 - Gmat v (h1 v) (h1 v)) / ((1 - v.b) / v.b) - Gmat v (h1 v) (h1 v)

def N01 (v : Param) : ℝ :=
  (-Gmat v (h1 v) (h2 v)) / ((1 - v.b) / v.b) - Gmat v (h1 v) (h2 v)

def N11 (v : Param) : ℝ :=
  (1 - Gmat v (h2 v) (h2 v)) / ((1 - v.b) / v.b) - Gmat v (h2 v) (h2 v)

def N22 (v : Param) : ℝ :=
  (1 - Gmat v (h3 v) (h3 v)) / ((1 - v.b) / v.b) - Gmat v (h3 v) (h3 v)

def N23 (v : Param) : ℝ :=
  (-Gmat v (h3 v) (h4 v)) / ((1 - v.b) / v.b) - Gmat v (h3 v) (h4 v)

def N33 (v : Param) : ℝ :=
  (1 - Gmat v (h4 v) (h4 v)) / ((1 - v.b) / v.b) - Gmat v (h4 v) (h4 v)

/-- Exact non-singular algebraic formulas for `(δ_{ij} - Gmat_{ij}) / s` (`s = (1 - b) / b > 0`),
eliminating the `1 / (1 - b)` singularity via `d1 = (4 - t1) / (1 - b)` and `d2 = (6 - t2) / (1 - b)`. -/
theorem shifted_matrix_formulas (v : Param) (hb_lt : v.b < 1)
    (hp1 : 0 < p1R3 v) (hp2 : 0 < p2R3 v) (hDp : 0 < Dpoly v) :
    let eps := 1 - v.b
    let s := eps / v.b
    let d1 := (4 - v.t1) / eps
    let d2 := (6 - v.t2) / eps
    let Q22_1 := 16 * v.t1 ^ 2 * v.t2 + 192 * v.t1 ^ 2 - 24 * v.t1 * v.t2 ^ 2 -
      96 * v.t1 * v.t2 + 672 * v.t1 + 9 * v.t2 ^ 3 - 129 * v.t2 ^ 2 - 400 * v.t2 + 2700
    let Q22_2 := 36 * (2 * v.t2 ^ 2 - v.t2 - 50)
    (1 - Gmat v (h3 v) (h3 v)) / s = v.b * d1 * (v.t1 + 1) / (6 * v.t1) ∧
    (1 - Gmat v (h4 v) (h4 v)) / s =
      v.b * (2 * d2 * (v.t1 + 4) - d1 * (3 * v.t1 + 13)) / (2 * v.t1) ∧
    (-Gmat v (h3 v) (h4 v)) / s =
      -(v.b * d1 * Real.sqrt (3 * (v.t1 - 1) * (1 - 3 * v.t1 + 2 * v.t2)) / (6 * v.t1)) ∧
    (1 - Gmat v (h2 v) (h2 v)) / s =
      v.b * (4 * v.t1 + 3 * v.t2 + 1) * (d1 * Q22_1 + d2 * Q22_2) /
        (72 * v.t1 * v.t2 * Dpoly v) ∧
    (-Gmat v (h1 v) (h2 v)) / s =
      v.b * Real.sqrt (p0R3 v * p1R3 v * p2R3 v) * (4 * v.t1 + 3 * v.t2 + 1) ^ 2 *
        (3 * d1 * (v.t2 + 2) * (v.t2 - 1) - 4 * d2 * (v.t1 ^ 2 - 1)) /
        (2048 * v.t1 * v.t2 * Dpoly v) := by
  have heps : 0 < 1 - v.b := by linarith
  have hb0 : 0 < v.b := v.hb0
  have hc : 0 < v.c := v.c_pos
  have hZ : 0 < v.Z := v.Z_pos
  have ht1 : 0 < v.t1 := v.t1_pos
  have ht2 : 0 < v.t2 := v.t2_pos
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsp1 : Real.sqrt (p1R3 v) ^ 2 = p1R3 v := Real.sq_sqrt hp1.le
  have hsp2 : Real.sqrt (p2R3 v) ^ 2 = p2R3 v := Real.sq_sqrt hp2.le
  have hs2Dp_pos : 0 < Real.sqrt (2 * Dpoly v) := Real.sqrt_pos.mpr (by positivity)
  have hs2Dp : Real.sqrt (2 * Dpoly v) ^ 2 = 2 * Dpoly v := Real.sq_sqrt (by positivity)
  have ht1_gt1 : 0 < v.t1 - 1 := by
    unfold p1R3 at hp1
    have : 0 < 16 * v.c := by positivity
    nlinarith
  have hp2_core : 0 < 1 - 3 * v.t1 + 2 * v.t2 := by
    unfold p2R3 at hp2
    have : 0 < 16 * v.c := by positivity
    nlinarith
  dsimp only
  have hc_def : v.c = 16 / (2 + 8 * v.t1 + 6 * v.t2) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- M33 / s
    have hg33 : Gmat v (h3 v) (h3 v) = (3 * p1R3 v / (32 * v.c * v.t1)) * (v.t1 + 4) := by
      unfold Gmat h3; rw [sum_count4]
      simp only [wtR3, ways, Nat.choose, Param.g, rowI1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      set r1 := Real.sqrt (p1R3 v); set r3 := Real.sqrt 3
      have e1 : r1 ^ 2 = p1R3 v := hsp1
      have e3 : r3 ^ 2 = 3 := hs3
      field_simp [hc.ne', ht1.ne', ht2.ne']
      ring_nf; rw [e1, e3]; ring
    rw [hg33]; unfold p1R3
    field_simp [hc.ne', ht1.ne', heps.ne', hb0.ne']; ring
  · -- M44 / s
    have hg44 : Gmat v (h4 v) (h4 v) = (3 * p2R3 v / (32 * v.c * v.t1)) * (v.t1 + 4) := by
      unfold Gmat h4; rw [sum_count4]
      simp only [wtR3, ways, Nat.choose, Param.g, rowI2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      set r2 := Real.sqrt (p2R3 v); set r3 := Real.sqrt 3
      have e2 : r2 ^ 2 = p2R3 v := hsp2
      have e3 : r3 ^ 2 = 3 := hs3
      field_simp [hc.ne', ht1.ne', ht2.ne']
      ring_nf; rw [e2, e3]; ring
    rw [hg44]; unfold p2R3
    field_simp [hc.ne', ht1.ne', heps.ne', hb0.ne']; ring
  · -- M34 / s
    have hg34 : Gmat v (h3 v) (h4 v) =
        (3 * Real.sqrt (p1R3 v) * Real.sqrt (p2R3 v) / (32 * v.c * v.t1)) * (4 - v.t1) := by
      unfold Gmat h3 h4; rw [sum_count4]
      simp only [wtR3, ways, Nat.choose, Param.g, rowI1, rowI2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      set r3 := Real.sqrt 3
      have e3 : r3 ^ 2 = 3 := hs3
      field_simp [hc.ne', ht1.ne', ht2.ne']
      ring_nf; rw [e3]; ring
    have hrad : Real.sqrt (p1R3 v) * Real.sqrt (p2R3 v) =
        (16 * v.c / 9) * Real.sqrt (3 * (v.t1 - 1) * (1 - 3 * v.t1 + 2 * v.t2)) := by
      rw [← Real.sqrt_mul hp1.le]
      have hpos : 0 ≤ 16 * v.c / 9 := by positivity
      rw [← Real.sqrt_sq hpos, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; unfold p1R3 p2R3; ring
    rw [hg34, mul_assoc 3, hrad]
    field_simp [hc.ne', ht1.ne', heps.ne', hb0.ne']; ring
  · -- M22 / s
    have hg22 : Gmat v (h2 v) (h2 v) =
        (v.c / (1152 * v.t1 * v.t2 * Dpoly v)) *
          (2 * v.t1 * v.t2 * h2Poly v 0 ^ 2 + 8 * v.t2 * h2Poly v 1 ^ 2 + 6 * v.t1 * h2Poly v 2 ^ 2) := by
      unfold Gmat h2; rw [sum_count4]
      simp only [wtR3, ways, Nat.choose, Param.g,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h40 : h2Poly v 4 = h2Poly v 0 := rfl
      have h31 : h2Poly v 3 = h2Poly v 1 := rfl
      rw [h40, h31]
      set s2 := Real.sqrt (2 * Dpoly v)
      have es2 : s2 ^ 2 = 2 * Dpoly v := hs2Dp
      have hs2_ne : s2 ≠ 0 := hs2Dp_pos.ne'
      field_simp [hc.ne', ht1.ne', ht2.ne', hs2_ne, hDp.ne']
      ring_nf; rw [es2]; ring
    rw [hg22]
    simp only [h2Poly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hc_def]
    have hZ_eq : 2 + 8 * v.t1 + 6 * v.t2 = v.Z := rfl
    have hZ_ne : (2 + 8 * v.t1 + 6 * v.t2 : ℝ) ≠ 0 := hZ.ne'
    field_simp [hZ_ne, ht1.ne', ht2.ne', hDp.ne', heps.ne', hb0.ne']
    unfold Dpoly; ring
  · -- M12 / s
    have hg12 : Gmat v (h1 v) (h2 v) =
        (sig1 v / (96 * v.t1 * v.t2 * Real.sqrt (2 * Dpoly v))) *
          (2 * v.t1 * v.t2 * h2Poly v 0 - 8 * v.t2 * h2Poly v 1 + 6 * v.t1 * h2Poly v 2) := by
      unfold Gmat h1 h2; rw [sum_count4]
      simp only [wtR3, ways, Nat.choose, Param.g,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h40 : h2Poly v 4 = h2Poly v 0 := rfl
      have h31 : h2Poly v 3 = h2Poly v 1 := rfl
      rw [h40, h31]
      have hs2_ne : Real.sqrt (2 * Dpoly v) ≠ 0 := hs2Dp_pos.ne'
      field_simp [hc.ne', ht1.ne', ht2.ne', hs2_ne]; ring
    have hsig_mul : sig1 v / Real.sqrt (2 * Dpoly v) =
        (3 / (16 * v.c * Dpoly v)) * Real.sqrt (p0R3 v * p1R3 v * p2R3 v) := by
      unfold sig1 DR3
      have hp0_pos : 0 < p0R3 v := p0R3_pos v
      have h2Dp_nn : 0 ≤ 2 * Dpoly v := by linarith
      rw [Real.sqrt_div (by positivity), div_div, ← Real.sqrt_mul (by positivity)]
      have hden_sq : (128 / 9 : ℝ) * v.c ^ 2 * Dpoly v * (2 * Dpoly v) =
          ((16 / 3 : ℝ) * v.c * Dpoly v) ^ 2 := by ring
      rw [hden_sq, Real.sqrt_sq (by positivity)]
      field_simp [hc.ne', hDp.ne']
    have hg12' : Gmat v (h1 v) (h2 v) =
        ((sig1 v / Real.sqrt (2 * Dpoly v)) / (96 * v.t1 * v.t2)) *
          (2 * v.t1 * v.t2 * h2Poly v 0 - 8 * v.t2 * h2Poly v 1 + 6 * v.t1 * h2Poly v 2) := by
      rw [hg12]; ring
    rw [hg12', hsig_mul]
    simp only [h2Poly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hc_def]
    have hZ_ne : (2 + 8 * v.t1 + 6 * v.t2 : ℝ) ≠ 0 := hZ.ne'
    field_simp [hZ_ne, ht1.ne', ht2.ne', hDp.ne', heps.ne', hb0.ne']
    ring

/-- Block-orthogonality of even (`h₁, h₂`) and odd (`h₃, h₄`) vectors under `wtR3`,
giving the exact quadratic-form identity `(1 + s) ∑ wt_k d_k² = 1 - s (uᵀ N u)`. -/
theorem sum_wt_d_sq_shifted (v : Param) (hb_lt : v.b < 1)
    {u1 ρ v2 v3 v4 : ℝ} (hu : u1 ^ 2 + ρ ^ 2 = 1) (hv : v2 ^ 2 + v3 ^ 2 + v4 ^ 2 = 1) :
    let s := (1 - v.b) / v.b
    let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
    (1 + s) * ∑ k : Count 4, wtR3 v k * d k ^ 2 =
      1 - s * (N00 v * u1 ^ 2 + 2 * N01 v * u1 * ρ * v2 +
        ρ ^ 2 * (N11 v * v2 ^ 2 + N22 v * v3 ^ 2 + 2 * N23 v * v3 * v4 + N33 v * v4 ^ 2)) := by
  have hs : 0 < (1 - v.b) / v.b := div_pos (by linarith) v.hb0
  have h13 : Gmat v (h1 v) (h3 v) = 0 := by
    unfold Gmat h1 h3; rw [sum_count4]
    simp only [wtR3, ways, Nat.choose, Param.g, rowI1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h14 : Gmat v (h1 v) (h4 v) = 0 := by
    unfold Gmat h1 h4; rw [sum_count4]
    simp only [wtR3, ways, Nat.choose, Param.g, rowI2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h23 : Gmat v (h2 v) (h3 v) = 0 := by
    unfold Gmat h2 h3; rw [sum_count4]
    simp only [wtR3, ways, Nat.choose, Param.g, h2Poly, rowI1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h24 : Gmat v (h2 v) (h4 v) = 0 := by
    unfold Gmat h2 h4; rw [sum_count4]
    simp only [wtR3, ways, Nat.choose, Param.g, h2Poly, rowI2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  dsimp only
  have hexp :
      (∑ k : Count 4, wtR3 v k * (u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)) ^ 2) =
      u1 ^ 2 * Gmat v (h1 v) (h1 v) + 2 * u1 * ρ * v2 * Gmat v (h1 v) (h2 v) +
      ρ ^ 2 * (v2 ^ 2 * Gmat v (h2 v) (h2 v) + v3 ^ 2 * Gmat v (h3 v) (h3 v) +
        2 * v3 * v4 * Gmat v (h3 v) (h4 v) + v4 ^ 2 * Gmat v (h4 v) (h4 v)) +
      2 * u1 * ρ * v3 * Gmat v (h1 v) (h3 v) + 2 * u1 * ρ * v4 * Gmat v (h1 v) (h4 v) +
      2 * ρ ^ 2 * v2 * v3 * Gmat v (h2 v) (h3 v) + 2 * ρ ^ 2 * v2 * v4 * Gmat v (h2 v) (h4 v) := by
    unfold Gmat; rw [sum_count4, sum_count4, sum_count4, sum_count4, sum_count4,
      sum_count4, sum_count4, sum_count4, sum_count4, sum_count4, sum_count4]; ring
  rw [hexp, h13, h14, h23, h24]
  unfold N00 N01 N11 N22 N23 N33
  set s := (1 - v.b) / v.b
  have hs_ne : s ≠ 0 := hs.ne'
  have hnorm1 : u1 ^ 2 + ρ ^ 2 * (v2 ^ 2 + v3 ^ 2 + v4 ^ 2) = 1 := by rw [hv]; linarith
  field_simp [hs_ne]
  linear_combination hnorm1

/-- Exponential tangent upper bound on `(1 + s) |z|^s` at `r = exp (m / 20)` for `s ∈ (0, 1]`. -/
theorem exp_tangent_pointwise {s z : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (m : ℤ) :
    let tb := (1 + s) / 2 * Real.exp ((m : ℝ) * (s - 2) / 40)
    let rs2m1_s := (Real.exp ((m : ℝ) * s / 40) - 1) / s
    let dab := (1 + s) * (rs2m1_s * (1 - s / 2) + (Real.exp ((m : ℝ) * (s - 2) / 40) - 1) / 2)
    (1 + s) * |z| ^ s ≤ (1 + s) + s * (dab + tb * (z ^ 2 - 1)) := by
  dsimp only
  set r := Real.exp ((m : ℝ) / 20)
  have hr : 0 < r := Real.exp_pos _
  have h1 := Regime2c.rpow_le_quad_tangent hr hs0.le hs1 z
  have hrs2 : r ^ (s / 2) = Real.exp ((m : ℝ) * s / 40) := by
    dsimp only [r]; rw [← Real.exp_mul]; congr 1; ring
  have hrsm1 : r ^ (s / 2 - 1) = Real.exp ((m : ℝ) * (s - 2) / 40) := by
    dsimp only [r]; rw [← Real.exp_mul]; congr 1; ring
  rw [hrs2, hrsm1] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + s)
  refine hmul.trans_eq ?_
  field_simp [hs0.ne']; ring

/-- Master non-singular tangent gap reduction: if `0 ≤ Gap` for ANY per-`k` integer radii `m k`,
then the stereographic inequality holds at `(u1, ρ, w, z, t)`. -/
theorem stereo_of_tangent_gap_nonneg (v : Param) (hb7 : 7 / 10 ≤ v.b) (hb_lt : v.b < 1)
    {u1 ρ v2 v3 v4 x y : ℝ} (hu : u1 ^ 2 + ρ ^ 2 = 1) (hv : v2 ^ 2 + v3 ^ 2 + v4 ^ 2 = 1)
    (m : Count 4 → ℤ)
    (hgap :
      let s := (1 - v.b) / v.b
      let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
      let tb (k : Count 4) := (1 + s) / 2 * Real.exp ((m k : ℝ) * (s - 2) / 40)
      let dab (k : Count 4) := (1 + s) * (((Real.exp ((m k : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
        (Real.exp ((m k : ℝ) * (s - 2) / 40) - 1) / 2)
      0 ≤ y ^ 2 + (N00 v * u1 ^ 2 + 2 * N01 v * u1 * ρ * v2 +
          ρ ^ 2 * (N11 v * v2 ^ 2 + N22 v * v3 ^ 2 + 2 * N23 v * v3 * v4 + N33 v * v4 ^ 2)) -
        ∑ k : Count 4, wtR3 v k * d k ^ 2 * (dab k + tb k * ((x + y * (d k / v.g k)) ^ 2 - 1))) :
    let s := (1 - v.b) / v.b
    let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
    (1 + s) * ∑ k : Count 4, wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s ≤
      1 + s * y ^ 2 := by
  dsimp only at hgap ⊢
  set s := (1 - v.b) / v.b
  have hs0 : 0 < s := div_pos (by linarith) v.hb0
  have hs1 : s ≤ 1 := by
    dsimp only [s]; rw [div_le_one v.hb0]; linarith
  set d : Count 4 → ℝ := fun k ↦ u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
  set tb : Count 4 → ℝ := fun k ↦ (1 + s) / 2 * Real.exp ((m k : ℝ) * (s - 2) / 40)
  set dab : Count 4 → ℝ := fun k ↦ (1 + s) * (((Real.exp ((m k : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
    (Real.exp ((m k : ℝ) * (s - 2) / 40) - 1) / 2)
  have hsum_le :
      (1 + s) * ∑ k : Count 4, wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s ≤
      (1 + s) * (∑ k : Count 4, wtR3 v k * d k ^ 2) +
      s * ∑ k : Count 4, wtR3 v k * d k ^ 2 * (dab k + tb k * ((x + y * (d k / v.g k)) ^ 2 - 1)) := by
    rw [mul_sum]
    have hterm : ∀ k ∈ (univ : Finset (Count 4)),
        (1 + s) * (wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s) ≤
        (1 + s) * (wtR3 v k * d k ^ 2) +
          s * (wtR3 v k * d k ^ 2 * (dab k + tb k * ((x + y * (d k / v.g k)) ^ 2 - 1))) := by
      intro k _
      have hwdk : 0 ≤ wtR3 v k * d k ^ 2 := mul_nonneg (wtR3_pos v k).le (sq_nonneg _)
      have hpt : (1 + s) * |x + y * (d k / v.g k)| ^ s ≤
          (1 + s) + s * (dab k + tb k * ((x + y * (d k / v.g k)) ^ 2 - 1)) :=
        exp_tangent_pointwise (z := x + y * (d k / v.g k)) hs0 hs1 (m k)
      have hm := mul_le_mul_of_nonneg_left hpt hwdk
      linarith [show wtR3 v k * d k ^ 2 * ((1 + s) * |x + y * (d k / v.g k)| ^ s) =
          (1 + s) * (wtR3 v k * d k ^ 2 * |x + y * (d k / v.g k)| ^ s) by ring,
        show wtR3 v k * d k ^ 2 * ((1 + s) + s * (dab k + tb k * ((x + y * (d k / v.g k)) ^ 2 - 1))) =
          (1 + s) * (wtR3 v k * d k ^ 2) +
            s * (wtR3 v k * d k ^ 2 * (dab k + tb k * ((x + y * (d k / v.g k)) ^ 2 - 1))) by ring]
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hshift := sum_wt_d_sq_shifted v hb_lt hu hv
  dsimp only at hshift
  rw [hshift] at hsum_le
  have hgap_s := mul_nonneg hs0.le hgap
  linarith

/-! #### Algebraic 3-band bounds (`|u1| ≥ 20/29` and `|u1| ≤ 8/17`) -/

/-- Positive definiteness of the `3 × 3` perpendicular block `N_perp = N11 ⊕ [N22, N23; N23, N33]`. -/
theorem nperp_nonneg {N11_v N22_v N23_v N33_v v2 v3 v4 : ℝ}
    (h11 : 0 < N11_v) (h22 : 0 < N22_v) (hdet : 0 < N22_v * N33_v - N23_v ^ 2) :
    0 ≤ N11_v * v2 ^ 2 + N22_v * v3 ^ 2 + 2 * N23_v * v3 * v4 + N33_v * v4 ^ 2 := by
  have h2x2 : 0 ≤ N22_v * (N22_v * v3 ^ 2 + 2 * N23_v * v3 * v4 + N33_v * v4 ^ 2) := by
    have : N22_v * (N22_v * v3 ^ 2 + 2 * N23_v * v3 * v4 + N33_v * v4 ^ 2) =
        (N22_v * v3 + N23_v * v4) ^ 2 + (N22_v * N33_v - N23_v ^ 2) * v4 ^ 2 := by ring
    rw [this]; positivity
  have h2x2' : 0 ≤ N22_v * v3 ^ 2 + 2 * N23_v * v3 * v4 + N33_v * v4 ^ 2 :=
    nonneg_of_mul_nonneg_right h2x2 h22
  nlinarith [sq_nonneg v2]

private theorem sum_quad_hi_expand (wt f1 f2 f3 f4 : Count 4 → ℝ) (u1 ρ v2 v3 v4 : ℝ) :
    (∑ k : Count 4, wt k * (u1 * f1 k + ρ * (v2 * f2 k + v3 * f3 k + v4 * f4 k)) ^ 2) =
    u1 ^ 2 * (∑ k : Count 4, wt k * f1 k * f1 k) +
    2 * u1 * ρ * v2 * (∑ k : Count 4, wt k * f1 k * f2 k) +
    ρ ^ 2 * (∑ k : Count 4, wt k * (v2 * f2 k + v3 * f3 k + v4 * f4 k) ^ 2) +
    2 * u1 * ρ * v3 * (∑ k : Count 4, wt k * f1 k * f3 k) +
    2 * u1 * ρ * v4 * (∑ k : Count 4, wt k * f1 k * f4 k) := by
  rw [sum_count4, sum_count4, sum_count4, sum_count4, sum_count4, sum_count4]; ring

private theorem Gmat_h1_h3 (v : Param) : Gmat v (h1 v) (h3 v) = 0 := by
  unfold Gmat h1 h3; rw [sum_count4]
  dsimp [wtR3, ways, Nat.choose, Param.g, rowI1]; ring

private theorem Gmat_h1_h4 (v : Param) : Gmat v (h1 v) (h4 v) = 0 := by
  unfold Gmat h1 h4; rw [sum_count4]
  dsimp [wtR3, ways, Nat.choose, Param.g, rowI2]; ring

/-- Band A (`|u1| ≥ 20/29`, `ρ ≤ 21/29`) deterministic bound on `|d k|` and `∑ wt_k d_k²`. -/
theorem band_hi_u1_bounds (v : Param) (hb_lt : v.b < 1) {u1 ρ v2 v3 v4 : ℝ}
    (hu : u1 ^ 2 + ρ ^ 2 = 1) (hρ0 : 0 ≤ ρ) (hv : v2 ^ 2 + v3 ^ 2 + v4 ^ 2 = 1)
    (hu1_ge : (20 / 29 : ℝ) ≤ |u1|)
    (hN00 : 0 ≤ N00 v) (hN11 : 0 < N11 v) (hN22 : 0 < N22 v)
    (hdet : 0 < N22 v * N33 v - N23 v ^ 2) :
    let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
    (400 / 841 : ℝ) * N00 v - |N01 v| ≤
      N00 v * u1 ^ 2 + 2 * N01 v * u1 * ρ * v2 +
        ρ ^ 2 * (N11 v * v2 ^ 2 + N22 v * v3 ^ 2 + 2 * N23 v * v3 * v4 + N33 v * v4 ^ 2) ∧
    (∀ k : Count 4, |d k| ≤ sig1 v + (21 / 29 : ℝ) * Real.sqrt (h2 v k ^ 2 + h3 v k ^ 2 + h4 v k ^ 2)) ∧
    (∑ k : Count 4, wtR3 v k * d k ^ 2) ≤
      (441 / 841 : ℝ) + (400 / 841 : ℝ) * Gmat v (h1 v) (h1 v) + |Gmat v (h1 v) (h2 v)| := by
  have hu1_sq : (400 / 841 : ℝ) ≤ u1 ^ 2 := by nlinarith [sq_abs u1]
  have hρ2_le : ρ ^ 2 ≤ 441 / 841 := by linarith
  have hρ_le : ρ ≤ 21 / 29 := by nlinarith
  have hu1_le1 : |u1| ≤ 1 := by
    have : u1 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ρ]
    exact abs_le.mpr (abs_le_of_sq_le_sq' this (by norm_num))
  have hv2_le1 : |v2| ≤ 1 := by
    have : v2 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg v3, sq_nonneg v4]
    exact abs_le.mpr (abs_le_of_sq_le_sq' this (by norm_num))
  have h2u1ρ : 2 * |u1 * ρ * v2| ≤ 1 := by
    have h1 : 2 * (|u1| * ρ) ≤ 1 := by nlinarith [sq_nonneg (|u1| - ρ), sq_abs u1]
    rw [abs_mul, abs_mul, abs_of_nonneg hρ0]
    calc 2 * (|u1| * ρ * |v2|) = (2 * (|u1| * ρ)) * |v2| := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 hv2_le1 (abs_nonneg _) (by norm_num)
      _ = 1 := mul_one 1
  refine ⟨?_, ?_, ?_⟩
  · have hnp := nperp_nonneg (v2 := v2) (v3 := v3) (v4 := v4) hN11 hN22 hdet
    have hcross : -|N01 v| ≤ 2 * N01 v * u1 * ρ * v2 := by
      have : |2 * N01 v * u1 * ρ * v2| ≤ |N01 v| := by
        calc |2 * N01 v * u1 * ρ * v2| = |N01 v| * (2 * |u1 * ρ * v2|) := by
              rw [show 2 * N01 v * u1 * ρ * v2 = N01 v * (2 * (u1 * ρ * v2)) by ring,
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |N01 v| * 1 := mul_le_mul_of_nonneg_left h2u1ρ (abs_nonneg _)
          _ = |N01 v| := mul_one _
      linarith [(abs_le.mp this).1]
    nlinarith [sq_nonneg ρ]
  · intro k
    dsimp only
    have hcs : |v2 * h2 v k + v3 * h3 v k + v4 * h4 v k| ≤
        Real.sqrt (h2 v k ^ 2 + h3 v k ^ 2 + h4 v k ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (v2 ^ 2 + v3 ^ 2 + v4 ^ 2) * (h2 v k ^ 2 + h3 v k ^ 2 + h4 v k ^ 2) -
          (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 2 =
          (v2 * h3 v k - v3 * h2 v k) ^ 2 + (v2 * h4 v k - v4 * h2 v k) ^ 2 +
          (v3 * h4 v k - v4 * h3 v k) ^ 2 := by ring
      rw [hv, one_mul] at this
      nlinarith [sq_abs (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k),
        sq_nonneg (v2 * h3 v k - v3 * h2 v k), sq_nonneg (v2 * h4 v k - v4 * h2 v k),
        sq_nonneg (v3 * h4 v k - v4 * h3 v k)]
    calc |u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)|
        ≤ |u1| * |h1 v k| + ρ * |v2 * h2 v k + v3 * h3 v k + v4 * h4 v k| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hρ0]
      _ ≤ 1 * sig1 v + (21 / 29 : ℝ) * Real.sqrt (h2 v k ^ 2 + h3 v k ^ 2 + h4 v k ^ 2) := by
          rw [h1_abs]
          exact add_le_add (mul_le_mul_of_nonneg_right hu1_le1 (Real.sqrt_nonneg _))
            (mul_le_mul hρ_le hcs (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  · dsimp only
    have hs0 : 0 < (1 - v.b) / v.b := div_pos (by linarith) v.hb0
    have hnp := nperp_nonneg (v2 := v2) (v3 := v3) (v4 := v4) hN11 hN22 hdet
    have hdp := sum_wt_d_sq_shifted v hb_lt (u1 := 0) (ρ := 1) (by norm_num) hv
    dsimp only at hdp
    simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_add, one_pow, one_mul] at hdp
    set Sdp := ∑ k : Count 4, wtR3 v k * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 2
    have hdp_le1 : Sdp ≤ 1 := by
      have h1 : (1 + (1 - v.b) / v.b) * Sdp ≤ 1 := by nlinarith
      have hnn : 0 ≤ Sdp := sum_nonneg fun k _ ↦ mul_nonneg (wtR3_pos v k).le (sq_nonneg _)
      nlinarith
    have hexp :
        (∑ k : Count 4, wtR3 v k * (u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)) ^ 2) =
        u1 ^ 2 * Gmat v (h1 v) (h1 v) + 2 * u1 * ρ * v2 * Gmat v (h1 v) (h2 v) +
        ρ ^ 2 * Sdp + 2 * u1 * ρ * v3 * Gmat v (h1 v) (h3 v) + 2 * u1 * ρ * v4 * Gmat v (h1 v) (h4 v) :=
      sum_quad_hi_expand (wtR3 v) (h1 v) (h2 v) (h3 v) (h4 v) u1 ρ v2 v3 v4
    rw [hexp, Gmat_h1_h3, Gmat_h1_h4, mul_zero, mul_zero, add_zero, add_zero]
    have hG00_le1 : Gmat v (h1 v) (h1 v) ≤ 1 := by
      have h0 := sum_wt_d_sq_shifted v hb_lt (u1 := 1) (ρ := 0) (by norm_num) hv
      dsimp only at h0
      simp only [one_mul, zero_mul, add_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0)] at h0
      have hsum_eq : (∑ k : Count 4, wtR3 v k * h1 v k ^ 2) = Gmat v (h1 v) (h1 v) :=
        sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq] at h0
      have hG00_nn : 0 ≤ Gmat v (h1 v) (h1 v) := by
        rw [← hsum_eq]; exact sum_nonneg fun k _ ↦ mul_nonneg (wtR3_pos v k).le (sq_nonneg _)
      have hsN00 : 0 ≤ ((1 - v.b) / v.b) * N00 v := mul_nonneg hs0.le hN00
      nlinarith
    generalize Gmat v (h1 v) (h1 v) = G00 at hG00_le1 ⊢
    generalize Gmat v (h1 v) (h2 v) = G01
    have hcrossG : 2 * u1 * ρ * v2 * G01 ≤ |G01| := by
      have : |2 * u1 * ρ * v2 * G01| ≤ |G01| := by
        calc |2 * u1 * ρ * v2 * G01| = |G01| * (2 * |u1 * ρ * v2|) := by
              rw [show 2 * u1 * ρ * v2 * G01 = G01 * (2 * (u1 * ρ * v2)) by ring,
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |G01| * 1 := mul_le_mul_of_nonneg_left h2u1ρ (abs_nonneg _)
          _ = _ := mul_one _
      exact le_of_abs_le this
    have hρ2_eq : ρ ^ 2 = 1 - u1 ^ 2 := by linarith only [hu]
    rw [hρ2_eq]
    have h1m_nn : 0 ≤ 1 - u1 ^ 2 := by
      have hρ2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      linarith only [hρ2_eq, hρ2_nn]
    have h1 : (1 - u1 ^ 2) * Sdp ≤ (1 - u1 ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hdp_le1 h1m_nn
    have h2 : (400 / 841 : ℝ) * (1 - G00) ≤ u1 ^ 2 * (1 - G00) :=
      mul_le_mul_of_nonneg_right hu1_sq (by linarith only [hG00_le1])
    linarith only [hcrossG, h1, h2]

private theorem low_u1_scalar_perk
    {u1 ρ dp h1k sig g tb dab x y : ℝ}
    (hu : u1 ^ 2 + ρ ^ 2 = 1) (hρ0 : 0 ≤ ρ) (hρ_le1 : ρ ≤ 1)
    (hu1_sq : u1 ^ 2 ≤ 64 / 289)
    (hu1_1mρ : |u1 * (1 - ρ)| ≤ (1 / 4 : ℝ) * u1 ^ 2)
    (h1mρ3 : |(1 - ρ ^ 3) - (1585 / 1088 : ℝ) * u1 ^ 2| ≤ (47 / 1088 : ℝ) * u1 ^ 2)
    (hu1_1mρ3 : |u1 * (1 - ρ ^ 3)| ≤ (12 / 17 : ℝ) * u1 ^ 2)
    (hu1_3 : |u1 ^ 3| ≤ (8 / 17 : ℝ) * u1 ^ 2)
    (hxy : x ^ 2 + y ^ 2 = 1) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hg : 0 < g) (htb : 0 ≤ tb) (hsig : 0 ≤ sig)
    (hh1_sq : h1k ^ 2 = sig ^ 2) (hh1_abs : |h1k| = sig) :
    let d := u1 * h1k + ρ * dp
    let gam := dab - tb * y ^ 2
    let mu := 2 * (tb / g) * (x * y)
    let nu := (tb / g ^ 2) * y ^ 2
    d ^ 2 * (dab + tb * ((x + y * (d / g)) ^ 2 - 1)) ≤
    (gam * dp ^ 2 + mu * dp ^ 3 + nu * dp ^ 4) +
      (h1k * (2 * gam * dp + 3 * mu * dp ^ 2 + 4 * nu * dp ^ 3)) * u1 -
      ((gam * (dp ^ 2 - sig ^ 2) - (1 / 2 : ℝ) * sig * |gam| * |dp|) +
        mu * ((1585 / 1088 : ℝ) * dp ^ 3 - (47 / 1088 : ℝ) * |dp| ^ 3 -
          (24 / 17 : ℝ) * sig * dp ^ 2 - 3 * sig ^ 2 * |dp| - (8 / 17 : ℝ) * sig ^ 3) +
        nu * ((514 / 289 : ℝ) * dp ^ 4 - (48 / 17 : ℝ) * sig * |dp| ^ 3 -
          6 * sig ^ 2 * dp ^ 2 - (32 / 17 : ℝ) * sig ^ 3 * |dp| - (64 / 289 : ℝ) * sig ^ 4)) * u1 ^ 2 := by
  dsimp only
  set d := u1 * h1k + ρ * dp
  set gam := dab - tb * y ^ 2
  set mu := 2 * (tb / g) * (x * y)
  set nu := (tb / g ^ 2) * y ^ 2
  have hmu_nn : 0 ≤ mu := by dsimp only [mu]; positivity
  have hnu_nn : 0 ≤ nu := by dsimp only [nu]; positivity
  have hexpand : d ^ 2 * (dab + tb * ((x + y * (d / g)) ^ 2 - 1)) =
      gam * d ^ 2 + mu * d ^ 3 + nu * d ^ 4 := by
    have hx2m1 : x ^ 2 - 1 = -y ^ 2 := by linarith
    dsimp only [gam, mu, nu]
    calc d ^ 2 * (dab + tb * ((x + y * (d / g)) ^ 2 - 1))
        = d ^ 2 * (dab + tb * ((x ^ 2 - 1) + 2 * x * y * (d / g) + y ^ 2 * (d / g) ^ 2)) := by ring
      _ = _ := by rw [hx2m1]; field_simp [hg.ne']; ring
  rw [hexpand]
  have hρ2_eq : ρ ^ 2 = 1 - u1 ^ 2 := by linarith
  have hb_deg2 : gam * d ^ 2 ≤
      gam * dp ^ 2 + (2 * gam * h1k * dp) * u1 -
      (gam * (dp ^ 2 - sig ^ 2) - (1 / 2 : ℝ) * sig * |gam| * |dp|) * u1 ^ 2 := by
    have hd2 : d ^ 2 = dp ^ 2 + 2 * h1k * dp * u1 - (dp ^ 2 - h1k ^ 2) * u1 ^ 2 -
        2 * h1k * dp * (u1 * (1 - ρ)) := by
      dsimp only [d]; linear_combination dp ^ 2 * hρ2_eq
    rw [hd2, hh1_sq]
    have habs2 : |-(2 * gam * h1k * dp * (u1 * (1 - ρ)))| ≤
        (1 / 2 : ℝ) * sig * |gam| * |dp| * u1 ^ 2 := by
      rw [abs_neg, show 2 * gam * h1k * dp * (u1 * (1 - ρ)) = (2 * gam * h1k * dp) * (u1 * (1 - ρ)) by ring,
        abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hh1_abs]
      calc 2 * |gam| * sig * |dp| * |u1 * (1 - ρ)|
          ≤ 2 * |gam| * sig * |dp| * ((1 / 4 : ℝ) * u1 ^ 2) :=
            mul_le_mul_of_nonneg_left hu1_1mρ (by positivity)
        _ = (1 / 2 : ℝ) * sig * |gam| * |dp| * u1 ^ 2 := by ring
    linarith [(abs_le.mp habs2).2]
  have hb_deg3 : mu * d ^ 3 ≤
      mu * dp ^ 3 + (3 * mu * h1k * dp ^ 2) * u1 -
      mu * ((1585 / 1088 : ℝ) * dp ^ 3 - (47 / 1088 : ℝ) * |dp| ^ 3 -
        (24 / 17 : ℝ) * sig * dp ^ 2 - 3 * sig ^ 2 * |dp| - (8 / 17 : ℝ) * sig ^ 3) * u1 ^ 2 := by
    suffices h3 : d ^ 3 ≤ dp ^ 3 + (3 * h1k * dp ^ 2) * u1 -
        ((1585 / 1088 : ℝ) * dp ^ 3 - (47 / 1088 : ℝ) * |dp| ^ 3 -
          (24 / 17 : ℝ) * sig * dp ^ 2 - 3 * sig ^ 2 * |dp| - (8 / 17 : ℝ) * sig ^ 3) * u1 ^ 2 by
      have hm := mul_le_mul_of_nonneg_left h3 hmu_nn; linarith
    have hd3 : d ^ 3 = dp ^ 3 + (3 * h1k * dp ^ 2) * u1 - (1585 / 1088 : ℝ) * dp ^ 3 * u1 ^ 2 -
        ((1 - ρ ^ 3) - (1585 / 1088 : ℝ) * u1 ^ 2) * dp ^ 3 - 3 * h1k * dp ^ 2 * u1 ^ 3 +
        3 * h1k ^ 2 * dp * ρ * u1 ^ 2 + h1k ^ 3 * u1 ^ 3 := by
      dsimp only [d]; linear_combination 3 * u1 * h1k * dp ^ 2 * hρ2_eq
    rw [hd3, hh1_sq]
    have tA : |((1 - ρ ^ 3) - (1585 / 1088 : ℝ) * u1 ^ 2) * dp ^ 3| ≤ (47 / 1088 : ℝ) * |dp| ^ 3 * u1 ^ 2 := by
      rw [abs_mul, abs_pow]
      calc |(1 - ρ ^ 3) - (1585 / 1088 : ℝ) * u1 ^ 2| * |dp| ^ 3
          ≤ ((47 / 1088 : ℝ) * u1 ^ 2) * |dp| ^ 3 := mul_le_mul_of_nonneg_right h1mρ3 (by positivity)
        _ = _ := by ring
    have tB : |3 * h1k * dp ^ 2 * u1 ^ 3| ≤ (24 / 17 : ℝ) * sig * dp ^ 2 * u1 ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), hh1_abs, abs_of_nonneg (sq_nonneg _)]
      calc 3 * sig * dp ^ 2 * |u1 ^ 3| ≤ 3 * sig * dp ^ 2 * ((8 / 17 : ℝ) * u1 ^ 2) :=
            mul_le_mul_of_nonneg_left hu1_3 (by positivity)
        _ = _ := by ring
    have tC : 3 * sig ^ 2 * dp * ρ * u1 ^ 2 ≤ 3 * sig ^ 2 * |dp| * u1 ^ 2 := by
      have hdpρ : dp * ρ ≤ |dp| := by
        calc dp * ρ ≤ |dp| * ρ := mul_le_mul_of_nonneg_right (le_abs_self _) hρ0
          _ ≤ |dp| * 1 := mul_le_mul_of_nonneg_left hρ_le1 (abs_nonneg _)
          _ = |dp| := mul_one _
      have h3s : 0 ≤ 3 * sig ^ 2 * u1 ^ 2 := by positivity
      calc 3 * sig ^ 2 * dp * ρ * u1 ^ 2 = (3 * sig ^ 2 * u1 ^ 2) * (dp * ρ) := by ring
        _ ≤ (3 * sig ^ 2 * u1 ^ 2) * |dp| := mul_le_mul_of_nonneg_left hdpρ h3s
        _ = _ := by ring
    have tD : |h1k ^ 3 * u1 ^ 3| ≤ (8 / 17 : ℝ) * sig ^ 3 * u1 ^ 2 := by
      rw [abs_mul, abs_pow, hh1_abs]
      calc sig ^ 3 * |u1 ^ 3| ≤ sig ^ 3 * ((8 / 17 : ℝ) * u1 ^ 2) :=
            mul_le_mul_of_nonneg_left hu1_3 (by positivity)
        _ = _ := by ring
    have tA1 := (abs_le.mp tA).1
    have tB1 := (abs_le.mp tB).1
    have tD2 := (abs_le.mp tD).2
    linarith only [tA1, tB1, tC, tD2]
  have hb_deg4 : nu * d ^ 4 ≤
      nu * dp ^ 4 + (4 * nu * h1k * dp ^ 3) * u1 -
      nu * ((514 / 289 : ℝ) * dp ^ 4 - (48 / 17 : ℝ) * sig * |dp| ^ 3 -
        6 * sig ^ 2 * dp ^ 2 - (32 / 17 : ℝ) * sig ^ 3 * |dp| - (64 / 289 : ℝ) * sig ^ 4) * u1 ^ 2 := by
    suffices h4 : d ^ 4 ≤ dp ^ 4 + (4 * h1k * dp ^ 3) * u1 -
        ((514 / 289 : ℝ) * dp ^ 4 - (48 / 17 : ℝ) * sig * |dp| ^ 3 -
          6 * sig ^ 2 * dp ^ 2 - (32 / 17 : ℝ) * sig ^ 3 * |dp| - (64 / 289 : ℝ) * sig ^ 4) * u1 ^ 2 by
      have hm := mul_le_mul_of_nonneg_left h4 hnu_nn
      linarith only [hm]
    have hd4 : d ^ 4 = dp ^ 4 - (2 - u1 ^ 2) * dp ^ 4 * u1 ^ 2 + (4 * h1k * dp ^ 3) * u1 -
        4 * h1k * dp ^ 3 * (u1 * (1 - ρ ^ 3)) + 6 * h1k ^ 2 * dp ^ 2 * ρ ^ 2 * u1 ^ 2 +
        4 * h1k ^ 3 * dp * ρ * u1 ^ 3 + h1k ^ 4 * u1 ^ 4 := by
      have hρ4 : ρ ^ 4 = (1 - u1 ^ 2) ^ 2 := by rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ2_eq]
      dsimp only [d]; linear_combination dp ^ 4 * hρ4
    have hh1_4 : h1k ^ 4 = sig ^ 4 := by
      calc h1k ^ 4 = (h1k ^ 2) ^ 2 := by ring
        _ = sig ^ 4 := by rw [hh1_sq]; ring
    rw [hd4, hh1_sq, hh1_4]
    have qA : (514 / 289 : ℝ) * dp ^ 4 * u1 ^ 2 ≤ (2 - u1 ^ 2) * dp ^ 4 * u1 ^ 2 := by
      have hdp4u : 0 ≤ dp ^ 4 * u1 ^ 2 := by positivity
      calc (514 / 289 : ℝ) * dp ^ 4 * u1 ^ 2 = (514 / 289 : ℝ) * (dp ^ 4 * u1 ^ 2) := by ring
        _ ≤ (2 - u1 ^ 2) * (dp ^ 4 * u1 ^ 2) := mul_le_mul_of_nonneg_right (by linarith only [hu1_sq]) hdp4u
        _ = (2 - u1 ^ 2) * dp ^ 4 * u1 ^ 2 := by ring
    have qB : |4 * h1k * dp ^ 3 * (u1 * (1 - ρ ^ 3))| ≤ (48 / 17 : ℝ) * sig * |dp| ^ 3 * u1 ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hh1_abs, abs_pow]
      calc 4 * sig * |dp| ^ 3 * |u1 * (1 - ρ ^ 3)|
          ≤ 4 * sig * |dp| ^ 3 * ((12 / 17 : ℝ) * u1 ^ 2) :=
            mul_le_mul_of_nonneg_left hu1_1mρ3 (by positivity)
        _ = _ := by ring
    have qC : 6 * sig ^ 2 * dp ^ 2 * ρ ^ 2 * u1 ^ 2 ≤ 6 * sig ^ 2 * dp ^ 2 * u1 ^ 2 := by
      have h6 : 0 ≤ 6 * sig ^ 2 * dp ^ 2 * u1 ^ 2 := by positivity
      have hρ2_1 : ρ ^ 2 ≤ 1 := by
        have hu1_nn : 0 ≤ u1 ^ 2 := sq_nonneg u1
        linarith only [hu, hu1_nn]
      calc 6 * sig ^ 2 * dp ^ 2 * ρ ^ 2 * u1 ^ 2
          = (6 * sig ^ 2 * dp ^ 2 * u1 ^ 2) * ρ ^ 2 := by ring
        _ ≤ (6 * sig ^ 2 * dp ^ 2 * u1 ^ 2) * 1 := mul_le_mul_of_nonneg_left hρ2_1 h6
        _ = 6 * sig ^ 2 * dp ^ 2 * u1 ^ 2 := mul_one _
    have qD : |4 * h1k ^ 3 * dp * ρ * u1 ^ 3| ≤ (32 / 17 : ℝ) * sig ^ 3 * |dp| * u1 ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_pow, hh1_abs, abs_of_nonneg hρ0]
      have hρ1 : ρ * |u1 ^ 3| ≤ 1 * ((8 / 17 : ℝ) * u1 ^ 2) :=
        mul_le_mul hρ_le1 hu1_3 (abs_nonneg _) (by norm_num)
      calc 4 * sig ^ 3 * |dp| * ρ * |u1 ^ 3|
          = 4 * sig ^ 3 * |dp| * (ρ * |u1 ^ 3|) := by ring
        _ ≤ 4 * sig ^ 3 * |dp| * (1 * ((8 / 17 : ℝ) * u1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hρ1 (by positivity)
        _ = _ := by ring
    have qE : sig ^ 4 * u1 ^ 4 ≤ (64 / 289 : ℝ) * sig ^ 4 * u1 ^ 2 := by
      have hs4u : 0 ≤ sig ^ 4 * u1 ^ 2 := by positivity
      calc sig ^ 4 * u1 ^ 4 = (sig ^ 4 * u1 ^ 2) * u1 ^ 2 := by ring
        _ ≤ (sig ^ 4 * u1 ^ 2) * (64 / 289 : ℝ) := mul_le_mul_of_nonneg_left hu1_sq hs4u
        _ = (64 / 289 : ℝ) * sig ^ 4 * u1 ^ 2 := by ring
    have qB1 := (abs_le.mp qB).1
    have qD2 := (abs_le.mp qD).2
    linarith only [qA, qB1, qC, qD2, qE]
  linarith only [hb_deg2, hb_deg3, hb_deg4]

private theorem sum_quad_dist (wt A B C h1v : Count 4 → ℝ) (u1 : ℝ) :
    (∑ k : Count 4, wt k * (A k + (h1v k * B k) * u1 - C k * u1 ^ 2)) =
    (∑ k : Count 4, wt k * A k) + (∑ k : Count 4, wt k * h1v k * B k) * u1 -
      (∑ k : Count 4, wt k * C k) * u1 ^ 2 := by
  rw [sum_count4, sum_count4, sum_count4, sum_count4]; ring

/-- Band C (`|u1| ≤ 8/17`, `ρ ∈ [15/17, 1]`) exact quadratic lower bound `A0 + L1 * u1 + Cu1 * u1² ≤ Gap`. -/
theorem band_low_u1_quad_le (v : Param)
    {u1 ρ v2 v3 v4 x y : ℝ} (hu : u1 ^ 2 + ρ ^ 2 = 1) (hρ0 : 0 ≤ ρ)
    (hu1 : |u1| ≤ 8 / 17) (hxy : x ^ 2 + y ^ 2 = 1) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (m : Count 4 → ℤ) :
    let s := (1 - v.b) / v.b
    let d (k : Count 4) := u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)
    let dp (k : Count 4) := v2 * h2 v k + v3 * h3 v k + v4 * h4 v k
    let tb (k : Count 4) := (1 + s) / 2 * Real.exp ((m k : ℝ) * (s - 2) / 40)
    let dab (k : Count 4) := (1 + s) * (((Real.exp ((m k : ℝ) * s / 40) - 1) / s) * (1 - s / 2) +
      (Real.exp ((m k : ℝ) * (s - 2) / 40) - 1) / 2)
    let gam (k : Count 4) := dab k - tb k * y ^ 2
    let mu (k : Count 4) := 2 * (tb k / v.g k) * (x * y)
    let nu (k : Count 4) := (tb k / v.g k ^ 2) * y ^ 2
    let Nperp := N11 v * v2 ^ 2 + N22 v * v3 ^ 2 + 2 * N23 v * v3 * v4 + N33 v * v4 ^ 2
    let A0 := y ^ 2 + Nperp - ∑ k : Count 4, wtR3 v k * (gam k * dp k ^ 2 + mu k * dp k ^ 3 + nu k * dp k ^ 4)
    let L1 := 2 * N01 v * v2 - ∑ k : Count 4, wtR3 v k * h1 v k * (2 * gam k * dp k + 3 * mu k * dp k ^ 2 + 4 * nu k * dp k ^ 3)
    let Cu1 := N00 v - Nperp - (1 / 2 : ℝ) * |N01 v| * |v2| +
      ∑ k : Count 4, wtR3 v k * (
        (gam k * (dp k ^ 2 - sig1 v ^ 2) - (1 / 2 : ℝ) * sig1 v * |gam k| * |dp k|) +
        mu k * ((1585 / 1088 : ℝ) * dp k ^ 3 - (47 / 1088 : ℝ) * |dp k| ^ 3 -
          (24 / 17 : ℝ) * sig1 v * dp k ^ 2 - 3 * sig1 v ^ 2 * |dp k| - (8 / 17 : ℝ) * sig1 v ^ 3) +
        nu k * ((514 / 289 : ℝ) * dp k ^ 4 - (48 / 17 : ℝ) * sig1 v * |dp k| ^ 3 -
          6 * sig1 v ^ 2 * dp k ^ 2 - (32 / 17 : ℝ) * sig1 v ^ 3 * |dp k| - (64 / 289 : ℝ) * sig1 v ^ 4))
    A0 + L1 * u1 + Cu1 * u1 ^ 2 ≤
      y ^ 2 + (N00 v * u1 ^ 2 + 2 * N01 v * u1 * ρ * v2 + ρ ^ 2 * Nperp) -
        ∑ k : Count 4, wtR3 v k * d k ^ 2 * (dab k + tb k * ((x + y * (d k / v.g k)) ^ 2 - 1)) := by
  dsimp only
  have hu1_sq : u1 ^ 2 ≤ 64 / 289 := by nlinarith [sq_abs u1, abs_nonneg u1]
  have hρ_ge : (15 / 17 : ℝ) ≤ ρ := by nlinarith
  have hρ_le1 : ρ ≤ 1 := by nlinarith [sq_nonneg u1]
  have h1s_pos : 0 < 1 + (1 - v.b) / v.b := by
    have : 1 + (1 - v.b) / v.b = 1 / v.b := by field_simp [v.hb0.ne']; ring
    rw [this]; exact div_pos (by norm_num) v.hb0
  have h1mρ : 0 ≤ 1 - ρ ∧ 1 - ρ ≤ (17 / 32 : ℝ) * u1 ^ 2 := by
    refine ⟨by linarith, ?_⟩
    have : (1 - ρ) * (1 + ρ) = u1 ^ 2 := by linarith
    nlinarith
  have hu1_1mρ : |u1 * (1 - ρ)| ≤ (1 / 4 : ℝ) * u1 ^ 2 := by
    rw [abs_mul, abs_of_nonneg h1mρ.1]
    calc |u1| * (1 - ρ) ≤ (8 / 17 : ℝ) * ((17 / 32 : ℝ) * u1 ^ 2) :=
          mul_le_mul hu1 h1mρ.2 h1mρ.1 (by norm_num)
      _ = (1 / 4 : ℝ) * u1 ^ 2 := by ring
  have h1mρ3 : |(1 - ρ ^ 3) - (1585 / 1088 : ℝ) * u1 ^ 2| ≤ (47 / 1088 : ℝ) * u1 ^ 2 := by
    have hfac : (1 + ρ) * (1 - ρ ^ 3) = u1 ^ 2 * (1 + ρ + ρ ^ 2) := by nlinarith
    have hlo : (769 / 544 : ℝ) * u1 ^ 2 ≤ 1 - ρ ^ 3 := by
      have hpoly : 0 ≤ 544 * (1 + ρ + ρ ^ 2) - 769 * (1 + ρ) := by
        have : 544 * (1 + ρ + ρ ^ 2) - 769 * (1 + ρ) = (17 * ρ - 15) * (32 * ρ + 15) := by ring
        rw [this]; nlinarith
      have : 769 * (1 + ρ) * u1 ^ 2 ≤ 544 * (1 + ρ + ρ ^ 2) * u1 ^ 2 := by nlinarith [sq_nonneg u1]
      have : 769 * (1 + ρ) * u1 ^ 2 ≤ 544 * ((1 + ρ) * (1 - ρ ^ 3)) := by linarith
      nlinarith
    have hhi : 1 - ρ ^ 3 ≤ (3 / 2 : ℝ) * u1 ^ 2 := by
      have : 2 * (1 + ρ + ρ ^ 2) * u1 ^ 2 ≤ 3 * (1 + ρ) * u1 ^ 2 := by nlinarith [sq_nonneg u1]
      have : 2 * ((1 + ρ) * (1 - ρ ^ 3)) ≤ 3 * (1 + ρ) * u1 ^ 2 := by linarith
      nlinarith
    rw [abs_le]; constructor <;> linarith
  have hu1_1mρ3 : |u1 * (1 - ρ ^ 3)| ≤ (12 / 17 : ℝ) * u1 ^ 2 := by
    have h0 : 0 ≤ 1 - ρ ^ 3 := by nlinarith [h1mρ.1]
    have hhi : 1 - ρ ^ 3 ≤ (3 / 2 : ℝ) * u1 ^ 2 := by linarith [(abs_le.mp h1mρ3).2]
    rw [abs_mul, abs_of_nonneg h0]
    calc |u1| * (1 - ρ ^ 3) ≤ (8 / 17 : ℝ) * ((3 / 2 : ℝ) * u1 ^ 2) :=
          mul_le_mul hu1 hhi h0 (by norm_num)
      _ = (12 / 17 : ℝ) * u1 ^ 2 := by ring
  have hu1_3 : |u1 ^ 3| ≤ (8 / 17 : ℝ) * u1 ^ 2 := by
    rw [show u1 ^ 3 = u1 * u1 ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg u1)]
    exact mul_le_mul_of_nonneg_right hu1 (sq_nonneg u1)
  set Nperp := N11 v * v2 ^ 2 + N22 v * v3 ^ 2 + 2 * N23 v * v3 * v4 + N33 v * v4 ^ 2
  have hN_part :
      Nperp + (2 * N01 v * v2) * u1 + (N00 v - Nperp - (1 / 2 : ℝ) * |N01 v| * |v2|) * u1 ^ 2 ≤
      N00 v * u1 ^ 2 + 2 * N01 v * u1 * ρ * v2 + ρ ^ 2 * Nperp := by
    have hρ2 : ρ ^ 2 = 1 - u1 ^ 2 := by linarith
    rw [hρ2]
    have habs : |2 * N01 v * v2 * (u1 * (1 - ρ))| ≤ (1 / 2 : ℝ) * |N01 v| * |v2| * u1 ^ 2 := by
      rw [show 2 * N01 v * v2 * (u1 * (1 - ρ)) = (2 * N01 v * v2) * (u1 * (1 - ρ)) by ring,
        abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |N01 v| * |v2| * |u1 * (1 - ρ)|
          ≤ 2 * |N01 v| * |v2| * ((1 / 4 : ℝ) * u1 ^ 2) :=
            mul_le_mul_of_nonneg_left hu1_1mρ (by positivity)
        _ = (1 / 2 : ℝ) * |N01 v| * |v2| * u1 ^ 2 := by ring
    linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
  have hperk : ∀ k ∈ (univ : Finset (Count 4)),
      wtR3 v k * ((u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)) ^ 2 *
        ((1 + (1 - v.b) / v.b) * (((Real.exp ((m k : ℝ) * ((1 - v.b) / v.b) / 40) - 1) / ((1 - v.b) / v.b)) *
            (1 - (1 - v.b) / v.b / 2) + (Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) - 1) / 2) +
          (1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) *
            ((x + y * ((u1 * h1 v k + ρ * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k)) / v.g k)) ^ 2 - 1))) ≤
      wtR3 v k * (
        (((1 + (1 - v.b) / v.b) * (((Real.exp ((m k : ℝ) * ((1 - v.b) / v.b) / 40) - 1) / ((1 - v.b) / v.b)) *
            (1 - (1 - v.b) / v.b / 2) + (Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) - 1) / 2) -
          (1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) * y ^ 2) *
          (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 2 +
         2 * ((1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) / v.g k) * (x * y) *
          (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 3 +
         ((1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) / v.g k ^ 2) * y ^ 2 *
          (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 4) +
        (h1 v k *
          (2 * ((1 + (1 - v.b) / v.b) * (((Real.exp ((m k : ℝ) * ((1 - v.b) / v.b) / 40) - 1) / ((1 - v.b) / v.b)) *
              (1 - (1 - v.b) / v.b / 2) + (Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) - 1) / 2) -
            (1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) * y ^ 2) *
            (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) +
           3 * (2 * ((1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) / v.g k) * (x * y)) *
            (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 2 +
           4 * (((1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) / v.g k ^ 2) * y ^ 2) *
            (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 3)) * u1 -
        ((((1 + (1 - v.b) / v.b) * (((Real.exp ((m k : ℝ) * ((1 - v.b) / v.b) / 40) - 1) / ((1 - v.b) / v.b)) *
              (1 - (1 - v.b) / v.b / 2) + (Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) - 1) / 2) -
            (1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) * y ^ 2) *
            ((v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 2 - sig1 v ^ 2) -
          (1 / 2 : ℝ) * sig1 v *
            |(1 + (1 - v.b) / v.b) * (((Real.exp ((m k : ℝ) * ((1 - v.b) / v.b) / 40) - 1) / ((1 - v.b) / v.b)) *
                (1 - (1 - v.b) / v.b / 2) + (Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) - 1) / 2) -
              (1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) * y ^ 2| *
            |v2 * h2 v k + v3 * h3 v k + v4 * h4 v k|) +
         2 * ((1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) / v.g k) * (x * y) *
          ((1585 / 1088 : ℝ) * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 3 -
            (47 / 1088 : ℝ) * |v2 * h2 v k + v3 * h3 v k + v4 * h4 v k| ^ 3 -
            (24 / 17 : ℝ) * sig1 v * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 2 -
            3 * sig1 v ^ 2 * |v2 * h2 v k + v3 * h3 v k + v4 * h4 v k| - (8 / 17 : ℝ) * sig1 v ^ 3) +
         ((1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) / v.g k ^ 2) * y ^ 2 *
          ((514 / 289 : ℝ) * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 4 -
            (48 / 17 : ℝ) * sig1 v * |v2 * h2 v k + v3 * h3 v k + v4 * h4 v k| ^ 3 -
            6 * sig1 v ^ 2 * (v2 * h2 v k + v3 * h3 v k + v4 * h4 v k) ^ 2 -
            (32 / 17 : ℝ) * sig1 v ^ 3 * |v2 * h2 v k + v3 * h3 v k + v4 * h4 v k| -
            (64 / 289 : ℝ) * sig1 v ^ 4)) * u1 ^ 2) := by
    intro k _
    refine mul_le_mul_of_nonneg_left ?_ (wtR3_pos v k).le
    have htb_nn : 0 ≤ (1 + (1 - v.b) / v.b) / 2 * Real.exp ((m k : ℝ) * ((1 - v.b) / v.b - 2) / 40) :=
      mul_nonneg (div_nonneg h1s_pos.le (by norm_num)) (Real.exp_pos _).le
    exact low_u1_scalar_perk hu hρ0 hρ_le1 hu1_sq hu1_1mρ h1mρ3 hu1_1mρ3 hu1_3 hxy hx0 hy0
      (v.g_pos k) htb_nn (Real.sqrt_nonneg _) (h1_sq v k) (h1_abs v k)
  have hsum_le := sum_le_sum hperk
  simp_rw [← mul_assoc (wtR3 v _) (_ ^ 2)] at hsum_le
  rw [sum_quad_dist] at hsum_le
  linarith [hN_part, hsum_le]

/-- Quadratic positivity on `|u1| ≤ 8/17`: if the endpoint margin `A0 + (64/289) Cu1 - (8/17) |L1| ≥ 0`
holds, and either `Cu1 ≤ 0`, `A0 - (8/17) |L1| ≥ 0`, or `(Cu1 > 0 ∧ 4 Cu1 A0 - L1² ≥ 0)`,
then `0 ≤ A0 + L1 * u1 + Cu1 * u1²`. -/
theorem quad_nonneg_on_low_u1 {A0 L1 Cu1 u1 : ℝ} (hu1 : |u1| ≤ 8 / 17)
    (hend : 0 ≤ A0 + (64 / 289 : ℝ) * Cu1 - (8 / 17 : ℝ) * |L1|)
    (hint : Cu1 ≤ 0 ∨ 0 ≤ A0 - (8 / 17 : ℝ) * |L1| ∨ (0 < Cu1 ∧ 0 ≤ 4 * Cu1 * A0 - L1 ^ 2)) :
    0 ≤ A0 + L1 * u1 + Cu1 * u1 ^ 2 := by
  have hu1_sq : u1 ^ 2 ≤ 64 / 289 := by nlinarith [sq_abs u1, abs_nonneg u1]
  have hlin : -(8 / 17 : ℝ) * |L1| ≤ L1 * u1 := by
    have h1 : |L1 * u1| ≤ (8 / 17 : ℝ) * |L1| := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hu1 (abs_nonneg L1)]
    linarith [(abs_le.mp h1).1]
  rcases hint with hneg | hmid | ⟨hpos, hdisc⟩
  · have : (64 / 289 : ℝ) * Cu1 ≤ Cu1 * u1 ^ 2 := by nlinarith
    linarith
  · rcases le_or_gt Cu1 0 with hc0 | hc0
    · have : (64 / 289 : ℝ) * Cu1 ≤ Cu1 * u1 ^ 2 := by nlinarith
      linarith
    · have : 0 ≤ Cu1 * u1 ^ 2 := by positivity
      linarith
  · have h4 : 0 ≤ 4 * Cu1 * (A0 + L1 * u1 + Cu1 * u1 ^ 2) := by
      have : 4 * Cu1 * (A0 + L1 * u1 + Cu1 * u1 ^ 2) =
          (2 * Cu1 * u1 + L1) ^ 2 + (4 * Cu1 * A0 - L1 ^ 2) := by ring
      rw [this]; positivity
    exact nonneg_of_mul_nonneg_right h4 (by positivity)

end TruthMines.Results.AdderFourth.Regime3

end
