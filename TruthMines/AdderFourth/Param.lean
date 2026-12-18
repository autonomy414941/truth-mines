module

public import TruthMines.AdderFourth.Duality
public import TruthMines.AdderCube.Derivatives

/-!
# Parameters and 3-point imaginary-multiplier kernel for h = 4

Defines the parameter bundle `Param` for `a = 1 + b ∈ (1, 2]`, the fair-binomial
dual vector `g = c * (1, 4^b, 6^b, 4^b, 1)`, the 3-point imaginary-multiplier
kernel `kernel3 := imagKernel 3 2 ![p0, p1] ![0, r]`, its exact attainment
`kernel3_attains`, and the second-derivative reduction `bounded_of_second_deriv`
to a homogeneous inequality on `u² + v² = 1, x² + y² = 1`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderFourth

open Finset Function Real Filter Topology
open scoped Classical

open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

/-- Parameter bundle for Gu's Conjecture 5.4 at `h = 4` and `a = 1 + b ∈ (1, 2]`. -/
structure Param where
  b : ℝ
  hb0 : 0 < b
  hb1 : b ≤ 1

namespace Param

variable (v : Param)

def a : ℝ := 1 + v.b
def q : ℝ := 1 + v.b⁻¹
def t1 : ℝ := (4 : ℝ) ^ v.b
def t2 : ℝ := (6 : ℝ) ^ v.b
def Z : ℝ := 2 + 8 * v.t1 + 6 * v.t2
def c : ℝ := 16 / v.Z
def m4 : ℝ := (2 + 6 * v.t2 - 8 * v.t1) / v.Z
def m2 : ℝ := 2 * (1 - v.t2) / v.Z

private theorem sum_count4 (f : Count 4 → ℝ) :
    ∑ k : Count 4, f k = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

theorem a_gt_one : 1 < v.a := by unfold a; linarith [v.hb0]
theorem a_le_two : v.a ≤ 2 := by unfold a; linarith [v.hb1]
theorem a_pos : 0 < v.a := by linarith [v.a_gt_one]
theorem q_ge_two : 2 ≤ v.q := by
  unfold q
  have : 1 ≤ v.b⁻¹ := one_le_inv₀ v.hb0 |>.mpr v.hb1
  linarith
theorem q_gt_one : 1 < v.q := by linarith [v.q_ge_two]
theorem q_pos : 0 < v.q := by linarith [v.q_ge_two]

theorem q_sub_one_mul_b : (v.q - 1) * v.b = 1 := by
  unfold q
  have hb : v.b ≠ 0 := v.hb0.ne'
  field_simp [hb]
  ring

theorem b_mul_q : v.b * v.q = v.b + 1 := by
  unfold q
  have hb : v.b ≠ 0 := v.hb0.ne'
  field_simp [hb]

theorem holder_conj : v.a⁻¹ + v.q⁻¹ = 1 := by
  unfold a q
  have hb : v.b ≠ 0 := v.hb0.ne'
  have ha : 1 + v.b ≠ 0 := by linarith [v.hb0]
  have h1 : 1 + v.b⁻¹ = (1 + v.b) / v.b := by
    field_simp [hb]
    ring
  rw [h1, inv_div, ← one_div, ← add_div, div_self ha]

theorem t1_pos : 0 < v.t1 := rpow_pos_of_pos (by norm_num) _
theorem t2_pos : 0 < v.t2 := rpow_pos_of_pos (by norm_num) _
theorem t1_gt_one : 1 < v.t1 := one_lt_rpow (by norm_num) v.hb0
theorem t2_gt_one : 1 < v.t2 := one_lt_rpow (by norm_num) v.hb0
theorem Z_pos : 0 < v.Z := by unfold Z; linarith [v.t1_pos, v.t2_pos]
theorem c_pos : 0 < v.c := div_pos (by norm_num) v.Z_pos
theorem neg_m2_pos : 0 < -v.m2 := by
  unfold m2
  have h1 : 0 < 2 * (v.t2 - 1) := by linarith [v.t2_gt_one]
  have h2 : -((2 * (1 - v.t2)) / v.Z) = 2 * (v.t2 - 1) / v.Z := by ring
  rw [h2]
  exact div_pos h1 v.Z_pos

/-- Fair-binomial dual maximizer `g = c * (1, 4^b, 6^b, 4^b, 1)`. -/
def g : Count 4 → ℝ := ![v.c, v.c * v.t1, v.c * v.t2, v.c * v.t1, v.c]

theorem g_pos (k : Count 4) : 0 < v.g k := by
  fin_cases k <;> simp [g] <;> positivity [v.c_pos, v.t1_pos, v.t2_pos]

/-- Dual `ℓ^q` power sum `G0 = ∑ k, g k ^ q`. -/
def G0 : ℝ := ∑ k : Count 4, v.g k ^ v.q

theorem G0_eq : v.G0 = v.c ^ v.q * v.Z := by
  unfold G0
  rw [sum_count4]
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h4 : v.t1 ^ v.q = 4 * v.t1 := by
    unfold t1
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 4), v.b_mul_q, rpow_add (by norm_num),
      rpow_one, mul_comm]
  have h6 : v.t2 ^ v.q = 6 * v.t2 := by
    unfold t2
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 6), v.b_mul_q, rpow_add (by norm_num),
      rpow_one, mul_comm]
  rw [mul_rpow v.c_pos.le v.t1_pos.le, mul_rpow v.c_pos.le v.t2_pos.le, h4, h6]
  unfold Z
  ring

theorem G0_pos : 0 < v.G0 := by
  rw [v.G0_eq]
  exact mul_pos (rpow_pos_of_pos v.c_pos _) v.Z_pos

/-- The optimal operator-norm constant `C = (lp a (bin (1/2)))⁻¹`. -/
def C : ℝ := (lp v.a (fun i : Count 4 ↦ bin (1 / 2) i))⁻¹

theorem binPowers4_eq : binPowers 4 v.a (1 / 2) = v.Z / (16 : ℝ) ^ v.a := by
  have h4 : (4 : ℝ) ^ v.a = 4 * v.t1 := by
    unfold a t1
    rw [rpow_add (by norm_num), rpow_one]
  have h6 : (6 : ℝ) ^ v.a = 6 * v.t2 := by
    unfold a t2
    rw [rpow_add (by norm_num), rpow_one]
  have h16 : (0 : ℝ) < (16 : ℝ) ^ v.a := rpow_pos_of_pos (by norm_num) _
  unfold binPowers
  rw [sum_count4]
  simp only [bin, ways, term]
  norm_num [Nat.choose]
  rw [show (1 / 16 : ℝ) ^ v.a = 1 / (16 : ℝ) ^ v.a by
      rw [div_rpow (by norm_num) (by norm_num), one_rpow],
    show (1 / 4 : ℝ) ^ v.a = (4 : ℝ) ^ v.a / (16 : ℝ) ^ v.a by
      rw [← div_rpow (by norm_num) (by norm_num)]; norm_num,
    show (3 / 8 : ℝ) ^ v.a = (6 : ℝ) ^ v.a / (16 : ℝ) ^ v.a by
      rw [← div_rpow (by norm_num) (by norm_num)]; norm_num,
    h4, h6]
  unfold Z
  field_simp [h16.ne']
  ring

theorem C_pos : 0 < v.C := by
  unfold C lp
  exact inv_pos.mpr (rpow_pos_of_pos (binPowers_pos 4 v.a (by norm_num) (by norm_num)) _)

theorem C_rpow_q : v.C ^ v.q = v.G0 := by
  have hbp : 0 < binPowers 4 v.a (1 / 2) := binPowers_pos 4 v.a (by norm_num) (by norm_num)
  have hqa : v.a⁻¹ * v.q = v.q - 1 := by
    have h1 := v.holder_conj
    have hq : v.q ≠ 0 := v.q_pos.ne'
    have := congrArg (fun x ↦ x * v.q) h1
    simp only [add_mul, inv_mul_cancel₀ hq, one_mul] at this
    linarith
  have hC_eq : v.C ^ v.q = (binPowers 4 v.a (1 / 2)) ^ (-(v.q - 1)) := by
    have hlp_eq : lp v.a (fun i : Count 4 ↦ bin (1 / 2) i) =
        (binPowers 4 v.a (1 / 2)) ^ v.a⁻¹ := rfl
    unfold C
    rw [hlp_eq, inv_rpow (rpow_nonneg hbp.le _), ← rpow_mul hbp.le, hqa, rpow_neg hbp.le]
  rw [hC_eq, v.binPowers4_eq, rpow_neg (div_pos v.Z_pos (rpow_pos_of_pos (by norm_num) _)).le,
    div_rpow v.Z_pos.le (rpow_nonneg (by norm_num) _), inv_div, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
  have haq : v.a * (v.q - 1) = v.q := by
    have ha : v.a ≠ 0 := v.a_pos.ne'
    have := congrArg (fun x ↦ v.a * x) hqa
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this
    exact this.symm
  rw [haq, v.G0_eq, c, div_rpow (by norm_num) v.Z_pos.le]
  have hZq : v.Z ^ v.q = v.Z ^ (v.q - 1) * v.Z := by
    rw [← rpow_add_one v.Z_pos.ne', sub_add_cancel]
  have hZp : 0 < v.Z ^ (v.q - 1) := rpow_pos_of_pos v.Z_pos _
  rw [hZq]
  field_simp [v.Z_pos.ne', hZp.ne']

/-! ### 3-point imaginary-multiplier kernel -/

def r2 : ℝ := v.m4 / (-v.m2)
def rad : ℝ := Real.sqrt v.r2
def p1 : ℝ := v.m2 ^ 2 / v.m4
def p0 : ℝ := 1 - v.p1

/-- The 3-point imaginary-multiplier kernel `u ∈ {0, ± i * rad}`. -/
def kernel3 : Kernel 3 4 4 :=
  imagKernel 3 2 ![v.p0, v.p1] ![0, v.rad]

/-- Explicit real and imaginary parts of `imagPhi 3 r k` for `h = 3`. -/
theorem imagPhi3_re (r : ℝ) :
    (fun k : Count 4 ↦ (imagPhi 3 r k).re) =
      ![1 - 6 * r ^ 2 + r ^ 4, 1 - r ^ 4, (1 + r ^ 2) ^ 2, 1 - r ^ 4, 1 - 6 * r ^ 2 + r ^ 4] := by
  funext k
  fin_cases k <;>
    simp [imagPhi, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem imagPhi3_im (r : ℝ) :
    (fun k : Count 4 ↦ (imagPhi 3 r k).im) =
      ![-4 * r * (1 - r ^ 2), -2 * r * (1 + r ^ 2), 0, 2 * r * (1 + r ^ 2), 4 * r * (1 - r ^ 2)] := by
  funext k
  fin_cases k <;>
    simp [imagPhi, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

private theorem kernel3_W_apply (k : Count 4) :
    v.kernel3.W 0 k = Real.sqrt v.p0 * (imagPhi 3 0 k).re ∧
    v.kernel3.W 1 k = Real.sqrt v.p1 * (imagPhi 3 v.rad k).re ∧
    v.kernel3.W 2 k = Real.sqrt v.p0 * (imagPhi 3 0 k).im ∧
    v.kernel3.W 3 k = Real.sqrt v.p1 * (imagPhi 3 v.rad k).im := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [kernel3, imagKernel]

/-- Exact attainment of `kernel3` on the fair binomial `bin (1/2)`. -/
theorem kernel3_attains (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0) :
    v.kernel3.Attains v.a v.C := by
  have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
  unfold Kernel.Attains
  have hrhs : v.C ^ 2 * lp v.a (fun i : Count 4 ↦ bin (1 / 2) i) ^ 2 = 1 := by
    have hlp : 0 < lp v.a (fun i : Count 4 ↦ bin (1 / 2) i) :=
      rpow_pos_of_pos (binPowers_pos 4 v.a (by norm_num) (by norm_num)) _
    unfold C
    rw [← mul_pow, inv_mul_cancel₀ hlp.ne', one_pow]
  rw [hrhs]
  have hre_bin (r : ℝ) :
      (∑ i : Count 4, (imagPhi 3 r i).re * bin (1 / 2) i) = 1 := by
    rw [sum_count4]
    have h0 := congrFun (imagPhi3_re r) 0
    have h1 := congrFun (imagPhi3_re r) 1
    have h2 := congrFun (imagPhi3_re r) 2
    have h3 := congrFun (imagPhi3_re r) 3
    have h4 := congrFun (imagPhi3_re r) 4
    rw [h0, h1, h2, h3, h4]
    simp only [bin, ways, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Nat.choose]
    ring
  have him_bin (r : ℝ) :
      (∑ i : Count 4, (imagPhi 3 r i).im * bin (1 / 2) i) = 0 := by
    rw [sum_count4]
    have h0 := congrFun (imagPhi3_im r) 0
    have h1 := congrFun (imagPhi3_im r) 1
    have h2 := congrFun (imagPhi3_im r) 2
    have h3 := congrFun (imagPhi3_im r) 3
    have h4 := congrFun (imagPhi3_im r) 4
    rw [h0, h1, h2, h3, h4]
    simp only [bin, ways, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Nat.choose]
  rw [Fin.sum_univ_four]
  have hW0 : ∀ i, v.kernel3.W 0 i = Real.sqrt v.p0 * (imagPhi 3 0 i).re := fun i ↦ (v.kernel3_W_apply i).1
  have hW1 : ∀ i, v.kernel3.W 1 i = Real.sqrt v.p1 * (imagPhi 3 v.rad i).re := fun i ↦ (v.kernel3_W_apply i).2.1
  have hW2 : ∀ i, v.kernel3.W 2 i = Real.sqrt v.p0 * (imagPhi 3 0 i).im := fun i ↦ (v.kernel3_W_apply i).2.2.1
  have hW3 : ∀ i, v.kernel3.W 3 i = Real.sqrt v.p1 * (imagPhi 3 v.rad i).im := fun i ↦ (v.kernel3_W_apply i).2.2.2
  simp_rw [hW0, hW1, hW2, hW3, mul_assoc, ← mul_sum, hre_bin, him_bin, mul_one, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sq_sqrt hp0, Real.sq_sqrt hp1]
  unfold p0
  ring

/-- Even orthogonal dual row `he` of `kernel3`. -/
def he : Count 4 → ℝ :=
  ![Real.sqrt (v.p0 * v.p1) * (-6 * v.r2 + v.r2 ^ 2),
    Real.sqrt (v.p0 * v.p1) * (-v.r2 ^ 2),
    Real.sqrt (v.p0 * v.p1) * (2 * v.r2 + v.r2 ^ 2),
    Real.sqrt (v.p0 * v.p1) * (-v.r2 ^ 2),
    Real.sqrt (v.p0 * v.p1) * (-6 * v.r2 + v.r2 ^ 2)]

/-- Odd orthogonal dual row `ho` of `kernel3`. -/
def ho : Count 4 → ℝ :=
  ![Real.sqrt v.p1 * (-4 * v.rad * (1 - v.r2)),
    Real.sqrt v.p1 * (-2 * v.rad * (1 + v.r2)),
    0,
    Real.sqrt v.p1 * (2 * v.rad * (1 + v.r2)),
    Real.sqrt v.p1 * (4 * v.rad * (1 - v.r2))]

/-- Orthogonality of `he` to `g^(q-1)` (i.e., to `bin (1/2)`). -/
theorem sum_g_he : ∑ k : Count 4, v.g k ^ (v.q - 1) * v.he k = 0 := by
  have hgq (k : Count 4) :
      v.g k ^ (v.q - 1) = v.c ^ (v.q - 1) * (ways k : ℝ) := by
    have h4 : v.t1 ^ (v.q - 1) = 4 := by
      unfold t1
      rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_comm, v.q_sub_one_mul_b, rpow_one]
    have h6 : v.t2 ^ (v.q - 1) = 6 := by
      unfold t2
      rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 6), mul_comm, v.q_sub_one_mul_b, rpow_one]
    fin_cases k <;> simp [g, ways, Nat.choose] <;>
      rw [mul_rpow v.c_pos.le (by positivity [v.t1_pos, v.t2_pos])] <;>
      simp [h4, h6]
  simp_rw [hgq]
  rw [sum_count4]
  simp only [ways, he, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [Nat.choose]
  ring

/-- Orthogonality of `ho` to `g^(q-1)` by odd symmetry. -/
theorem sum_g_ho : ∑ k : Count 4, v.g k ^ (v.q - 1) * v.ho k = 0 := by
  rw [sum_count4]
  simp only [g, ho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact rotated representation of `Wᵀ w` for `kernel3`. -/
theorem kernel3_dual_entry (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0) (w : Fin 4 → ℝ) (k : Count 4) :
    (∑ c : Fin 4, v.kernel3.W c k * w c) =
      (Real.sqrt v.p0 * w 0 + Real.sqrt v.p1 * w 1) * v.g k +
      (-Real.sqrt v.p1 * w 0 + Real.sqrt v.p0 * w 1) * v.he k +
      w 3 * v.ho k := by
  have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
  have hr2 : 0 ≤ v.r2 := div_nonneg hm4.le v.neg_m2_pos.le
  have hsq_rad : v.rad ^ 2 = v.r2 := Real.sq_sqrt hr2
  have hrad4 : v.rad ^ 4 = v.r2 ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_rad]
  have hp01 : v.p0 + v.p1 = 1 := by unfold p0; ring
  have hm2 : v.m2 ≠ 0 := by linarith [v.neg_m2_pos]
  have hpr2 : v.p1 * v.r2 = -v.m2 := by
    unfold p1 r2
    field_simp [hm4.ne', hm2]
  have hpr4 : v.p1 * v.r2 ^ 2 = v.m4 := by
    unfold p1 r2
    field_simp [hm4.ne', hm2]
  have hsqrt_mul : Real.sqrt (v.p0 * v.p1) = Real.sqrt v.p0 * Real.sqrt v.p1 :=
    Real.sqrt_mul hp0 v.p1
  have hZ : v.Z ≠ 0 := v.Z_pos.ne'
  have hg0 : 1 + 6 * v.m2 + v.m4 = v.c := by
    unfold m2 m4 c
    have hZdef : v.Z = 2 + 8 * v.t1 + 6 * v.t2 := rfl
    field_simp [hZ]
    linarith [hZdef]
  have hg1 : 1 - v.m4 = v.c * v.t1 := by
    unfold m4 c
    have hZdef : v.Z = 2 + 8 * v.t1 + 6 * v.t2 := rfl
    field_simp [hZ]
    linarith [hZdef]
  have hg2 : 1 - 2 * v.m2 + v.m4 = v.c * v.t2 := by
    unfold m2 m4 c
    have hZdef : v.Z = 2 + 8 * v.t1 + 6 * v.t2 := rfl
    field_simp [hZ]
    linarith [hZdef]
  have s0 : Real.sqrt v.p0 ^ 2 = v.p0 := Real.sq_sqrt hp0
  have s1 : Real.sqrt v.p1 ^ 2 = v.p1 := Real.sq_sqrt hp1
  rw [Fin.sum_univ_four]
  have ⟨hW0, hW1, hW2, hW3⟩ := v.kernel3_W_apply k
  rw [hW0, hW1, hW2, hW3]
  have hre0 := congrFun (imagPhi3_re 0) k
  have him0 := congrFun (imagPhi3_im 0) k
  have hrer := congrFun (imagPhi3_re v.rad) k
  have himr := congrFun (imagPhi3_im v.rad) k
  rw [hre0, him0, hrer, himr]
  fin_cases k <;>
    simp only [g, he, ho] <;>
    rw [hsqrt_mul] <;>
    norm_num
  · linear_combination
      (w 0 * Real.sqrt v.p0 + w 1 * Real.sqrt v.p1) * (hg0 - 6 * hpr2 + hpr4) +
      w 0 * Real.sqrt v.p0 * (-6 * v.r2 + v.r2 ^ 2) * s1 -
      w 1 * Real.sqrt v.p1 * (-6 * v.r2 + v.r2 ^ 2) * s0 +
      w 1 * Real.sqrt v.p1 * (6 * v.r2 - v.r2 ^ 2) * hp01 +
      w 1 * Real.sqrt v.p1 * (-6 * hsq_rad + hrad4) +
      w 3 * Real.sqrt v.p1 * (4 * v.rad * hsq_rad)
  · linear_combination
      (w 0 * Real.sqrt v.p0 + w 1 * Real.sqrt v.p1) * (hg1 - hpr4) -
      w 0 * Real.sqrt v.p0 * v.r2 ^ 2 * s1 +
      w 1 * Real.sqrt v.p1 * v.r2 ^ 2 * s0 +
      w 1 * Real.sqrt v.p1 * v.r2 ^ 2 * hp01 -
      w 1 * Real.sqrt v.p1 * hrad4 -
      w 3 * Real.sqrt v.p1 * (2 * v.rad * hsq_rad)
  · linear_combination
      (w 0 * Real.sqrt v.p0 + w 1 * Real.sqrt v.p1) * (hg2 + 2 * hpr2 + hpr4) +
      w 0 * Real.sqrt v.p0 * (2 * v.r2 + v.r2 ^ 2) * s1 -
      w 1 * Real.sqrt v.p1 * (2 * v.r2 + v.r2 ^ 2) * s0 -
      w 1 * Real.sqrt v.p1 * (2 * v.r2 + v.r2 ^ 2) * hp01 +
      w 1 * Real.sqrt v.p1 * (2 * hsq_rad + hrad4)
  · linear_combination
      (w 0 * Real.sqrt v.p0 + w 1 * Real.sqrt v.p1) * (hg1 - hpr4) -
      w 0 * Real.sqrt v.p0 * v.r2 ^ 2 * s1 +
      w 1 * Real.sqrt v.p1 * v.r2 ^ 2 * s0 +
      w 1 * Real.sqrt v.p1 * v.r2 ^ 2 * hp01 -
      w 1 * Real.sqrt v.p1 * hrad4 +
      w 3 * Real.sqrt v.p1 * (2 * v.rad * hsq_rad)
  · linear_combination
      (w 0 * Real.sqrt v.p0 + w 1 * Real.sqrt v.p1) * (hg0 - 6 * hpr2 + hpr4) +
      w 0 * Real.sqrt v.p0 * (-6 * v.r2 + v.r2 ^ 2) * s1 -
      w 1 * Real.sqrt v.p1 * (-6 * v.r2 + v.r2 ^ 2) * s0 +
      w 1 * Real.sqrt v.p1 * (6 * v.r2 - v.r2 ^ 2) * hp01 +
      w 1 * Real.sqrt v.p1 * (-6 * hsq_rad + hrad4) -
      w 3 * Real.sqrt v.p1 * (4 * v.rad * hsq_rad)

/-! ### Second-derivative reduction for `kernel3` -/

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

/-- Homogeneous second-derivative criterion for `v.kernel3.Bounded v.a v.C`:
for `q > 2` (i.e., `b < 1`), it suffices to verify the homogeneous inequality
on the product of unit circles `u² + v² = 1` and `x² + y² = 1`. -/
theorem bounded_of_second_deriv (hb_lt : v.b < 1) (hm4 : 0 < v.m4) (hp0 : 0 ≤ v.p0)
    (h2 : ∀ u w x y : ℝ, u ^ 2 + w ^ 2 = 1 → x ^ 2 + y ^ 2 = 1 →
      (v.q - 1) * ∑ k : Count 4, (u * v.he k + w * v.ho k) ^ 2 *
          |x * v.g k + y * (u * v.he k + w * v.ho k)| ^ (v.q - 2) ≤
        v.G0 * (x ^ 2 + (v.q - 1) * y ^ 2)) :
    v.kernel3.Bounded v.a v.C := by
  have hq_gt2 : 2 < v.q := by
    unfold q
    have : 1 < v.b⁻¹ := one_lt_inv₀ v.hb0 |>.mpr hb_lt
    linarith
  have hp1 : 0 ≤ v.p1 := div_nonneg (sq_nonneg _) hm4.le
  have hline : ∀ (s ae ao : ℝ),
      (∑ k : Count 4, |s * v.g k + ae * v.he k + ao * v.ho k| ^ v.q) ≤
        v.G0 * (s ^ 2 + ae ^ 2 + ao ^ 2) ^ (v.q / 2) := by
    have hline_one : ∀ (u w t : ℝ), u ^ 2 + w ^ 2 = 1 →
        (∑ k : Count 4, |v.g k + t * (u * v.he k + w * v.ho k)| ^ v.q) ≤
          v.G0 * (1 + t ^ 2) ^ (v.q / 2) := by
      intro u w t huv
      let d (k : Count 4) : ℝ := u * v.he k + w * v.ho k
      let F (z : ℝ) : ℝ := ∑ k : Count 4, |v.g k + z * d k| ^ v.q
      let F' (z : ℝ) : ℝ := v.q * ∑ k : Count 4, d k * AdderCube.grad v.q (v.g k + z * d k)
      let F'' (z : ℝ) : ℝ :=
        v.q * (v.q - 1) * ∑ k : Count 4, d k ^ 2 * |v.g k + z * d k| ^ (v.q - 2)
      let G (z : ℝ) : ℝ := v.G0 * (1 + z ^ 2) ^ (v.q / 2)
      let G' (z : ℝ) : ℝ := v.q * v.G0 * z * (1 + z ^ 2) ^ (v.q / 2 - 1)
      let G'' (z : ℝ) : ℝ :=
        v.q * v.G0 * (1 + z ^ 2) ^ (v.q / 2 - 2) * (1 + (v.q - 1) * z ^ 2)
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
          · simp only [AdderCube.grad, AdderSquare.sq_power]
            ring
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
        simp only [G']
        ring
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
            rw [← rpow_add_one hp.ne']
            congr 1; ring
          have hexp2 : (v.q / 2 - 1) - 1 = v.q / 2 - 2 := by ring
          rw [hexp2, hexp]
          simp only [G'']
          ring
      have h0 : F 0 = G 0 := by
        simp only [F, G, G0, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_rpow, mul_one]
        exact sum_congr rfl fun k _ ↦ by rw [abs_of_pos (v.g_pos k)]
      have h0' : F' 0 = G' 0 := by
        simp only [F', G', zero_mul, add_zero, mul_zero]
        have hgrad (k : Count 4) : AdderCube.grad v.q (v.g k) = v.g k ^ (v.q - 1) := by
          unfold AdderCube.grad
          rw [AdderSquare.sq_power, abs_of_pos (v.g_pos k), ← rpow_one_add' (v.g_pos k).le (by linarith)]
          congr 1; ring
        have hsum : ∑ k : Count 4, d k * AdderCube.grad v.q (v.g k) = 0 := by
          simp_rw [hgrad, d, add_mul, mul_assoc]
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          have h1 : ∑ k : Count 4, v.he k * v.g k ^ (v.q - 1) = 0 := by
            simpa only [mul_comm] using v.sum_g_he
          have h2 : ∑ k : Count 4, v.ho k * v.g k ^ (v.q - 1) = 0 := by
            simpa only [mul_comm] using v.sum_g_ho
          rw [h1, h2]; ring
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
        have hstep := h2 u w x y huv hxy
        have hscale : 0 < v.q * R ^ (v.q - 2) := mul_pos v.q_pos (rpow_pos_of_pos hR _)
        have hmul := mul_le_mul_of_nonneg_left hstep hscale.le
        have hlhs :
            v.q * R ^ (v.q - 2) *
              ((v.q - 1) * ∑ k : Count 4, d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2)) =
              F'' z := by
          simp only [F'']
          rw [show v.q * R ^ (v.q - 2) * ((v.q - 1) * ∑ k : Count 4, d k ^ 2 * |x * v.g k + y * d k| ^ (v.q - 2)) =
              v.q * (v.q - 1) * ∑ k : Count 4, d k ^ 2 * (R ^ (v.q - 2) * |x * v.g k + y * d k| ^ (v.q - 2)) by
            rw [mul_sum, mul_sum, mul_sum]
            refine sum_congr rfl fun k _ ↦ by ring]
          congr 1
          refine sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [← mul_rpow hR.le (abs_nonneg _), ← abs_of_pos hR, ← abs_mul]
          congr 2
          simp only [x, y]
          field_simp [hR.ne']
        have hrhs :
            v.q * R ^ (v.q - 2) * (v.G0 * (x ^ 2 + (v.q - 1) * y ^ 2)) = G'' z := by
          have hRq : R ^ (v.q - 2) = (1 + z ^ 2) ^ (v.q / 2 - 1) := by
            rw [show R = (1 + z ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← rpow_mul hp.le]
            congr 1; ring
          have hexp : (1 + z ^ 2) ^ (v.q / 2 - 1) = (1 + z ^ 2) ^ (v.q / 2 - 2) * (1 + z ^ 2) := by
            rw [← rpow_add_one hp.ne']
            congr 1; ring
          have hxy2 : x ^ 2 + (v.q - 1) * y ^ 2 = (1 + (v.q - 1) * z ^ 2) / (1 + z ^ 2) := by
            simp only [x, y, div_pow, one_pow, hR2]
            field_simp [hp.ne']
          rw [hRq, hexp, hxy2]
          simp only [G'']
          field_simp [hp.ne']
        linarith only [hmul, hlhs, hrhs]
      exact le_of_second_deriv_le hF hG hF' hG' h0 h0' h2z t
    have hline_ne : ∀ (s ae ao : ℝ), s ≠ 0 →
        (∑ k : Count 4, |s * v.g k + ae * v.he k + ao * v.ho k| ^ v.q) ≤
          v.G0 * (s ^ 2 + ae ^ 2 + ao ^ 2) ^ (v.q / 2) := by
      intro s ae ao hs
      by_cases ha : ae ^ 2 + ao ^ 2 = 0
      · have hae : ae = 0 := by nlinarith
        have hao : ao = 0 := by nlinarith
        subst hae hao
        simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
        have hspos : 0 < |s| := abs_pos.mpr hs
        have hl : (∑ k : Count 4, |s * v.g k| ^ v.q) = |s| ^ v.q * v.G0 := by
          simp_rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_sum]
          congr 1
          exact sum_congr rfl fun k _ ↦ by rw [abs_of_pos (v.g_pos k)]
        rw [hl, ← AdderSquare.sq_power, mul_comm]
      · set r := Real.sqrt (ae ^ 2 + ao ^ 2)
        have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm ha))
        have hr2 : r ^ 2 = ae ^ 2 + ao ^ 2 := Real.sq_sqrt (by positivity)
        have huv : (ae / r) ^ 2 + (ao / r) ^ 2 = 1 := by
          rw [div_pow, div_pow, ← add_div, hr2, div_self (by positivity : ae ^ 2 + ao ^ 2 ≠ 0)]
        have hstep := hline_one (ae / r) (ao / r) (r / s) huv
        have hs_pos : 0 < |s| ^ v.q := rpow_pos_of_pos (abs_pos.mpr hs) _
        have hmul := mul_le_mul_of_nonneg_left hstep hs_pos.le
        have hlhs :
            |s| ^ v.q * (∑ k : Count 4, |v.g k + r / s * (ae / r * v.he k + ao / r * v.ho k)| ^ v.q) =
              ∑ k : Count 4, |s * v.g k + ae * v.he k + ao * v.ho k| ^ v.q := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [← mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
          congr 2
          field_simp [hs, hr.ne']
          ring
        have hrhs :
            |s| ^ v.q * (v.G0 * (1 + (r / s) ^ 2) ^ (v.q / 2)) =
              v.G0 * (s ^ 2 + ae ^ 2 + ao ^ 2) ^ (v.q / 2) := by
          have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
          rw [← AdderSquare.sq_power, mul_left_comm, ← mul_rpow hs2.le (by positivity)]
          congr 2
          rw [div_pow, hr2]
          field_simp [hs2.ne']
          ring
        linarith only [hmul, hlhs, hrhs]
    intro s ae ao
    by_cases hs : s = 0
    · subst hs
      have hcontL : Continuous (fun z : ℝ ↦ ∑ k : Count 4, |z * v.g k + ae * v.he k + ao * v.ho k| ^ v.q) := by
        refine continuous_finsetSum _ fun k _ ↦ ?_
        exact Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr v.q_pos.le)
      have hcontR : Continuous (fun z : ℝ ↦ v.G0 * (z ^ 2 + ae ^ 2 + ao ^ 2) ^ (v.q / 2)) := by
        refine continuous_const.mul ?_
        exact Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr (by positivity [v.q_pos]))
      have hL : Tendsto (fun z : ℝ ↦ ∑ k : Count 4, |z * v.g k + ae * v.he k + ao * v.ho k| ^ v.q)
          (𝓝[≠] (0 : ℝ)) (𝓝 (∑ k : Count 4, |0 * v.g k + ae * v.he k + ao * v.ho k| ^ v.q)) :=
        hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hR : Tendsto (fun z : ℝ ↦ v.G0 * (z ^ 2 + ae ^ 2 + ao ^ 2) ^ (v.q / 2))
          (𝓝[≠] (0 : ℝ)) (𝓝 (v.G0 * (0 ^ 2 + ae ^ 2 + ao ^ 2) ^ (v.q / 2))) :=
        hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hL hR
        (eventually_nhdsWithin_of_forall fun z hz ↦ hline_ne z ae ao hz)
    · exact hline_ne s ae ao hs
  refine v.kernel3.bounded_of_dual v.a_gt_one v.q_gt_one v.holder_conj v.C_pos.le fun w ↦ ?_
  simp_rw [v.kernel3_dual_entry hm4 hp0 w]
  have h1 := hline (Real.sqrt v.p0 * w 0 + Real.sqrt v.p1 * w 1)
    (-Real.sqrt v.p1 * w 0 + Real.sqrt v.p0 * w 1) (w 3)
  rw [v.C_rpow_q]
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ v.G0_pos.le
  refine rpow_le_rpow (by positivity) ?_ (by positivity [v.q_pos])
  rw [Fin.sum_univ_four]
  have s0 : Real.sqrt v.p0 ^ 2 = v.p0 := Real.sq_sqrt hp0
  have s1 : Real.sqrt v.p1 ^ 2 = v.p1 := Real.sq_sqrt hp1
  have hp01 : v.p0 + v.p1 = 1 := by unfold p0; ring
  have hw2 : 0 ≤ w 2 ^ 2 := sq_nonneg _
  nlinarith [s0, s1, hp01, hw2]

end Param

end TruthMines.AdderFourth
