module

public import TruthMines.Results.NewtonResistance.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform angular Taylor bounds on the outer half of the disk.
The quadratic remainder grows at most like the frequency squared. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
namespace TruthMines.Results.NewtonResistance

variable {z x y : ℂ}

private theorem first (hz : ‖z‖ = 1) (n : ℕ) : ‖z ^ n - 1‖ ≤ n * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - 1 = z ^ n * (z - 1) + (z ^ n - 1) by ring, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow]
    linarith

private theorem second (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1 - (n : ℂ) * (z - 1)‖ ≤ (n : ℝ) ^ 2 * ‖z - 1‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ,
      show z ^ (n + 1) - 1 - ((n : ℂ) + 1) * (z - 1) =
        (z ^ n - 1) * (z - 1) + (z ^ n - 1 - n * (z - 1)) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_right (first hz n) (norm_nonneg (z - 1)), sq_nonneg ‖z - 1‖,
      show (0 : ℝ) ≤ n * ‖z - 1‖ ^ 2 by positivity]

variable (hx : 1 / 2 ≤ ‖x‖) (hy : 1 / 2 ≤ ‖y‖)
include hx hy

private theorem angle_loss :
    0 ≤ 1 - (turn x y).re ∧ 1 - (turn x y).re ≤ 2 * ‖y - x‖ ^ 2 := by
  have hx' : 0 < ‖x‖ := by linarith
  have hy' : 0 < ‖y‖ := by linarith
  have ht := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (turn_unit hx' hy'))
  have h := (radius_bounds hx hy').2
  rw [offset_re hx' hy'] at h
  exact ⟨sub_nonneg.mpr ht, by linarith [mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr ht)]⟩

private theorem turn_norm : ‖turn x y - 1‖ ≤ 2 * ‖y - x‖ := by
  have h : ‖turn x y - 1‖ ^ 2 = 2 * (1 - (turn x y).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      turn_unit (by linarith : 0 < ‖x‖) (by linarith : 0 < ‖y‖)]
    simp
    ring
  nlinarith [(angle_loss hx hy).2, norm_nonneg (y - x)]

theorem turn_first (n : ℕ) : ‖turn x y ^ n - 1‖ ≤ 2 * n * ‖y - x‖ := by
  have ht := turn_unit (by linarith : 0 < ‖x‖) (by linarith : 0 < ‖y‖)
  refine (first ht n).trans ?_
  linarith [mul_le_mul_of_nonneg_left (turn_norm hx hy) (Nat.cast_nonneg (α := ℝ) n)]

private theorem turn_linear :
    ‖turn x y - 1 - ((offset x y).im / ‖x‖ : ℝ) • Complex.I‖ ≤ 6 * ‖y - x‖ ^ 2 := by
  have hx' : 0 < ‖x‖ := by linarith
  have hy' : 0 < ‖y‖ := by linarith
  have hb : |(turn x y).im| ≤ 2 * ‖y - x‖ := by
    simpa using (Complex.abs_im_le_norm _).trans (turn_norm hx hy)
  have he : |(turn x y).im - (offset x y).im / ‖x‖| ≤ 4 * ‖y - x‖ ^ 2 := by
    rw [offset_im hx' hy', sub_div' hx'.ne', abs_div, abs_of_nonneg hx'.le,
      div_le_iff₀ hx']
    have h := mul_le_mul (abs_norm_sub_norm_le y x) hb (abs_nonneg _) (norm_nonneg _)
    rw [← abs_mul, abs_le] at h
    apply abs_le.mpr
    constructor <;> linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖y - x‖), h.1, h.2]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one]
  rw [abs_sub_comm, abs_of_nonneg (angle_loss hx hy).1]
  linarith [(angle_loss hx hy).2]

theorem turn_second (n : ℕ) :
    ‖turn x y ^ n - 1 - (n : ℂ) * (((offset x y).im / ‖x‖ : ℝ) • Complex.I)‖ ≤
      10 * (n : ℝ) ^ 2 * ‖y - x‖ ^ 2 := by
  have ht := turn_unit (by linarith : 0 < ‖x‖) (by linarith : 0 < ‖y‖)
  set b := ((offset x y).im / ‖x‖ : ℝ) • Complex.I
  rw [show turn x y ^ n - 1 - n * b = (turn x y ^ n - 1 - n * (turn x y - 1)) +
    n * (turn x y - 1 - b) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  have hn : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have ha := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (turn_norm hx hy) 2) (sq_nonneg (n : ℝ))
  have hb := mul_le_mul_of_nonneg_left (turn_linear hx hy) (Nat.cast_nonneg (α := ℝ) n)
  unfold b
  linarith [second ht n, mul_le_mul_of_nonneg_right hn (sq_nonneg ‖y - x‖)]

end TruthMines.Results.NewtonResistance
