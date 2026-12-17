import TruthMines.PlanarPhoton.Operator
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Chordal distance and a positive kernel

The complement of squared chordal distance on the Riemann sphere is a
Gram kernel with four real coordinates. Its logarithmic series detects
all products of those coordinates.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

def scale (x : ℂ) := 1 + ‖x‖^2

theorem scale_pos (x : ℂ) : 0 < scale x := by unfold scale; positivity

theorem scale_cont : Continuous scale := by unfold scale; fun_prop

def feature (i : Fin 4) : C(ℂ, ℝ) where
  toFun x := ![1, ‖x‖^2, √2*x.re, √2*x.im] i / scale x
  continuous_toFun := by
    refine Continuous.div ?_ scale_cont (fun x => (scale_pos x).ne')
    fin_cases i <;> simp <;> fun_prop

def gram (x y : ℂ) : ℝ := ∑ i, feature i x * feature i y

theorem gram_cont : Continuous (fun p : ℂ × ℂ => gram p.1 p.2) := by
  unfold gram
  exact continuous_finsetSum _ fun i _ =>
    ((feature i).continuous.comp continuous_fst).mul ((feature i).continuous.comp continuous_snd)

private theorem norm_coord (z : ℂ) : ‖z‖^2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, sq, sq]
  rfl

private theorem gram_mul (x y : ℂ) :
    gram x y * (scale x * scale y) = 1 + ‖x‖^2 * ‖y‖^2 + 2 * (x.re*y.re + x.im*y.im) := by
  have hx := (scale_pos x).ne'
  have hy := (scale_pos y).ne'
  unfold gram
  simp [Fin.sum_univ_four, feature]
  field_simp
  have hs : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  simp only [hs]
  ring

theorem gram_nonneg (x y : ℂ) : 0 ≤ gram x y := by
  apply nonneg_of_mul_nonneg_left _ (mul_pos (scale_pos x) (scale_pos y))
  rw [gram_mul, norm_coord, norm_coord,
    show 1 + (x.re^2+x.im^2)*(y.re^2+y.im^2) + 2*(x.re*y.re + x.im*y.im) =
      (1+x.re*y.re+x.im*y.im)^2+(x.re*y.im-x.im*y.re)^2 by ring]
  positivity

theorem chordal (x y : ℂ) :
    1 - gram x y = ‖y-x‖^2 / (scale x * scale y) := by
  rw [eq_div_iff (mul_pos (scale_pos x) (scale_pos y)).ne', sub_mul, gram_mul]
  simp only [scale, norm_coord, Complex.sub_re, Complex.sub_im]
  ring

theorem gram_self (x : ℂ) : gram x x = 1 := by
  have := chordal x x
  simp at this
  exact (sub_eq_zero.mp this).symm

theorem gram_lt {x y : ℂ} (e : x ≠ y) : gram x y < 1 := by
  apply sub_pos.mp
  rw [chordal]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e.symm)))
    (mul_pos (scale_pos _) (scale_pos _))

theorem separates {x y : ℂ} (e : x ≠ y) : ∃ i, feature i x ≠ feature i y := by
  by_contra! h
  have he : gram x y = gram y y := by simp only [gram, h]
  rw [gram_self] at he
  exact (gram_lt e).ne he

def chordLog (x y : ℂ) : ℝ := -Real.log (1-gram x y)

theorem chordLog_series {x y : ℂ} (h : x ≠ y) :
    HasSum (fun n : ℕ => gram x y ^ (n + 1) / (n + 1 : ℝ)) (chordLog x y) :=
  Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg (gram_nonneg x y)).trans_lt (gram_lt h))

theorem chordLog_eq {x y : ℂ} (h : x ≠ y) :
    chordLog x y = Real.log (scale x) + Real.log (scale y) - 2*Real.log ‖y-x‖ := by
  have hx := (scale_pos x).ne'
  have hy := (scale_pos y).ne'
  have he := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [chordLog, chordal, Real.log_div (pow_ne_zero _ he) (mul_ne_zero hx hy), Real.log_mul hx hy,
    Real.log_pow, Nat.cast_ofNat]
  ring

end TruthMines.PlanarPhoton
