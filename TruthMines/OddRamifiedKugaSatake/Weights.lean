module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-!
# Two real square roots for the change of K3 polarization

The coefficients of either isometry need not lie in the real
quadratic field. The three products of two coefficients do. The
second isometry is obtained by composing with A / √2, where A is
the rational real multiplication operator with A² = 2.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

/-- Positive square root of two in the real coefficient field. -/
def s : ℝ := Real.sqrt 2

theorem s_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem s_pos : 0 < s := Real.sqrt_pos.2 (by norm_num)

theorem s_ne : s ≠ 0 := s_pos.ne'

/-- The real coefficients of a + b A, retaining the rational and
irrational parts of the three products in a pair of generators. -/
structure Weights (P H N : ℚ) where
  a : ℝ
  b : ℝ
  aa : a ^ 2 = P + s * N
  ab : a * b = H
  bb : b ^ 2 = (P - s * N) / 2

namespace Weights

variable {P H N : ℚ}

theorem norm (w : Weights P H N) : w.a ^ 2 + 2 * w.b ^ 2 = 2 * P := by
  rw [w.aa, w.bb]
  ring

/-- Change sign on only the negative eigenspace. -/
def conjugate (w : Weights P H N) : Weights P H (-N) where
  a := s * w.b
  b := (s / 2) * w.a
  aa := by
    rw [mul_pow, s_sq, w.bb, Rat.cast_neg]
    ring
  ab := by
    rw [show s * w.b * (s / 2 * w.a) = s ^ 2 / 2 * (w.a * w.b) by ring, s_sq, w.ab]
    ring
  bb := by
    rw [mul_pow, div_pow, s_sq, w.aa, Rat.cast_neg]
    ring

/-- Choose one of the two square roots of the inverse multiplier. -/
def principal : Weights (1 / 2) (1 / 4) (1 / 4) := by
  let a := Real.sqrt (1 / 2 + s / 4)
  have hs := s_pos
  have ha : a ^ 2 = 1 / 2 + s / 4 := Real.sq_sqrt (by positivity)
  have hn : a ≠ 0 := ne_of_gt (by unfold a; positivity)
  refine ⟨a, 1 / (4 * a), ?_, ?_, ?_⟩
  · rw [ha]
    norm_num
    ring
  · norm_num
    field_simp
  · push_cast
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [← mul_pow, show a * (1 / (4 * a)) = 1 / 4 by field_simp, ha]
    linear_combination s_sq / 32

abbrev Forward (N : ℚ) := Weights (1 / 2) (1 / 4) N

theorem sum (w : Forward N) : w.a ^ 2 + 2 * w.b ^ 2 = 1 := by
  simpa using w.norm

theorem cross (w : Forward N) : w.a * w.b = 1 / 4 := by
  simpa using w.ab

/-- The inverse is (2 - A)(a + b A). -/
def inverse (w : Forward N) : Weights 1 (-1 / 2) (2 * N) where
  a := 2 * w.a - 2 * w.b
  b := 2 * w.b - w.a
  aa := by
    have ha := w.aa
    have hb := w.bb
    push_cast at ha hb ⊢
    linear_combination 4 * ha + 4 * hb - 8 * w.cross
  ab := by
    push_cast
    linear_combination 6 * w.cross - 2 * w.sum
  bb := by
    have ha := w.aa
    have hb := w.bb
    push_cast at ha hb ⊢
    linear_combination ha + 4 * hb - 4 * w.cross

theorem inverse_const (w : Forward N) :
    w.a * w.inverse.a + 2 * w.b * w.inverse.b = 1 := by
  simp only [inverse]
  linear_combination 2 * w.sum - 4 * w.cross

theorem inverse_linear (w : Forward N) :
    w.b * w.inverse.a + w.a * w.inverse.b = 0 := by
  simp only [inverse]
  linear_combination -w.sum + 4 * w.cross

end Weights

end KS

end TruthMines.OddRamifiedKugaSatake
