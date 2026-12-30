module

public import TruthMines.Results.ContinuedFractions.ReturnMatrix
import Mathlib.Tactic.Linarith

/-!
# Four small forms on a return matrix

Conjugating into coordinates along the limiting slope gives bounds
of orders QⱼQᵢ, Qⱼ/Qᵢ, Qᵢ/Qⱼ and exp(-n)/(QⱼQᵢ). Only the last
bound uses the repeated block.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open MahlerPeriods Core.Combinatorics.Words

variable {b i j n : ℕ} {d : ℕ → ℤ} {x : ℕ → ℝ}

theorem inv_scale (n : ℕ) : (scale 1 n)⁻¹ = scale (-1) n := by
  rw [scale, scale, neg_mul, Real.exp_neg]

namespace Expansion

variable (hx : Expansion d x) (hd : Alphabet d b)

include hx hd

theorem err_bound (i : ℕ) (s : Fin 2) :
    |x 0 * word d 0 i 0 s - word d 0 i 1 s| ≤ (Q d i)⁻¹ := by
  rw [Q_eq]
  fin_cases s
  · exact (hx.errors hd 0 i).1
  · exact (hx.errors hd 0 i).2

theorem ret_upper (i j : ℕ) :
    |(ret d i j 0 0 : ℝ) + x 0 * ret d i j 0 1| ≤ 2 * Q d j * (Q d i)⁻¹ := by
  rw [ret_left, ret_right, show
      (word d 0 j 0 0 : ℝ) * word d 0 i 1 1 - (word d 0 j 0 1 : ℝ) * word d 0 i 1 0 +
      x 0 * ((word d 0 j 0 1 : ℝ) * word d 0 i 0 0 -
        (word d 0 j 0 0 : ℝ) * word d 0 i 0 1) =
      (word d 0 j 0 0 : ℝ) * gap d (x 0) i +
        (word d 0 j 0 1 : ℝ) * (x 0 * word d 0 i 0 0 - word d 0 i 1 0) by unfold gap; ring,
    two_mul, add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (TruthMines.ContinuedFractions.Alphabet.Q_entry hd ..) ((TruthMines.ContinuedFractions.Expansion.gap_bound hx) hd i) (abs_nonneg _) ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) j).le)
    (mul_le_mul (TruthMines.ContinuedFractions.Alphabet.Q_entry hd ..) ((TruthMines.ContinuedFractions.Expansion.err_bound hx) hd i 0) (abs_nonneg _) ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) j).le)

theorem ret_lower (i j : ℕ) (s : Fin 2) :
    |(ret d i j 1 s : ℝ) - x 0 * ret d i j 0 s| ≤ 2 * Q d i * (Q d j)⁻¹ := by
  let t (r : Fin 2) := ((word d 0 i).adjugate r s : ℝ)
  let e (r : Fin 2) := x 0 * word d 0 j 0 r - word d 0 j 1 r
  have he : (ret d i j 1 s : ℝ) - x 0 * ret d i j 0 s =
      -(t 0 * e 0 + t 1 * e 1) := by
    simp only [ret, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, t, e]
    ring
  rw [he, abs_neg, two_mul, add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ((TruthMines.ContinuedFractions.Alphabet.adj_entry hd) i 0 s) ((TruthMines.ContinuedFractions.Expansion.err_bound hx) hd j 0) (abs_nonneg _) ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) i).le)
    (mul_le_mul ((TruthMines.ContinuedFractions.Alphabet.adj_entry hd) i 1 s) ((TruthMines.ContinuedFractions.Expansion.err_bound hx) hd j 1) (abs_nonneg _) ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) i).le)

theorem close_window (i n : ℕ) :
    |x i - center d i (window n)| ≤ scale (-1) n := by
  have h := (TruthMines.ContinuedFractions.Alphabet.zoom_sq hd) i n
  have hq : scale 1 n ≤ (q d i (window n) : ℝ) := by
    refine (two.step_ge n).trans ?_
    have h' := (le_self_pow₀ (zoom_ge n) (by decide : 2 ≠ 0)).trans h
    unfold zoom at h'
    exact_mod_cast h'
  apply (hx.close hd i _).trans
  rw [← inv_scale, inv_pow]
  apply inv_anti₀ (scale_pos ..)
  exact hq.trans (le_self_pow₀ (by exact_mod_cast hd.q_one ..) (by decide : 2 ≠ 0))

theorem ret_small (he : block d (window n) i = block d (window n) j) :
    |(ret d i j 1 0 : ℝ) - x 0 * ret d i j 0 0 +
      x 0 * ((ret d i j 1 1 : ℝ) - x 0 * ret d i j 0 1)| ≤
        (Q d i)⁻¹ * (Q d j)⁻¹ * (2 * scale (-1) n) := by
  have ht : |x i - x j| ≤ 2 * scale (-1) n := by
    refine (abs_sub_le (x i) (center d i (window n) : ℝ) (x j)).trans ?_
    rw [two_mul]
    exact add_le_add ((TruthMines.ContinuedFractions.Expansion.close_window hx) hd i n) (by
      rw [center_eq he, abs_sub_comm]
      exact (TruthMines.ContinuedFractions.Expansion.close_window hx) hd j n)
  rw [(TruthMines.ContinuedFractions.Expansion.ret_error hx), abs_mul, abs_mul]
  have hi := inv_nonneg.mpr ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) i).le
  have hj := inv_nonneg.mpr ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) j).le
  exact mul_le_mul (mul_le_mul ((TruthMines.ContinuedFractions.Expansion.gap_bound hx) hd i) ((TruthMines.ContinuedFractions.Expansion.gap_bound hx) hd j)
    (abs_nonneg _) hi) ht (abs_nonneg _) (mul_nonneg hi hj)

end Expansion
end TruthMines.ContinuedFractions
