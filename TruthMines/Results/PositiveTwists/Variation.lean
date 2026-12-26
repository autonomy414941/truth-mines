module

public import TruthMines.Results.PositiveTwists.Spectrum

/-! # Uniform movement and the exclusion of a shared root -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex Polynomial
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

variable {c d : Box b} {z : ℂ}

private theorem on_circle (hz : ‖z‖ = 1) :
    ‖(poly c).eval z - (poly d).eval z - ↑(mid c - mid d) * z^b‖ ≤
      4 * |x c - x d| + |y c - y d| := by
  have ha : ‖z^(2*b-1)+z‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow, hz, one_pow]
    norm_num
  have hb : ‖z^(2*b-2)+z^2‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow, norm_pow, hz, one_pow, one_pow]
    norm_num
  have he : (poly c).eval z - (poly d).eval z - ↑(mid c - mid d) * z^b =
      -↑(x c - x d)*(z^(2*b-1)+z) + ↑(x c - x d - (y c - y d)/2)*(z^(2*b-2)+z^2) := by
    rw [value, value]
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_neg, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  apply (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans
  have hu := abs_sub (x c - x d) ((y c - y d)/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  linarith

theorem root_unique (hz : ‖z‖ = 1) (hc : (poly c).eval z = 0)
    (hd : (poly d).eval z = 0)
    (hx : |x c - x d| ≤ |mid c - mid d|/10) (hy : |y c - y d| ≤ |mid c - mid d|/10) :
    mid c = mid d := by
  have hh := on_circle (c := c) (d := d) hz
  rw [hc, hd, sub_zero, zero_sub, norm_neg, norm_mul, norm_pow, hz, one_pow, mul_one,
    norm_real, Real.norm_eq_abs] at hh
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (mid c - mid d)]))

theorem eval_close (c d : Box b) (hz : ‖z‖ = 1) :
    ‖(poly c).eval z - (poly d).eval z‖ ≤ 6 * dist c d := by
  have hm : ‖↑(mid c - mid d) * z^b‖ ≤ dist c d := by
    rw [norm_mul, norm_pow, hz, one_pow, mul_one, norm_real, Real.norm_eq_abs]
    exact mid_diff c d
  have h := norm_sub_norm_le ((poly c).eval z - (poly d).eval z) (↑(mid c - mid d) * z^b)
  linarith [on_circle (c := c) (d := d) hz, x_diff c d, y_diff c d]

theorem entry_lip (hb : 7 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ c d : Box b, ∀ j, ‖entry hb c j - entry hb d j‖ ≤ K * dist c d := by
  obtain ⟨δ,hδ,hd⟩ := gap hb
  refine ⟨6 / δ^(2*b-1), by positivity, ?_⟩
  intro c d j
  have he := eval_close c d (entry_unit hb c j)
  rw [eval_entry, zero_sub, norm_neg, product_eval hb,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), norm_mul, norm_prod] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_trans _ he
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hh := Finset.prod_le_prod₀ (s := Finset.univ.erase j)
    (fun _ _ => hδ.le) (g := fun i => ‖entry hb c j - entry hb d i‖)
    (fun i hi => hd c d j i (Ne.symm (Finset.mem_erase.mp hi).1))
  simpa using hh

end Local

end TruthMines.Results.PositiveTwists
