/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LocalSum
public import TruthMines.Results.TripleProductBasic.Relabel

/-!
# Pointwise bounds with the exact cost of a Fourier level

Write every estimate as a power of the same positive square root.
The small coefficients may be complex and may vanish.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open IsUltrametricDist
open scoped Classical

public lemma root_positive : 0 < rootQ v := zero_lt_one.trans (rootQ_pos v)

public lemma q_power (m : ℤ) : q v ^ m = (↑(rootQ v ^ (2*m)) : ℂ) := by
  rw [zpow_mul,zpow_ofNat,Complex.ofReal_zpow,Complex.ofReal_pow,rootQ_sq]

public lemma norm_q_power (m : ℤ) : ‖q v ^ m‖ = rootQ v ^ (2*m) := by
  rw [q_power,Complex.norm_of_nonneg (zpow_pos (root_positive v) _).le]

private lemma norm_band (m : ℤ) (d : LocalField v) :
    ‖band v m d‖ ≤ rootQ v ^ (2 * (-m)) := by
  have hp := zpow_pos (root_positive v) (2 * (-m))
  have hl := zpow_le_zpow_right₀ (rootQ_pos v).le
    (show 2 * (-(m+1)) ≤ 2 * (-m) by omega)
  have hn := zpow_pos (root_positive v) (2 * (-(m+1)))
  rw [band,disk_apply,disk_apply,q_power,q_power]
  split_ifs <;> simp only [mul_zero,mul_one,sub_zero,zero_sub,norm_zero,norm_neg,
    ← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hl),
    Complex.norm_of_nonneg hn.le,Complex.norm_of_nonneg hp.le]
  all_goals first | exact le_rfl | exact sub_le_self _ hn.le | exact hl | exact hp.le

namespace Raw

variable (r : Raw)

@[expose] public def extra : ℤ :=
  if r.early then 2 * (-r.level) else 0

public lemma shape_bound (w : Angles v) (y : Triple v) (d : LocalField v) :
    ‖r.shapeFunction v w y d‖ ≤ rootQ v ^ r.extra := by
  unfold shapeFunction extra
  by_cases he : r.early
  · rw [ite_eq_left he,ite_eq_left he]
    exact norm_band v _ _
  · rw [ite_eq_right he,ite_eq_right he,disk_apply,zpow_zero]
    split <;> simp

public lemma modulator_bound (A : Weights) : ‖r.modulator A‖ ≤ 1 := by
  rw [modulator,norm_mul,norm_parity,one_mul,norm_prod]
  have h (i : B) : ‖A.standard i ^ r.1.k i * A.rankin i ^ r.1.l i‖ ≤ 1 := by
    rw [norm_mul,norm_pow,norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) (A.bounded i))).trans (pow_le_one₀ (norm_nonneg _) (A.small i))
  rw [Fin.prod_univ_three]
  exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h 2)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (h 1))).trans (h 0)

@[expose] public def height : ℤ :=
  r.shift + ∑ i, 2 * ((r.point.a i : ℤ) + 2 * r.point.b i - r.J i)

public lemma amplitude_bound (A : Weights) : ‖r.amplitude v A‖ ≤ rootQ v ^ r.height := by
  rw [amplitude,norm_mul,norm_mul,mul_assoc]
  apply (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (r.modulator_bound A)).trans
  rw [norm_pow,Complex.norm_of_nonneg (root_positive v).le,norm_prod,height,
    zpow_add₀ (root_positive v).ne',zpow_natCast]
  apply le_of_eq
  congr 1
  simp only [norm_q_power,Fin.sum_univ_three,zpow_add₀ (root_positive v).ne',
    Fin.prod_univ_three]

end Raw

end TruthMines.Results.TripleProductBasic
