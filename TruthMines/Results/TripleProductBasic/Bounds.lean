/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LocalSum
public import TruthMines.Results.TripleProductBasic.Relabel

/-!
# Norms of the residue powers and the coefficient multipliers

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

namespace Raw

variable (r : Raw)

public lemma modulator_bound (A : Weights) : ‖r.modulator A‖ ≤ 1 := by
  rw [modulator,norm_mul,norm_parity,one_mul,norm_prod]
  have h (i : B) : ‖A.standard i ^ r.1.k i * A.rankin i ^ r.1.l i‖ ≤ 1 := by
    rw [norm_mul,norm_pow,norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) (A.bounded i))).trans (pow_le_one₀ (norm_nonneg _) (A.small i))
  rw [Fin.prod_univ_three]
  exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h 2)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (h 1))).trans (h 0)

end Raw

end TruthMines.Results.TripleProductBasic
