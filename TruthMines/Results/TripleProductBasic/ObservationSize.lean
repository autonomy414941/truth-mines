/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.EmissionSize
public import TruthMines.Results.TripleProductBasic.Bounds
public import TruthMines.Results.TripleProductBasic.Orbital

/-!
# Pointwise decay of the observable data

After the density correction, a single emitted value costs exactly
one power of the inverse square root per tensor order.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

@[expose] public def scaleBound (x : Base) : ℝ :=
  216 * (1 + (x.mass : ℝ)) ^ 45 *
    rootQ v ^ (heightIndex (label x) - reserve x)

public lemma scale_positive (x : Base) : 0 < scaleBound v x := by
  unfold scaleBound
  have := root_pos v
  positivity

variable (A : Weights)

private lemma unit_bound {r : Raw} (ha : r.anchor) (hm : 0 < r.point.mass) (n : ℤ) :
    ‖coefficient v r.point * r.outputValue v A (orderAt r.point n)‖ ≤
      fieldSize v ^ (n - upperBound r.point) *
      rootQ v ^ (heightIndex (label r.point) - reserve r.point) := by
  have hs := root_pos v
  by_cases he : r.emits (orderAt r.point n)
  · rw [emission_coefficient v A he,norm_mul,norm_zpow,Complex.norm_of_nonneg hs.le]
    apply (mul_le_of_le_one_right (zpow_pos hs _).le (r.modulator_bound A)).trans
    rw [← field_norm,← rootQ_sq,norm_pow,Complex.norm_of_nonneg hs.le,
      ← zpow_ofNat,← zpow_mul,← zpow_add₀ hs.ne']
    apply zpow_le_zpow_right₀ (rootQ_pos v).le
    have := radius_saving ha hm he
    omega
  · rw [Raw.outputValue,ite_eq_right he,mul_zero,norm_zero]
    exact mul_nonneg (zpow_pos (field_pos v) _).le (zpow_pos hs _).le

public lemma observation_size (ξ : Scale v) (x : Base) (hm : 0 < x.mass) (n : ℤ) :
    ‖observation v ξ (basic v A) x n‖ ≤ fieldSize v ^ (n - upperBound x) * scaleBound v x := by
  rw [observation,orbital_basic,mul_sum]
  apply (norm_sum_le _ _).trans
  let B := fieldSize v ^ (n - upperBound x) * rootQ v ^ (heightIndex (label x) - reserve x)
  have hp : 0 < B := mul_pos (zpow_pos (field_pos v) _) (zpow_pos (root_pos v) _)
  have h (a : Atom) (ha : a ∈ pool x) :
      ‖coefficient v x * a.val.outputValue v A (orderAt x n)‖ ≤ B := by
    have := (mem_pool x a).mp ha
    subst x
    exact unit_bound v A a.property hm n
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  have hc : ((pool x).card : ℝ) ≤ 216 * (1 + (x.mass : ℝ)) ^ 45 := by exact_mod_cast pool_card x
  apply (mul_le_mul_of_nonneg_right hc hp.le).trans
  unfold B scaleBound
  exact le_of_eq (by ring)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
