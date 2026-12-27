/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ShortRows

/-!
# The physical orbit map on every Iwasawa frame

The last coordinate uses the sum of the short roots. No diagonal
average and no inverse of the field element three occurs.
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

variable {v}

namespace Level

variable (m : Level) (u : Uppers v) (h : ShortUppers v) (k : KParts v)

@[expose] public def frame : Gamma v := upper v u h * m.torus v * pack v k

public lemma frameTime : (m.frame u h k).2.2.toAdd = m.t := by
  change (1 * Multiplicative.ofAdd m.t * 1).toAdd = _
  rw [one_mul,mul_one]
  rfl

public lemma frameOrder : order v (m.frame u h k) = m.aux := by
  rw [frame,order_mul,order_mul,order_torus,order_upper,order_pack,zero_add,add_zero]

public lemma base_frame :
    basePoint v (m.frame u h k) =
      turn v (coordinates v m.T m.κ 1 (power v m.w * ∑ i, short h i)) (rotate k) := by
  apply Prod.ext
  · funext i j
    rw [turn_row]
    exact m.short_row h k i j
  · funext a
    rw [turn_tensor]
    change power v (-(m.frame u h k).2.2.toAdd) *
      (∑ i, ∏ j, (m.shortMatrix h k j).val (tip i j) (a j)) =
      (1 : LocalField v) * _
    rw [one_mul,frameTime]
    simp_rw [m.short_product h k]
    rw [← mul_sum,← mul_assoc,← power_add,
      show -m.t + ∑ i, m.R i = m.w by unfold w; omega, sum_add_distrib,
      mul_add,← sum_mul,mul_assoc,add_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,← power_add,entry,
      show m.w + (m.P i - m.R i) = m.κ i by unfold κ; omega]
    change _ = power v (m.κ i) * 1 * _
    rw [mul_one]

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
