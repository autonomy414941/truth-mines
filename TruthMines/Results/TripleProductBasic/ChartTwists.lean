/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ResolveLevels
public import TruthMines.Results.TripleProductBasic.PeriodFrame
public import TruthMines.Results.TripleProductBasic.Torus
import Mathlib.Tactic.FinCases

/-!
# The affine shift of the three Whittaker parameters and the oscillatory phase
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

open Whittaker.Spherical

namespace Level

variable (x : Base) (p : ℤ)

public lemma chart_gap (i : B) : (fromChart x p).gap i = -(p + x.κ i) := by
  rw [gap,chart_R,chart_P,high]
  abel

public lemma chart_linear (z : Free v) :
    entry v p 1 * joint v x 1 (change v (fromChart x p).gap (fromChart x p).w z).1
      (change v (fromChart x p).gap (fromChart x p).w z).2 = linear z := by
  simp only [linear,joint,fiber,change,chart_w,chart_gap,entry,Subgroup.coe_one,
    Units.val_one,Pi.one_apply,mul_one]
  rw [mul_add,mul_sum,← mul_assoc,← power_add,add_neg_cancel,power_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_assoc,← power_add,← power_add,add_neg_cancel,power_zero,one_mul]

public lemma chart_long (i : B) :
    (fromChart x p).L i = x.orders p i + (fun _ => low x i) := by
  funext j
  fin_cases j <;> simp [fromChart,Base.diagonal,Base.orders,low,high] <;> ring

variable {v} {χ : Scale v} {α : Satake} {W : Functions v}

public lemma central_twist (hw : unramified v χ α W) (i : B) :
    W i (iwasawaDiagonal v ((fromChart x p).L i)) =
      centralMonomial (α i) (-(x.T i : ℤ)) * W i (iwasawaDiagonal v (x.orders p i)) := by
  have hh (j : ℤ) :
      torusHalf v (x.orders p i + fun _ => j) = torusHalf v (x.orders p i) := by
    rw [torusHalf_three,torusHalf_three,Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]
  rw [chart_long,eigenTorus_value_eq v (W i),(hw i).1.uniform_shift v (α i) (hw i).2,
    hh,eigenTorus_value_eq v (W i),low]
  ring

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
