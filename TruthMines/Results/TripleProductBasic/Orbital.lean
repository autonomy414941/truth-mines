/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LocalSum
public import TruthMines.Results.TripleProductBasic.RowsTransform

/-!
# The oscillatory integral of the locally finite sum

At fixed orders the same finite set suffices at every point.
Both angular integrations now have constant integrands.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (χ : Scale v)
open scoped Classical

variable (A : Weights) (x : Base) (p : ℤ)

private lemma last_sum (z : Angular v) (w : Angles v) (y : Triple v) :
    (∫ d, basic v A x w y d * oscillator v χ x p z w y d ∂unitAdditiveHaar v) =
      ∑ a ∈ pool x, a.val.last v χ A p z w y := by
  simp only [basic,Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [← (mem_pool x a).mp ha]
    rfl
  · intro a ha
    rw [← (mem_pool x a).mp ha]
    exact a.val.last_int v χ A p z w y

private lemma rows_sum (z : Angular v) (w : Angles v) :
    (∫ y, ∫ d, basic v A x w y d * oscillator v χ x p z w y d
      ∂unitAdditiveHaar v ∂tensorHaar v) =
      ∑ a ∈ pool x, a.val.outputValue v A p := by
  simp_rw [last_sum]
  rw [integral_finsetSum _ (fun a _ => a.val.rows_int v χ A p z w)]
  simp_rw [Raw.rows_value]

public lemma angular_univ : angularHaar v Set.univ = 1 := by
  let : IsProbabilityMeasure (angles v) := isProbabilityMeasure_iff.mpr (angle_univ v)
  rw [angularHaar,Measure.pi_univ]
  simp

public lemma orbital_basic : orbital v χ (basic v A) x p =
    ∑ a ∈ pool x, a.val.outputValue v A p := by
  simp only [orbital,rows_sum,integral_const,Measure.real,angular_univ,angle_univ,
    ENNReal.toReal_one,one_smul]

end TruthMines.Results.TripleProductBasic
