/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Observations

/-!
# Moment differences, stabilization and the inverse relation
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

variable {v} {f : Section v} (x : Base) (n : ℤ)

public lemma piece_formula (hu : supported v f) (hm : smooth v f) :
    piece v f x n =
    if n = lower (label x) then moment v f x n
    else moment v f x n - moment v f x (n-1) := by
  unfold piece stratum moment cumulative
  split
  · rfl
  · exact setIntegral_sdiff (window_clopen v x 1 _).isClosed.measurableSet
      (density_integrable x hu hm).integrableOn (window_mono v x 1 (by omega))

public lemma piece_vanish (hi : x.integral) (hn : upperBound x < n)
    (hu : supported v f) (hm : smooth v f) : piece v f x n = 0 := by
  have := lower_le hi
  rw [piece_formula x n hu hm,ite_eq_right (show n ≠ lower (label x) by omega),
    moment,moment,cumulative_tail x n _ hn.le,cumulative_tail x (n-1) _ (by omega),sub_self]

public lemma q_sub_ne (v : FinPlace K) : q v - 1 ≠ 0 := by
  rw [← field_complex,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
  linarith [field_two v]

public lemma moment_end (ξ : Scale v) (hn : upperBound x ≤ n)
    (hu : supported v f) (hm : smooth v f) (hs : spherical v f) :
    moment v f x n = observation v ξ f x n := by
  have he : moment v f x (n+1) = moment v f x n := by
    rw [moment,moment,cumulative_tail x n _ hn,cumulative_tail x (n+1) _ (by omega)]
  have ht := moment_step x ξ n hu hm hs
  rw [he,← sub_one_mul] at ht
  exact mul_left_cancel₀ (q_sub_ne v) ht

@[expose] public def ceilingAt (s : Label) : ℤ :=
  ∑ y ∈ members s, 2 * (y.mass : ℤ)

public lemma ceiling_bound {x : Base} {s : Label} (h : x ∈ members s) :
    upperBound x ≤ ceilingAt s :=
  (upper_bound (mem_members.mp h).1).trans
    (single_le_sum (f := fun y : Base => 2 * (y.mass : ℤ)) (fun _ _ => by positivity) h)

public structure Admissible (f : Section v) : Prop where
  support : supported v f
  regular : smooth v f
  radial : spherical v f

variable {s : Label} (hf : Admissible f) (ξ : Scale v)
include hf

public lemma sum_step (s : Label) :
    q v * (∑ y ∈ members s, moment v f y n) - (∑ y ∈ members s, moment v f y (n+1)) =
      (q v - 1) * (∑ y ∈ members s, observation v ξ f y n) := by
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun y _ => moment_step y ξ n hf.support hf.regular hf.radial

public lemma sum_end (hn : ceilingAt s ≤ n) :
    (∑ y ∈ members s, moment v f y n) = ∑ y ∈ members s, observation v ξ f y n :=
  sum_congr rfl fun y h => moment_end y n ξ ((ceiling_bound h).trans hn)
    hf.support hf.regular hf.radial

public lemma sum_piece (s : Label) :
    (∑ y ∈ members s, piece v f y n) = (∑ y ∈ members s, moment v f y n) -
      (if n = lower s then 0 else ∑ y ∈ members s, moment v f y (n-1)) := by
  by_cases hn : n = lower s
  · rw [ite_eq_left hn,sub_zero]
    apply sum_congr rfl
    intro y h
    rw [piece_formula y n hf.support hf.regular,(mem_members.mp h).2,ite_eq_left hn]
  · rw [ite_eq_right hn,← sum_sub_distrib]
    apply sum_congr rfl
    intro y h
    rw [piece_formula y n hf.support hf.regular,(mem_members.mp h).2,ite_eq_right hn]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
