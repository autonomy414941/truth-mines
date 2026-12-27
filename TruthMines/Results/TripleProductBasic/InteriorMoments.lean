/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.AbsoluteTransfer

/-!
# Order-independent normalized moments strictly inside the boxes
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

attribute [local instance] probability

variable {v} {x y : Base} {n : ℤ} (C : StratumValues)

private lemma scaled_ball (v : FinPlace K) (hx : n ≤ upperBound x) :
    q v ^ upperBound x * ((law v x).real (window v x 1 n) : ℂ) = q v ^ n := by
  rw [window_mass v x hx,Complex.ofReal_zpow,field_complex,← zpow_add₀ (q_ne_zero v)]
  rw [add_sub_cancel]

private lemma scaled_share (v : FinPlace K) (hx : n ≤ upperBound x) :
    q v ^ upperBound x * (share v x n : ℂ) = q v ^ n -
      (if n = lower (label x) then 0 else q v ^ (n-1)) := by
  unfold share stratum
  split
  · rw [sub_zero,scaled_ball v hx]
  · rw [measureReal_sdiff (window_mono v x 1 (show n-1 ≤ n by omega))
      (window_clopen v _ _ _).isClosed.measurableSet,Complex.ofReal_sub,mul_sub,
      scaled_ball v hx,scaled_ball v (show n-1 ≤ upperBound x by omega)]

public lemma scaled_moment (v : FinPlace K) (hi : x.integral) (hj : y.integral)
    (he : label x = label y) (hl : lower (label x) ≤ n) (hx : n ≤ upperBound x)
    (hy : n ≤ upperBound y) :
    q v ^ upperBound x * moment v (assemble v C) x n =
    q v ^ upperBound y * moment v (assemble v C) y n := by
  have hf := admissible_assemble v C
  have hp (j : ℤ) (hl : lower (label x) ≤ j) (hx : j ≤ upperBound x) (hy : j ≤ upperBound y) :
      q v ^ upperBound x * piece v (assemble v C) x j =
      q v ^ upperBound y * piece v (assemble v C) y j := by
    rw [projected_piece _ hi hl,projected_piece _ hj (by rwa [← he]),
      ← mul_assoc,← mul_assoc,scaled_share v hx,scaled_share v hy,he]
  induction n using Int.inductionOn' (b := lower (label x)) with
  | zero =>
    have ht := hp _ hl hx hy
    simpa only [piece_formula _ _ hf.support hf.regular,← he,ite_true] using ht
  | succ k hk ih =>
    have ht := hp _ hl hx hy
    simp only [piece_formula _ _ hf.support hf.regular,← he,ite_eq_right (show
      k+1 ≠ lower (label x) by omega),add_sub_cancel_right,mul_sub,
      ih hk (by omega) (by omega)] at ht
    exact sub_left_inj.mp ht
  | pred _ _ _ => omega

public lemma scaled_observation (ξ : Scale v) (hi : x.integral) (hj : y.integral)
    (he : label x = label y) (hl : lower (label x) ≤ n) (hx : n < upperBound x)
    (hy : n < upperBound y) :
    q v ^ upperBound x * observation v ξ (assemble v C) x n =
    q v ^ upperBound y * observation v ξ (assemble v C) y n := by
  have hf := admissible_assemble v C
  apply mul_left_cancel₀ (q_sub_ne v)
  rw [mul_left_comm,mul_left_comm (q v - 1) (q v ^ upperBound y),
    ← moment_step x ξ n hf.support hf.regular hf.radial,
    ← moment_step y ξ n hf.support hf.regular hf.radial,mul_sub,mul_sub,
    mul_left_comm (q v ^ upperBound x) (q v),mul_left_comm (q v ^ upperBound y) (q v),
    scaled_moment C v hi hj he hl hx.le hy.le,
    scaled_moment C v hi hj he (show lower (label x) ≤ n+1 by omega) hx hy]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
