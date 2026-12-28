/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ObservationSize
public import TruthMines.Results.TripleProductBasic.PieceRelations

/-!
# Descent from an observation bound to every nested ball

The radial recurrence loses one factor linear in the span.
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

private lemma subtract_one : ‖q v - 1‖ ≤ fieldSize v := by
  rw [← field_complex,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg]
  · linarith
  · linarith [field_two v]

variable (A : Weights) (x : Base) (hm : 0 < x.mass)
include hm

public lemma moment_size (n : ℤ) (hn : n ≤ upperBound x) :
    ‖moment v (basic v A) x n‖ ≤ (1 + ((upperBound x - n : ℤ) : ℝ)) *
      (fieldSize v ^ (n - upperBound x) * scaleBound v x) := by
  obtain ⟨ξ⟩ := scale_exists v
  have hu := basic_support v A
  have hr := basic_smooth v A
  have hs := basic_spherical v A
  apply descent (P := fun e =>
    ‖moment v (basic v A) x e‖ ≤ (1 + ((upperBound x - e : ℤ) : ℝ)) *
      (fieldSize v ^ (e - upperBound x) * scaleBound v x)) _ _ hn
  · rw [moment_end x _ ξ le_rfl hu hr hs,sub_self,Int.cast_zero,add_zero,one_mul]
    simpa only [sub_self] using observation_size v A ξ x hm (upperBound x)
  · intro e _ ih
    have ht := sub_eq_iff_eq_add.mp (moment_step x ξ e hu hr hs)
    apply le_of_mul_le_mul_left _ (field_pos v)
    rw [← field_norm,← norm_mul,ht]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add (mul_le_mul (subtract_one v) (observation_size v A ξ x hm e)
      (norm_nonneg _) (field_pos v).le) ih).trans
    rw [show e+1-upperBound x = e-upperBound x+1 by omega,
      zpow_add_one₀ (field_pos v).ne',field_norm]
    push_cast
    exact le_of_eq (by ring)

private lemma close_size (n e : ℤ) (he : e ≤ n) (hi : x.integral)
    (hl : lower (label x) ≤ n) (hn : n ≤ upperBound x) (hb : n-1 ≤ e) :
    ‖moment v (basic v A) x e‖ ≤
      6 * (1 + (x.mass : ℝ)) * (share v x n * scaleBound v x) := by
  apply (moment_size v A x hm e (he.trans hn)).trans
  have ht : (1 + ((upperBound x - e : ℤ) : ℝ)) ≤ 3 * (1 + (x.mass : ℝ)) := by
    have : 1 + (upperBound x - e) ≤ 3 * (1 + (x.mass : ℤ)) := by
      have := span_bound hi hl
      omega
    exact_mod_cast this
  have hs := (zpow_le_zpow_right₀ (show 1 ≤ fieldSize v by linarith [field_two v])
    (show e - upperBound x ≤ n - upperBound x by omega)).trans (share_lower v x n hn)
  apply (mul_le_mul ht (mul_le_mul_of_nonneg_right hs (scale_positive v x).le)
    (mul_nonneg (zpow_pos (field_pos v) _).le (scale_positive v x).le) (by positivity)).trans
  exact le_of_eq (by ring)

public lemma piece_size (hi : x.integral) (n : ℤ) (hl : lower (label x) ≤ n) :
    ‖piece v (basic v A) x n‖ ≤
      12 * (1 + (x.mass : ℝ)) * scaleBound v x * share v x n := by
  have hu := basic_support v A
  have hr := basic_smooth v A
  by_cases hn : n ≤ upperBound x
  · have hs := close_size v A x hm n n le_rfl hi hl hn (by omega)
    rw [piece_formula x n hu hr]
    split
    · linarith [norm_nonneg (moment v (basic v A) x n)]
    · apply (norm_sub_le _ _).trans
      linarith [close_size v A x hm n (n-1) (by omega) hi hl hn le_rfl]
  · rw [piece_vanish x n hi (not_le.mp hn) hu hr,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (scale_positive v x).le) (share_nonneg v x n)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
