/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.MomentSize
public import TruthMines.Results.TripleProductBasic.Projection
public import TruthMines.Results.TripleProductBasic.FrameDecay

/-!
# Uniform control of weighted averages on the joint strata

Mass is comparable inside a class. The normalizing height is
constant on it, so moving between boxes costs no power of q.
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

@[expose] public def classBound (x : Base) : ℝ :=
  profileConstant * (1 + (x.mass : ℝ)) ^ 46 *
    rootQ v ^ (heightIndex (label x) - ((x.mass / 960 + 1 : ℕ) : ℤ))

variable {x y : Base}

private lemma change_box (hi : x.integral) (hj : y.integral) (he : label y = label x) :
    12 * (1 + (y.mass : ℝ)) * scaleBound v y ≤ classBound v x := by
  have h₁ := mass_le hj hi he
  have h₂ := mass_le hi hj he.symm
  have hp : 1 + (y.mass : ℝ) ≤ 3 * (1 + (x.mass : ℝ)) := by
    exact_mod_cast (show 1 + y.mass ≤ 3 * (1 + x.mass) by omega)
  have hr : ((x.mass / 960 + 1 : ℕ) : ℤ) ≤ reserve y := by unfold reserve; omega
  rw [classBound,scaleBound,he,← mul_assoc]
  apply mul_le_mul _ (zpow_le_zpow_right₀ (rootQ_pos v).le (by omega))
    (zpow_pos (root_pos v) _).le (by have := zero_lt_one.trans_le constant_one; positivity)
  calc
    _ = 216 * 12 * (1 + (y.mass : ℝ)) ^ 46 := by ring
    _ ≤ 216 * 12 * (3 * (1 + (x.mass : ℝ))) ^ 46 := by gcongr
    _ = _ := by rw [mul_pow,← mul_assoc,profileConstant]

public lemma average_size (A : Weights) (hi : x.integral) (hm : 0 < x.mass)
    {n : ℤ} (hl : lower (label x) ≤ n) (hn : n ≤ upperBound x) :
    ‖averageOf v (basic v A) (label x) n‖ ≤ classBound v x := by
  have hx : x ∈ members (label x) := mem_members.mpr ⟨hi,rfl⟩
  have hp := lt_of_lt_of_le (share_pos v x n hn) (share_le hx n)
  rw [averageOf,norm_div,Complex.norm_of_nonneg hp.le,div_le_iff₀ hp,totalShare,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro y hy
  obtain ⟨hj,he⟩ := mem_members.mp hy
  have hmy : 0 < y.mass := by have := mass_le hi hj he.symm; omega
  apply (piece_size v A y hmy hj n (by rwa [he])).trans
  exact mul_le_mul_of_nonneg_right (change_box v hi hj he) (share_nonneg v y n)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
