/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.AverageSize

/-!
# Exponential decay for the canonical function in the physical gauge

The factor undone on each box restores exactly the worst-case
exponent allowed by the integral bounds on the free variables.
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

private lemma gauge_bound {x : Base} {c : Free v} (hi : x.integral)
    (hc : c ∈ rectangle v x.b) :
    -index x + heightIndex (label x) ≤ gauge v x c.1 := by
  have hw (i : B) : width v x c.1 i ≤ x.b i :=
    Nat.sInf_le ⟨by omega,((rectangle_mem v _ _).mp hc).1 i⟩
  rw [index,height_formula hi,gauge,Base.mass_eq]
  simp only [size,Fin.sum_univ_three,Nat.cast_add]
  have := hw 0
  have := hw 1
  have := hw 2
  omega

private lemma restore {x : Base} {c : Free v} (hi : x.integral)
    (hc : c ∈ rectangle v x.b) :
    ‖(factor v x)⁻¹‖ * classBound v x ≤
      profileConstant * (1 + (x.mass : ℝ)) ^ 46 *
        rootQ v ^ (gauge v x c.1 - ((x.mass / 960 + 1 : ℕ) : ℤ)) := by
  have hp := root_pos v
  have ht := zero_lt_one.trans_le constant_one
  rw [norm_inv,factor_norm,classBound,mul_left_comm,← zpow_neg,← zpow_add₀ hp.ne']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply zpow_le_zpow_right₀ (rootQ_pos v).le
  rw [← add_sub_assoc]
  exact sub_le_sub (gauge_bound v hi hc) le_rfl

private lemma restore_average (A : Weights) (x : Base) (w : Angles v)
    (c : Free v) (hm : 0 < x.mass)
    (hz : project v (basic v A) x w c.1 c.2 ≠ 0) :
    ‖project v (basic v A) x w c.1 c.2‖ ≤
      profileConstant * (1 + (x.mass : ℝ)) ^ 46 *
        rootQ v ^ (gauge v x c.1 - ((x.mass / 960 + 1 : ℕ) : ℤ)) := by
  have hu : supported v (project v (basic v A)) := assembled_support v _
  have hi := (hu _ _ _ _ hz).1
  have hc := in_box (c := c) x hu hz
  obtain ⟨n,hn,hs⟩ := stratum_exists v x w hi hc
  obtain ⟨hl,hn⟩ := mem_Icc.mp hn
  rw [project,assembled_value _ hi hc hl hs,norm_mul]
  exact (mul_le_mul_of_nonneg_left (average_size v A hi hm hl hn)
    (norm_nonneg _)).trans (restore v hi hc)

public lemma projected_decay (A : Weights) : decay v (project v (basic v A)) := by
  intro x w y d hm
  by_cases hz : project v (basic v A) x w y d = 0
  · rw [hz,norm_zero]
    have hp := root_pos v
    have ht := zero_lt_one.trans_le constant_one
    positivity
  exact restore_average v A x w (y,d) hm hz

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
