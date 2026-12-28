/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrameDecay
public import TruthMines.Results.TripleProductBasic.FreeBoxes

/-!
# Matching the analytic saving with the volume of each box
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

@[expose] public def saving (x : Base) : ℕ :=
  if x.mass = 0 then 0 else x.mass / 960 + 1

public def lengthBound (n : ℕ) : ℕ := 960 * (n+1)

public lemma length_eq (n : ℕ) : lengthBound n = 960 * (n+1) := by unfold lengthBound; rfl

@[expose] public def widths (n : ℕ) : Finset Orders :=
  Fintype.piFinset (fun _ : B => range (lengthBound n))

public lemma widths_card (n : ℕ) : (widths n).card = lengthBound n ^ 3 := by
  rw [widths,Fintype.card_piFinset,prod_const,card_range,card_univ]
  rfl

public lemma saving_bound (x : Base) : x.mass < lengthBound (saving x) := by
  unfold lengthBound saving
  split <;> omega

public lemma entries {x : Base} (h : x.integral) (i : B) :
    x.T i ≤ x.mass ∧ x.κ i ≤ x.mass ∧ x.a i ≤ x.mass ∧ x.b i ≤ x.mass := by
  have h₁ : x.κ i + x.T i ≤ x.mass :=
    single_le_sum_of_canonicallyOrdered (f := fun j => x.κ j + x.T j) (mem_univ i)
  have h₂ := h i
  omega

public lemma width_choice {x : Base} (hi : x.integral) (J : Orders) (h : ∀ i, J i ≤ x.b i) :
    J ∈ widths (saving x) := by
  simp only [widths,Fintype.mem_piFinset,mem_range]
  exact fun i => ((h i).trans (entries hi i).2.2.2).trans_lt (saving_bound x)

@[expose] public def factor (n : ℕ) := (profileConstant : ℝ) * lengthBound n ^ 46

@[expose] public def rectangleCost (x : Base) (J : Orders) : ℝ≥0∞ :=
  ENNReal.ofReal (factor (saving x) ^ 2) * Q v (cost x - widthSum J - saving x)

@[expose] public def cover (x : Base) (J : Orders) : Free v → ℝ≥0∞ :=
  (rectangle v J).indicator (fun _ => rectangleCost v x J)

public lemma cover_measurable (x : Base) (J : Orders) : Measurable (cover v x J) :=
  measurable_const.indicator (rectangle_measurable v J)

public lemma cover_integral (x : Base) (J : Orders) :
    Q v (-cost x) * (∫⁻ z, cover v x J z ∂freeMeasure v) =
    ENNReal.ofReal (factor (saving x) ^ 2) * Q v (-(saving x : ℤ)) := by
  rw [cover,lintegral_indicator (rectangle_measurable v J),setLIntegral_const,
    rectangleCost,rectangle_mass,mul_assoc (ENNReal.ofReal _),mul_left_comm,← Q_add,
    ← Q_add,show -cost x + (cost x - widthSum J - (saving x : ℤ) + widthSum J) =
      -(saving x : ℤ) by ring]

variable {v} {x : Base}

public lemma energy_decay {f : Section v} (hd : decay v f) (hx : 0 < x.mass)
    (z : Free v) : energyAt v f x z ≤ rectangleCost v x (width v x z.1) := by
  let e := cost x - widthSum (width v x z.1) - saving x
  have he : e = gauge v x z.1 - ((x.mass / 960 + 1 : ℕ) : ℤ) := by
    rw [gauge,sum_sub_distrib,← add_sub_assoc]
    simp only [e,saving,ite_eq_right hx.ne',cost,widthSum]
  have hb : ‖f x 1 z.1 z.2‖ ≤ factor (saving x) * rootQ v ^ e := by
    refine (hd _ _ _ _ hx).trans ?_
    rw [he,factor]
    have hpos := zero_lt_one.trans_le constant_one
    have ht := zero_lt_one.trans (rootQ_pos v)
    have hn : 1 + (x.mass : ℝ) ≤ lengthBound (saving x) := by
      rw [add_comm]
      exact_mod_cast saving_bound x
    gcongr
  have ho : (rootQ v ^ e) ^ 2 = (v.asIdeal.absNorm : ℝ) ^ e := by
    rw [← zpow_natCast,← zpow_mul,mul_comm e,zpow_mul,zpow_natCast,rootQ,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  rw [mul_pow,ho,ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact h

end Fourier

end TruthMines.Results.TripleProductBasic
