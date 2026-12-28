/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BoxLaw
public import TruthMines.Results.TripleProductBasic.RowsTransform

/-!
# Exact Fourier cutoff for normalized box measure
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

variable (x : Base) (n : ℤ) (ξ : Scale v)

private lemma as_product (c : Free v) :
    kernel v ξ x n c 1 =
    phase v ξ (∑ i, (entry v (orderAt x n) 1 * fiber v x 1 i) * c.1 i) *
    phase v ξ (power v (orderAt x n) * c.2) := by
  simp only [kernel,joint,mul_one,mul_add,mul_sum,entry,Subgroup.coe_one,Units.val_one,
    AddChar.map_add_eq_mul,mul_assoc]
  exact mul_comm _ _

private lemma cutoff_cond :
    (0 ≤ orderAt x n ∧ ∀ i, (x.b i : ℤ) ≤ orderAt x n + x.κ i) ↔ upperBound x ≤ n := by
  rw [upper_iff,orderAt]
  constructor
  · exact fun h => ⟨by omega,fun i => by have := h.2 i; omega⟩
  · exact fun h => ⟨by omega,fun i => by have := h.2 i; omega⟩

public lemma rectangle_wave :
    q v ^ (-(size x.b : ℤ)) *
      waveIntegral v ξ x n ((rectangle v x.b).indicator 1) =
      if upperBound x ≤ n then 1 else 0 := by
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  have he (c : Free v) :
      (rectangle v x.b).indicator (1 : Free v → ℂ) c * kernel v ξ x n c 1 =
      (rectangle v x.b).indicator (fun z => kernel v ξ x n z 1) c := by
    simp [Set.indicator_apply]
  have ht : ‖power v (orderAt x n)‖ * v.step ^ (0 : ℤ) ≤ 1 ↔ 0 ≤ orderAt x n := by
    rw [norm_power,zpow_zero,mul_one,← zpow_zero v.step,step_cmp]
    omega
  simp only [waveIntegral,he]
  rw [integral_indicator (rectangle_measurable v _)]
  simp only [as_product,freeMeasure,rectangle]
  rw [setIntegral_prod_mul (fun y : Triple v => phase v ξ (∑ i,
      (entry v (orderAt x n) 1 * fiber v x 1 i) * y i))
      (fun z => phase v ξ (power v (orderAt x n) * z)),
    box_transform,ball_transform]
  simp only [ht,ray_cutoff,← cutoff_cond,prod_pow_eq_pow_sum,size]
  by_cases hd : 0 ≤ orderAt x n
  · simp only [hd,true_and,ite_true,zpow_zero,mul_one]
    split
    · rw [← zpow_natCast,← zpow_add₀ (q_ne_zero v),neg_add_cancel,zpow_zero]
    · rw [mul_zero]
  · simp [hd]

public lemma rectangle_step :
    q v * cumulative v x n 1 - cumulative v x (n+1) 1 =
    (q v - 1) * (if upperBound x ≤ n then 1 else 0) := by
  obtain ⟨ξ⟩ := scale_exists v
  rw [← rectangle_wave v x n ξ]
  apply cumulative_step
  · apply (integrable_indicator_iff (rectangle_measurable v _)).mpr
    exact integrableOn_const (by rw [rectangle_mass]; exact ENNReal.ofReal_ne_top)
  · intro z c
    simp [Set.indicator_apply,rectangle_mem,unitChange,norm_mul,
      (Place.mem_subgroup_fin v z.val).mp z.property]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
