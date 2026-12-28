module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Momentum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Scaling the transfer dispersion

Write the reciprocal of the one-step transfer factor as 1 + e.
After multiplication by the number of steps e tends to the continuum
momentum length. A lower bound remains valid up to the edges of the zone.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open scoped Real

private def excess (a : ℝ) : ℝ := Real.sqrt a * ((Real.sqrt a + Real.sqrt (4 + a)) / 2)

private theorem excess_eq {a : ℝ} (ha : 0 ≤ a) :
    excess a = a / 2 + Real.sqrt (a * (4 + a)) / 2 := by
  rw [Real.sqrt_mul ha]
  unfold excess
  nlinarith only [Real.sq_sqrt ha]

private theorem transfer_eq {a : ℝ} (ha : 0 ≤ a) :
    maxwellTimeBase a = (1 + excess a)⁻¹ := by
  rw [maxwellTimeBase, excess_eq ha, add_assoc]

private theorem excess_lower {a : ℝ} (ha : 0 ≤ a) : Real.sqrt a ≤ excess a := by
  unfold excess
  apply le_mul_of_one_le_right (Real.sqrt_nonneg _)
  have ht : 2 ≤ Real.sqrt (4 + a) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  linarith only [ht, Real.sqrt_nonneg a]

private theorem excess_upper {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 12) :
    1 + excess a ≤ 16 := by
  rw [excess_eq ha]
  have ht : Real.sqrt (a * (4 + a)) ≤ 14 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith only [ha, hb, mul_le_mul_of_nonneg_left hb ha]
  linarith

theorem tendsto_symbol_zero (p : Fin 3 → ℝ) :
    Tendsto (fun n => spatialSymbol (scalePoint n p)) atTop (𝓝 0) := by
  have hv := (continuous_spatialSymbol.tendsto _).comp (tendsto_scalePoint p)
  simpa [Function.comp_def, spatialSymbol, spatialModeLambda] using hv

theorem dispersion_limit (p : Fin 3 → ℝ) :
    Tendsto (fun n => maxwellTimeBase (spatialSymbol (scalePoint n p)) ^ n)
      atTop (𝓝 (Real.exp (-radius p))) := by
  let a := fun n => spatialSymbol (scalePoint n p)
  have hv : Tendsto a atTop (𝓝 0) := tendsto_symbol_zero p
  have he : Tendsto (fun n : ℕ => (n : ℝ) * excess (a n)) atTop (𝓝 (radius p)) := by
    have hr : Tendsto (fun n => (Real.sqrt (a n) + Real.sqrt (4 + a n)) / 2)
        atTop (𝓝 1) := by
      have h := (hv.sqrt.add ((tendsto_const_nhds (x := (4 : ℝ))).add hv).sqrt).div_const 2
      have hs : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [hs] at h
      exact h
    simpa only [excess, mul_assoc, mul_one, a] using (scaled_symbol p).mul hr
  have he' := (Real.tendsto_one_add_pow_exp_of_tendsto he).inv₀
    (Real.exp_pos (radius p)).ne'
  rw [Real.exp_neg]
  refine he'.congr fun n => ?_
  rw [transfer_eq (spatialSymbol_nonneg _), inv_pow]

theorem dispersion_bound (p : Fin 3 → ℝ) {n : ℕ} (hn : 0 < n)
    (hp : scalePoint n p ∈ zone) :
    maxwellTimeBase (spatialSymbol (scalePoint n p)) ^ n ≤
      Real.exp (-(1 / (8 * π) * radius p)) := by
  let a := spatialSymbol (scalePoint n p)
  have ha : 0 ≤ a := spatialSymbol_nonneg _
  have hb := excess_lower ha
  have hc : 1 + excess a ≤ 16 := excess_upper ha (symbol_le _)
  have hd : 0 < 1 + excess a := by linarith only [hb, Real.sqrt_nonneg a]
  have hq : maxwellTimeBase a ≤ 1 - Real.sqrt a / 16 := by
    rw [transfer_eq ha, ← one_div, div_le_iff₀ hd]
    linarith only [hb, mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg a)]
  have hq' : maxwellTimeBase a ≤ Real.exp (-(Real.sqrt a / 16)) := by
    exact hq.trans (by linarith only [Real.add_one_le_exp (-(Real.sqrt a / 16))])
  refine (pow_le_pow_left₀ (maxwellTimeBase_pos ha).le hq' n).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hm : 2 / π * radius p ≤ (n : ℝ) * Real.sqrt a := (symbol_bounds p hn hp).1
  have he : 1 / (8 * π) * radius p = (2 / π * radius p) / 16 := by ring
  rw [he]
  linarith only [hm]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
