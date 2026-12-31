module

public import TruthMines.Results.SphericalSlicing.Reconstruction
import Mathlib.Analysis.Real.Pi.Bounds
import TruthMines.Core.Probability.GaussianProjection
import Mathlib.Probability.Independence.Basic

/-!
# A Gaussian estimate for sign separation

The two bisectors of equal-length vectors are perpendicular. Conditioning
on the difference coordinate reduces sign separation to a scalar strip
probability.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def strip (a t : ℝ) : ℝ := if |t| ≤ |a| then 1 else 0

lemma strip_value (a t : ℝ) : strip a t = 0 ∨ strip a t = 1 := by unfold strip; split <;> simp

lemma strip_measurable : Measurable (fun z : ℝ × ℝ => strip z.1 z.2) := by
  unfold strip
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

lemma normal_strip (a : ℝ) : (∫ t, strip a t ∂N) ≤ 2 * |a| := by
  have he : strip a = (Icc (-|a|) |a|).indicator (1 : ℝ → ℝ) := by
    funext t
    simp [strip, Set.indicator, abs_le]
  rw [he, integral_indicator_one measurableSet_Icc, Measure.real,
    gaussianReal_apply 0 one_ne_zero]
  have h (t : ℝ) : gaussianPDF 0 1 t ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine (mul_le_of_le_one_left (exp_pos _).le ?_).trans (exp_le_one_iff.mpr (by nlinarith))
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  have H := setLIntegral_mono' (s := Icc (-|a|) |a|) (μ := volume) measurableSet_Icc
    (f := gaussianPDF 0 1) (g := fun _ => 1) fun t _ => h t
  rw [setLIntegral_const, one_mul, Real.volume_Icc] at H
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans ?_
  rw [ENNReal.toReal_ofReal (by linarith [abs_nonneg a])]
  linarith

lemma strip_average {u v : E} (hu : ‖u‖ = 1) (ho : ⟪v,u⟫ = 0) :
    (∫ h, strip ⟪v,h⟫ ⟪u,h⟫ ∂γ) ≤ 2 * (‖v‖ * moment) := by
  let Q := (γ).map fun h => ⟪v,h⟫
  have hm : Measurable (fun h => ⟪v,h⟫) := by fun_prop
  have : IsProbabilityMeasure Q := ⟨by rw [show Q = _ from rfl, Measure.map_apply hm .univ,
    preimage_univ, measure_univ]⟩
  have hi : Integrable (fun z : ℝ × ℝ => strip z.1 z.2) (Q.prod N) := by
    refine int_bounded strip_measurable (K := 1) fun z => ?_
    rcases strip_value z.1 z.2 with h|h <;> simp [h]
  have H := IndepFun.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
    (TruthMines.Core.Probability.GaussianProjection.inner_indep ho)
  rw [TruthMines.Core.Probability.GaussianProjection.map_inner_unit hu] at H
  have hi' : Integrable (fun t => |t|) Q := by
    rw [show Q = _ from rfl, integrable_map_measure (by fun_prop) hm.aemeasurable]
    exact (IsGaussian.integrable_dual γ (innerSL ℝ v)).abs
  have hq : (∫ t, |t| ∂Q) = ‖v‖ * moment := by
    rw [show Q = _ from rfl, integral_map hm.aemeasurable (by fun_prop), abs_inner]
  rw [← hq, ← integral_const_mul, ← integral_map
    (φ := fun h => (⟪v,h⟫,⟪u,h⟫)) (by fun_prop) strip_measurable.aestronglyMeasurable,
    H, integral_prod _ hi]
  exact integral_mono hi.integral_prod_left (hi'.const_mul 2) normal_strip

end TruthMines.SphericalSlicing
