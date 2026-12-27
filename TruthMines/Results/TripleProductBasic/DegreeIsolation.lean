/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SpectralWeights
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Extracting a degree from an absolutely summable Laurent series

No analytic continuation is used. A single circle in the open cone suffices.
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

private lemma fourier_power (j : ℤ) (z : AddCircle (1 : ℝ)) :
    fourier j z = (z.toCircle : ℂ) ^ j := by
  rw [fourier_apply,AddCircle.toCircle_zsmul,Circle.coe_zpow]

private lemma character_mean (a : ℂ) (w j : ℤ) :
    (∫ z : AddCircle (1 : ℝ), fourier (-w) z * fourier j z * a ∂AddCircle.haarAddCircle) =
    if j = w then a else 0 := by
  rw [integral_mul_const]
  have he := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) j) w
  simp only [fourierCoeff,smul_eq_mul,Pi.single_apply] at he
  rw [he]
  by_cases h : j = w
  · simp [h]
  · simp [h,Ne.symm h]

public lemma degree_zero {ι : Type} [Countable ι] (d : ι → ℤ) (c : ι → ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i => z ^ d i * c i) 0)
    (w : ℤ) (s : Finset ι) (hs : ∀ i ∈ s, d i = w)
    (hz : ∀ i ∉ s, d i = w → c i = 0) :
    ∑ i ∈ s, c i = 0 := by
  let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
  let F (i : ι) (z : AddCircle (1 : ℝ)) := fourier (-w) z * fourier (d i) z * c i
  have h₀ : HasSum c 0 := by simpa only [one_zpow,one_mul] using h 1 norm_one
  have ht (i : ι) (z : AddCircle (1 : ℝ)) : ‖F i z‖ = ‖c i‖ := by
    simp only [F,norm_mul,fourier_apply,Circle.norm_coe,one_mul]
  have hi (i : ι) : Integrable (F i) μ := by
    have hc : Continuous (F i) :=
      ((fourier _).continuous.mul (fourier _).continuous).mul continuous_const
    exact (integrable_const ‖c i‖).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (ht i z).le)
  have hm : Summable (fun i => ∫ z, ‖F i z‖ ∂μ) := by
    simpa only [ht,integral_const,probReal_univ,one_smul] using
      (show Summable (fun i => ‖c i‖) from h₀.summable.norm)
  have ha (z : AddCircle (1 : ℝ)) : (∑' i, F i z) = 0 := by
    simpa only [F,fourier_power,mul_assoc,mul_zero] using
      ((h z.toCircle (Circle.norm_coe _)).mul_left (fourier (-w) z)).tsum_eq
  have he := (hasSum_integral_of_summable_integral_norm hi hm).tsum_eq
  rw [tsum_eq_sum (s := s)] at he
  · simp only [ha,integral_zero] at he
    refine Eq.trans ?_ he
    refine sum_congr rfl fun i h' => ?_
    exact ((character_mean (c i) w (d i)).trans (ite_eq_left (hs i h'))).symm
  · intro i hi'
    unfold F μ
    rw [character_mean]
    split
    · exact hz _ hi' ‹_›
    · rfl

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
