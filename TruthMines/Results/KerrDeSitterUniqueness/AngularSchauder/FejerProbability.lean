/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.Bott
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.AffineAverage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The genuine Fejér probability kernel and a uniform concentration bound

Uses the established Core Fejér kernel, its exact mass and tail bound.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.Bott
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

/-- Normalized Fejér probability density on one full angular interval. -/
def fejerProbability (N : ℕ) : Measure ℝ :=
  (volume.restrict (Icc (-Real.pi) Real.pi)).withDensity
    (fun t=>ENNReal.ofReal ((2*Real.pi)⁻¹*fejerKernel N t))

private theorem fejerDensity_nonneg (N : ℕ) (t : ℝ) :
    0≤(2*Real.pi)⁻¹*fejerKernel N t :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (fejerKernel_nonneg N t)

instance fejerProbability_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (fejerProbability N) := by
  constructor
  have hi : IntegrableOn (fun t=> (2*Real.pi)⁻¹*fejerKernel N t) (Icc (-Real.pi) Real.pi) :=
    (continuous_const.mul (continuous_fejerKernel N)).integrableOn_Icc
  rw [fejerProbability,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fejerDensity_nonneg N)),
    integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_fejerKernel,ENNReal.ofReal_one]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_fejerProbability (N : ℕ) (g : ℝ→F) :
    ∫ t,g t ∂fejerProbability N =
      (2*Real.pi)⁻¹ • ∫ t in (-Real.pi)..Real.pi,fejerKernel N t • g t := by
  have hc : Continuous (fun t=> (2*Real.pi)⁻¹*fejerKernel N t) :=
    continuous_const.mul (continuous_fejerKernel N)
  have hm : Measurable (fun t=>ENNReal.ofReal ((2*Real.pi)⁻¹*fejerKernel N t)) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  rw [fejerProbability,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) g]
  simp_rw [ENNReal.toReal_ofReal (fejerDensity_nonneg N _),mul_smul]
  rw [integral_smul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- Uniform concentration for any continuous norm-bounded observable
small near zero. The explicit remainder tends to zero with N. -/
theorem norm_fejerProbability_integral_le (N : ℕ) {g : ℝ→F} (hg : Continuous g)
    {δ ε M : ℝ} (hδ : 0<δ) (hδπ : δ<Real.pi) (hε : 0≤ε) (hM : 0≤M)
    (hnear : ∀ t, |t|≤δ→‖g t‖≤ε) (hbound : ∀ t,‖g t‖≤M) :
    ‖∫ t,g t ∂fejerProbability N‖≤
      ε+M*((N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2) := by
  let C := (N+1:ℝ)⁻¹*(2/Real.sin (δ/2))^2
  have hC : 0≤C := by dsimp [C]; positivity
  have h : ∀ t∈Icc (-Real.pi) Real.pi, ‖fejerKernel N t • g t‖≤ε*fejerKernel N t+M*C := by
    intro t ht
    rw [norm_smul,Real.norm_of_nonneg (fejerKernel_nonneg N t)]
    by_cases ha : |t|≤δ
    · exact ((mul_le_mul_of_nonneg_left (hnear t ha) (fejerKernel_nonneg N t)).trans_eq (mul_comm _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg hM hC))
    · have htail := fejerKernel_tail_le N hδ hδπ (le_of_not_ge ha) (abs_le.mpr ht)
      exact (mul_le_mul htail (hbound t) (norm_nonneg _) hC).trans
        (by linarith [mul_nonneg hε (fejerKernel_nonneg N t)])
  have hpi : -Real.pi≤Real.pi := by linarith [Real.pi_pos]
  have hcont : Continuous (fun t=> fejerKernel N t • g t) := (continuous_fejerKernel N).smul hg
  have hmajor : Continuous (fun t=>ε*fejerKernel N t+M*C) :=
    (continuous_const.mul (continuous_fejerKernel N)).add continuous_const
  have hest : ‖∫ t in (-Real.pi)..Real.pi, fejerKernel N t • g t‖≤
      ∫ t in (-Real.pi)..Real.pi, ε*fejerKernel N t+M*C := by
    apply (intervalIntegral.norm_integral_le_integral_norm hpi).trans
    exact intervalIntegral.integral_mono_on hpi (hcont.norm.intervalIntegrable _ _)
      (hmajor.intervalIntegrable _ _) h
  rw [integral_fejerProbability,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  refine (mul_le_mul_of_nonneg_left hest (inv_nonneg.mpr (by positivity))).trans_eq ?_
  have hi : IntervalIntegrable (fun t=>ε*fejerKernel N t) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (continuous_fejerKernel N)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi (intervalIntegrable_const (c:=M*C)),intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  rw [mul_add,show (2*Real.pi)⁻¹*(ε*∫ t in (-Real.pi)..Real.pi,fejerKernel N t)=
      ε*((2*Real.pi)⁻¹*∫ t in (-Real.pi)..Real.pi,fejerKernel N t) by ring,integral_fejerKernel,mul_one]
  dsimp [C]
  congr 1
  field_simp
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
