module

public import TruthMines.Core.Analysis.TransportDual.Fourier.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Spherical and pointwise Fourier distances of real order
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Core.Analysis.FourierTransport

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open scoped InnerProductSpace

variable {d : ℕ} (μ ν : Measure (Space d))

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma error_le (ξ : Space d) : error μ ν ξ ≤ 2 := by
  refine (norm_sub_le ..).trans ?_
  linarith [norm_charFun_le_one (μ := μ) ξ,norm_charFun_le_one (μ := ν) ξ]

@[fun_prop] lemma error_cont : Continuous (error μ ν) :=
  (continuous_charFun.sub continuous_charFun).norm

private lemma angular_error_cont (ξ : Space d) :
    Continuous (fun g : Orth d => error μ ν (turn g ξ)^2) := by
  have h : Continuous (fun g : Orth d => turn g ξ) :=
    (continuous_orthApply_const ξ).comp continuous_inv
  exact ((error_cont μ ν).comp h).pow 2

variable {μ ν} {p D a : ℝ}

lemma Uniform.angular (h : Uniform μ ν p D) : Angular μ ν p D where
  nn := h.1
  bound ξ := by
    refine (integral_mono ((angular_error_cont μ ν ξ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const ((D * ‖ξ‖^p)^2))
      (fun g => ?_)).trans_eq (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [error] using h.2 (turn g ξ)) _

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma Angular.dilate (h : Angular μ ν p D) (ha : 0 < a) :
    Angular (μ.map (a • ·)) (ν.map (a • ·)) p (D * a^p) where
  nn := mul_nonneg h.nn (by positivity)
  bound ξ := by
    have e := h.bound (a • ξ)
    simp only [map_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.mul_rpow ha.le (norm_nonneg _),
      ← mul_assoc,error] at e
    simpa only [error,charFun_map_smul] using e

lemma Angular.eq_zero (h : Angular μ ν p 0) : μ = ν := by
  apply Measure.ext_of_charFun
  funext ξ
  have he := angular_error_cont μ ν ξ
  have hz : (∫ g, error μ ν (turn g ξ)^2 ∂orthHaar d) = 0 := by
    refine le_antisymm ?_ (integral_nonneg (fun _ => sq_nonneg _))
    simpa using h.bound ξ
  have hv := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hz
  have hw := Measure.eq_of_ae_eq hv he (by fun_prop)
  have he1 : turn (1:Orth d) ξ = ξ := by rw [turn,inv_one]; exact orthApply_one _
  simpa [he1,error,sub_eq_zero] using congrFun hw 1

section Supremum

variable {d : ℕ} {μ ν : Measure (Space d)} {p D : ℝ}

lemma Uniform.ratio (h : Uniform μ ν p D) (ξ : Space d) :
    error μ ν ξ / ‖ξ‖^p ≤ D := by
  by_cases hz : ‖ξ‖^p = 0
  · rw [hz,div_zero]
    exact h.1
  exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr (h.2 ξ)

lemma Uniform.le (h : Uniform μ ν p D) : fourierDistance μ ν p ≤ D := ciSup_le h.ratio

lemma Uniform.optimal (h : Uniform μ ν p D) : Uniform μ ν p (fourierDistance μ ν p) := by
  have he (ξ : Space d) : error μ ν ξ / ‖ξ‖^p ≤ fourierDistance μ ν p :=
    le_ciSup ⟨D,forall_mem_range.mpr h.ratio⟩ ξ
  refine ⟨le_trans (by unfold error; positivity) (he 0),fun ξ => ?_⟩
  by_cases hz : ‖ξ‖^p = 0
  · simpa only [hz,mul_zero] using h.2 ξ
  exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mp (he ξ)

end Supremum

end TruthMines.Core.Analysis.FourierTransport
