module

public import TruthMines.FourierTransport.Bump
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Spherical and pointwise Fourier distances of real order
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

variable {d : ℕ} (μ ν : Measure (Space d))

def error (ξ : Space d) := ‖charFun μ ξ - charFun ν ξ‖

/-- An upper bound for the Fourier distance of order p. This formulation also
accounts for pairs whose distance is infinite. -/
def Uniform (p D : ℝ) : Prop := 0 ≤ D ∧ ∀ ξ, error μ ν ξ ≤ D * ‖ξ‖ ^ p

/-- The weaker condition used in the upper bound. Only the mean square on
each frequency sphere is controlled. -/
structure Angular (p D : ℝ) : Prop where
  nn : 0 ≤ D
  bound : ∀ ξ, (∫ g, error μ ν (turn g ξ)^2 ∂orthHaar d) ≤ (D * ‖ξ‖ ^ p)^2

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma error_le (ξ : Space d) : error μ ν ξ ≤ 2 := by
  refine (norm_sub_le ..).trans ?_
  linarith [norm_charFun_le_one (μ := μ) ξ,norm_charFun_le_one (μ := ν) ξ]

@[fun_prop] lemma error_meas : Measurable (error μ ν) :=
  (stronglyMeasurable_charFun.measurable.sub stronglyMeasurable_charFun.measurable).norm

@[fun_prop] lemma error_cont : Continuous (error μ ν) :=
  (continuous_charFun.sub continuous_charFun).norm

variable {μ ν} {p D a : ℝ}

lemma Uniform.angular (h : Uniform μ ν p D) : Angular μ ν p D where
  nn := h.1
  bound ξ := by
    refine (integral_mono (compact_int (by fun_prop)) (integrable_const ((D * ‖ξ‖^p)^2))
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
  have he : Continuous (fun g : Orth d => error μ ν (turn g ξ)^2) := by fun_prop
  have hz : (∫ g, error μ ν (turn g ξ)^2 ∂orthHaar d) = 0 := by
    refine le_antisymm ?_ (integral_nonneg (fun _ => sq_nonneg _))
    simpa using h.bound ξ
  have hv := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (compact_int he)).mp hz
  have hw := Measure.eq_of_ae_eq hv he (by fun_prop)
  have he1 : turn (1:Orth d) ξ = ξ := by rw [turn,inv_one]; exact orthApply_one _
  simpa [he1,error,sub_eq_zero] using congrFun hw 1

end TruthMines.FourierTransport
