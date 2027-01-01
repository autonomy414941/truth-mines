/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupFields
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # The actual normalized/physical area change

The Euclidean coordinate pair is volume preserving; the first-coordinate
division by μ has determinant 1/μ. Consequently pushing forward physical
Lebesgue measure gives exactly μ times normalized Lebesgue measure.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def physicalPlaneMeasurableEquiv : E₂ ≃ᵐ OrbitPlane :=
  (MeasurableEquiv.toLp 2 (Fin 2→ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem physicalPlaneMeasurableEquiv_apply (z : E₂) :
    physicalPlaneMeasurableEquiv z=euclideanPlane z := rfl

theorem euclideanPlane_measurePreserving :
    MeasurePreserving euclideanPlane (volume : Measure E₂) volume := by
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

def physicalTargetMeasurableEquiv (S : Space) : E₂ ≃ᵐ OrbitPlane :=
  physicalPlaneMeasurableEquiv.trans
    ((Homeomorph.smul (Units.mk0 S.μ⁻¹ (inv_ne_zero S.μ_pos.ne'))).toMeasurableEquiv.prodCongr
      (MeasurableEquiv.refl ℝ))

theorem physicalTargetMeasurableEquiv_apply (S : Space) (z : E₂) :
    physicalTargetMeasurableEquiv S z=physicalTargetPoint S z := by
  change (S.μ⁻¹*z 0,z 1)=(z 0/S.μ,z 1)
  rw [div_eq_mul_inv,mul_comm]

theorem physicalTargetPoint_measurableEmbedding (S : Space) :
    MeasurableEmbedding (physicalTargetPoint S) := by
  have h : (physicalTargetMeasurableEquiv S : E₂→OrbitPlane)=physicalTargetPoint S :=
    funext (physicalTargetMeasurableEquiv_apply S)
  rw [←h]
  exact (physicalTargetMeasurableEquiv S).measurableEmbedding

theorem physicalTargetPoint_map_volume (S : Space) :
    Measure.map (physicalTargetPoint S) (volume : Measure E₂)=
      ENNReal.ofReal S.μ • (volume : Measure OrbitPlane) := by
  have he : physicalTargetPoint S =
      Prod.map (fun x : ℝ=>S.μ⁻¹ • x) id ∘ euclideanPlane := by
    funext z
    change (z 0/S.μ,z 1)=(S.μ⁻¹*z 0,z 1)
    rw [div_eq_mul_inv,mul_comm]
  rw [he,← Measure.map_map ((measurable_const_smul S.μ⁻¹).prodMap measurable_id)
    euclideanPlane.continuous.measurable,euclideanPlane_measurePreserving.map_eq,Measure.volume_eq_prod,
    ← Measure.map_prod_map _ _ (measurable_const_smul S.μ⁻¹) measurable_id,Measure.map_id,
    Measure.map_addHaar_smul volume (inv_ne_zero S.μ_pos.ne'),Module.finrank_self,pow_one,inv_inv,
    abs_of_pos S.μ_pos,Measure.prod_smul_left]

theorem physicalTargetPoint_integral (S : Space) (f : OrbitPlane→ℝ) (B : Set OrbitPlane) :
    (∫ z in physicalTargetPoint S ⁻¹' B,f (physicalTargetPoint S z))=
      S.μ*(∫ z in B,f z) := by
  rw [← (physicalTargetPoint_measurableEmbedding S).setIntegral_map f B,
    physicalTargetPoint_map_volume,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal S.μ_pos.le,smul_eq_mul]

theorem physicalTargetPoint_integrableOn (S : Space) {f : OrbitPlane→ℝ} {B : Set OrbitPlane}
    (hf : IntegrableOn f B volume) :
    IntegrableOn (fun z=>f (physicalTargetPoint S z)) (physicalTargetPoint S ⁻¹' B) volume := by
  have h : IntegrableOn f B (Measure.map (physicalTargetPoint S) volume) := by
    rw [physicalTargetPoint_map_volume]
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  unfold IntegrableOn at h ⊢
  rw [(physicalTargetPoint_measurableEmbedding S).restrict_map] at h
  exact (physicalTargetPoint_measurableEmbedding S).integrable_map_iff.mp h

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
