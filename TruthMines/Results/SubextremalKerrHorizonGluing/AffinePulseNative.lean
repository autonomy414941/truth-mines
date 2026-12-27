module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffinePulseFlow

/-!
# Return of the affine controls to the native Killing parameter

The clipping is entirely in the pulse-free past. Consequently the
actual lapse and angular shape on the pulse strip are unchanged by
returning to the native Killing parameter, including their nonlinear
dependence on the controls.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix Finset
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness Pulse AreaJunction

lemma killingTime_smooth (κ : ℝ) : ContDiff ℝ ∞ (killingTime κ) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma affineClip_end_lt {κ : ℝ} (hκ : 0<κ) :
    affineClipBase κ+affineClipWidth κ<killingTime κ (3/4) := by
  have hq : affineClipBase κ<Real.exp (-κ/4) :=
    Real.exp_lt_exp.mpr (by change -(3/8:ℝ)*κ< -κ/4; linarith)
  unfold affineClipWidth killingTime
  rw [show κ*(3/4-1)=-κ/4 by ring]
  linarith

lemma safeAffineV_before {κ V : ℝ} (hκ : 0<κ)
    (hV : V<affineClipBase κ+affineClipWidth κ) :
    safeAffineV κ V<killingTime κ (3/4) := by
  let χ:=leftCut (affineClipBase κ-affineClipWidth κ) (affineClipWidth κ) V
  have hq : affineClipBase κ<killingTime κ (3/4) :=
    (lt_add_of_pos_right _ (affineClipWidth_pos hκ)).trans (affineClip_end_lt hκ)
  have hV' := hV.trans (affineClip_end_lt hκ)
  have hχ₀ : 0≤χ := leftCut_nonneg _ _ _
  have hχ₁ : χ≤1 := leftCut_le_one _ _ _
  change χ*affineClipBase κ+(1-χ)*V<killingTime κ (3/4)
  by_cases h : χ=0
  · simpa [h] using hV'
  · have h1 := mul_pos (lt_of_le_of_ne hχ₀ (Ne.symm h)) (sub_pos.mpr hq)
    have h2 := mul_nonneg (sub_nonneg.mpr hχ₁) (sub_nonneg.mpr hV'.le)
    nlinarith only [h1,h2]

lemma clipped_time_before {κ v : ℝ} (hκ : 0<κ)
    (hV : killingTime κ v<affineClipBase κ+affineClipWidth κ) :
    v<3/4 ∧ clippedAffineTime κ (killingTime κ v)<3/4 := by
  have h := hV.trans (affineClip_end_lt hκ)
  have hv : v<3/4 := by
    have ht := Real.exp_lt_exp.mp h
    change κ*(v-1)<κ*(3/4-1) at ht
    by_contra! hh
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (sub_le_sub_right hh 1) hκ.le)) ht
  have hS : 0<safeAffineV κ (killingTime κ v) :=
    (Real.exp_pos _).trans_le (safeAffineV_lower hκ _)
  have hs := Real.log_lt_log hS (safeAffineV_before hκ hV)
  change Real.log (safeAffineV κ (killingTime κ v)) < Real.log (Real.exp (κ*(3/4-1))) at hs
  rw [Real.log_exp] at hs
  have hd : Real.log (safeAffineV κ (killingTime κ v))/κ<3/4-1 :=
    (div_lt_iff₀ hκ).mpr (by linarith)
  exact ⟨hv,by unfold clippedAffineTime affineTime; linarith⟩

lemma pulse_wave_reparam {κ : ℝ} (hκ : 0<κ) (f : Waveform) (v : ℝ) :
    f (clippedAffineTime κ (killingTime κ v)-1)=f (v-1) := by
  by_cases h : affineClipBase κ+affineClipWidth κ≤killingTime κ v
  · rw [clippedAffineTime_eq hκ h,affine_killing hκ.ne']
  · obtain ⟨hv,hw⟩ := clipped_time_before hκ (lt_of_not_ge h)
    rw [f.off _ (by apply lt_abs.mpr; right; linarith),
      f.off _ (by apply lt_abs.mpr; right; linarith)]

lemma generatorChange_pderiv_one {F : Vec4→ℝ} {f : ℝ→ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f (z 1)) (hF : DifferentiableAt ℝ F (generatorChange f z)) :
    pderiv4 1 (fun w=>F (generatorChange f w)) z=deriv f (z 1)*pderiv4 1 F (generatorChange f z) := by
  rw [pderiv4_comp_vec4 hF (differentiableAt_generatorChange hf),jacobian_generatorChange hf]
  simp [Fin.sum_univ_four,mul_comm]

namespace Correction

open Superposition Collar Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X→L[ℝ] Potentials (s+8))

theorem affineAngular_native (x : Correction.State X s) (i : Fin 3) (z : Vec4) :
    affineAngular b hb s c R x i (generatorChange (killingTime (unitKerrKappa b)) z)=
      pulseAngular b hb s c R x i z := by
  have hκ := unitKerrKappa_pos hb
  simp [affineAngular,pulseAngular,rawAngular,referenceDet,angle,pulse_wave_reparam hκ]

theorem affineLapse_native (x : Correction.State X s) (z : Vec4) :
    Real.sqrt (unitKerrKappa b*killingTime (unitKerrKappa b) (z 1))*
      affineLapse b hb s c x (generatorChange (killingTime (unitKerrKappa b)) z)=
      pulseLapse b hb s c x z := by
  let κ:=unitKerrKappa b
  have hκ : 0<κ := unitKerrKappa_pos hb
  have hW := pulse_wave_reparam hκ (Waveform.first κ) (z 1)
  have hE : Real.sqrt (killingTime κ (z 1))=Real.exp (κ/2*(z 1-1)) := by
    have hh := Real.exp_pos (κ/2*(z 1-1))
    have he : killingTime κ (z 1)=(Real.exp (κ/2*(z 1-1)))^2 := by
      rw [pow_two,← Real.exp_add]
      unfold killingTime
      congr 1; ring
    rw [he,Real.sqrt_sq hh.le]
  change Real.sqrt (κ*killingTime κ (z 1))*_ = _
  rw [Real.sqrt_mul hκ.le,hE]
  change Real.sqrt κ * Real.exp (κ/2*(z 1-1)) *
    (Real.exp ((1/2:ℝ)*Waveform.first κ (clippedAffineTime κ (killingTime κ (z 1))-1)*
      lapseAngular b hb s c x (angle z))/Real.sqrt κ)=
    Real.exp (κ/2*(z 1-1)+(1/2:ℝ)*Waveform.first κ (z 1-1)*
      lapseAngular b hb s c x (angle z))
  rw [hW,Real.exp_add]
  field_simp [(Real.sqrt_pos.mpr hκ).ne'] <;> ring

end Correction

end TruthMines.SubextremalKerrHorizonGluing
