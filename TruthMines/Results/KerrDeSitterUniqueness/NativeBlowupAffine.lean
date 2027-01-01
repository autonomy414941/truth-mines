/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalTargetCoordinates
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenBounds
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

/-! # Actual affine rescaling in the physical Euclidean plane

These are genuine derivatives and volume integrals for the affine map
z ↦ z₀+r z. They are the change of coordinates used in the two blow-ups
of section 5.1, before any compactness or limit argument.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators Pointwise Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def blowupAffine (z₀ : E₂) (r : ℝ) (z : E₂) : E₂ := r • z+z₀

theorem blowupAffine_smooth (z₀ : E₂) (r : ℝ) : ContDiff ℝ ∞ (blowupAffine z₀ r) :=
  by
    unfold blowupAffine
    have hi : ContDiff ℝ ∞ (id : E₂→E₂) := contDiff_id
    exact (hi.const_smul r).add contDiff_const

theorem blowupAffine_hasFDerivAt (z₀ : E₂) (r : ℝ) (z : E₂) :
    HasFDerivAt (blowupAffine z₀ r) (r • ContinuousLinearMap.id ℝ E₂) z :=
  ((hasFDerivAt_id z).const_smul r).add_const z₀

theorem blowupAffine_zero (z₀ : E₂) (r : ℝ) : blowupAffine z₀ r 0=z₀ := by
  simp [blowupAffine]

theorem blowupAffine_mem_ball {z₀ z : E₂} {r R : ℝ} (hr : 0<r)
    (hz : z∈ball (0:E₂) R) : blowupAffine z₀ r z∈ball z₀ (r*R) := by
  rw [mem_ball,blowupAffine,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have h : ‖z‖<R := by simpa [mem_ball,dist_eq_norm] using hz
  exact mul_lt_mul_of_pos_left h hr

def blowupScalar (f : E₂→ℝ) (z₀ : E₂) (r c d : ℝ) (z : E₂) : ℝ :=
  c*f (blowupAffine z₀ r z)+d

theorem blowupScalar_smoothAt {f : E₂→ℝ} {z₀ z : E₂} {r c d : ℝ}
    (hf : ContDiffAt ℝ ∞ f (blowupAffine z₀ r z)) :
    ContDiffAt ℝ ∞ (blowupScalar f z₀ r c d) z :=
  (contDiffAt_const.mul (hf.comp z (blowupAffine_smooth z₀ r).contDiffAt)).add contDiffAt_const

theorem blowupScalar_partial {f : E₂→ℝ} {z₀ z : E₂} {r c d : ℝ}
    (hf : DifferentiableAt ℝ f (blowupAffine z₀ r z)) (i : Fin 2) :
    partialDeriv i (blowupScalar f z₀ r c d) z=
      c*r*partialDeriv i f (blowupAffine z₀ r z) := by
  have h := ((hf.hasFDerivAt.comp z (blowupAffine_hasFDerivAt z₀ r z)).const_mul c).add_const d
  have h' : HasFDerivAt (blowupScalar f z₀ r c d) _ z := h
  unfold partialDeriv
  rw [h'.fderiv]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul]
  ring

theorem blowupScalar_laplacian {f : E₂→ℝ} {U : Set E₂} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {z₀ z : E₂} {r c d : ℝ}
    (hz : blowupAffine z₀ r z∈U) :
    Δ (blowupScalar f z₀ r c d) z=c*r^2*Δ f (blowupAffine z₀ r z) := by
  have hs := hf.contDiffAt (ho.mem_nhds hz)
  have hr := blowupScalar_smoothAt (c:=c) (d:=d) hs
  rw [euclidean_laplacian_eq_partial_sum hr,euclidean_laplacian_eq_partial_sum hs]
  have h2 (i : Fin 2) :
      partialDeriv i (partialDeriv i (blowupScalar f z₀ r c d)) z=
        c*r*r*partialDeriv i (partialDeriv i f) (blowupAffine z₀ r z) := by
    have hE : partialDeriv i (blowupScalar f z₀ r c d)=ᶠ[𝓝 z]
        blowupScalar (partialDeriv i f) z₀ r (c*r) 0 := by
      filter_upwards [(blowupAffine_smooth z₀ r).continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hz)] with v hv
      rw [blowupScalar_partial ((hf.contDiffAt (ho.mem_nhds hv)).differentiableAt (by simp)) i]
      simp [blowupScalar]
    have hi : DifferentiableAt ℝ (partialDeriv i f) (blowupAffine z₀ r z) :=
      ((hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    calc
      _=partialDeriv i (blowupScalar (partialDeriv i f) z₀ r (c*r) 0) z := by
        change (fderiv ℝ (partialDeriv i (blowupScalar f z₀ r c d)) z) (stdBasis i)=
          (fderiv ℝ (blowupScalar (partialDeriv i f) z₀ r (c*r) 0) z) (stdBasis i)
        rw [hE.fderiv_eq]
      _=_ := blowupScalar_partial hi i
  simp only [Fin.sum_univ_two,h2]
  ring

/-- Actual two-dimensional volume scaling for any real integrand. -/
theorem blowupAffine_integral_ball (f : E₂→ℝ) (z₀ : E₂) {r : ℝ} (hr : 0<r) (R : ℝ) :
    (∫ z in ball (0:E₂) R,r^2*f (blowupAffine z₀ r z))=
      ∫ z in ball z₀ (r*R),f z := by
  rw [integral_const_mul]
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure E₂)
    (fun z=>f (z+z₀)) (ball (0:E₂) R) hr
  change (∫ z in ball (0:E₂) R,f (blowupAffine z₀ r z))=_ at h
  rw [smul_ball hr.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hr] at h
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at h
  rw [TruthMines.Results.KerrDeSitterUniqueness.LocalDisk.integral_ball_translate] at h
  rw [h]
  field_simp [hr.ne']

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
