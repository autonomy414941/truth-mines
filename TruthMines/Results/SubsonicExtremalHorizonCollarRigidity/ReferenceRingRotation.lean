/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingDifferential
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPRotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Both literal periodic isometries on the twisted ring tube
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma ringShift_P (θ φ s : ℝ) (x : E) : ringP (mpShiftRot θ φ s x)=ringP x := by
  unfold ringP ringRho34
  congr 1
  simp [mpShiftRot,mpRotVec,proj4,e,Pi.single_apply]
  linear_combination (x 3^2+x 4^2)*Real.cos_sq_add_sin_sq φ

lemma ringShift_R (θ φ s : ℝ) (x : E) : ringR (mpShiftRot θ φ s x)=ringR x := by
  change Real.sqrt ((mpShiftRot θ φ s x 1)^2+(mpShiftRot θ φ s x 2)^2+
    (ringP (mpShiftRot θ φ s x)-2)^2)=Real.sqrt (x 1^2+x 2^2+(ringP x-2)^2)
  rw [ringShift_P]
  congr 1
  simp [mpShiftRot,mpRotVec,e,Pi.single_apply]
  linear_combination (x 1^2+x 2^2)*Real.cos_sq_add_sin_sq θ

lemma ringShift_N (θ φ s : ℝ) (x : E) :
    ringN (mpShiftRot θ φ s x)=![Real.cos θ*ringN x 0-Real.sin θ*ringN x 1,
      Real.sin θ*ringN x 0+Real.cos θ*ringN x 1,ringN x 2] := by
  ext i
  fin_cases i
  · change mpShiftRot θ φ s x 1/ringR (mpShiftRot θ φ s x)=_
    rw [ringShift_R]
    simp [mpShiftRot,mpRotVec,ringN,ringUnit3,proj4,ringR,e,Pi.single_apply]
    ring
  · change mpShiftRot θ φ s x 2/ringR (mpShiftRot θ φ s x)=_
    rw [ringShift_R]
    simp [mpShiftRot,mpRotVec,ringN,ringUnit3,proj4,ringR,e,Pi.single_apply]
    ring
  · change (ringP (mpShiftRot θ φ s x)-2)/ringR (mpShiftRot θ φ s x)=_
    rw [ringShift_P,ringShift_R]
    rfl

lemma ringDP_cov (x u : E) : mpCov (ringDP x) u=(x 3*u 3+x 4*u 4)/ringP x := by
  simp [mpCov,ringDP,Fin.sum_univ_five]
  ring

lemma ringDPsi_cov (x u : E) : mpCov (ringDPsi x) u=(x 3*u 4-x 4*u 3)/(x 3^2+x 4^2) := by
  simp [mpCov,ringDPsi,Fin.sum_univ_five]
  ring

lemma ringShift_DP (θ φ s : ℝ) (x u : E) :
    mpCov (ringDP (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=mpCov (ringDP x) u := by
  rw [ringDP_cov,ringDP_cov,ringShift_P]
  simp only [mpShiftRot,mpRotVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,Pi.single_apply]
  have h := mpRot_dot φ (x 3) (x 4) (u 3) (u 4)
  simpa using congrArg (fun t=>t/ringP x) h

lemma ringShift_DPsi (θ φ s : ℝ) (x u : E) :
    mpCov (ringDPsi (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=mpCov (ringDPsi x) u := by
  rw [ringDPsi_cov,ringDPsi_cov,← ringP_sq,← ringP_sq,ringShift_P]
  simp only [mpShiftRot,mpRotVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,Pi.single_apply]
  have h := mpRot_area φ (x 3) (x 4) (u 3) (u 4)
  simpa using congrArg (fun t=>t/ringP x^2) h

lemma ringShift_DR (θ φ s : ℝ) (x u : E) :
    mpCov (ringDR (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=mpCov (ringDR x) u := by
  rw [ringDR_cov_split,ringDR_cov_split,ringShift_N,ringShift_DP]
  simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  rw [mpRot_dot θ]

lemma ringShift_DN1 (θ φ s : ℝ) (x u : E) :
    mpCov (ringDN1 (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=
      Real.cos θ*mpCov (ringDN1 x) u-Real.sin θ*mpCov (ringDN2 x) u := by
  rw [ringDN1_cov,ringDN1_cov,ringDN2_cov,ringShift_DR,ringShift_N,ringShift_R]
  simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  ring

lemma ringShift_DN2 (θ φ s : ℝ) (x u : E) :
    mpCov (ringDN2 (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=
      Real.sin θ*mpCov (ringDN1 x) u+Real.cos θ*mpCov (ringDN2 x) u := by
  rw [ringDN2_cov,ringDN1_cov,ringDN2_cov,ringShift_DR,ringShift_N,ringShift_R]
  simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  ring

lemma ringShift_DN3 (θ φ s : ℝ) (x u : E) :
    mpCov (ringDN3 (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=mpCov (ringDN3 x) u := by
  rw [ringDN3_cov,ringDN3_cov,ringShift_DR,ringShift_DP,ringShift_N,ringShift_R]
  rfl

lemma ringShift_W (θ φ s : ℝ) (x u : E) :
    mpCov (ringW (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=mpCov (ringW x) u := by
  rw [ringW_cov,ringW_cov,ringShift_DN1,ringShift_DN2,ringShift_N]
  exact mpRot_area θ (ringN x 0) (ringN x 1) (mpCov (ringDN1 x) u) (mpCov (ringDN2 x) u)

lemma ringShift_sinSq (θ φ s : ℝ) (x : E) : ringSinSq (mpShiftRot θ φ s x)=ringSinSq x := by
  unfold ringSinSq
  rw [ringShift_N]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  linear_combination (ringN x 0^2+ringN x 1^2)*Real.cos_sq_add_sin_sq θ

lemma ringShift_gamma (θ φ s : ℝ) (x : E) : ringGam (mpShiftRot θ φ s x)=ringGam x := by
  unfold ringGam
  rw [ringShift_N]
  rfl

lemma ringShift_H (b θ φ s : ℝ) (x u : E) :
    mpCov (ringH b (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=mpCov (ringH b x) u := by
  rw [ringH_cov,ringH_cov,ringShift_W,ringShift_DPsi,ringShift_DN3,ringShift_gamma,ringShift_sinSq,ringShift_N]
  rfl

lemma ringReference_shift_isometry (b ell θ φ s : ℝ) (x u v : E) :
    form (referenceTwistedNHEKRing b ell (mpShiftRot θ φ s x)) (mpRotVec θ φ u) (mpRotVec θ φ v)=
      form (referenceTwistedNHEKRing b ell x) u v := by
  rw [referenceRing_form,referenceRing_form]
  simp only [ringShift_DR,ringShift_R,ringShift_H,ringShift_gamma,ringShift_DN1,ringShift_DN2,ringShift_DN3,
    ringShift_W,ringShift_DPsi,ringF,ringKK,ringWC,ringPC,ringPP,ringShift_gamma,ringShift_sinSq,ringShift_N]
  simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  rw [mpRot_dot θ]

lemma ringStationary_eq (free : Bool) (Ω s : ℝ) :
    (ringShell free).stationaryFlow Ω s=
      if free then mpShiftRot 0 (s*Ω) s else mpShiftRot (s*Ω) 0 s := by
  funext x
  cases free <;> ext i <;> fin_cases i <;>
    simp [HorizonShell4.stationaryFlow,ringShell,ringRot,mpShiftRot,mpRotVec,embed4,proj4,e,Pi.single_apply] <;> rfl

theorem referenceRing_stationary (free : Bool) (b ell Ω s : ℝ) (x u v : E) :
    form (referenceTwistedNHEKRing b ell ((ringShell free).stationaryFlow Ω s x))
      (fderiv ℝ ((ringShell free).stationaryFlow Ω s) x u)
      (fderiv ℝ ((ringShell free).stationaryFlow Ω s) x v)=form (referenceTwistedNHEKRing b ell x) u v := by
  cases free <;> rw [ringStationary_eq] <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    rw [mpShiftRot_deriv,mpRotateCLM_apply,mpRotateCLM_apply] <;> exact ringReference_shift_isometry _ _ _ _ _ _ _ _

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
