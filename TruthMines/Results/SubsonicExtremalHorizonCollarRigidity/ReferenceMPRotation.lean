/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPDifferential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact isometries of the literal polar-free Myers–Perry metric

The proof uses the two planar rotations of the covectors in the actual
Cartesian formula, with the derivative of the affine spacetime action.
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def mpRotVec (θ φ : ℝ) (u : E) : E :=
  ![u 0,Real.cos θ*u 1-Real.sin θ*u 2,Real.sin θ*u 1+Real.cos θ*u 2,
    Real.cos φ*u 3-Real.sin φ*u 4,Real.sin φ*u 3+Real.cos φ*u 4]

def mpShiftRot (θ φ s : ℝ) (x : E) : E :=
  mpRotVec θ φ x+s • e 0

def mpRotateCLM (θ φ : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.pi ![refProj 0,
    Real.cos θ • refProj 1-Real.sin θ • refProj 2,
    Real.sin θ • refProj 1+Real.cos θ • refProj 2,
    Real.cos φ • refProj 3-Real.sin φ • refProj 4,
    Real.sin φ • refProj 3+Real.cos φ • refProj 4]

lemma mpRotateCLM_apply (θ φ : ℝ) (u : E) : mpRotateCLM θ φ u=mpRotVec θ φ u := by
  ext i
  fin_cases i <;> simp [mpRotateCLM,refProj,mpRotVec]

lemma mpShiftRot_deriv (θ φ s : ℝ) (x : E) :
    fderiv ℝ (mpShiftRot θ φ s) x=mpRotateCLM θ φ := by
  have he : mpShiftRot θ φ s=fun y=>mpRotateCLM θ φ y+s • e 0 := by
    funext y
    rw [mpRotateCLM_apply]
    rfl
  rw [he]
  exact ((mpRotateCLM θ φ).hasFDerivAt.add_const _).fderiv

lemma mpRot_dot (θ x y u v : ℝ) :
    (Real.cos θ*x-Real.sin θ*y)*(Real.cos θ*u-Real.sin θ*v)+
    (Real.sin θ*x+Real.cos θ*y)*(Real.sin θ*u+Real.cos θ*v)=x*u+y*v := by
  linear_combination (x*u+y*v)*Real.cos_sq_add_sin_sq θ

lemma mpRot_area (θ x y u v : ℝ) :
    (Real.cos θ*x-Real.sin θ*y)*(Real.sin θ*u+Real.cos θ*v)-
    (Real.sin θ*x+Real.cos θ*y)*(Real.cos θ*u-Real.sin θ*v)=x*v-y*u := by
  linear_combination (x*v-y*u)*Real.cos_sq_add_sin_sq θ

lemma mpShiftRot_rho (θ φ s : ℝ) (x : E) : rho4 (mpShiftRot θ φ s x)=rho4 x := by
  unfold rho4
  congr 1
  simp [mpShiftRot,mpRotVec,e,Pi.single_apply]
  linear_combination (x 1^2+x 2^2)*Real.cos_sq_add_sin_sq θ+(x 3^2+x 4^2)*Real.cos_sq_add_sin_sq φ

lemma mpShiftRot_N (θ φ s : ℝ) (x : E) :
    mpN (mpShiftRot θ φ s x)=mpRotVec θ φ (mpN x) := by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · rw [mpN_spatial,mpShiftRot_rho]
    fin_cases j <;> simp [mpRotVec,mpShiftRot,mpN,mpRadialDir,e,Pi.single_apply] <;> ring

lemma mpCov_rot (θ φ : ℝ) (u v : E) : mpCov (mpRotVec θ φ u) (mpRotVec θ φ v)=mpCov u v := by
  simp only [mpCov,Fin.sum_univ_five,mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  linear_combination (u 1*v 1+u 2*v 2)*Real.cos_sq_add_sin_sq θ+
    (u 3*v 3+u 4*v 4)*Real.cos_sq_add_sin_sq φ

lemma mpShiftRot_DN (θ φ s : ℝ) (x u : E) :
    (fun k=>mpCov (mpDN (mpShiftRot θ φ s x) k) (mpRotVec θ φ u))=
      mpRotVec θ φ (fun k=>mpCov (mpDN x k) u) := by
  ext k
  fin_cases k
  · simp [mpDN,mpCov,mpRotVec]
  · change mpCov (mpDN (mpShiftRot θ φ s x) 1) (mpRotVec θ φ u)=
      Real.cos θ*mpCov (mpDN x 1) u-Real.sin θ*mpCov (mpDN x 2) u
    rw [mpCov_dn 1 (by decide),mpCov_dn 1 (by decide),mpCov_dn 2 (by decide),mpShiftRot_N,mpCov_rot,mpShiftRot_rho]
    simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
    ring
  · change mpCov (mpDN (mpShiftRot θ φ s x) 2) (mpRotVec θ φ u)=
      Real.sin θ*mpCov (mpDN x 1) u+Real.cos θ*mpCov (mpDN x 2) u
    rw [mpCov_dn 2 (by decide),mpCov_dn 1 (by decide),mpCov_dn 2 (by decide),mpShiftRot_N,mpCov_rot,mpShiftRot_rho]
    simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
    ring
  · change mpCov (mpDN (mpShiftRot θ φ s x) 3) (mpRotVec θ φ u)=
      Real.cos φ*mpCov (mpDN x 3) u-Real.sin φ*mpCov (mpDN x 4) u
    rw [mpCov_dn 3 (by decide),mpCov_dn 3 (by decide),mpCov_dn 4 (by decide),mpShiftRot_N,mpCov_rot,mpShiftRot_rho]
    simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
    ring
  · change mpCov (mpDN (mpShiftRot θ φ s x) 4) (mpRotVec θ φ u)=
      Real.sin φ*mpCov (mpDN x 3) u+Real.cos φ*mpCov (mpDN x 4) u
    rw [mpCov_dn 4 (by decide),mpCov_dn 3 (by decide),mpCov_dn 4 (by decide),mpShiftRot_N,mpCov_rot,mpShiftRot_rho]
    simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
    ring

lemma mpShiftRot_W1 (θ φ s : ℝ) (x u : E) :
    mpCov (mpW1 (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=mpCov (mpW1 x) u := by
  rw [mpCov_mpW1,mpCov_mpW1,mpShiftRot_N]
  have h := mpShiftRot_DN θ φ s x u
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [h1,h2]
  exact mpRot_area θ (mpN x 1) (mpN x 2) (mpCov (mpDN x 1) u) (mpCov (mpDN x 2) u)

lemma mpShiftRot_W2 (θ φ s : ℝ) (x u : E) :
    mpCov (mpW2 (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=mpCov (mpW2 x) u := by
  rw [mpCov_mpW2,mpCov_mpW2,mpShiftRot_N]
  have h := mpShiftRot_DN θ φ s x u
  have h1 := congrFun h 3
  have h2 := congrFun h 4
  rw [h1,h2]
  exact mpRot_area φ (mpN x 3) (mpN x 4) (mpCov (mpDN x 3) u) (mpCov (mpDN x 4) u)

lemma mpShiftRot_y1 (θ φ s : ℝ) (x : E) : mpY1 (mpShiftRot θ φ s x)=mpY1 x := by
  unfold mpY1
  rw [mpShiftRot_N]
  simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  linear_combination (mpN x 1^2+mpN x 2^2)*Real.cos_sq_add_sin_sq θ

lemma mpShiftRot_y2 (θ φ s : ℝ) (x : E) : mpY2 (mpShiftRot θ φ s x)=mpY2 x := by
  unfold mpY2
  rw [mpShiftRot_N]
  simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  linear_combination (mpN x 3^2+mpN x 4^2)*Real.cos_sq_add_sin_sq φ

lemma mpShiftRot_U (a b θ φ s : ℝ) (x : E) : mpU a b (mpShiftRot θ φ s x)=mpU a b x := by
  simp [mpU,mpShiftRot_y1,mpShiftRot_y2]

lemma mpShiftRot_Gamma (a b θ φ s : ℝ) (x : E) : mpGamma a b (mpShiftRot θ φ s x)=mpGamma a b x := by
  simp [mpGamma,mpShiftRot_U]

lemma mpShiftRot_F (a b θ φ s : ℝ) (x : E) : mpF a b (mpShiftRot θ φ s x)=mpF a b x := by
  simp [mpF,mpKK,mpShiftRot_U,mpShiftRot_Gamma,mpShiftRot_y1,mpShiftRot_y2]

lemma mpShiftRot_H (a b θ φ s : ℝ) (x u : E) :
    mpCov (mpH a b (mpShiftRot θ φ s x)) (mpRotVec θ φ u)=mpCov (mpH a b x) u := by
  rw [mpCov_mpH,mpCov_mpH,mpShiftRot_U,mpShiftRot_Gamma,mpShiftRot_W1,mpShiftRot_W2,mpShiftRot_N]
  have h := mpShiftRot_DN θ φ s x u
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  rw [h1,h2,h3,h4]
  simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  rw [mpRot_dot θ,mpRot_dot φ]

lemma mpReference_shift_isometry (a b θ φ s : ℝ) (x u v : E) :
    form (referenceMP a b (mpShiftRot θ φ s x)) (mpRotVec θ φ u) (mpRotVec θ φ v)=
      form (referenceMP a b x) u v := by
  rw [referenceMP_form,referenceMP_form]
  simp only [mpShiftRot_N,mpCov_rot,mpShiftRot_H,mpShiftRot_F,mpCov_mpAW,mpShiftRot_W1,mpShiftRot_W2,
    mpShiftRot_U,mpSignedRad,mpShiftRot_rho]
  have h (w : E) (k : I) := congrFun (mpShiftRot_DN θ φ s x w) k
  rw [h u 1,h u 2,h u 3,h u 4,h v 1,h v 2,h v 3,h v 4]
  simp only [mpRotVec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  rw [mpRot_dot θ,mpRot_dot φ]

lemma mpStationary_eq (Ω s : ℝ) : mpStationaryFlow Ω s=mpShiftRot (s*Ω) (s*Ω) s := by
  funext x
  ext i
  fin_cases i <;> simp [mpStationaryFlow,mpShiftRot,mpRotVec,e,Pi.single_apply]

theorem referenceMP_stationary (a b Ω s : ℝ) (x u v : E) :
    form (referenceMP a b (mpStationaryFlow Ω s x))
      (fderiv ℝ (mpStationaryFlow Ω s) x u) (fderiv ℝ (mpStationaryFlow Ω s) x v)=
      form (referenceMP a b x) u v := by
  rw [mpStationary_eq,mpShiftRot_deriv,mpRotateCLM_apply,mpRotateCLM_apply]
  exact mpReference_shift_isometry a b (s*Ω) (s*Ω) s x u v

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
