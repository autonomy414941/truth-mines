/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.MPHorizonSpecializationData
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The true spin-weighted circle-plane Killing generator on the matched section
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def mpPairRot (θ φ : ℝ) (q : E4) : E4 :=
  proj4 (mpRotVec θ φ (embed4 0 q))
def mpPairCLM (θ φ : ℝ) : E4→L[ℝ] E4 :=
  proj4CLM.comp ((mpRotateCLM θ φ).comp refEmbedCLM)

lemma mpPairCLM_apply (θ φ : ℝ) (q : E4) : mpPairCLM θ φ q=mpPairRot θ φ q := by
  simp [mpPairCLM,mpRotateCLM_apply,refEmbedCLM_apply,proj4CLM,mpPairRot]
  rfl

lemma mpPairRot_embed (θ φ : ℝ) (q : E4) :
    embed4 0 (mpPairRot θ φ q)=mpRotVec θ φ (embed4 0 q) := by
  ext i
  refine Fin.cases ?_ (fun k=>?_) i <;> rfl

lemma mpPairRot_diag (θ : ℝ) (q : E4) : mpPairRot θ θ q=mpRot θ q := by
  ext i
  fin_cases i <;> rfl

lemma mpPairRot_rho (θ φ : ℝ) (q : E4) : mpRho (mpPairRot θ φ q)=mpRho q := by
  rw [← mpRho_embed,mpPairRot_embed,← mpRho_embed]
  have h := mpShiftRot_rho θ φ 0 (embed4 0 q)
  simpa [mpShiftRot] using h

lemma mpPairRot_dot (θ φ : ℝ) (u w : E4) :
    dot4 (mpPairRot θ φ u) (mpPairRot θ φ w)=dot4 u w := by
  have h := mpCov_rot θ φ (embed4 0 u) (embed4 0 w)
  rw [← mpPairRot_embed,← mpPairRot_embed] at h
  simpa [mpCov,dot4,Fin.sum_univ_four,Fin.sum_univ_five,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4] using h

lemma mpPairRot_sectionForm (a b θ φ : ℝ) (q u w : E4) :
    sectionForm (referenceMP a b) (mpPairRot θ φ q) (mpPairRot θ φ u) (mpPairRot θ φ w)=
      sectionForm (referenceMP a b) q u w := by
  have h := mpReference_shift_isometry a b θ φ 0 (embed4 0 q) (embed4 0 u) (embed4 0 w)
  unfold sectionForm
  simp only [mpShiftRot,zero_smul,add_zero] at h
  simpa [mpPairRot_embed] using h

lemma mpCalGamma_invariant (a b θ φ : ℝ) (q : E4) :
    mpCalGamma a b (mpPairRot θ φ q)=mpCalGamma a b q := by
  have h := mpShiftRot_Gamma a b θ φ 0 (embed4 0 q)
  simpa [mpCalGamma,mpPairRot_embed,mpShiftRot] using h

lemma mpCalK_equivariant (a b θ φ : ℝ) (q : E4) :
    mpPairRot θ φ (mpCalK a b q)=mpCalK a b (mpPairRot θ φ q) := by
  ext i
  fin_cases i <;> simp [mpPairRot,mpCalK,mpJ1,mpJ2,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4] <;> ring

def mpKFlow (a b : ℝ) (t : ℝ) (q : E4) : E4 :=
  mpPairRot (mpAngle1 a b*t) (mpAngle2 a b*t) q

lemma mpKFlow_zero (a b : ℝ) (q : E4) : mpKFlow a b 0 q=q := by
  ext i
  fin_cases i <;> simp [mpKFlow,mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4]

lemma mpKFlow_deriv (a b : ℝ) (q : E4) :
    HasDerivAt (fun t : ℝ=>mpKFlow a b t q) (mpCalK a b q) 0 := by
  have h1s := (Real.hasDerivAt_sin (mpAngle1 a b*0)).comp (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).const_mul (mpAngle1 a b))
  have h1c := (Real.hasDerivAt_cos (mpAngle1 a b*0)).comp (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).const_mul (mpAngle1 a b))
  have h2s := (Real.hasDerivAt_sin (mpAngle2 a b*0)).comp (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).const_mul (mpAngle2 a b))
  have h2c := (Real.hasDerivAt_cos (mpAngle2 a b*0)).comp (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).const_mul (mpAngle2 a b))
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [mpKFlow,mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4,mpCalK,mpJ1,mpJ2,Function.comp_def] using
      (h1c.mul_const (q 0)).fun_sub (h1s.mul_const (q 1))
  · simpa [mpKFlow,mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4,mpCalK,mpJ1,mpJ2,Function.comp_def] using
      (h1s.mul_const (q 0)).fun_add (h1c.mul_const (q 1))
  · simpa [mpKFlow,mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4,mpCalK,mpJ1,mpJ2,Function.comp_def] using
      (h2c.mul_const (q 2)).fun_sub (h2s.mul_const (q 3))
  · simpa [mpKFlow,mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4,mpCalK,mpJ1,mpJ2,Function.comp_def] using
      (h2s.mul_const (q 2)).fun_add (h2c.mul_const (q 3))

lemma mpCalGamma_rot_invariance (a b r₀ : ℝ) (h₀ : 0<r₀) (h₁ : r₀<1) (θ : ℝ) (q : E4) :
    mpCalGamma a b ((mpShell r₀ h₀ h₁).rotFlow θ q)=mpCalGamma a b q := by
  change mpCalGamma a b (mpRot θ q)=_
  rw [← mpPairRot_diag,mpCalGamma_invariant]

lemma mpCalK_rot_equivariance (a b r₀ : ℝ) (h₀ : 0<r₀) (h₁ : r₀<1) (θ : ℝ) (q : E4) :
    fderiv ℝ ((mpShell r₀ h₀ h₁).rotFlow θ) q (mpCalK a b q)=
      mpCalK a b ((mpShell r₀ h₀ h₁).rotFlow θ q) := by
  change fderiv ℝ (mpRot θ) q (mpCalK a b q)=mpCalK a b (mpRot θ q)
  have he : mpRot θ=mpPairCLM θ θ := by
    funext x; rw [mpPairCLM_apply,mpPairRot_diag]
  rw [he,(mpPairCLM θ θ).hasFDerivAt.fderiv,mpPairCLM_apply,mpPairCLM_apply,mpCalK_equivariant]

def MPSectionMatch (S : HorizonShell4) (g : MetricField) (a b : ℝ) : Prop :=
  ∀ q∈S.crossSection,∀u w : E4,dot4 (S.gradR q) u=0→dot4 (S.gradR q) w=0→
    sectionForm g q u w=sectionForm (referenceMP a b) q u w

theorem mpCalK_killing_of_match {a b r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {g : MetricField}
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) ((mpShell r₀ h₀ h₁).collar r₀))
    (hm : MPSectionMatch (mpShell r₀ h₀ h₁) g a b)
    {q : E4} (hq : q∈(mpShell r₀ h₀ h₁).crossSection) (u w : E4)
    (hu : dot4 ((mpShell r₀ h₀ h₁).gradR q) u=0)
    (hw : dot4 ((mpShell r₀ h₀ h₁).gradR q) w=0) :
    (∑ i : I4,mpCalK a b q i*D4 i (fun y=>sectionForm g y u w) q)+
      sectionForm g q (fderiv ℝ (mpCalK a b) q u) w+
      sectionForm g q u (fderiv ℝ (mpCalK a b) q w)=0 := by
  let S := mpShell r₀ h₀ h₁
  have hF (t : ℝ) : sectionForm g (mpKFlow a b t q) (mpKFlow a b t u) (mpKFlow a b t w)=sectionForm g q u w := by
    let q' := mpKFlow a b t q
    have hr : mpRho q'=1 := by unfold q' mpKFlow; rw [mpPairRot_rho,mpSection_rho hq]
    have hq' : q'∈S.crossSection := by
      change q'∈mpShellDomain r₀ ∧ mpRadius q'=0
      exact ⟨⟨by linarith,by linarith⟩,sub_eq_zero.mpr hr⟩
    have hu' : dot4 (S.gradR q') (mpKFlow a b t u)=0 := by
      rw [mpSectionGrad hq']
      change dot4 (mpKFlow a b t q) (mpKFlow a b t u)=0
      unfold mpKFlow
      rw [mpPairRot_dot,← mpSectionGrad hq,hu]
    have hw' : dot4 (S.gradR q') (mpKFlow a b t w)=0 := by
      rw [mpSectionGrad hq']
      change dot4 (mpKFlow a b t q) (mpKFlow a b t w)=0
      unfold mpKFlow
      rw [mpPairRot_dot,← mpSectionGrad hq,hw]
    rw [hm q' hq' _ _ hu' hw',hm q hq u w hu hw]
    exact mpPairRot_sectionForm a b _ _ q u w
  have hd : ∀ i j,DifferentiableAt ℝ (fun y=>g (embed4 0 y) i j) q :=
    fun i j=>refSectionDifferentiable hs hq i j
  have h := refSectionLie_deriv hd (mpKFlow_zero a b q) (mpKFlow_zero a b u) (mpKFlow_zero a b w)
    (mpKFlow_deriv a b q) (mpKFlow_deriv a b u) (mpKFlow_deriv a b w)
  have he : (fun t=>sectionForm g (mpKFlow a b t q) (mpKFlow a b t u) (mpKFlow a b t w))=
      fun _ : ℝ=>sectionForm g q u w := by funext t;exact hF t
  rw [he] at h
  rw [mpCalK_deriv,mpCalK_deriv]
  exact h.unique (hasDerivAt_const 0 _)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
