/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPRotation
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPChartPullback
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPSectionFlow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Intrinsic calibration on the true unit three-sphere
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma mpEmbed1 (q : E4) : (Fin.cases (motive:=fun _ : I=>ℝ) (0:ℝ) q) (1:I)=q 0 := rfl
lemma mpEmbed2 (q : E4) : (Fin.cases (motive:=fun _ : I=>ℝ) (0:ℝ) q) (2:I)=q 1 := rfl
lemma mpEmbed3 (q : E4) : (Fin.cases (motive:=fun _ : I=>ℝ) (0:ℝ) q) (3:I)=q 2 := rfl
lemma mpEmbed4 (q : E4) : (Fin.cases (motive:=fun _ : I=>ℝ) (0:ℝ) q) (4:I)=q 3 := rfl

def mpJ1 (q : E4) : E4 := ![-q 1,q 0,0,0]
def mpJ2 (q : E4) : E4 := ![0,0,-q 3,q 2]
def mpCalK (a b : ℝ) (q : E4) : E4 := mpAngle1 a b • mpJ1 q+mpAngle2 a b • mpJ2 q
def mpCalGamma (a b : ℝ) (q : E4) : ℝ := mpGamma a b (embed4 0 q)
def mpMargin (a b : ℝ) : ℝ := 4*a*b/(a+b)^2

def mpKCLM (a b : ℝ) : E4→L[ℝ] E4 :=
  ContinuousLinearMap.pi ![-mpAngle1 a b • refSectionProj 1,mpAngle1 a b • refSectionProj 0,
    -mpAngle2 a b • refSectionProj 3,mpAngle2 a b • refSectionProj 2]

lemma mpKCLM_apply (a b : ℝ) (q : E4) : mpKCLM a b q=mpCalK a b q := by
  ext i
  fin_cases i <;> simp [mpKCLM,mpCalK,mpJ1,mpJ2,refSectionProj]

lemma mpCalK_smooth (a b : ℝ) : ContDiff ℝ ∞ (mpCalK a b) := by
  rw [show mpCalK a b=mpKCLM a b by funext q; exact (mpKCLM_apply a b q).symm]
  exact (mpKCLM a b).contDiff

lemma mpCalK_deriv (a b : ℝ) (q u : E4) :
    fderiv ℝ (mpCalK a b) q u=mpCalK a b u := by
  rw [← mpKCLM_apply a b u]
  rw [show mpCalK a b=mpKCLM a b by funext z; exact (mpKCLM_apply a b z).symm,
    (mpKCLM a b).hasFDerivAt.fderiv]

lemma mpRho_embed (q : E4) : rho4 (embed4 0 q)=mpRho q := by rw [← mpRho_proj4,proj4_embed4]

lemma mpCalGamma_smooth (a b r₀ : ℝ) (h₁ : r₀<1) :
    ContDiffOn ℝ ∞ (mpCalGamma a b) (mpShellDomain r₀) := by
  apply (mpGamma_smooth a b).comp refEmbedCLM.contDiff.contDiffOn
  intro q hq
  change 0<rho4 (embed4 0 q)
  rw [mpRho_embed]
  exact mpRho_pos_of_mem h₁ hq

lemma mpCalGamma_pos {a b r₀ : ℝ} (ha : 0<a) (hb : 0<b) (h₁ : r₀<1)
    {q : E4} (hq : q∈mpShellDomain r₀) : 0<mpCalGamma a b q := by
  apply mpGamma_pos ha hb
  rw [mpRho_embed]
  exact mpRho_pos_of_mem h₁ hq

lemma mpCalK_tangent (a b r₀ : ℝ) (h₁ : r₀<1) {q : E4} (hq : q∈mpShellDomain r₀) :
    dot4 (fun i=>D4 i mpRadius q) (mpCalK a b q)=0 := by
  simp_rw [mpRadius_partial (mpRho_pos_of_mem h₁ hq)]
  simp [dot4,Fin.sum_univ_four,mpCalK,mpJ1,mpJ2,div_eq_mul_inv]
  ring

lemma mpCalGamma_D {a b r₀ : ℝ} (h₁ : r₀<1) {q : E4} (hq : q∈mpShellDomain r₀) (i : I4) :
    D4 i (mpCalGamma a b) q=mpDGamma a b (embed4 0 q) i.succ := by
  have hq' : 0<rho4 (embed4 0 q) := by rw [mpRho_embed];exact mpRho_pos_of_mem h₁ hq
  have hd := ((mpGamma_smooth a b).contDiffAt (mpPositiveDomain_open.mem_nhds hq')).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (mpGamma a b) (refEmbedCLM q) := by rw [refEmbedCLM_apply];exact hd
  have h := hd'.hasFDerivAt.comp q refEmbedCLM.hasFDerivAt
  have he : mpCalGamma a b = mpGamma a b ∘ refEmbedCLM := by funext q;simp [mpCalGamma,refEmbedCLM_apply]
  rw [D4,Coordinate.partialAlong,he,h.fderiv,ContinuousLinearMap.comp_apply,refEmbedCLM_apply,refEmbedCLM_apply]
  have he' : embed4 0 (e4 i)=e i.succ := by
    ext j
    refine Fin.cases ?_ (fun k=>?_) j
    · simp [e]
    · simp [e4,e,Pi.single_apply]
  rw [he']
  exact mpGamma_partial hq' a b i.succ

lemma mpCalGamma_deriv {a b r₀ : ℝ} (h₁ : r₀<1) {q w : E4} (hq : q∈mpShellDomain r₀) :
    ∑ i : I4,w i*D4 i (mpCalGamma a b) q=
      mpCov (mpDGamma a b (embed4 0 q)) (embed4 0 w) := by
  simp_rw [mpCalGamma_D h₁ hq]
  unfold mpCov
  conv_rhs=>rw [Fin.sum_univ_succ]
  simp only [embed4_zero_coord,embed4_succ_coord,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mpCalK_preserves_Gamma {a b r₀ : ℝ} (h₁ : r₀<1) {q : E4} (hq : q∈mpShellDomain r₀) :
    ∑ i : I4,mpCalK a b q i*D4 i (mpCalGamma a b) q=0 := by
  rw [mpCalGamma_deriv h₁ hq]
  unfold mpCov mpDGamma mpDN mpN mpRadialDir
  simp [Fin.sum_univ_five,embed4,mpCalK,mpJ1,mpJ2,mpRho_embed,div_eq_mul_inv,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4]
  ring

lemma mpSection_rho {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) : mpRho q=1 := sub_eq_zero.mp hq.2

lemma mpSectionGrad {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) :
    (mpShell r₀ h₀ h₁).gradR q=q := by
  have hr := mpSection_rho hq
  change (fun a=>D4 a mpRadius q)=q
  rw [mpGrad r₀ h₁ hq.1,hr,inv_one,one_smul]

lemma mpSectionN {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) :
    mpN (embed4 0 q)=embed4 0 q := by
  have h := mpSection_rho hq
  ext i
  refine Fin.cases ?_ (fun k=>?_) i
  · rfl
  · simp [mpN,mpRadialDir,mpRho_embed,h]

lemma mpSectionCov {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q w : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) :
    mpCov (mpN (embed4 0 q)) (embed4 0 w)=dot4 ((mpShell r₀ h₀ h₁).gradR q) w := by
  rw [mpSectionN hq,mpSectionGrad hq]
  simp [mpCov,dot4,Fin.sum_univ_five,Fin.sum_univ_four,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4]

lemma mpSectionDN {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q w : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection)
    (hw : dot4 ((mpShell r₀ h₀ h₁).gradR q) w=0) (i : I4) :
    mpCov (mpDN (embed4 0 q) i.succ) (embed4 0 w)=w i := by
  rw [mpCov_dn _ (Fin.succ_ne_zero i),mpSectionCov hq,hw,mul_zero,sub_zero,mpRho_embed,mpSection_rho hq,div_one]
  rfl

lemma mpSectionW1 {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q w : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) (hw : dot4 ((mpShell r₀ h₀ h₁).gradR q) w=0) :
    mpCov (mpW1 (embed4 0 q)) (embed4 0 w)=q 0*w 1-q 1*w 0 := by
  have h0' : mpCov (mpDN (embed4 0 q) 1) (embed4 0 w)=w 0 := mpSectionDN hq hw 0
  have h1' : mpCov (mpDN (embed4 0 q) 2) (embed4 0 w)=w 1 := mpSectionDN hq hw 1
  rw [mpCov_mpW1,mpSectionN hq,h0',h1']
  rfl

lemma mpSectionW2 {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q w : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) (hw : dot4 ((mpShell r₀ h₀ h₁).gradR q) w=0) :
    mpCov (mpW2 (embed4 0 q)) (embed4 0 w)=q 2*w 3-q 3*w 2 := by
  have h2' : mpCov (mpDN (embed4 0 q) 3) (embed4 0 w)=w 2 := mpSectionDN hq hw 2
  have h3' : mpCov (mpDN (embed4 0 q) 4) (embed4 0 w)=w 3 := mpSectionDN hq hw 3
  rw [mpCov_mpW2,mpSectionN hq,h2',h3']
  rfl

lemma mpSection_form_explicit {a b r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q u w : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection)
    (hu : dot4 ((mpShell r₀ h₀ h₁).gradR q) u=0) (hw : dot4 ((mpShell r₀ h₀ h₁).gradR q) w=0) :
    sectionForm (referenceMP a b) q u w=
      (a+b)*a*(u 0*w 0+u 1*w 1)+(a+b)*b*(u 2*w 2+u 3*w 3)+
      ((a+b)/mpU a b (embed4 0 q))*(a*(q 0*u 1-q 1*u 0)+b*(q 2*u 3-q 3*u 2))*
        (a*(q 0*w 1-q 1*w 0)+b*(q 2*w 3-q 3*w 2)) := by
  have hU1 : mpCov (mpDN (embed4 0 q) 1) (embed4 0 u)=u 0 := mpSectionDN hq hu 0
  have hU2 : mpCov (mpDN (embed4 0 q) 2) (embed4 0 u)=u 1 := mpSectionDN hq hu 1
  have hU3 : mpCov (mpDN (embed4 0 q) 3) (embed4 0 u)=u 2 := mpSectionDN hq hu 2
  have hU4 : mpCov (mpDN (embed4 0 q) 4) (embed4 0 u)=u 3 := mpSectionDN hq hu 3
  have hW1 : mpCov (mpDN (embed4 0 q) 1) (embed4 0 w)=w 0 := mpSectionDN hq hw 0
  have hW2 : mpCov (mpDN (embed4 0 q) 2) (embed4 0 w)=w 1 := mpSectionDN hq hw 1
  have hW3 : mpCov (mpDN (embed4 0 q) 3) (embed4 0 w)=w 2 := mpSectionDN hq hw 2
  have hW4 : mpCov (mpDN (embed4 0 q) 4) (embed4 0 w)=w 3 := mpSectionDN hq hw 3
  unfold sectionForm
  rw [referenceMP_form]
  simp only [embed4_zero_coord,zero_mul,mul_zero,zero_add,add_zero,
    hU1,hU2,hU3,hU4,hW1,hW2,hW3,hW4,mpCov_mpAW,mpSectionW1 hq hu,mpSectionW1 hq hw,
    mpSectionW2 hq hu,mpSectionW2 hq hw]

lemma mpCalKFlat_eq {a b r₀ : ℝ} (ha : 0<a) (hb : 0<b) {h₀ : 0<r₀} {h₁ : r₀<1}
    {q w : E4} (hq : q∈(mpShell r₀ h₀ h₁).crossSection)
    (hw : dot4 ((mpShell r₀ h₀ h₁).gradR q) w=0) :
    sectionForm (referenceMP a b) q (mpCalK a b q) w=
      mpCov (mpKFlat a b (embed4 0 q)) (embed4 0 w) := by
  have hk : dot4 ((mpShell r₀ h₀ h₁).gradR q) (mpCalK a b q)=0 :=
    mpCalK_tangent a b r₀ h₁ hq.1
  have hx : rho4 (embed4 0 q)=1 := by rw [mpRho_embed,mpSection_rho hq]
  have hx' : 0<rho4 (embed4 0 q) := by rw [hx];norm_num
  have hU := mpU_pos ha hb hx'
  have hunit := mpRho_sq q
  rw [mpSection_rho hq,one_pow] at hunit
  have hq3 : q 3^2=1-q 0^2-q 1^2-q 2^2 := by
    simp [mpRhoSq,Fin.sum_univ_four] at hunit;linarith
  rw [mpSection_form_explicit hq hk hw,mpCov_KFlat_split,mpSectionW1 hq hw,mpSectionW2 hq hw]
  simp [mpCalK,mpJ1,mpJ2]
  unfold mpAngle1 mpAngle2
  field_simp [ha.ne',hb.ne',hU.ne']
  ring_nf
  have hq33 : q 3^3=q 3*(1-q 0^2-q 1^2-q 2^2) := by
    calc
      _ = q 3*(q 3^2) := by ring
      _ = _ := congrArg (fun t=>q 3*t) hq3
  rw [hq3,hq33]
  ring

lemma mpCalKK_eq {a b r₀ : ℝ} (ha : 0<a) (hb : 0<b) {h₀ : 0<r₀} {h₁ : r₀<1}
    {q : E4} (hq : q∈(mpShell r₀ h₀ h₁).crossSection) :
    sectionForm (referenceMP a b) q (mpCalK a b q) (mpCalK a b q)=mpKK a b (embed4 0 q) := by
  have hk : dot4 ((mpShell r₀ h₀ h₁).gradR q) (mpCalK a b q)=0 :=
    mpCalK_tangent a b r₀ h₁ hq.1
  have hx : 0<rho4 (embed4 0 q) := by rw [mpRho_embed,mpSection_rho hq];norm_num
  have hU := mpU_pos ha hb hx
  rw [mpCalKFlat_eq ha hb hq hk,mpCov_KFlat_split,mpSectionW1 hq hk,mpSectionW2 hq hk]
  unfold mpKK mpY1 mpY2
  rw [mpSectionN hq]
  simp [mpCalK,mpJ1,mpJ2,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4]
  unfold mpAngle1 mpAngle2
  field_simp [ha.ne',hb.ne',hU.ne']
  ring_nf
  rw [Real.sq_sqrt (mul_nonneg ha.le hb.le)]
  ring

lemma mpMargin_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<mpMargin a b := by unfold mpMargin;positivity

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
