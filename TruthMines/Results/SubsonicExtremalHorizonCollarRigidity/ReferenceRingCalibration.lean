/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingRotation
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.MPHorizonSpecializationFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Actual Γ and azimuthal k on the compact ring section
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def ringCalGamma (q : E4) : ℝ := ringGam (embed4 0 q)
def ringCalK (q : E4) : E4 := mpJ1 q

lemma ringShell_collar (free : Bool) : (ringShell free).collar (ringShell free).r₀=ringFullDomain := by
  ext x
  exact ⟨fun h=>h.1,fun h=>⟨h,(ringShell free).r_bounds _ h⟩⟩

lemma ringSection_R {free : Bool} {q : E4} (hq : q∈(ringShell free).crossSection) :
    ringR (embed4 0 q)=1 := by
  unfold ringR
  rw [proj4_embed4]
  exact sub_eq_zero.mp hq.2

lemma ringShell_tangent_cov (free : Bool) {x : E} (hx : x∈ringFullDomain) (w : E4) :
    dot4 ((ringShell free).gradR (proj4 x)) w=mpCov (ringDR x) (embed4 0 w) := by
  rw [ringDR_eq free hx]
  unfold HorizonShell4.radialDir
  simp [dot4,mpCov,Fin.sum_univ_five,Fin.sum_univ_four,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4]

lemma ringCalK_tangent (free : Bool) {q : E4} (hq : q∈ringShellDomain) :
    dot4 ((ringShell free).gradR q) (ringCalK q)=0 := by
  have hx : embed4 0 q∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain;simpa
  rw [← proj4_embed4 0 q,ringShell_tangent_cov free hx]
  rw [proj4_embed4]
  unfold ringCalK
  rw [ringDR_cov_split,ringDP_cov]
  simp [mpJ1,ringN,ringUnit3,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4]
  ring

lemma ringCalGamma_smooth : ContDiffOn ℝ ∞ ringCalGamma ringShellDomain := by
  apply ringGam_smooth.comp refEmbedCLM.contDiff.contDiffOn
  intro q hq
  change proj4 (refEmbedCLM q)∈ringShellDomain
  rwa [refEmbedCLM_apply,proj4_embed4]

lemma ringCalK_smooth : ContDiff ℝ ∞ ringCalK := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : E4=>-q 1);fun_prop
  · change ContDiff ℝ ∞ (fun q : E4=>q 0);fun_prop
  · exact contDiff_const
  · exact contDiff_const

def ringKCLM : E4→L[ℝ] E4 := ContinuousLinearMap.pi
  ![-refSectionProj 1,refSectionProj 0,0,0]

lemma ringKCLM_apply (q : E4) : ringKCLM q=ringCalK q := by
  ext i
  fin_cases i <;> simp [ringKCLM,ringCalK,mpJ1,refSectionProj]

lemma ringCalK_deriv (q v : E4) : fderiv ℝ ringCalK q v=ringCalK v := by
  rw [← ringKCLM_apply v,show ringCalK=ringKCLM by funext z;exact (ringKCLM_apply z).symm,
    ringKCLM.hasFDerivAt.fderiv]

lemma ringCalRot (free : Bool) (θ : ℝ) :
    (ringShell free).rotFlow θ=if free then mpPairRot 0 θ else mpPairRot θ 0 := by
  funext q
  cases free <;> ext i <;> fin_cases i <;> simp [ringShell,ringRot,mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4]

lemma ringCalGamma_invariant (free : Bool) (θ : ℝ) (q : E4) :
    ringCalGamma ((ringShell free).rotFlow θ q)=ringCalGamma q := by
  rw [ringCalRot]
  cases free <;> simp only [Bool.false_eq_true,ite_false,ite_true,ringCalGamma,mpPairRot_embed]
  · simpa [mpShiftRot] using ringShift_gamma θ 0 0 (embed4 0 q)
  · simpa [mpShiftRot] using ringShift_gamma 0 θ 0 (embed4 0 q)

lemma ringCalK_pair_equiv (θ φ : ℝ) (q : E4) :
    mpPairRot θ φ (ringCalK q)=ringCalK (mpPairRot θ φ q) := by
  ext i
  fin_cases i <;> simp [ringCalK,mpJ1,mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4] <;> ring

lemma ringCalK_equivariant (free : Bool) (θ : ℝ) (q : E4) :
    fderiv ℝ ((ringShell free).rotFlow θ) q (ringCalK q)=ringCalK ((ringShell free).rotFlow θ q) := by
  rw [ringCalRot]
  cases free
  · simp only [Bool.false_eq_true,ite_false]
    rw [show mpPairRot θ 0=mpPairCLM θ 0 by funext q;exact (mpPairCLM_apply θ 0 q).symm,
      (mpPairCLM θ 0).hasFDerivAt.fderiv,mpPairCLM_apply,mpPairCLM_apply,ringCalK_pair_equiv]
  · simp only [ite_true]
    rw [show mpPairRot 0 θ=mpPairCLM 0 θ by funext q;exact (mpPairCLM_apply 0 θ q).symm,
      (mpPairCLM 0 θ).hasFDerivAt.fderiv,mpPairCLM_apply,mpPairCLM_apply,ringCalK_pair_equiv]

lemma ringGam_partial {x : E} (hx : x∈ringFullDomain) (i : I) :
    D i ringGam x=ringDGam x i := by
  have hd := ((ringN_smooth 2).contDiffAt (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)
  have h := ((hd.hasFDerivAt.pow 2).const_add 1).const_mul (1/2:ℝ)
  have he : ringGam=fun y=>(1/2:ℝ)*(1+ringN y 2^2) := by funext y;unfold ringGam;ring
  rw [D,Coordinate.partialAlong,he,h.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul]
  norm_num [nsmul_eq_mul]
  change (1/2:ℝ)*(2*ringN x 2*D i (fun y=>ringN y 2) x)=_
  rw [ringN_partial3 hx]
  unfold ringDGam
  ring

lemma ringCalGamma_D {q : E4} (hq : q∈ringShellDomain) (i : I4) :
    D4 i ringCalGamma q=ringDGam (embed4 0 q) i.succ := by
  have hx : embed4 0 q∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain;simpa
  have hd := (ringGam_smooth.contDiffAt (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ ringGam (refEmbedCLM q) := by rw [refEmbedCLM_apply];exact hd
  have h := hd'.hasFDerivAt.comp q refEmbedCLM.hasFDerivAt
  have he : ringCalGamma=ringGam ∘ refEmbedCLM := by funext q;simp [ringCalGamma,refEmbedCLM_apply]
  rw [D4,Coordinate.partialAlong,he]
  have h' := h.fderiv
  rw [refEmbedCLM_apply] at h'
  rw [h',ContinuousLinearMap.comp_apply,refEmbedCLM_apply]
  have he' : embed4 0 (e4 i)=e i.succ := by
    ext j
    refine Fin.cases ?_ (fun k=>?_) j
    · simp [e]
    · simp [e4,e,Pi.single_apply]
  rw [he']
  exact ringGam_partial hx i.succ

lemma ringCalGamma_deriv {q w : E4} (hq : q∈ringShellDomain) :
    ∑ i : I4,w i*D4 i ringCalGamma q=mpCov (ringDGam (embed4 0 q)) (embed4 0 w) := by
  simp_rw [ringCalGamma_D hq]
  unfold mpCov
  conv_rhs=>rw [Fin.sum_univ_succ]
  simp only [embed4_zero_coord,embed4_succ_coord,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma ringK_DN {free : Bool} {q : E4} (hq : q∈(ringShell free).crossSection) :
    mpCov (ringDN1 (embed4 0 q)) (embed4 0 (ringCalK q))= -ringN (embed4 0 q) 1 ∧
    mpCov (ringDN2 (embed4 0 q)) (embed4 0 (ringCalK q))=ringN (embed4 0 q) 0 ∧
    mpCov (ringDN3 (embed4 0 q)) (embed4 0 (ringCalK q))=0 ∧
    mpCov (ringDPsi (embed4 0 q)) (embed4 0 (ringCalK q))=0 := by
  have hx : embed4 0 q∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain;simpa using (show q∈ringShellDomain from hq.1)
  have ht := ringCalK_tangent free hq.1
  have ht' : mpCov (ringDR (embed4 0 q)) (embed4 0 (ringCalK q))=0 := by
    rw [← ringShell_tangent_cov free hx,proj4_embed4];exact ht
  have hr := ringSection_R hq
  rw [ringDN1_cov,ringDN2_cov,ringDN3_cov,ht']
  simp only [mul_zero,sub_zero,hr,div_one]
  constructor
  · change -q 1 = -(q 1/ringR (embed4 0 q))
    rw [hr,div_one]
  constructor
  · change q 0=q 0/ringR (embed4 0 q)
    rw [hr,div_one]
  constructor
  · rw [ringDP_cov]
    change (q 2*0+q 3*0)/ringP (embed4 0 q)=0
    ring
  · rw [ringDPsi_cov]
    change (q 2*0-q 3*0)/(q 2^2+q 3^2)=0
    ring

lemma ringDGam_cov (x w : E) :
    mpCov (ringDGam x) w=ringN x 2*mpCov (ringDN3 x) w := by
  simp [mpCov,ringDGam,Fin.sum_univ_five]
  ring

lemma ringKFlat_cov (b : ℝ) (x w : E) :
    mpCov (ringKFlat b x) w=(2/(1+ringN x 2^2))*
      (mpCov (ringW x) w+b*ringSinSq x*mpCov (ringDPsi x) w) := by
  simp [mpCov,ringKFlat,Fin.sum_univ_five]
  ring

lemma ringCalK_preserves_Gamma {free : Bool} {q : E4} (hq : q∈(ringShell free).crossSection) :
    ∑ i : I4,ringCalK q i*D4 i ringCalGamma q=0 := by
  rw [ringCalGamma_deriv hq.1,ringDGam_cov,(ringK_DN hq).2.2.1,mul_zero]

lemma ringFlat_coefficient {x : E} (hx : x∈ringFullDomain) :
    ringGam x+ringWC x*ringSinSq x=2/(1+ringN x 2^2) := by
  have hn := ringN_sq hx
  unfold ringGam ringWC
  rw [show ringSinSq x=1-ringN x 2^2 by linarith]
  field_simp [ringDen_ne x]
  ring

lemma ringCalK_flat_eq {free : Bool} (b ell : ℝ) {q w : E4} (hq : q∈(ringShell free).crossSection) :
    sectionForm (referenceTwistedNHEKRing b ell) q (ringCalK q) w=
      mpCov (ringKFlat b (embed4 0 q)) (embed4 0 w) := by
  let x := embed4 0 q
  have hx : x∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain; simpa using (show q∈ringShellDomain from hq.1)
  have hd := ringK_DN hq
  change mpCov (ringDN1 x) (embed4 0 (ringCalK q))= -ringN x 1 ∧
    mpCov (ringDN2 x) (embed4 0 (ringCalK q))=ringN x 0 ∧
    mpCov (ringDN3 x) (embed4 0 (ringCalK q))=0 ∧
    mpCov (ringDPsi x) (embed4 0 (ringCalK q))=0 at hd
  have hw : mpCov (ringW x) (embed4 0 (ringCalK q))=ringSinSq x := by
    rw [ringW_cov,hd.1,hd.2.1];unfold ringSinSq;ring
  unfold sectionForm
  change form (referenceTwistedNHEKRing b ell x) (embed4 0 (ringCalK q)) (embed4 0 w)=
    mpCov (ringKFlat b x) (embed4 0 w)
  rw [referenceRing_form,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,hw,ringKFlat_cov,ringW_cov x (embed4 0 w)]
  simp only [embed4_zero_coord,zero_mul,mul_zero,zero_add,add_zero]
  let T := ringN x 0*mpCov (ringDN2 x) (embed4 0 w)-ringN x 1*mpCov (ringDN1 x) (embed4 0 w)
  have hcoef : ringPC b x*ringSinSq x=(2/(1+ringN x 2^2))*(b*ringSinSq x) := by
    unfold ringPC;ring
  calc
    _ = (ringGam x+ringWC x*ringSinSq x)*T+
        (ringPC b x*ringSinSq x)*mpCov (ringDPsi x) (embed4 0 w) := by unfold T;ring
    _ = _ := by rw [ringFlat_coefficient hx,hcoef];unfold T;ring

lemma ringCalKK_eq {free : Bool} (b ell : ℝ) {q : E4} (hq : q∈(ringShell free).crossSection) :
    sectionForm (referenceTwistedNHEKRing b ell) q (ringCalK q) (ringCalK q)=ringKK (embed4 0 q) := by
  rw [ringCalK_flat_eq b ell hq,ringKFlat_cov]
  have hd := ringK_DN hq
  rw [ringW_cov,hd.1,hd.2.1,hd.2.2.2]
  unfold ringKK ringSinSq
  ring

lemma ringTwist_ref {free : Bool} (b ell : ℝ) {q : E4} (hq : q∈(ringShell free).crossSection) (w : E4) :
    (ringShell free).radialDeriv (fun y=>form (referenceTwistedNHEKRing b ell y) (e 0) (embed4 0 w)) (embed4 0 q)=
      (sectionForm (referenceTwistedNHEKRing b ell) q (ringCalK q) w-
        ∑ i : I4,w i*D4 i ringCalGamma q)/ringCalGamma q := by
  have hx : embed4 0 q∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain;simpa using (show q∈ringShellDomain from hq.1)
  rw [ringReference_radial0w free b ell hx (ringSection_R hq) rfl,
    ringCalK_flat_eq b ell hq,ringCalGamma_deriv hq.1,ringH_cov,ringKFlat_cov,ringDGam_cov]
  rfl

lemma ringLapse_ref {free : Bool} (b ell : ℝ) {q : E4} (hq : q∈(ringShell free).crossSection) :
    (1/2:ℝ)*(ringShell free).radialDeriv
      ((ringShell free).radialDeriv (fun y=>referenceTwistedNHEKRing b ell y 0 0)) (embed4 0 q)=
      (sectionForm (referenceTwistedNHEKRing b ell) q (ringCalK q) (ringCalK q)-ringCalGamma q)/
        (ringCalGamma q)^2 := by
  have hx : embed4 0 q∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain;simpa using (show q∈ringShellDomain from hq.1)
  rw [ringReference_radial_radial00 free b ell hx,ringCalKK_eq b ell hq]
  unfold ringF ringCalGamma
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
