/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingDifferential
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPSectionFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native radial jets on the ring tube

Meridian and circle coordinates remain constant along each eikonal
normal ray. The lapse coefficient therefore has its genuine second
radial derivative, and the twist jet is the displayed covector.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def ringNormalLine (x : E) (t : ℝ) : E := x+t • ringDR x

lemma refRadialDeriv_line (S : HorizonShell4) {f : E→ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    S.radialDeriv f x=deriv (fun t : ℝ=>f (x+t • S.radialDir x)) 0 := by
  have hline : HasDerivAt (fun t : ℝ=>x+t • S.radialDir x) (S.radialDir x) 0 := by
    have h := (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id (0:ℝ)).smul_const (S.radialDir x))
    simpa only [zero_add,id_eq,one_smul] using h
  have h₀ : x+(0:ℝ) • S.radialDir x=x := by simp
  have h := hf.hasFDerivAt
  rw [← h₀] at h
  have h' := h.comp_hasDerivAt 0 hline
  rw [h₀] at h'
  have hd := h'.deriv
  simp only [Function.comp_def] at hd
  rw [hd,← refD_directional]
  unfold HorizonShell4.radialDeriv mpCov
  exact Finset.sum_congr rfl fun i _=>mul_comm _ _

lemma ringLine_spatial {x : E} (hx : x∈ringFullDomain) (t : ℝ) :
    proj4 (ringNormalLine x t)=ringTube (ringR x+t) (ringN x) (ringC x) := by
  have hR : ringTube (ringR x) (ringN x) (ringC x)=proj4 x := ringTube_reconstruct hx
  have hN : proj4 (ringDR x)=ringNormal (ringN x) (ringC x) := by
    rw [ringDR_eq false hx]
    simp only [HorizonShell4.radialDir,proj4_embed4,HorizonShell4.gradR,ringShell]
    funext i
    exact ringRadius_partial hx i
  rw [← ringTube_add,hR]
  ext i
  change x i.succ+t*ringDR x i.succ = _
  rw [← hN]
  rfl

lemma ringLine_rho {x : E} (hx : x∈ringFullDomain) {t : ℝ}
    (ht₁ : 1/2<ringR x+t) (ht₂ : ringR x+t<3/2) :
    ringR (ringNormalLine x t)=ringR x+t := by
  unfold ringR
  rw [ringLine_spatial hx]
  exact ringTube_rho2 (by linarith) ht₂ (ringUnit3_norm hx) (ringUnit2_norm hx)

lemma ringLine_units {x : E} (hx : x∈ringFullDomain) {t : ℝ}
    (ht₁ : 1/2<ringR x+t) (ht₂ : ringR x+t<3/2) :
    ringN (ringNormalLine x t)=ringN x ∧ ringC (ringNormalLine x t)=ringC x := by
  unfold ringN ringC
  rw [ringLine_spatial hx]
  exact ringTube_units (by linarith) ht₂ (ringUnit3_norm hx) (ringUnit2_norm hx)

lemma ringLine_mem {x : E} (hx : x∈ringFullDomain) {t : ℝ}
    (ht₁ : 1/2<ringR x+t) (ht₂ : ringR x+t<3/2) :
    ringNormalLine x t∈ringFullDomain := by
  change 1/2<ringR (ringNormalLine x t) ∧ ringR (ringNormalLine x t)<3/2
  rw [ringLine_rho hx ht₁ ht₂]
  exact ⟨ht₁,ht₂⟩

lemma ringLine_DR {x : E} (hx : x∈ringFullDomain) {t : ℝ}
    (ht₁ : 1/2<ringR x+t) (ht₂ : ringR x+t<3/2) :
    ringDR (ringNormalLine x t)=ringDR x := by
  have hu := ringLine_units hx ht₁ ht₂
  have hmem := ringLine_mem hx ht₁ ht₂
  have he (y : E) (hy : y∈ringFullDomain) :
      ringDR y=embed4 0 (ringNormal (ringN y) (ringC y)) := by
    rw [ringDR_eq false hy]
    unfold HorizonShell4.radialDir HorizonShell4.gradR ringShell
    congr 1
    funext i
    exact ringRadius_partial hy i
  rw [he _ hmem,he _ hx,hu.1,hu.2]

lemma ringLine_F {x : E} (hx : x∈ringFullDomain) {t : ℝ}
    (ht₁ : 1/2<ringR x+t) (ht₂ : ringR x+t<3/2) :
    ringF (ringNormalLine x t)=ringF x := by
  simp [ringF,ringKK,ringGam,ringSinSq,(ringLine_units hx ht₁ ht₂).1]

lemma ringLine_near {x : E} (hx : x∈ringFullDomain) :
    {t : ℝ | 1/2<ringR x+t ∧ ringR x+t<3/2}∈𝓝 0 := by
  have h : IsOpen ({t : ℝ | 1/2<ringR x+t}∩{t:ℝ | ringR x+t<3/2}) :=
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  apply h.mem_nhds
  change 1/2<ringR x+0 ∧ ringR x+0<3/2
  simpa only [add_zero] using (show 1/2<ringR x ∧ ringR x<3/2 from hx)

lemma ringReference00 (b ell : ℝ) (x : E) :
    referenceTwistedNHEKRing b ell x 0 0=(ringR x-1)^2*ringF x := by
  rw [ringMetric_eq]
  simp [e,ringDR,ringDN1,ringDN2,ringDN3,ringDP,ringDPsi,ringH,ringW,ringDGam,ringKFlat]

lemma ringTime_dn1 (x : E) : mpCov (ringDN1 x) (e 0)=0 := by simp [mpCov,ringDN1,e,Pi.single_apply,ringDR]
lemma ringTime_dn2 (x : E) : mpCov (ringDN2 x) (e 0)=0 := by simp [mpCov,ringDN2,e,Pi.single_apply,ringDR]
lemma ringTime_dn3 (x : E) : mpCov (ringDN3 x) (e 0)=0 := by simp [mpCov,ringDN3,e,Pi.single_apply,ringDR,ringDP]
lemma ringTime_psi (x : E) : mpCov (ringDPsi x) (e 0)=0 := by simp [mpCov,ringDPsi,e,Pi.single_apply]
lemma ringTime_w (x : E) : mpCov (ringW x) (e 0)=0 := by rw [ringW_cov,ringTime_dn1,ringTime_dn2];ring

lemma ringReference0w (b ell : ℝ) (x w : E) (hw : w 0=0) :
    form (referenceTwistedNHEKRing b ell x) (e 0) w=
      mpCov (ringDR x) w+(ringR x-1)*mpCov (ringH b x) w := by
  rw [referenceRing_form,hw]
  simp only [show e 0 0=1 from rfl,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,ringTime_dn1,
    ringTime_dn2,ringTime_dn3,ringTime_psi,ringTime_w]

lemma ringReference_radial00 (free : Bool) (b ell : ℝ) {x : E} (hx : x∈ringFullDomain) :
    (ringShell free).radialDeriv (fun y=>referenceTwistedNHEKRing b ell y 0 0) x=
      2*(ringR x-1)*ringF x := by
  have hd := ((referenceRing_smooth b ell 0 0).contDiffAt
    (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)
  rw [refRadialDeriv_line _ hd,← ringDR_eq free hx]
  have he : (fun t=>referenceTwistedNHEKRing b ell (ringNormalLine x t) 0 0)=ᶠ[𝓝 0]
      fun t=>(ringR x+t-1)^2*ringF x := by
    filter_upwards [ringLine_near hx] with t ht
    rw [ringReference00,ringLine_rho hx ht.1 ht.2,ringLine_F hx ht.1 ht.2]
  change deriv (fun t=>referenceTwistedNHEKRing b ell (ringNormalLine x t) 0 0) 0=_
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id (0:ℝ)).const_add (ringR x)).sub_const 1).pow 2
  simpa using (h.mul_const (ringF x)).deriv

lemma ringReference_radial_radial00 (free : Bool) (b ell : ℝ) {x : E} (hx : x∈ringFullDomain) :
    (ringShell free).radialDeriv ((ringShell free).radialDeriv
      (fun y=>referenceTwistedNHEKRing b ell y 0 0)) x=2*ringF x := by
  let f : E→ℝ := fun y=>2*(ringR y-1)*ringF y
  have he : (ringShell free).radialDeriv (fun y=>referenceTwistedNHEKRing b ell y 0 0)=ᶠ[𝓝 x] f := by
    filter_upwards [ringFullDomain_open.mem_nhds hx] with y hy
    exact ringReference_radial00 free b ell hy
  have hd : DifferentiableAt ℝ f x :=
    ((((contDiffOn_const.mul (ringR_smooth.sub contDiffOn_const)).mul ringF_smooth).contDiffAt
      (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp))
  have hEq : (ringShell free).radialDeriv ((ringShell free).radialDeriv (fun y=>referenceTwistedNHEKRing b ell y 0 0)) x=
      (ringShell free).radialDeriv f x := by
    change (∑ i,(ringShell free).radialDir x i*D i ((ringShell free).radialDeriv
      (fun y=>referenceTwistedNHEKRing b ell y 0 0)) x)=∑ i,(ringShell free).radialDir x i*D i f x
    exact Finset.sum_congr rfl fun i _=>congrArg (fun t=>(ringShell free).radialDir x i*t)
      (Coordinate.partialAlong_congr_nhds e he i)
  rw [hEq,refRadialDeriv_line _ hd,← ringDR_eq free hx]
  have hE : (fun t=> f (ringNormalLine x t))=ᶠ[𝓝 0]
      fun t=>2*(ringR x+t-1)*ringF x := by
    filter_upwards [ringLine_near hx] with t ht
    unfold f
    rw [ringLine_rho hx ht.1 ht.2,ringLine_F hx ht.1 ht.2]
  change deriv (fun t=>f (ringNormalLine x t)) 0=_
  rw [hE.deriv_eq]
  have h := (((hasDerivAt_id (0:ℝ)).const_add (ringR x)).sub_const 1).const_mul 2
  simpa using (h.mul_const (ringF x)).deriv

lemma ringReference_radial0w (free : Bool) (b ell : ℝ) {x w : E}
    (hx : x∈ringFullDomain) (hr : ringR x=1) (h0 : w 0=0) :
    (ringShell free).radialDeriv (fun y=>form (referenceTwistedNHEKRing b ell y) (e 0) w) x=
      mpCov (ringH b x) w := by
  have hd : DifferentiableAt ℝ (fun y=>form (referenceTwistedNHEKRing b ell y) (e 0) w) x := by
    unfold form
    exact DifferentiableAt.fun_sum fun i _=>DifferentiableAt.fun_sum fun j _=>
      ((((referenceRing_smooth b ell i j).contDiffAt
        (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)).mul_const _).mul_const _
  rw [refRadialDeriv_line _ hd,← ringDR_eq free hx]
  let H := fun t : ℝ=>mpCov (ringH b (ringNormalLine x t)) w
  have hHd : DifferentiableAt ℝ H 0 := by
    have hline : DifferentiableAt ℝ (ringNormalLine x) 0 := by unfold ringNormalLine;fun_prop
    have hzero : ringNormalLine x 0=x := by simp [ringNormalLine]
    unfold H mpCov
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.mul_const
    change DifferentiableAt ℝ ((fun y=>ringH b y i) ∘ ringNormalLine x) 0
    apply DifferentiableAt.comp
    · rw [hzero]
      exact ((ringH_smooth b i).contDiffAt
        (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)
    · exact hline
  have he : (fun t=>form (referenceTwistedNHEKRing b ell (ringNormalLine x t)) (e 0) w)=ᶠ[𝓝 0]
      fun t=>mpCov (ringDR x) w+t*H t := by
    filter_upwards [ringLine_near hx] with t ht
    rw [ringReference0w b ell _ _ h0,ringLine_DR hx ht.1 ht.2,ringLine_rho hx ht.1 ht.2,hr]
    unfold H
    ring
  change deriv (fun t=>form (referenceTwistedNHEKRing b ell (ringNormalLine x t)) (e 0) w) 0=_
  rw [he.deriv_eq]
  have h := ((hasDerivAt_id (0:ℝ)).fun_mul hHd.hasDerivAt).const_add (mpCov (ringDR x) w)
  simpa [H,ringNormalLine] using h.deriv

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
