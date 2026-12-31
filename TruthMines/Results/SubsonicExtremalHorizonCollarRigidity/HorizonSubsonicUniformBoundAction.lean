/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonSubsonicUniformBoundGeometry
import TruthMines.Core.Geometry.Lorentzian.Jacobi.Variation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Generator and its actual infinitesimal isotropy representation

The linearized flow is the derivative of the given smooth circle
action. The general smooth ODE variational identity from the core
is applied to this genuine family, rather than hypothesizing a
linearization.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def uniformJoint (S : HorizonShell4) : ℝ×E4→E4 := fun p=>S.rotFlow p.1 p.2
def uniformJointDomain (S : HorizonShell4) : Set (ℝ×E4) := univ ×ˢ S.U_shell

lemma uniformJoint_open (S : HorizonShell4) : IsOpen (uniformJointDomain S) :=
  isOpen_univ.prod S.isOpen_shell

lemma uniformJoint_smooth (S : HorizonShell4) :
    ContDiffOn ℝ ∞ (uniformJoint S) (uniformJointDomain S) := S.smooth_rot

lemma uniformJoint_at (S : HorizonShell4) (θ : ℝ) {q : E4} (hq : q∈S.U_shell) :
    ContDiffAt ℝ ∞ (uniformJoint S) (θ,q) :=
  (uniformJoint_smooth S).contDiffAt ((uniformJoint_open S).mem_nhds ⟨mem_univ _,hq⟩)

lemma uniform_time_deriv_joint (S : HorizonShell4) (θ : ℝ) {q : E4} (hq : q∈S.U_shell) :
    HasDerivAt (fun t=>S.rotFlow t q) (fderiv ℝ (uniformJoint S) (θ,q) (1,0)) θ := by
  have h := (uniformJoint_at S θ hq).differentiableAt (by simp)
  exact h.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ q))

lemma uniform_rotGen_joint (S : HorizonShell4) {q : E4} (hq : q∈S.U_shell) :
    S.rotGen q=fderiv ℝ (uniformJoint S) (0,q) (1,0) := by
  ext i
  exact (((ContinuousLinearMap.proj i : E4→L[ℝ]ℝ).hasFDerivAt).comp_hasDerivAt 0
    (uniform_time_deriv_joint S 0 hq)).deriv

lemma uniform_rotGen_smooth (S : HorizonShell4) :
    ContDiffOn ℝ ∞ S.rotGen S.U_shell := by
  have hD := (uniformJoint_smooth S).fderiv_of_isOpen (m:=∞) (uniformJoint_open S) (by simp)
  have h := (hD.comp (contDiffOn_const.prodMk contDiffOn_id)
    (show MapsTo (fun x : E4=>(0:ℝ,x)) S.U_shell (uniformJointDomain S) from
      fun _ hx=>⟨mem_univ _,hx⟩)).clm_apply contDiffOn_const
  exact h.congr (fun x hx=>uniform_rotGen_joint S hx)

lemma uniform_rotGen_hasDerivAt (S : HorizonShell4) {q : E4} (hq : q∈S.U_shell) :
    HasDerivAt (fun θ=>S.rotFlow θ q) (S.rotGen q) 0 := by
  rw [uniform_rotGen_joint S hq]
  exact uniform_time_deriv_joint S 0 hq

lemma uniform_time_deriv (S : HorizonShell4) (θ : ℝ) {q : E4} (hq : q∈S.U_shell) :
    HasDerivAt (fun t=>S.rotFlow t q) (S.rotGen (S.rotFlow θ q)) θ := by
  have hh := uniform_rotGen_hasDerivAt S (S.rot_mapsTo θ hq)
  have hd : HasDerivAt (fun t=>t-θ) 1 θ := (hasDerivAt_id θ).sub_const θ
  have hh' : HasDerivAt (fun t=>S.rotFlow t (S.rotFlow θ q)) (S.rotGen (S.rotFlow θ q))
      ((fun t=>t-θ) θ) := by simpa only [sub_self] using hh
  have h := hh'.comp θ hd
  have he : (fun t=>S.rotFlow (t-θ) (S.rotFlow θ q))=fun t=>S.rotFlow t q := by
    funext t;rw [← S.rot_add (t-θ) θ q hq,sub_add_cancel]
  simpa only [Function.comp_def,he,one_smul] using h

lemma uniform_time_deriv_push (S : HorizonShell4) (θ : ℝ) {q : E4} (hq : q∈S.U_shell) :
    HasDerivAt (fun t=>S.rotFlow t q) (fderiv ℝ (S.rotFlow θ) q (S.rotGen q)) θ := by
  have hd := ((uniform_rot_smooth S θ).contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (S.rotFlow θ) (S.rotFlow 0 q) := by rw [S.rot_zero q hq];exact hd
  have h := hd'.hasFDerivAt.comp_hasDerivAt 0 (uniform_rotGen_hasDerivAt S hq)
  have hfun : (fun t=>S.rotFlow θ (S.rotFlow t q))=fun t=>S.rotFlow (θ+t) q := by
    funext t;exact (S.rot_add θ t q hq).symm
  simp only [Function.comp_def,hfun,S.rot_zero q hq] at h
  have line : HasDerivAt (fun t=>t-θ) 1 θ := (hasDerivAt_id θ).sub_const θ
  have hh : HasDerivAt (fun t=>S.rotFlow (θ+t) q) (fderiv ℝ (S.rotFlow θ) q (S.rotGen q))
      ((fun t=>t-θ) θ) := by simpa only [sub_self] using h
  have h' := hh.comp θ line
  have he : (fun t=>S.rotFlow (θ+(t-θ)) q)=fun t=>S.rotFlow t q := by funext t;rw [add_sub_cancel]
  simpa only [Function.comp_def,he,one_smul] using h'

lemma uniform_axis_fixed (S : HorizonShell4) {q : E4} (hq : q∈S.U_shell)
    (hZ : S.rotGen q=0) (θ : ℝ) : S.rotFlow θ q=q := by
  have hd (t : ℝ) : HasDerivAt (fun θ=>S.rotFlow θ q) 0 t := by
    simpa only [hZ,map_zero] using uniform_time_deriv_push S t hq
  have h := is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) (fun t=>(hd t).deriv) θ 0
  exact h.trans (S.rot_zero q hq)

lemma uniform_rotGen_tangent (S : HorizonShell4) {q : E4} (hq : q∈S.U_shell) :
    dot4 (S.gradR q) (S.rotGen q)=0 := by
  have hd := (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ S.r_fn (S.rotFlow 0 q) := by rw [S.rot_zero q hq];exact hd
  have h := hd'.hasFDerivAt.comp_hasDerivAt 0 (uniform_rotGen_hasDerivAt S hq)
  have he : (fun t=>S.r_fn (S.rotFlow t q))=fun _ : ℝ=>S.r_fn q := by
    funext t;exact S.rot_preserves_r t q hq
  simp only [Function.comp_def,he,S.rot_zero q hq] at h
  rw [← S.gradR_fderiv_apply]
  exact h.unique (hasDerivAt_const 0 _)

lemma uniform_rot_zero_deriv (S : HorizonShell4) {q : E4} (hq : q∈S.U_shell) :
    fderiv ℝ (S.rotFlow 0) q=ContinuousLinearMap.id ℝ E4 := by
  have h : S.rotFlow 0=ᶠ[𝓝 q] id := by
    filter_upwards [S.isOpen_shell.mem_nhds hq] with x hx
    exact S.rot_zero x hx
  exact h.fderiv_eq.trans (fderiv_id (𝕜:=ℝ))

lemma uniform_spatial_deriv_joint (S : HorizonShell4) (θ : ℝ) {q : E4}
    (hq : q∈S.U_shell) (u : E4) :
    fderiv ℝ (uniformJoint S) (θ,q) (0,u)=fderiv ℝ (S.rotFlow θ) q u := by
  let L : E4→L[ℝ] ℝ×E4 := ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ E4)
  have hL := (L.hasFDerivAt (x:=q)).const_add (θ,(0:E4))
  have hF := (uniformJoint_at S θ hq).differentiableAt (by simp)
  have hF' : DifferentiableAt ℝ (uniformJoint S) ((θ,(0:E4))+L q) := by simpa [L] using hF
  have hh := hF'.hasFDerivAt.comp q hL
  have he : uniformJoint S ∘ (fun x => (θ,(0:E4))+L x)=S.rotFlow θ := by
    funext x;simp [uniformJoint,L]
  have hd := hh.fderiv
  rw [he] at hd
  have h : fderiv ℝ (S.rotFlow θ) q u=fderiv ℝ (uniformJoint S) (θ,q) (0,u) := by
    simpa [L] using DFunLike.congr_fun hd u
  exact h.symm

/-- Actual derivative of the spatial differential along the given flow. -/
lemma uniform_variational (S : HorizonShell4) (θ : ℝ) {q : E4} (hq : q∈S.U_shell)
    (u : E4) :
    HasDerivAt (fun t=>fderiv ℝ (S.rotFlow t) q u)
      (fderiv ℝ S.rotGen (S.rotFlow θ q) (fderiv ℝ (S.rotFlow θ) q u)) θ := by
  let L : ℝ×ℝ→L[ℝ] ℝ×E4 :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u)
  let T := fun p : ℝ×ℝ=>(0,q)+L p
  let F := uniformJoint S ∘ T
  have hT : ContDiff ℝ ∞ T := contDiff_const.add L.contDiff
  have hTz : ∀ t : ℝ, T (t,0)=(t,q) := by intro t;simp [T,L]
  have hF : ContDiffAt ℝ ∞ F (θ,0) := by
    apply ContDiffAt.comp (θ,0) _ hT.contDiffAt
    rw [hTz]
    exact uniformJoint_at S θ hq
  have hD (z : ℝ×ℝ) (hz : T z∈uniformJointDomain S) (v : ℝ×ℝ) :
      fderiv ℝ F z v=fderiv ℝ (uniformJoint S) (T z) (L v) := by
    have hJ := ((uniformJoint_smooth S).contDiffAt ((uniformJoint_open S).mem_nhds hz)).differentiableAt (by simp)
    have hL := (L.hasFDerivAt (x:=z)).const_add (0,q)
    exact DFunLike.congr_fun (hJ.hasFDerivAt.comp z hL).fderiv v
  have he (t : ℝ) : fderiv ℝ F (t,0) (0,1)=fderiv ℝ (S.rotFlow t) q u := by
    have hz : T (t,0)∈uniformJointDomain S := by rw [hTz];exact ⟨mem_univ _,hq⟩
    rw [hD _ hz,hTz,show L (0,1)=(0,u) by simp [L]]
    exact uniform_spatial_deriv_joint S t hq u
  have hn : T (θ,0)∈uniformJointDomain S := by rw [hTz];exact ⟨mem_univ _,hq⟩
  have hEq : (fun z=>fderiv ℝ F z (1,0)) =ᶠ[𝓝 (θ,0)] S.rotGen ∘ F := by
    filter_upwards [(hT.continuous.continuousAt.preimage_mem_nhds ((uniformJoint_open S).mem_nhds hn))] with z hz
    rw [hD z hz,show L (1,0)=(1,0) by simp [L]]
    have hzq : (T z).2∈S.U_shell := hz.2
    have h1 := uniform_time_deriv_joint S (T z).1 hzq
    have h2 := uniform_time_deriv S (T z).1 hzq
    exact h1.unique h2
  have hX : DifferentiableAt ℝ S.rotGen (F (θ,0)) := by
    change DifferentiableAt ℝ S.rotGen (uniformJoint S (T (θ,0)))
    rw [hTz]
    exact ((uniform_rotGen_smooth S).contDiffAt (S.isOpen_shell.mem_nhds (S.rot_mapsTo θ hq))).differentiableAt (by simp)
  have h := Jacobi.linearized_family F S.rotGen θ 0 hF hX hEq
  have hfun : (fun t=>fderiv ℝ F (t,0) (0,1))=fun t=>fderiv ℝ (S.rotFlow t) q u := funext he
  rw [hfun,he] at h
  change HasDerivAt _ (fderiv ℝ S.rotGen (uniformJoint S (T (θ,0))) _) θ at h
  rwa [hTz] at h

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
