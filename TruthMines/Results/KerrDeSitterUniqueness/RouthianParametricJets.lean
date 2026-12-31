/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianTranslationDirect
import Mathlib.Tactic

/-! # Differentiation of actual parameter-dependent Routhian jets

A separate real family parameter is kept distinct from the physical
conformal coordinates. Smooth joint derivatives commute with the
baseline physical derivatives, including the true weighted divergence
and Laplacian; no formal jet values are prescribed independently.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

abbrev JointPoint:=ℝ×OrbitPlane

def jointDir (w:JointPoint)(f:JointPoint→ℝ):JointPoint→ℝ:=
  fun z=>fderiv ℝ f z w

def jointTime:JointPoint:=(1,0)

def jointSpace (μ:ℝ)(i:Fin 2):JointPoint:=(0,if i=0 then (μ⁻¹,0) else (0,1))

def parameterRate (f:JointPoint→ℝ)(t:ℝ):OrbitPlane→ℝ:=
  fun p=>jointDir jointTime f (t,p)

theorem jointDir_smoothAt (w:JointPoint){f:JointPoint→ℝ}{z:JointPoint}
    (hf:ContDiffAt ℝ ∞ f z):ContDiffAt ℝ ∞ (jointDir w f) z:=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem jointDir_smoothOn (w:JointPoint){U:Set JointPoint}(ho:IsOpen U)
    {f:JointPoint→ℝ}(hf:ContDiffOn ℝ ∞ f U):ContDiffOn ℝ ∞ (jointDir w f) U:=
  fun _ hz=>(jointDir_smoothAt w (hf.contDiffAt (ho.mem_nhds hz))).contDiffWithinAt

theorem jointDir_commute (w u:JointPoint){f:JointPoint→ℝ}{z:JointPoint}(hf:ContDiffAt ℝ ∞ f z):
    jointDir w (jointDir u f) z=jointDir u (jointDir w f) z:=by
  have h:ContDiffAt ℝ 2 f z:=hf.of_le (by simp)
  have H (v r:JointPoint):jointDir v (jointDir r f) z=fderiv ℝ (fderiv ℝ f) z v r:=
    directional_compL v (ContinuousLinearMap.apply ℝ ℝ r)
      ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
  rw [H,H]
  exact (h.isSymmSndFDerivAt (n:=2) (by norm_num)).eq _ _

theorem jointSlice_space_eq (μ:ℝ)(i:Fin 2){f:JointPoint→ℝ}{t:ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (t,p)):
    d μ i (fun q=>f (t,q)) p=jointDir (jointSpace μ i) f (t,p):=by
  have H:HasFDerivAt (fun q:OrbitPlane=>f (t,q)) _ p:=
    hf.hasFDerivAt.comp p ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
  unfold d directional jointDir jointSpace
  rw [H.fderiv]
  simp

theorem jointSlice_time_rate {f:JointPoint→ℝ}{t:ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (t,p)):
    HasDerivAt (fun s=>f (s,p)) (parameterRate f t p) t:=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))

theorem jointSlice_space_smooth{f:JointPoint→ℝ}{t:ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f (t,p)):
    ContDiffAt ℝ ∞ (fun q=>f (t,q)) p:=
  hf.comp p (contDiffAt_const.prodMk contDiffAt_id)

theorem parameterRate_smoothAt {f:JointPoint→ℝ}{t:ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f (t,p)):
    ContDiffAt ℝ ∞ (parameterRate f t) p:=
  jointSlice_space_smooth (jointDir_smoothAt jointTime hf)

theorem jointProduct_rate {f g:JointPoint→ℝ}{t:ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (t,p))(hg:DifferentiableAt ℝ g (t,p)):
    parameterRate (fun z=>f z*g z) t p=
      parameterRate f t p*g (t,p)+f (t,p)*parameterRate g t p:=
  (jointSlice_time_rate (hf.mul hg)).unique ((jointSlice_time_rate hf).mul (jointSlice_time_rate hg))

theorem parameter_space_rate (μ:ℝ)(i:Fin 2){U:Set JointPoint}(ho:IsOpen U)
    {f:JointPoint→ℝ}(hf:ContDiffOn ℝ ∞ f U){t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U):
    HasDerivAt (fun s=>d μ i (fun q=>f (s,q)) p)
      (d μ i (parameterRate f t) p) t:=by
  have sm:=hf.contDiffAt (ho.mem_nhds hp)
  have S:HasDerivAt (fun s=>jointDir (jointSpace μ i) f (s,p))
      (parameterRate (jointDir (jointSpace μ i) f) t p) t:=
    jointSlice_time_rate ((jointDir_smoothAt (jointSpace μ i) sm).differentiableAt (by simp))
  have ht:Tendsto (fun s:ℝ=>(s,p)) (𝓝 t) (𝓝 (t,p)):=
    (continuous_id.prodMk continuous_const).continuousAt
  have E:(fun s=>d μ i (fun q=>f (s,q)) p)=ᶠ[𝓝 t]
      fun s=>jointDir (jointSpace μ i) f (s,p):=by
    filter_upwards [ht.eventually (ho.mem_nhds hp)] with s hs
    exact jointSlice_space_eq μ i ((hf.contDiffAt (ho.mem_nhds hs)).differentiableAt (by simp))
  have V:d μ i (parameterRate f t) p=parameterRate (jointDir (jointSpace μ i) f) t p:=by
    change d μ i (fun q=>jointDir jointTime f (t,q)) p=_
    rw [jointSlice_space_eq μ i ((jointDir_smoothAt jointTime sm).differentiableAt (by simp))]
    unfold parameterRate
    exact jointDir_commute (jointSpace μ i) jointTime sm
  rw [V]
  exact S.congr_of_eventuallyEq E

theorem parameter_divergence_rate (μ:ℝ){U:Set JointPoint}(ho:IsOpen U)
    {f:Fin 2→JointPoint→ℝ}(hf:∀i,ContDiffOn ℝ ∞ (f i) U){t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U):
    HasDerivAt (fun s=>∑i,d μ i (fun q=>f i (s,q)) p)
      (∑i,d μ i (parameterRate (f i) t) p) t:=by
  simp only [Fin.sum_univ_two]
  exact (parameter_space_rate μ 0 ho (hf 0) hp).add (parameter_space_rate μ 1 ho (hf 1) hp)

theorem parameter_laplacian_rate (μ:ℝ){U:Set JointPoint}(ho:IsOpen U)
    {f:JointPoint→ℝ}(hf:ContDiffOn ℝ ∞ f U){t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U):
    HasDerivAt (fun s=>laplacian μ (fun q=>f (s,q)) p)
      (laplacian μ (parameterRate f t) p) t:=by
  let F:=fun i=>jointDir (jointSpace μ i) f
  have Fs(i:Fin 2):ContDiffOn ℝ ∞ (F i) U:=jointDir_smoothOn _ ho hf
  have H:=parameter_divergence_rate μ ho Fs hp
  have ht:Tendsto (fun s:ℝ=>(s,p)) (𝓝 t) (𝓝 (t,p)):=
    (continuous_id.prodMk continuous_const).continuousAt
  have E:(fun s=>laplacian μ (fun q=>f (s,q)) p)=ᶠ[𝓝 t]
      fun s=>∑i,d μ i (fun q=>F i (s,q)) p:=by
    filter_upwards [ht.eventually (ho.mem_nhds hp)] with s hs
    unfold laplacian divergence
    apply Finset.sum_congr rfl
    intro i _
    apply d_local_eq μ i
    have hq:Tendsto (fun q:OrbitPlane=>(s,q)) (𝓝 p) (𝓝 (s,p)):=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hq.eventually (ho.mem_nhds hs)] with q hqmem
    exact jointSlice_space_eq μ i ((hf.contDiffAt (ho.mem_nhds hqmem)).differentiableAt (by simp))
  have hq:Tendsto (fun q:OrbitPlane=>(t,q)) (𝓝 p) (𝓝 (t,p)):=
    (continuous_const.prodMk continuous_id).continuousAt
  have EE:laplacian μ (parameterRate f t) p=∑i,d μ i (parameterRate (F i) t) p:=by
    unfold laplacian divergence
    apply Finset.sum_congr rfl
    intro i _
    apply d_local_eq μ i
    filter_upwards [hq.eventually (ho.mem_nhds hp)] with q hqmem
    have sm:=hf.contDiffAt (ho.mem_nhds hqmem)
    change d μ i (fun z=>jointDir jointTime f (t,z)) q=
      jointDir jointTime (jointDir (jointSpace μ i) f) (t,q)
    rw [jointSlice_space_eq μ i ((jointDir_smoothAt jointTime sm).differentiableAt (by simp))]
    exact jointDir_commute (jointSpace μ i) jointTime sm
  rw [EE]
  exact H.congr_of_eventuallyEq E

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
