/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianParametricJets
import Mathlib.Tactic

/-! # Exact parameter rates of the target quantities

The target frame coefficient and cosmological potential are actual
functions of the physical background family. Their parameter rates
are the covariant component expressions used by the bulk identity.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

structure JointTarget where
  ρ : JointPoint→ℝ
  p : JointPoint→ℝ
  q : JointPoint→ℝ
  Y : JointPoint→ℝ
  Λ : ℝ

namespace JointTarget

variable (F:JointTarget)

def slice (t:ℝ):TargetBackground where
  ρ:=fun z=>F.ρ (t,z)
  p:=fun z=>F.p (t,z)
  q:=fun z=>F.q (t,z)
  Y:=fun z=>F.Y (t,z)
  Λ:=F.Λ

def P (t:ℝ):OrbitPlane→ℝ:=parameterRate F.p t
def s (t:ℝ):OrbitPlane→ℝ:=parameterRate F.q t
def v (t:ℝ):OrbitPlane→ℝ:=parameterRate F.ρ t
def Z (t:ℝ)(p:OrbitPlane):ℝ:=
  (1/2:ℝ)*Real.exp (-2*F.p (t,p))*parameterRate F.Y t p

def jointB (μ:ℝ)(i:Fin 2)(z:JointPoint):ℝ:=
  (1/2:ℝ)*Real.exp (-2*F.p z)*jointDir (jointSpace μ i) F.Y z

def jointPot (z:JointPoint):ℝ:=F.Λ*Real.exp (2*F.q z-2*F.p z)

theorem jointB_smoothOn (μ:ℝ)(i:Fin 2){U:Set JointPoint}(ho:IsOpen U)
    (ps:ContDiffOn ℝ ∞ F.p U)(Ys:ContDiffOn ℝ ∞ F.Y U):
    ContDiffOn ℝ ∞ (F.jointB μ i) U:=by
  unfold jointB
  exact ((contDiffOn_const.mul (Real.contDiff_exp.contDiffOn.comp
    (contDiffOn_const.mul ps) (Set.mapsTo_univ _ _))).mul (jointDir_smoothOn _ ho Ys))

theorem jointPot_smoothOn {U:Set JointPoint}
    (ps:ContDiffOn ℝ ∞ F.p U)(qs:ContDiffOn ℝ ∞ F.q U):
    ContDiffOn ℝ ∞ F.jointPot U:=by
  unfold jointPot
  exact contDiffOn_const.mul (Real.contDiff_exp.contDiffOn.comp
    ((contDiffOn_const.mul qs).sub (contDiffOn_const.mul ps)) (Set.mapsTo_univ _ _))

theorem jointB_eq (μ:ℝ)(i:Fin 2){t:ℝ}{p:OrbitPlane}(Ys:DifferentiableAt ℝ F.Y (t,p)):
    targetB μ (F.slice t) i p=F.jointB μ i (t,p):=by
  rw [targetB_eq]
  unfold jointB slice
  rw [jointSlice_space_eq μ i Ys]

theorem jointPot_eq (t:ℝ)(p:OrbitPlane):targetPotential (F.slice t) p=F.jointPot (t,p):=by
  unfold targetPotential jointPot slice
  congr 2
  ring

theorem parameter_potential_rate {t:ℝ}{p:OrbitPlane}
    (ps:DifferentiableAt ℝ F.p (t,p))(qs:DifferentiableAt ℝ F.q (t,p)):
    HasDerivAt (fun s=>F.jointPot (s,p))
      (2*F.jointPot (t,p)*(F.s t p-F.P t p)) t:=by
  have H:=(((jointSlice_time_rate qs).const_mul 2).sub ((jointSlice_time_rate ps).const_mul 2)).exp.const_mul F.Λ
  unfold jointPot JointTarget.s JointTarget.P
  convert H using 1
  simp only [Pi.sub_apply]
  ring

theorem parameterRate_jointSpace (μ:ℝ)(i:Fin 2){U:Set JointPoint}(ho:IsOpen U)
    {f:JointPoint→ℝ}(hf:ContDiffOn ℝ ∞ f U){t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U):
    parameterRate (jointDir (jointSpace μ i) f) t p=d μ i (parameterRate f t) p:=by
  have sm:=hf.contDiffAt (ho.mem_nhds hp)
  change jointDir jointTime (jointDir (jointSpace μ i) f) (t,p)=
    d μ i (fun q=>jointDir jointTime f (t,q)) p
  rw [jointSlice_space_eq μ i ((jointDir_smoothAt jointTime sm).differentiableAt (by simp))]
  exact jointDir_commute jointTime (jointSpace μ i) sm

theorem parameter_B_rate (μ:ℝ)(i:Fin 2){U:Set JointPoint}(ho:IsOpen U)
    (ps:ContDiffOn ℝ ∞ F.p U)(Ys:ContDiffOn ℝ ∞ F.Y U)
    {t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U):
    HasDerivAt (fun s=>F.jointB μ i (s,p))
      (BVariation μ (F.slice t) (F.P t) (F.Z t) i p) t:=by
  have p0:=ps.contDiffAt (ho.mem_nhds hp)
  have y0:=Ys.contDiffAt (ho.mem_nhds hp)
  have pt:=jointSlice_time_rate (p0.differentiableAt (by simp))
  have Yt:=jointSlice_time_rate ((jointDir_smoothAt (jointSpace μ i) y0).differentiableAt (by simp))
  have H:=(((pt.const_mul (-2)).exp.const_mul (1/2:ℝ)).mul Yt)
  rw [parameterRate_jointSpace μ i ho Ys hp] at H
  have Ps:ContDiffAt ℝ ∞ (fun q=>F.p (t,q)) p:=jointSlice_space_smooth p0
  have Vr:ContDiffAt ℝ ∞ (parameterRate F.Y t) p:=parameterRate_smoothAt y0
  have Esp:ContDiffAt ℝ ∞ (fun q=> -2*F.p (t,q)) p:=contDiffAt_const.mul Ps
  have Es:ContDiffAt ℝ ∞ (fun q=>Real.exp (-2*F.p (t,q))) p:=Real.contDiff_exp.comp_contDiffAt p Esp
  have E:d μ i (F.Z t) p=(1/2:ℝ)*Real.exp (-2*F.p (t,p))*
    (d μ i (parameterRate F.Y t) p-2*d μ i (fun q=>F.p (t,q)) p*parameterRate F.Y t p):=by
    unfold Z
    rw [d_product μ i (f:=fun q=>(1/2:ℝ)*Real.exp (-2*F.p (t,q))) (g:=parameterRate F.Y t)
      ((contDiffAt_const.mul Es).differentiableAt (by simp)) (Vr.differentiableAt (by simp)),
      d_scale μ i (1/2) (Es.differentiableAt (by simp)),d_exponential μ i (Esp.differentiableAt (by simp)),
      d_scale μ i (-2) (Ps.differentiableAt (by simp))]
    ring
  unfold jointB
  convert H using 1
  unfold BVariation
  rw [E,F.jointB_eq μ i (y0.differentiableAt (by simp))]
  unfold slice jointB P Z
  ring

theorem parameterRate_jointPot {U:Set JointPoint}(ho:IsOpen U)
    (ps:ContDiffOn ℝ ∞ F.p U)(qs:ContDiffOn ℝ ∞ F.q U)
    {t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U):
    parameterRate F.jointPot t p=2*F.jointPot (t,p)*(F.s t p-F.P t p):=
  (jointSlice_time_rate (((F.jointPot_smoothOn ps qs).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))).unique
    (F.parameter_potential_rate ((ps.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))
      ((qs.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)))

theorem parameterRate_jointB (μ:ℝ)(i:Fin 2){U:Set JointPoint}(ho:IsOpen U)
    (ps:ContDiffOn ℝ ∞ F.p U)(Ys:ContDiffOn ℝ ∞ F.Y U)
    {t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U):
    parameterRate (F.jointB μ i) t p=BVariation μ (F.slice t) (F.P t) (F.Z t) i p:=
  (jointSlice_time_rate (((F.jointB_smoothOn μ i ho ps Ys).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))).unique
    (F.parameter_B_rate μ i ho ps Ys hp)

end JointTarget

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
