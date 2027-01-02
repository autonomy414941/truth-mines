/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularConstraintActual
import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The three corner compatibility conditions

The actual smooth extension of the Routhian quadratic differential has
zero real trace and all four corner values zero. The off-shell Noether
identity then proves that each of the three added forcing coefficients
vanishes once its actual corner matching condition holds. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F:RegularTrialFields)

theorem logAxial_smoothOn:ContDiffOn ℝ ∞ F.logAxial Exterior:=
  F.axial_smooth.contDiffOn.log (fun _ hp=>(F.axial_pos hp).ne')

theorem routhianTargetLog_smoothOn:ContDiffOn ℝ ∞ F.routhianTargetLog Exterior:=
  contDiffOn_const.mul F.logAxial_smoothOn

theorem conformalLogField_smoothOn:ContDiffOn ℝ ∞ F.conformalLogField Exterior:=
  F.logAxial_smoothOn.add F.b_smooth.contDiffOn

def constraintForcing (μ:ℝ)(E G:OrbitPlane→ℝ)(p:OrbitPlane):ℂ:=
  (F.rho p:ℂ)*dzConformal μ (fun q=>(F.logAxial q:ℂ)) p*(E p:ℂ)-
    (1/2:ℂ)*dzConformal μ (fun q=>(F.rho q:ℂ)) p*(G p:ℂ)

/-- The genuine regular extension has the off-shell forcing
identity when the other two scalar equations hold exactly. -/
theorem dbar_regularConstraint_eq_forcing {μ Λ J:ℝ}(hμ:μ≠0)
    {E G:OrbitPlane→ℝ}
    (hR:∀p∈Exterior,routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog p=0)
    (hY:∀p∈Exterior,routhianELY μ F.rho F.routhianTargetLog (F.twist J) p=0)
    (hE:∀p∈Exterior,routhianELu μ Λ F.rho F.conformalLogField F.routhianTargetLog
      (F.twist J) p=F.rho p*E p)
    (hG:∀p∈Exterior,routhianConstraintC μ Λ F.conformalLogField F.routhianTargetLog
      (F.twist J) p=G p)
    {p:OrbitPlane}(hp:p∈Exterior):
    dbarConformal μ (F.regularConstraint μ J) p=F.constraintForcing μ E G p:=by
  have ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have Q:F.regularConstraint μ J=ᶠ[𝓝 p]
      routhianQuadraticDiffQ μ F.rho F.conformalLogField F.routhianTargetLog (F.twist J):=
    Filter.eventually_of_mem (ho.mem_nhds hp) (fun q hq=>F.regularConstraint_eq_routhian μ J hq)
  rw [dbarConformal_congr Q,dbar_routhianQuadraticDiffQ_noether_identity
    (Λ:=Λ) hμ ho hp (F.rho_smooth.of_le (by simp)).contDiffOn
    (F.conformalLogField_smoothOn.of_le (by simp)) (F.routhianTargetLog_smoothOn.of_le (by simp))
    ((F.twist_smooth J).of_le (by simp)).contDiffOn]
  have z:(fun q=>(routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog q:ℂ))
      =ᶠ[𝓝 p] fun _=>0:=by
    filter_upwards [ho.mem_nhds hp] with q hq
    simp [hR q hq]
  have zD:dzConformal μ (fun q=>(routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog q:ℂ)) p=0:=by
    rw [dzConformal_congr z,dzConformal_const]
  have target:(fun q=>(F.routhianTargetLog q:ℂ))=fun q=>2*(F.logAxial q:ℂ):=by
    funext q
    unfold routhianTargetLog
    push_cast
    rfl
  rw [zD,hR p hp,hY p hp,hE p hp,hG p hp,target]
  have D:dzConformal μ (fun q=>2*(F.logAxial q:ℂ)) p=
      2*dzConformal μ (fun q=>(F.logAxial q:ℂ)) p:=
    dzConformal_const_mul μ 2 (ComplexDiffAt.ofReal
      ((F.logAxial_smoothOn.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)))
  rw [D]
  unfold constraintForcing
  push_cast
  ring

def cornerPoint : Fin 4→OrbitPlane :=
  ![(0,0),(0,Real.pi),(Real.pi,0),(Real.pi,Real.pi)]

theorem cornerPoint_mem (i:Fin 4):cornerPoint i∈closedOrbitRect2:=by
  fin_cases i <;> simp [cornerPoint,closedOrbitRect2,Real.pi_pos.le]

theorem cornerPoint_sines (i:Fin 4):Real.sin (cornerPoint i).1=0 ∧
    Real.sin (cornerPoint i).2=0:=by
  fin_cases i <;> simp [cornerPoint]

def cornerPotential (f:Fin 3→OrbitPlane→ℝ)(β:Fin 3→ℝ)(p:OrbitPlane):ℝ:=
  ∑i,β i*f i p

theorem cornerPotential_smooth {f:Fin 3→OrbitPlane→ℝ}(fs:∀i,ContDiff ℝ ∞ (f i))
    (β:Fin 3→ℝ):ContDiff ℝ ∞ (cornerPotential f β):=by
  unfold cornerPotential
  simp only [Fin.sum_univ_three]
  exact ((contDiff_const.mul (fs 0)).add (contDiff_const.mul (fs 1))).add (contDiff_const.mul (fs 2))

/-- Evaluation of the holomorphic corrected constraint at the four
corners removes exactly the three range-correction parameters. -/
theorem corner_compatibility {μ J:ℝ}(hμ:0<μ)
    {f:Fin 3→OrbitPlane→ℝ}(fs:∀i,ContDiff ℝ ∞ (f i))
    (f0:∀i,f i (cornerPoint 0)=0)
    (fk:∀i j:Fin 3,f i (cornerPoint j.succ)=(if i=j then 1 else 0))
    (β:Fin 3→ℝ)
    (hf:∀p∈Exterior,dbarConformal μ (F.regularConstraint μ J) p=
      dbarConformal μ (fun q=>Complex.I*(cornerPotential f β q:ℂ)) p):
    (∀i,β i=0) ∧ ∀p∈closedOrbitRect2,F.regularConstraint μ J p=0:=by
  let w:=fun q=>F.regularConstraint μ J q-Complex.I*(cornerPotential f β q:ℂ)
  have Cs:=F.regularConstraint_smooth μ J
  have Ps:ContDiff ℝ ∞ (fun q=>Complex.I*(cornerPotential f β q:ℂ)):=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (cornerPotential_smooth fs β))
  have ws:ContDiff ℝ ∞ w:=Cs.sub Ps
  have reS:ContDiff ℝ ∞ (fun q=>(w q).re):=Complex.reCLM.contDiff.comp ws
  have imS:ContDiff ℝ ∞ (fun q=>(w q).im):=Complex.imCLM.contDiff.comp ws
  have he:∀p∈Exterior,dbarConformal μ w p=0:=by
    intro p hp
    have cD:ComplexDiffAt (F.regularConstraint μ J) p:=
      ⟨(Complex.reCLM.contDiff.comp Cs).differentiable (by simp) p,
       (Complex.imCLM.contDiff.comp Cs).differentiable (by simp) p⟩
    have pD:ComplexDiffAt (fun q=>Complex.I*(cornerPotential f β q:ℂ)) p:=
      ⟨(Complex.reCLM.contDiff.comp Ps).differentiable (by simp) p,
       (Complex.imCLM.contDiff.comp Ps).differentiable (by simp) p⟩
    unfold w
    rw [dbarConformal_sub μ cD pD,hf p hp,sub_self]
  have hb:∀p∈closedOrbitRect2,p∉Exterior→(w p).re=0:=by
    intro p hp hpn
    simp [w,Complex.sub_re,Complex.mul_re,F.regularConstraint_re_boundary μ J hp hpn]
  obtain ⟨d,hd⟩:=dbar_zero_imaginary_constant hμ ws.continuous.continuousOn
    (reS.of_le (by simp)).contDiffOn (imS.of_le (by simp)).contDiffOn he hb
  have w0:w (cornerPoint 0)=0:=by
    unfold w
    rw [F.regularConstraint_corner μ J
      (cornerPoint_sines 0).1 (cornerPoint_sines 0).2]
    simp [cornerPotential,f0]
  have hd0:=hd _ (cornerPoint_mem 0)
  rw [w0] at hd0
  have d0:d=0:=by
    have E:=congrArg Complex.im hd0
    simpa [Complex.mul_im] using E.symm
  have hw:∀p∈closedOrbitRect2,w p=0:=by simpa [d0] using hd
  have β0(i:Fin 3):β i=0:=by
    have E:=hw _ (cornerPoint_mem i.succ)
    unfold w at E
    rw [F.regularConstraint_corner μ J (cornerPoint_sines i.succ).1
      (cornerPoint_sines i.succ).2] at E
    have H:=congrArg Complex.im E
    simp [cornerPotential,fk] at H
    exact H
  refine ⟨β0,fun p hp=>?_⟩
  simpa [w,cornerPotential,β0] using hw p hp

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
