/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonVelocity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseNormalFlowPointwise
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeConnection
import Mathlib.Tactic

/-! # Genuine affine optical normal trajectories of the marginal graph

The actual characteristic velocity becomes U times the physical
unit normal under τ=log(t)/κ. Its optical speed is one and the
optical cross pairing vanishes. Differentiating these true
identities forces the native affine optical geodesic equation;
thus the already verified pointwise lapse-flow identity applies
to the actual marginal-horizon family. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

/-- Converse Gauss pairing: a regular unit-speed orthogonal
two-dimensional coordinate family has affine geodesic time lines. -/
theorem affine_of_unit_orthogonal {μ:ℝ}(hμ:μ≠0){φ:OrbitPlane→OrbitPlane}{b:OrbitPlane→ℝ}
    {z:OrbitPlane}(reg:ContDiffAt ℝ 2 φ z)(db:DifferentiableAt ℝ b (φ z))
    (hz:planeD 0 φ z≠0)
    (unit:∀ᶠ w in 𝓝 z,conformalAreaPair μ b (φ w) (planeD 1 φ w) (planeD 1 φ w)=1)
    (orth:∀ᶠ w in 𝓝 z,conformalAreaPair μ b (φ w) (planeD 0 φ w) (planeD 1 φ w)=0):
    planeD 1 (planeD 1 φ) z=conformalAcceleration μ b (φ z) (planeD 1 φ z) := by
  let A:=planeD 0 φ z
  let B:=planeD 1 φ z
  let p:=φ z
  let a:=Real.exp (2*b p)
  let M:=planeD 1 (planeD 1 φ) z
  let N:=planeD 0 (planeD 1 φ) z
  let C:=conformalAcceleration μ b p B
  have a0:0<a:=Real.exp_pos _
  have hB:a*flatPair μ B B=1:=unit.self_of_nhds
  have hO:a*flatPair μ A B=0:=orth.self_of_nhds
  have ho:flatPair μ A B=0:=(mul_eq_zero.mp hO).resolve_left a0.ne'
  have ha:0<flatPair μ A A:=(mul_pos_iff.mp (show 0<a*flatPair μ A A from
    conformalAreaPair_positive hμ b p A hz)).resolve_right (fun x=>a0.not_gt x.1) |>.2
  have hb:0<flatPair μ B B:=(mul_pos_iff.mp (hB.trans_gt zero_lt_one)).resolve_right
    (fun x=>a0.not_gt x.1) |>.2
  have dA:=(planeD_regular reg 0).differentiableAt (by norm_num)
  have dB:=(planeD_regular reg 1).differentiableAt (by norm_num)
  have dφ:=reg.differentiableAt (by norm_num)
  have e:(fun w=>conformalAreaPair μ b (φ w) (planeD 1 φ w) (planeD 1 φ w))=ᶠ[𝓝 z] fun _=>1:=unit
  have e':(fun w=>conformalAreaPair μ b (φ w) (planeD 0 φ w) (planeD 1 φ w))=ᶠ[𝓝 z] fun _=>0:=orth
  have d(i:OrbitSlot):orbitD i (fun w=>conformalAreaPair μ b (φ w) (planeD 1 φ w) (planeD 1 φ w)) z=0:=by
    unfold orbitD;rw [e.fderiv_eq];simp
  have d':orbitD 1 (fun w=>conformalAreaPair μ b (φ w) (planeD 0 φ w) (planeD 1 φ w)) z=0:=by
    unfold orbitD;rw [e'.fderiv_eq];simp
  have E1:=direction_flow_pair μ 1 (v:=planeD 1 φ) (w:=planeD 1 φ) dφ db dB dB
  have E0:=direction_flow_pair μ 0 (v:=planeD 1 φ) (w:=planeD 1 φ) dφ db dB dB
  have E2:=direction_flow_pair μ 1 (v:=planeD 0 φ) (w:=planeD 1 φ) dφ db dA dB
  rw [d 1] at E1
  rw [d 0] at E0
  rw [d',planeD_mixed reg] at E2
  change 0=a*(2*directional B b p*flatPair μ B B+flatPair μ M B+flatPair μ B M) at E1
  change 0=a*(2*directional A b p*flatPair μ B B+flatPair μ N B+flatPair μ B N) at E0
  change 0=a*(2*directional B b p*flatPair μ A B+flatPair μ N B+flatPair μ A M) at E2
  have E1':2*directional B b p*flatPair μ B B+flatPair μ M B+flatPair μ B M=0:=
    (mul_eq_zero.mp E1.symm).resolve_left a0.ne'
  have E0':2*directional A b p*flatPair μ B B+flatPair μ N B+flatPair μ B N=0:=
    (mul_eq_zero.mp E0.symm).resolve_left a0.ne'
  have E2':2*directional B b p*flatPair μ A B+flatPair μ N B+flatPair μ A M=0:=
    (mul_eq_zero.mp E2.symm).resolve_left a0.ne'
  have MB:flatPair μ M B= -directional B b p*flatPair μ B B:=by
    unfold flatPair at E1' ⊢
    linarith only [E1']
  have NB:flatPair μ N B= -directional A b p*flatPair μ B B:=by
    unfold flatPair at E0' ⊢
    linarith only [E0']
  have MA:flatPair μ M A=directional A b p*flatPair μ B B:=by
    rw [ho, mul_zero,zero_add,NB] at E2'
    unfold flatPair at E2' ⊢
    linarith only [E2']
  have CB:flatPair μ C B= -directional B b p*flatPair μ B B:=by
    unfold C conformalAcceleration
    rw [directional_components]
    simp [flatPair]
    field_simp [hμ]
    ring
  have CA:flatPair μ C A=directional A b p*flatPair μ B B:=by
    unfold C conformalAcceleration
    rw [directional_components,directional_components]
    simp [flatPair]
    field_simp [hμ]
    unfold flatPair at ho
    linear_combination -2*(B.1*orbitD 0 b p+B.2*orbitD 1 b p)*ho
  have m0:flatPair μ (M-C) A=0:=by
    unfold flatPair at MA CA ⊢
    simp only [Prod.fst_sub,Prod.snd_sub]
    linear_combination MA-CA
  have m1:flatPair μ (M-C) B=0*flatPair μ B B:=by
    unfold flatPair at MB CB ⊢
    simp only [Prod.fst_sub,Prod.snd_sub]
    linear_combination MB-CB
  exact sub_eq_zero.mp ((tube_flat_pair_unique hμ ha hb ho m0 m1).trans (zero_smul _ _))

namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

def logTimeDomain : Set OrbitPlane:=Ioo 0 Real.pi×ˢIio (Real.log F.δ/marginalKappa S x)

def logTimePoint (_F:MarginalHorizonGraph S x d) (z:OrbitPlane):OrbitPlane:=(z.1,Real.exp (marginalKappa S x*z.2))

def normalFlow (z:OrbitPlane):OrbitPlane:=F.physical (F.logTimePoint z)

theorem logTimePoint_mem {z:OrbitPlane}(hz:z∈F.logTimeDomain):
    F.logTimePoint z∈Ioo 0 Real.pi×ˢIoo 0 F.δ := by
  change z∈Ioo 0 Real.pi×ˢIio (Real.log F.δ/marginalKappa S x) at hz
  refine ⟨hz.1,Real.exp_pos _,?_⟩
  change Real.exp (marginalKappa S x*z.2)<F.δ
  rw [←Real.log_lt_log_iff (Real.exp_pos _) F.δ_pos,Real.log_exp]
  simpa [mul_comm] using (lt_div_iff₀ (marginalKappa_pos S x)).mp hz.2

theorem logTimePoint_source {z:OrbitPlane}(hz:z∈F.logTimeDomain):
    F.logTimePoint z∈graphProjectionDomain F.δ:=by
  have h:=F.logTimePoint_mem hz
  refine ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,
    (neg_lt_zero.mpr F.δ_pos).trans h.2.1,h.2.2⟩

theorem normalFlow_regular {z:OrbitPlane}(hz:z∈F.logTimeDomain):
    ContDiffAt ℝ ∞ F.normalFlow z :=
  (F.physical_regular (F.source_sub (F.logTimePoint_source hz))).comp z
    (contDiffAt_fst.prodMk ((contDiffAt_const.mul contDiffAt_snd).exp))

theorem normalFlow_interior {z:OrbitPlane}(hz:z∈F.logTimeDomain)(hx:x=0∨x=Real.pi):
    F.normalFlow z∈Exterior:=F.physical_interior (F.logTimePoint_mem hz) hx

theorem normalFlow_space_derivative {z:OrbitPlane}(hz:z∈F.logTimeDomain):
    planeD 0 F.normalFlow z=planeD 0 F.physical (F.logTimePoint z):=by
  have D:=planeD_space_section ((F.physical_regular (F.source_sub (F.logTimePoint_source hz))).differentiableAt (by simp))
  have E:=planeD_space_section ((F.normalFlow_regular hz).differentiableAt (by simp))
  exact E.unique D

theorem normalFlow_time_derivative {z:OrbitPlane}(hz:z∈F.logTimeDomain):
    planeD 1 F.normalFlow z=(marginalKappa S x*(F.logTimePoint z).2)•
      planeD 1 F.physical (F.logTimePoint z):=by
  let k:=marginalKappa S x
  have D:=planeD_time_section ((F.physical_regular (F.source_sub (F.logTimePoint_source hz))).differentiableAt (by simp))
  have T:=((hasDerivAt_id z.2).const_mul k).exp
  have H:=D.scomp z.2 T
  have E:=planeD_time_section ((F.normalFlow_regular hz).differentiableAt (by simp))
  apply E.unique
  simpa [normalFlow,logTimePoint,k,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using H

theorem normalFlow_unit_orth {z:OrbitPlane}(hz:z∈F.logTimeDomain)(hx:x=0∨x=Real.pi):
    let b:=fun p=>S.a p-Real.log (S.U p)
    conformalAreaPair S.μ b (F.normalFlow z) (planeD 1 F.normalFlow z) (planeD 1 F.normalFlow z)=1 ∧
    conformalAreaPair S.μ b (F.normalFlow z) (planeD 0 F.normalFlow z) (planeD 1 F.normalFlow z)=0 ∧
      planeD 0 F.normalFlow z≠0 := by
  let w:=F.logTimePoint z
  let p:=F.physical w
  let U:=S.U p
  let q:=F.physicalGraphNorm w
  let b:=fun p=>S.a p-Real.log (S.U p)
  have hW:=F.logTimePoint_source hz
  have u0:0<U:=U_pos S (F.normalFlow_interior hz hx)
  have q2:q^2=1+w.2^2*graphCharP F.X w^2:=Real.sq_sqrt (by positivity)
  have q0:q≠0:=(Real.sqrt_pos.mpr (by positivity : (0:ℝ)<1+w.2^2*graphCharP F.X w^2)).ne'
  have dY:0<orbitD 0 (graphCharY F.X) w:=(F.project_pos w (F.source_proj_closed hW)).1
  have hn:=F.physical_t_direction hW hx (Real.exp_pos _).ne'
  have hs:=F.physical_s_direction hW
  rw [F.normalFlow_space_derivative hz,F.normalFlow_time_derivative hz]
  change conformalAreaPair S.μ b p ((marginalKappa S x*w.2)•planeD 1 F.physical w) _=1 ∧
    conformalAreaPair S.μ b p (planeD 0 F.physical w) ((marginalKappa S x*w.2)•planeD 1 F.physical w)=0 ∧
      planeD 0 F.physical w≠0
  rw [hn,hs]
  have E:Real.exp (2*b p)=Real.exp (2*S.a p)/U^2:=by
    change Real.exp (2*(S.a p-Real.log U))=_
    rw [show 2*(S.a p-Real.log U)=2*S.a p-2*Real.log U by ring,Real.exp_sub,
      show 2*Real.log U=(2:ℕ)*Real.log U by norm_num,Real.exp_nat_mul,Real.exp_log u0]
  have E0:Real.exp (2*S.a p)*Real.exp (-S.a p)^2=1:=by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    convert Real.exp_zero using 1
    push_cast
    ring
  have sg:=horizonInwardSign_sq x
  refine ⟨?_,?_,?_⟩
  · simp only [conformalAreaPair,E,smul_apply,smul_eq_mul,flatAreaPair_apply,
      physicalNormalSpan,Prod.smul_fst,Prod.smul_snd]
    change Real.exp (2*S.a p)/U^2*
      (S.μ^2*(U*Real.exp (-S.a p)/q*(horizonInwardSign x/S.μ))*
        (U*Real.exp (-S.a p)/q*(horizonInwardSign x/S.μ))+
        (U*Real.exp (-S.a p)/q*(-w.2*graphCharP F.X w))*
        (U*Real.exp (-S.a p)/q*(-w.2*graphCharP F.X w)))=1
    field_simp [u0.ne',q0,S.μ_pos.ne']
    rw [sg]
    linear_combination (1+w.2^2*graphCharP F.X w^2)*E0-q2
  · simp only [conformalAreaPair,E,smul_apply,smul_eq_mul,flatAreaPair_apply,
      physicalNormalSpan,physicalSpan,Prod.smul_fst,Prod.smul_snd]
    field_simp [u0.ne',q0,S.μ_pos.ne']
    rw [sg]
    ring
  · intro e
    have H:=congrArg Prod.snd e
    simp [physicalSpan] at H
    exact dY.ne' H

theorem normalFlow_affine {z:OrbitPlane}(hz:z∈F.logTimeDomain)(hx:x=0∨x=Real.pi):
    planeD 1 (planeD 1 F.normalFlow) z=
      conformalAcceleration S.μ (fun p=>S.a p-Real.log (S.U p))
        (F.normalFlow z) (planeD 1 F.normalFlow z) := by
  have A:=F.normalFlow_unit_orth hz hx
  have win:∀ᶠ w in 𝓝 z,w∈F.logTimeDomain:=
    (isOpen_Ioo.prod isOpen_Iio).mem_nhds hz
  exact affine_of_unit_orthogonal S.μ_pos.ne' ((F.normalFlow_regular hz).of_le (by simp))
    ((S.a_smooth.differentiable (by simp) _).sub
      (((U_smooth S).differentiable (by simp) _).log (U_pos S (F.normalFlow_interior hz hx)).ne'))
    A.2.2 (win.mono (fun w hw=>(F.normalFlow_unit_orth hw hx).1))
    (win.mono (fun w hw=>(F.normalFlow_unit_orth hw hx).2.1))

/-- The already verified native lapse-flow identity now applies to
the true marginal-horizon logarithmic normal family. -/
theorem normalFlow_rates (W:GlobalTwist S){z:OrbitPlane}(hz:z∈F.logTimeDomain)(hx:x=0∨x=Real.pi):
    HasDerivAt (fun τ=>lapseFlowExpansion S W F.normalFlow (z.1,τ))
      (-lapseFlowSecondFormSq S W F.normalFlow z-2*(lapseFlowTwistNormal S W F.normalFlow z)^2) z.2 ∧
    HasDerivAt (fun τ=>lapseFlowDensity S W F.normalFlow (z.1,τ))
      (S.U (F.normalFlow z)*lapseFlowMean S W F.normalFlow z*lapseFlowDensity S W F.normalFlow z) z.2 := by
  have win:∀ᶠ w in 𝓝 z,w∈F.logTimeDomain:=
    (isOpen_Ioo.prod isOpen_Iio).mem_nhds hz
  obtain ⟨E,D,_⟩:=lapseFlow_pointwise S W (F.normalFlow_interior hz hx)
    ((F.normalFlow_regular hz).of_le (by simp)) (F.normalFlow_unit_orth hz hx).2.2
    (win.mono fun w hw=>(F.normalFlow_unit_orth hw hx).1)
    (win.mono fun w hw=>(F.normalFlow_unit_orth hw hx).2.1)
    (win.mono fun w hw=>F.normalFlow_affine hw hx)
  exact ⟨E,D⟩

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
