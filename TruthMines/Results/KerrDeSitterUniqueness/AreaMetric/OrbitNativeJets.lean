module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitSpinBochner
import Mathlib.Tactic

/-! # Native Einstein tensors in the real orthonormal barrier frame. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner
local notation "Plane" => (ℝ×ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem orbitLogDensity_rate {F:Fields}{p:Plane}
    (U:DifferentiableAt ℝ F.lapse p)(V:DifferentiableAt ℝ F.axial p)
    (u:0<F.lapse p)(v:0<F.axial p)(i:OrbitSlot):
    orbitD i (orbitLogDensity F) p=orbitD i F.lapse p/F.lapse p+orbitD i F.axial p/F.axial p:=by
  have A:orbitD i (fun z=>Real.log (F.lapse z)) p=(F.lapse p)⁻¹*orbitD i F.lapse p:=dir_chain U (Real.hasDerivAt_log u.ne')
  have B:orbitD i (logRadius F) p=(F.axial p)⁻¹*orbitD i F.axial p:=dir_chain V (Real.hasDerivAt_log v.ne')
  have E:=directional_add_real (planarBasis i) (U.log u.ne') (V.log v.ne')
  change orbitD i (orbitLogDensity F) p=orbitD i (fun z=>Real.log (F.lapse z)) p+orbitD i (logRadius F) p at E
  rw [E,A,B];ring

theorem native_realWeyl_eq {μ Λ:ℝ}{F:Fields}{p:Plane}
    (U:DifferentiableAt ℝ F.lapse p)(V:DifferentiableAt ℝ F.axial p)
    (u:0<F.lapse p)(v:0<F.axial p):
    let a:=F.conformal
    orbitRealWeyl μ Λ F p=realWeyl Λ (orthoGrad μ a (orbitLogDensity F) p)
      (orthoGrad μ a (orbitLogRatio F) p) (orbitTwistVector μ F p):=by
  let a:=F.conformal
  have G:rsq (orthoGrad μ a (orbitLogDensity F) p)-rsq (orthoGrad μ a (orbitLogRatio F) p)=
      4*scale a p*conformalDot μ F.lapse F.axial p/(F.lapse p*F.axial p):=by
    unfold rsq orthoGrad rdot
    rw [scale_eq_sq]
    simp only [Prod.fst,Prod.snd,orbitLogDensity_rate U V u v,orbitLogRatio_rate U V u v,dot_forms,dot,d]
    field_simp [u.ne',v.ne'];ring
  dsimp only
  unfold realWeyl
  rw [G,←orbitTwistVector_sq v]
  unfold orbitSpinSq orbitRealWeyl scale a
  ring

theorem native_ortho_density_hess {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{p:X}{F:Fields}{shift:Plane→ℝ}
    {Ω:Set Plane}{μ Λ:ℝ}(hm:0<μ)
    (P:CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S:F.Solves μ Λ Ω)(twist:F.IsShift μ shift Ω):
    let q:=proj (c p);let a:=F.conformal
    orthoHess μ a (orbitLogDensity F) q=
      densityHess Λ (orthoGrad μ a (orbitLogDensity F) q)
        (orthoGrad μ a (orbitLogRatio F) q) (orbitTwistVector μ F q):=by
  let q:=proj (c p);let a:=F.conformal
  let x:=orthoGrad μ a (orbitLogDensity F) q
  let y:=orthoGrad μ a (orbitLogRatio F) q
  let z:=orbitTwistVector μ F q
  let e:=orbitRealWeyl μ Λ F q
  have N:=P.regular.isOpen.mem_nhds P.interior
  have U:=S.Ureg.contDiffAt N
  have V:=S.Vreg.contDiffAt N
  obtain ⟨u,v⟩:=S.positive _ P.interior
  have ud:=U.differentiableAt (by norm_num);have vd:=V.differentiableAt (by norm_num)
  have t2:ContDiffAt ℝ 2 (orbitLogDensity F) q:=(U.log u.ne').add (V.log v.ne')
  have sig:(orbitSigma F 0)=(fun z=> -1*orbitLogDensity F z):=by
    funext z;unfold orbitSigma orbitLogDensity;ring
  have Hscale:orthoHess μ a (orbitSigma F 0) q=
      ⟨-1*(orthoHess μ a (orbitLogDensity F) q).xx,-1*(orthoHess μ a (orbitLogDensity F) q).xy,
        -1*(orthoHess μ a (orbitLogDensity F) q).yy⟩:=by rw [sig,orthoHess_scale t2]
  have sigD(i:OrbitSlot):orbitD i (orbitSigma F 0) q= -orbitD i (orbitLogDensity F) q:=by
    rw [orbitSigma_rate 0 ud vd u v,orbitLogDensity_rate ud vd u v];ring
  have h(i j:OrbitSlot):orbitHess (conformalBase μ a) (orbitSigma F 0) i j q=
      (2*Λ/3+e)*conformalBase μ a q j i-
      starRotation μ F.axial F.twist q i*starRotation μ F.axial F.twist q j/2+
      (orbitD i (orbitSigma F 0) q*orbitD j (orbitSigma F 0) q)/2+
      (orbitD i (orbitLogRatio F) q*orbitD j (orbitLogRatio F) q)/2:=
    native_orbit_sigma_hessian hm 0 P S twist i j
  have unit:scale a q*Real.exp (2*a q)=1:=by unfold scale;rw [←Real.exp_add];ring_nf;exact Real.exp_zero
  have Hs:orthoHess μ a (orbitSigma F 0) q=
      ⟨2*Λ/3+e-z.2^2/2+x.1^2/2+y.1^2/2,
        z.1*z.2/2+x.1*x.2/2+y.1*y.2/2,
        2*Λ/3+e-z.1^2/2+x.2^2/2+y.2^2/2⟩:=by
    simp only [orthoHess,h,conformalBase_entry,sigD]
    dsimp [z,x,y,orbitTwistVector,rscale,orthoGrad]
    simp [starRotation,flatBaseEntry]
    rw [scale_eq_sq] at unit ⊢
    dsimp only [a] at unit ⊢
    have unit':Real.exp (-F.conformal q)^2*Real.exp (F.conformal q*2)=1:=by rw [mul_comm (F.conformal q) 2];exact unit
    have E:=congrArg (fun r:ℝ=>(4*Λ+6*e)*μ^2*r) unit'
    refine ⟨?_,?_,?_⟩ <;> field_simp [hm.ne',v.ne'] <;> first | (ring; done) | linear_combination E
  have eEq:e=realWeyl Λ x y z:=native_realWeyl_eq ud vd u v
  rw [Hs] at Hscale
  change orthoHess μ a (orbitLogDensity F) q=densityHess Λ x y z
  have X:rsq x=x.1^2+x.2^2:=by unfold rsq rdot;ring
  have Y:rsq y=y.1^2+y.2^2:=by unfold rsq rdot;ring
  have Z:rsq z=z.1^2+z.2^2:=by unfold rsq rdot;ring
  have E0:=congrArg OrthoHess.xx Hscale
  have E1:=congrArg OrthoHess.xy Hscale
  have E2:=congrArg OrthoHess.yy Hscale
  simp only at E0 E1 E2
  rw [eEq] at E0 E2
  unfold realWeyl at E0 E2
  unfold densityHess
  rw [X,Y,Z] at *
  generalize orthoHess μ a (orbitLogDensity F) q=R at *
  cases R with
  | mk R0 R1 R2 =>
    simp only at E0 E1 E2
    congr 1 <;> linarith only [E0,E1,E2]

theorem native_twistHess_trace {μ Λ:ℝ}(hm:μ≠0){F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω):
    let a:=F.conformal;let x:=orthoGrad μ a (orbitLogDensity F) p;let y:=orthoGrad μ a (orbitLogRatio F) p
    let z:=orbitTwistVector μ F p;let H:=orbitTwistHess μ F p
    H.xx+H.yy=rdot x z+2*rdot y z:=by
  let a:=F.conformal;let t:=orbitLogDensity F;let s:=orbitLogRatio F
  let x:=orthoGrad μ a t p;let y:=orthoGrad μ a s p
  let z:=orbitTwistVector μ F p;let H:=orbitTwistHess μ F p
  have N:=O.mem_nhds hp
  have ar:=S.Areg.contDiffAt N
  have U:=S.Ureg.contDiffAt N;have V:=S.Vreg.contDiffAt N
  obtain ⟨u,v⟩:=S.positive _ hp
  have tD:DifferentiableAt ℝ t p:=((U.log u.ne').add (V.log v.ne')).differentiableAt (by norm_num)
  have D(i:OrbitSlot):orbitD i (orbitDensityDrift F) p=3*orbitD i t p:=by
    have E:=orbitD_linear 3 tD (differentiableAt_const (0:ℝ)) i
    have G:(fun z=>3*t z+0)=orbitDensityDrift F:=by funext z;unfold t orbitDensityDrift;ring
    rw [G] at E
    change _=3*orbitD i t p+directional (planarBasis i) (fun _=>0) p at E
    rw [directional_const,add_zero] at E
    exact E
  have lapE:lap μ a (orbitDensityDrift F) F.twist p=
      scale a p*conformalLaplacian μ F.twist p+3*orthoPair μ a t F.twist p:=by
    unfold lap orthoPair
    simp only [dot_forms,dot,d,D]
    ring
  have B:scale a p*conformalLaplacian μ F.twist p=orthoPair μ a t F.twist p+2*orthoPair μ a s F.twist p:=by
    have G:=(native_density_three_fields O S hp).2.2.1
    change lap μ a (orbitDensityDrift F) F.twist p=_ at G
    rw [lapE] at G
    linarith only [G]
  change H.xx+H.yy=_
  unfold H orbitTwistHess orthoHessScale
  simp only
  rw [←mul_add,orthoHess_trace hm (ar.differentiableAt (by norm_num)),B,orthoPair_eq,orthoPair_eq]
  simp only [orbitTwistVector,rscale,rdot]
  dsimp only [x,y,a,t,s]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
