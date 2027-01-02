module

public import TruthMines.Results.KerrDeSitterUniqueness.EquivariantTransition
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.OrbitDirections
import Mathlib.Tactic

/-! # The orbit map of an arbitrary equivariant isometry
The Killing coordinates have fixed linear parts by equivariance.
The metric forces the two cyclic translation gradients to vanish
and determines the orbit Jacobian, lapse, drag and axial radius. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.Transition
variable {S T:Space}(I:Between S T)

def component (i:Fin 4)(p:OrbitPlane):ℝ:=I.Υ (orbitSample p) i
def orbitMap (p:OrbitPlane):OrbitPlane:=(component I 2 p,component I 3 p)

theorem sample_mem {p:OrbitPlane}(h:p∈Exterior):orbitSample p∈D:=h

theorem sample_smooth:ContDiff ℝ ∞ orbitSample:=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_fst
  · exact contDiff_snd

theorem comp_smooth (i:Fin 4):ContDiffOn ℝ ∞ (component I i) Exterior:=
  (I.Υ_smooth i).comp sample_smooth.contDiffOn (fun _ h=>sample_mem h)

theorem orbit_maps:MapsTo (orbitMap I) Exterior Exterior:=
  fun _ h=>I.Υ_maps (sample_mem h)

theorem action (q:Vec4)(h:q∈D):
    I.Υ q=![I.s*q 0+component I 0 (orbitProj q),
      q 1-I.B*q 0+component I 1 (orbitProj q),
      component I 2 (orbitProj q),component I 3 (orbitProj q)]:=by
  let r:=orbitSample (orbitProj q)
  have hr:r∈D:=h
  have eq:axialShift4 (q 1) (timeShift4 (q 0) r)=q:=by
    ext i
    fin_cases i <;> simp [r,orbitSample,timeShift4,axialShift4]
  rw [←eq,I.axial_equivariant _ _ (time_mem r hr _),I.stationary_equivariant _ r hr]
  ext i
  fin_cases i <;>
    simp [component,r,orbitSample,timeShift4,axialShift4] <;> ring

theorem orbit_proj_map(q:Vec4)(h:q∈D):orbitProj (I.Υ q)=orbitMap I (orbitProj q):=by
  rw [action I q h]
  rfl

theorem orbit_inj:InjOn (orbitMap I) Exterior:=by
  intro p hp r hr e
  let q:=orbitSample p
  let z:=orbitSample r
  let τ:ℝ:=(I.Υ q 0-I.Υ z 0)/I.s
  let θ:ℝ:=I.Υ q 1-I.Υ z 1+I.B*τ
  let w:=axialShift4 θ (timeShift4 τ z)
  have hw:w∈D:=axial_mem _ (time_mem _ (sample_mem hr) τ) θ
  have hi:I.Υ w=I.Υ q:=by
    unfold w
    rw [I.axial_equivariant _ _ (time_mem _ (sample_mem hr) τ),
      I.stationary_equivariant τ z (sample_mem hr)]
    ext i
    fin_cases i
    · simp [timeShift4,axialShift4,τ];field_simp [I.s_pos.ne'];ring
    · simp [timeShift4,axialShift4,θ];ring
    · exact (congrArg Prod.fst e).symm
    · exact (congrArg Prod.snd e).symm
  have h:w=q:=by rw [←I.Υ_left_inv w hw,hi,I.Υ_left_inv q (sample_mem hp)]
  exact (congrArg orbitProj h).symm

theorem orbit_surj:SurjOn (orbitMap I) Exterior Exterior:=by
  intro p hp
  let q:=I.Υ_inv (orbitSample p)
  have hq:q∈D:=I.Υ_inv_maps (sample_mem hp)
  refine ⟨orbitProj q,hq,?_⟩
  rw [←orbit_proj_map I q hq,I.Υ_right_inv _ (sample_mem hp),orbitProj_sample]

theorem orbit_bij:BijOn (orbitMap I) Exterior Exterior:=
  ⟨orbit_maps I,orbit_inj I,orbit_surj I⟩

private theorem lift_d (f:OrbitPlane→ℝ)(p:OrbitPlane)(hf:DifferentiableAt ℝ f p)(j:Fin 4):
    fderiv ℝ (f∘orbitProj) (orbitSample p) (basisVec4 j)=
      ![0,0,dxConformal f p,dyConformal f p] j:=by
  have d:HasFDerivAt (f∘orbitProj) ((fderiv ℝ f p).comp orbitProj) (orbitSample p):=
    (show HasFDerivAt f (fderiv ℝ f p) (orbitProj (orbitSample p)) by
      rw [orbitProj_sample];exact hf.hasFDerivAt).comp _ orbitProj.hasFDerivAt
  rw [d.fderiv,ContinuousLinearMap.comp_apply]
  fin_cases j
  · change (fderiv ℝ f p) 0=0
    exact map_zero _
  · change (fderiv ℝ f p) 0=0
    exact map_zero _
  · rfl
  · rfl

theorem jacobian (p:OrbitPlane)(h:p∈Exterior):
    jacobianMat4 I.Υ (orbitSample p)=Matrix.of
      ![![I.s,0,dxConformal (component I 0) p,dyConformal (component I 0) p],
        ![-I.B,1,dxConformal (component I 1) p,dyConformal (component I 1) p],
        ![0,0,dxConformal (component I 2) p,dyConformal (component I 2) p],
        ![0,0,dxConformal (component I 3) p,dyConformal (component I 3) p]]:=by
  let pr:=fun i:Fin 4=>ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) i
  let q:=orbitSample p
  have dh(i:Fin 4):DifferentiableAt ℝ (component I i) p:=
    ((comp_smooth I i).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h)).differentiableAt (by simp)
  have d(i:Fin 4):DifferentiableAt ℝ (component I i∘orbitProj) q:=
    (show DifferentiableAt ℝ (component I i) (orbitProj q) by change DifferentiableAt ℝ (component I i) (orbitProj (orbitSample p)); rw [orbitProj_sample]; exact dh i).comp _ orbitProj.differentiableAt
  ext i j
  have ev: (fun z=>I.Υ z i) =ᶠ[𝓝 q]
      fun z=> (![I.s*z 0+component I 0 (orbitProj z),
        z 1-I.B*z 0+component I 1 (orbitProj z),
        component I 2 (orbitProj z),component I 3 (orbitProj z)]:Vec4) i:=by
    filter_upwards [open_D.mem_nhds (sample_mem h)] with z hz
    exact congrFun (action I z hz) i
  change fderiv ℝ (fun z=>I.Υ z i) q (basisVec4 j)=_
  rw [ev.fderiv_eq]
  fin_cases i
  · change fderiv ℝ ((fun z:Vec4=>I.s*z 0)+(component I 0∘orbitProj)) q (basisVec4 j)=_
    have f:HasFDerivAt (fun z:Vec4=>I.s*z 0) (I.s • pr 0) q:=
      ((pr 0).hasFDerivAt (x:=q)).const_mul I.s
    rw [fderiv_add f.differentiableAt (d 0),ContinuousLinearMap.add_apply,f.fderiv,lift_d _ p (dh 0)]
    fin_cases j <;> simp [pr,basisVec4]
  · change fderiv ℝ ((fun z:Vec4=>z 1-I.B*z 0)+(component I 1∘orbitProj)) q (basisVec4 j)=_
    have f:HasFDerivAt (fun z:Vec4=>z 1-I.B*z 0) (pr 1-I.B • pr 0) q:=
      ((pr 1).hasFDerivAt (x:=q)).sub (((pr 0).hasFDerivAt (x:=q)).const_mul I.B)
    rw [fderiv_add f.differentiableAt (d 1),ContinuousLinearMap.add_apply,f.fderiv,lift_d _ p (dh 1)]
    fin_cases j <;> simp [pr,basisVec4]
  · exact lift_d _ p (dh 2) j
  · exact lift_d _ p (dh 3) j

theorem metric_data (p:OrbitPlane)(h:p∈Exterior):
    T.V (orbitMap I p)=S.V p ∧
    I.s*T.U (orbitMap I p)=S.U p ∧
    S.drag p=I.B+I.s*T.drag (orbitMap I p) ∧
    dxConformal (component I 0) p=0 ∧ dyConformal (component I 0) p=0 ∧
    dxConformal (component I 1) p=0 ∧ dyConformal (component I 1) p=0 ∧
    Real.exp (2*T.a (orbitMap I p))*(T.μ^2*(dxConformal (component I 2) p)^2+
      (dxConformal (component I 3) p)^2)=Real.exp (2*S.a p)*S.μ^2 ∧
    Real.exp (2*T.a (orbitMap I p))*(T.μ^2*(dyConformal (component I 2) p)^2+
      (dyConformal (component I 3) p)^2)=Real.exp (2*S.a p) ∧
    T.μ^2*dxConformal (component I 2) p*dyConformal (component I 2) p+
      dxConformal (component I 3) p*dyConformal (component I 3) p=0:=by
  let q:=orbitMap I p
  let a:=T.U q
  let b:=T.V q
  let w:=T.drag q
  let u:=S.U p
  let v:=S.V p
  let d:=S.drag p
  let s:=I.s
  let B:=I.B
  let A:=Real.exp (2*T.a q)
  let C:=Real.exp (2*S.a p)
  let m:=T.μ
  let n:=S.μ
  let x:=dxConformal (component I 0) p
  let y:=dyConformal (component I 0) p
  let z:=dxConformal (component I 1) p
  let t:=dyConformal (component I 1) p
  let fx:=dxConformal (component I 2) p
  let fy:=dyConformal (component I 2) p
  let gx:=dxConformal (component I 3) p
  let gy:=dyConformal (component I 3) p
  have e:=I.metric_pullback_eq _ (sample_mem h)
  unfold pullbackSym2_4 at e
  rw [jacobian I p h] at e
  change (Matrix.of ![![s,0,x,y],![-B,1,z,t],![0,0,fx,fy],![0,0,gx,gy]]).transpose *
    circularMetricSqMat4 (a^2) (b^2) w (A*m^2) A *
    Matrix.of ![![s,0,x,y],![-B,1,z,t],![0,0,fx,fy],![0,0,gx,gy]] =
    circularMetricSqMat4 (u^2) (v^2) d (C*n^2) C at e
  have hq:=orbit_maps I h
  have ap:0<a:=U_pos T hq
  have bp:0<b:=V_pos T hq
  have up:0<u:=U_pos S h
  have vp:0<v:=V_pos S h
  have sp:0<s:=I.s_pos
  have Ap:0<A:=Real.exp_pos _
  have h₁₁:=congrFun (congrFun e (1:Fin 4)) (1:Fin 4)
  simp [circularMetricSqMat4,Matrix.mul_apply,Fin.sum_univ_four] at h₁₁
  have bv:b=v:=by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁₁ with k|k
    · exact k
    · linarith
  have h₀₁:=congrFun (congrFun e (0:Fin 4)) (1:Fin 4)
  simp [circularMetricSqMat4,Matrix.mul_apply,Fin.sum_univ_four] at h₀₁
  have wd:d=B+s*w:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 bp.ne')
    rw [←bv] at h₀₁
    linear_combination h₀₁
  have h₀₀:=congrFun (congrFun e (0:Fin 4)) (0:Fin 4)
  simp [circularMetricSqMat4,Matrix.mul_apply,Fin.sum_univ_four] at h₀₀
  rw [←bv,wd] at h₀₀
  have au:s*a=u:=by
    have a2:(s*a)^2=u^2:=by linear_combination -h₀₀
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp a2 with k|k
    · exact k
    · nlinarith [mul_pos sp ap]
  have h₁₂:=congrFun (congrFun e (1:Fin 4)) (2:Fin 4)
  have h₁₃:=congrFun (congrFun e (1:Fin 4)) (3:Fin 4)
  simp [circularMetricSqMat4,Matrix.mul_apply,Fin.sum_univ_four] at h₁₂ h₁₃
  have zx:z=w*x:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 bp.ne')
    linear_combination h₁₂
  have ty:t=w*y:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 bp.ne')
    linear_combination h₁₃
  have h₀₂:=congrFun (congrFun e (0:Fin 4)) (2:Fin 4)
  have h₀₃:=congrFun (congrFun e (0:Fin 4)) (3:Fin 4)
  simp [circularMetricSqMat4,Matrix.mul_apply,Fin.sum_univ_four,zx,ty] at h₀₂ h₀₃
  have x0:x=0:=by
    apply mul_left_cancel₀ (mul_ne_zero sp.ne' (pow_ne_zero 2 ap.ne'))
    linear_combination -h₀₂
  have y0:y=0:=by
    apply mul_left_cancel₀ (mul_ne_zero sp.ne' (pow_ne_zero 2 ap.ne'))
    linear_combination -h₀₃
  have z0:z=0:=by rw [zx,x0,mul_zero]
  have t0:t=0:=by rw [ty,y0,mul_zero]
  have h₂₂:=congrFun (congrFun e (2:Fin 4)) (2:Fin 4)
  have h₃₃:=congrFun (congrFun e (3:Fin 4)) (3:Fin 4)
  have h₂₃:=congrFun (congrFun e (2:Fin 4)) (3:Fin 4)
  simp [circularMetricSqMat4,Matrix.mul_apply,Fin.sum_univ_four,x0,y0,z0,t0] at h₂₂ h₃₃ h₂₃
  refine ⟨bv,au,wd,x0,y0,z0,t0,?_,?_,?_⟩
  · change A*(m^2*fx^2+gx^2)=C*n^2
    linear_combination h₂₂
  · change A*(m^2*fy^2+gy^2)=C
    linear_combination h₃₃
  · change m^2*fx*fy+gx*gy=0
    apply mul_left_cancel₀ Ap.ne'
    linear_combination h₂₃

end TruthMines.Results.KerrDeSitterUniqueness.Transition
