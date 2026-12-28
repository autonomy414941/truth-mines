/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.StaticTypeDAngular
import Mathlib.Tactic
/-! The literal Schwarzschild–de Sitter radial mass first integral,
obtained from the zero-spin Einstein equations and the genuine
separated metric. The zero radial derivative is treated separately. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
open TypeD

variable (S:Space)

def lapse (x:ℝ):ℝ:=S.U (x,Real.pi/2)
theorem lapse_smooth:ContDiff ℝ ∞ (lapse S):=(U_smooth S).comp (contDiff_id.prodMk contDiff_const)
theorem lapse_pos {x:ℝ}(hx:x∈Ioo 0 Real.pi):0<lapse S x:=U_pos S ⟨hx,mid_in.2⟩
theorem lapse_ends:lapse S 0=0 ∧ lapse S Real.pi=0:=by simp [lapse,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]

structure StaticData (c:ℝ) : Prop where
  exp_a : ∀p∈Exterior,Real.exp (S.a p)=radius S p.1
  U_eq : ∀p∈Exterior,S.U p=lapse S p.1
  V_eq : ∀p∈Exterior,S.V p=radius S p.1*Real.sin p.2
  shift_eq : ∀p∈Exterior,S.drag p=S.drag mid
  grad_a : ∀p∈Exterior,S.μ⁻¹*orbD 0 S.a p=c*S.U p

theorem static_data (P:ReducedConformalRouthianPackage S)(hJ:P.J=0):
    ∃c:ℝ,StaticData S c:=by
  obtain ⟨Q,hQJ,hY,hlam,hD⟩:=zero_spin_unboosted_package S P hJ
  have hJ' : Q.J=0:=hQJ.trans hJ
  have T:=transport S Q hD
  obtain ⟨c,d,h⟩:=gradient_constants S Q hJ' hlam T
  obtain ⟨k,k0,ek⟩:=weyl_constant S Q hJ' hlam hD T
  obtain ⟨d0,gSin⟩:=angular_rigidity S Q hJ' hlam T k0 h ek
  refine ⟨c,⟨?_,?_,?_,shift_constant S Q hJ',?_⟩⟩
  · exact fun p hp=>(separated_metric S Q hJ' hlam T h d0 gSin p hp).1
  · intro p hp
    have e:=(separated_metric S Q hJ' hlam T h d0 gSin p hp).2.1
    have e':=(separated_metric S Q hJ' hlam T h d0 gSin (p.1,Real.pi/2) ⟨hp.1,mid_in.2⟩).2.1
    exact e.trans e'.symm
  · exact fun p hp=>(separated_metric S Q hJ' hlam T h d0 gSin p hp).2.2
  · exact fun p hp=>(R_to_a_gradient S h p hp).1

variable {c:ℝ}(A:StaticData S c)

include A in
theorem U_germ (p:OrbitPlane)(hp:p∈Exterior):
    S.U=ᶠ[𝓝 p] fun q=>lapse S q.1:=by
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using A.U_eq q hq
include A in
theorem V_germ (p:OrbitPlane)(hp:p∈Exterior):
    S.V=ᶠ[𝓝 p] fun q=>radius S q.1*Real.sin q.2:=by
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using A.V_eq q hq

include A in
theorem U_derivatives (p:OrbitPlane)(hp:p∈Exterior):
    dxConformal S.U p=deriv (lapse S) p.1 ∧ dyConformal S.U p=0:=by
  unfold dxConformal dyConformal
  rw [directional_congr (Prolate.directions 0) (U_germ S A p hp),directional_congr (Prolate.directions 1) (U_germ S A p hp)]
  exact derivatives_first ((lapse_smooth S).differentiable (by simp) p.1)

include A in
theorem V_derivatives (p:OrbitPlane)(hp:p∈Exterior):
    dxConformal S.V p=deriv (radius S) p.1*Real.sin p.2 ∧
    dyConformal S.V p=radius S p.1*Real.cos p.2:=by
  unfold dxConformal dyConformal
  rw [directional_congr (Prolate.directions 0) (V_germ S A p hp),directional_congr (Prolate.directions 1) (V_germ S A p hp)]
  change orbD 0 (fun q=>radius S q.1*Real.sin q.2) p=_∧orbD 1 (fun q=>radius S q.1*Real.sin q.2) p=_
  have hs:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=Real.contDiff_sin.comp contDiff_snd
  have hr:ContDiff ℝ ∞ (fun q:OrbitPlane=>radius S q.1):=(radius_smooth S).comp contDiff_fst
  rw [orbD_mul hr hs,orbD_mul hr hs]
  obtain ⟨a,b⟩:=derivatives_first ((radius_smooth S).differentiable (by simp) p.1)
  obtain ⟨d,e⟩:=derivatives_second (Real.differentiable_sin.differentiableAt (x:=p.2))
  change orbD 0 (fun q=>radius S q.1) p=_ at a
  change orbD 1 (fun q=>radius S q.1) p=_ at b
  change orbD 0 (fun q=>Real.sin q.2) p=_ at d
  change orbD 1 (fun q=>Real.sin q.2) p=_ at e
  rw [a,b,d,e,Real.deriv_sin]
  simp

include A in
theorem U_lap (p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian S.μ S.U p=S.μ⁻¹^2*deriv (deriv (lapse S)) p.1:=by
  have x:dxConformal S.U=ᶠ[𝓝 p] fun q=>deriv (lapse S) q.1:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using (U_derivatives S A q hq).1
  have y:dyConformal S.U=ᶠ[𝓝 p] fun _=>0:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using (U_derivatives S A q hq).2
  unfold conformalLaplacian dxConformal dyConformal
  rw [directional_congr (Prolate.directions 0) x,directional_congr (Prolate.directions 1) y,directional_const]
  change S.μ⁻¹^2*dxConformal (fun q=>deriv (lapse S) q.1) p+0=_
  rw [(derivatives_first ((contDiff_infty_iff_deriv.mp (lapse_smooth S)).2.differentiable (by simp) p.1)).1,add_zero]

include A in
theorem V_lap (p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian S.μ S.V p=(S.μ⁻¹^2*deriv (deriv (radius S)) p.1-radius S p.1)*Real.sin p.2:=by
  let F:=fun q:OrbitPlane=>radius S q.1*Real.sin q.2
  have x:dxConformal S.V=ᶠ[𝓝 p] dxConformal F:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using directional_congr (Prolate.directions 0) (V_germ S A q hq)
  have y:dyConformal S.V=ᶠ[𝓝 p] dyConformal F:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using directional_congr (Prolate.directions 1) (V_germ S A q hq)
  have l:conformalLaplacian S.μ S.V p=conformalLaplacian S.μ F p:=by
    unfold conformalLaplacian dxConformal dyConformal
    rw [directional_congr (Prolate.directions 0) x,directional_congr (Prolate.directions 1) y]
  rw [l,product_lap S.μ (radius_smooth S) Real.contDiff_sin,Real.deriv_sin,Real.deriv_cos]
  ring

include A in
theorem radius_rate(x:ℝ)(hx:x∈Ioo 0 Real.pi):
    deriv (radius S) x=S.μ*c*radius S x*lapse S x:=by
  let p:OrbitPlane:=(x,Real.pi/2)
  have hp:p∈Exterior:=⟨hx,mid_in.2⟩
  have d:=((sliceX_hasDeriv S.a_smooth x (Real.pi/2)).exp).deriv
  have H:=A.grad_a p hp
  change deriv (radius S) x=radius S x*orbD 0 S.a p at d
  rw [d]
  have H':orbD 0 S.a p=S.μ*c*lapse S x:=by
    apply mul_left_cancel₀ (inv_ne_zero S.μ_pos.ne')
    rw [H]
    change c*lapse S x=_
    field_simp [S.μ_pos.ne']
  rw [H'];ring

include A in
theorem radius_second(x:ℝ)(hx:x∈Ioo 0 Real.pi):
    deriv (deriv (radius S)) x=S.μ*c*(deriv (radius S) x*lapse S x+radius S x*deriv (lapse S) x):=by
  have e:deriv (radius S)=ᶠ[𝓝 x] fun y=>S.μ*c*radius S y*lapse S y:=by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using radius_rate S A y hy
  have h:=(((radius_smooth S).differentiable (by simp) x).hasDerivAt.mul
    ((lapse_smooth S).differentiable (by simp) x).hasDerivAt).const_mul (S.μ*c)
  rw [e.deriv_eq]
  have e':(fun y=>S.μ*c*radius S y*lapse S y)=fun y=>S.μ*c*(radius S y*lapse S y):=by funext y;ring
  rw [e']
  exact h.deriv

variable (P:ReducedConformalRouthianPackage S)(hJ:P.J=0)
include A hJ in
theorem radial_eqV(x:ℝ)(hx:x∈Ioo 0 Real.pi):
    S.μ⁻¹^2*(deriv (deriv (radius S)) x+
      deriv (lapse S) x/lapse S x*deriv (radius S) x)-radius S x+S.Λ*(radius S x)^3=0:=by
  let p:OrbitPlane:=(x,Real.pi/2)
  have hp:p∈Exterior:=⟨hx,mid_in.2⟩
  obtain ⟨_,_,Ω,u,v,l,jx,jy,O,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,dxY,dyY,xa,ya,xv,yu,hV,hU,_⟩:=P.smooth_conformal
  have E:=hV p hp
  have ep:Real.exp (2*S.a p)=(radius S p.1)^2:=by rw [two_mul,Real.exp_add,A.exp_a p hp,pow_two]
  unfold conformalEqV at E
  rw [V_lap S A p hp,A.U_eq p hp,A.V_eq p hp,ep] at E
  unfold conformalDot at E
  rw [(U_derivatives S A p hp).1,(U_derivatives S A p hp).2,
      (V_derivatives S A p hp).1,(V_derivatives S A p hp).2,
      (zero_spin_derivatives S P hJ p hp).1,(zero_spin_derivatives S P hJ p hp).2.1] at E
  simp [p,Real.sin_pi_div_two,Real.cos_pi_div_two] at E
  linear_combination E

include A hJ in
theorem radial_eqU(x:ℝ)(hx:x∈Ioo 0 Real.pi):
    S.μ⁻¹^2*deriv (deriv (lapse S)) x+
      S.μ⁻¹^2*deriv (lapse S) x*deriv (radius S) x/radius S x+S.Λ*(radius S x)^2*lapse S x=0:=by
  let p:OrbitPlane:=(x,Real.pi/2)
  have hp:p∈Exterior:=⟨hx,mid_in.2⟩
  obtain ⟨_,_,Ω,u,v,l,jx,jy,O,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,dxY,dyY,xa,ya,xv,yu,hV,hU,_⟩:=P.smooth_conformal
  have E:=hU p hp
  have ep:Real.exp (2*S.a p)=(radius S p.1)^2:=by rw [two_mul,Real.exp_add,A.exp_a p hp,pow_two]
  unfold conformalEqU at E
  rw [U_lap S A p hp,A.U_eq p hp,A.V_eq p hp,ep] at E
  unfold conformalDot at E
  rw [(U_derivatives S A p hp).1,(U_derivatives S A p hp).2,
    (V_derivatives S A p hp).1,(V_derivatives S A p hp).2,
    (zero_spin_derivatives S P hJ p hp).1,(zero_spin_derivatives S P hJ p hp).2.1] at E
  simp [p,Real.sin_pi_div_two,Real.cos_pi_div_two] at E
  linear_combination E

include A hJ in
theorem radial_first_order(x:ℝ)(hx:x∈Ioo 0 Real.pi):
    c^2*(lapse S x)^2+2*S.μ⁻¹*c*deriv (lapse S) x+S.Λ*(radius S x)^2=1:=by
  have E:=radial_eqV S A P hJ x hx
  rw [radius_second S A x hx,radius_rate S A x hx] at E
  apply mul_left_cancel₀ (radius_pos S x).ne'
  field_simp [S.μ_pos.ne',(lapse_pos S hx).ne'] at E ⊢
  linear_combination E

def mass (c:ℝ)(x:ℝ):ℝ := radius S x/2*(1-c^2*(lapse S x)^2-S.Λ*(radius S x)^2/3)
theorem mass_smooth:ContDiff ℝ ∞ (mass S c):=by
  unfold mass
  have hr:=radius_smooth S
  have hu:=lapse_smooth S
  fun_prop

include A hJ in
theorem mass_deriv_zero(x:ℝ)(hx:x∈Ioo 0 Real.pi):
    deriv (mass S c) x=0:=by
  have hu:=((lapse_smooth S).differentiable (by simp) x).hasDerivAt
  have hr:=((radius_smooth S).differentiable (by simp) x).hasDerivAt
  have d:=((hr.div_const 2).mul (((hu.pow 2).const_mul (c^2)).const_sub 1 |>.sub
    (((hr.pow 2).const_mul S.Λ).div_const 3))).deriv
  change deriv (mass S c) x=_ at d
  simp only [Pi.sub_apply,Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat] at d
  rw [d,radius_rate S A x hx]
  have E:=radial_first_order S A P hJ x hx
  have E':S.μ*(c^2*(lapse S x)^2 + S.Λ*(radius S x)^2-1)+2*c*deriv (lapse S) x=0:=by
    calc
      _=S.μ*(c^2*(lapse S x)^2+2*S.μ⁻¹*c*deriv (lapse S) x+S.Λ*(radius S x)^2-1):=by
        field_simp [S.μ_pos.ne']
        ring
      _=0:=by rw [E];ring
  linear_combination -(c*radius S x*lapse S x/2)*E'


include A hJ in
theorem mass_constant:
    ∀x∈Icc 0 Real.pi,mass S c x=mass S c 0:=by
  obtain ⟨M,hM⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun x _=>((mass_smooth S (c:=c)).differentiable (by simp) x).differentiableWithinAt)
    (mass_deriv_zero S A P hJ)
  have hM':EqOn (mass S c) (fun _=>M) (Ioo 0 Real.pi):=fun x hx=>hM x hx
  have e:EqOn (mass S c) (fun _=>M) (Icc 0 Real.pi):=hM'.of_subset_closure
    (mass_smooth S (c:=c)).continuous.continuousOn continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo Real.pi_pos.ne])
  intro x hx
  exact (e hx).trans (e ⟨le_rfl,Real.pi_pos.le⟩).symm

end TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
