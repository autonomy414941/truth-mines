module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonWeylLimit
import Mathlib.Tactic

/-! # Tangential horizon Weyl identities

The nonzero extended principal potential identifies the limiting
curvature scalar with its reciprocal cube. The exact horizon
field equations eliminate both normal second derivatives. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

def boundaryWeyl (p:OrbitPlane):ℂ:=(Q.boundaryPhi S P p^3)⁻¹

theorem boundaryWeyl_eq (p:OrbitPlane)(hp:p∈Exterior):
    Q.boundaryWeyl S P p=E S P p:=by
  unfold boundaryWeyl
  rw [Q.boundaryPhi_eq S P hp]
  exact (eq_inv_of_mul_eq_one_right (Q.cube p hp)).symm

theorem boundaryWeyl_cont (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam):
    ContinuousOn (Q.boundaryWeyl S P) closedOrbitRect2:=
  ((Q.boundaryPhi_cont S P).continuousOn.pow 3).inv₀
    (fun p hp=>pow_ne_zero _ (Q.boundaryPhi_ne S P hD hp))

private theorem dot_eq (f g:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot S.μ f g p=dot S.μ f g p:=by
  change S.μ⁻¹^2*(orbD 0 f p*orbD 0 g p)+orbD 1 f p*orbD 1 g p=_
  unfold dot
  ring

theorem boundaryWeyl_eq_twist (T:GlobalTwist S)(p:OrbitPlane)(hp:p∈Exterior):
    Q.boundaryWeyl S P p=wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a T.Y p:=by
  rw [Q.boundaryWeyl_eq S P p hp]
  change wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a P.Y p=_
  obtain ⟨dx,dy⟩:=same_twist_rates S T P p hp
  have h:wirtingerTwist S.μ S.V P.Y p=wirtingerTwist S.μ S.V T.Y p:=by
    unfold wirtingerTwist
    rw [dzConformal_ofReal,dzConformal_ofReal,dx,dy]
  unfold wirtingerSelfDualWeyl
  rw [h]

private theorem extend_eq {f g:OrbitPlane→ℝ}(hf:ContinuousOn f closedOrbitRect2)
    (hg:ContinuousOn g closedOrbitRect2)(h:EqOn f g Exterior):
    EqOn f g closedOrbitRect2:=by
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact h.of_subset_closure hf hg
    (show Exterior⊆closedOrbitRect2 from cl ▸ subset_closure) (cl ▸ subset_rfl)

theorem real_weyl_regularized (T:GlobalTwist S)(B:SinNormalDerivative S.V)
    (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
    4*Real.exp (2*S.a p)*S.V p^4*((Q.boundaryWeyl S P p).re-S.Λ/3)=
      4*S.V p^3*lapseCross S B p+dot S.μ T.Y T.Y p:=by
  let f:=fun p=>4*Real.exp (2*S.a p)*S.V p^4*((Q.boundaryWeyl S P p).re-S.Λ/3)
  let g:=fun p=>4*S.V p^3*lapseCross S B p+dot S.μ T.Y T.Y p
  have realC:ContinuousOn (fun p=>(Q.boundaryWeyl S P p).re) closedOrbitRect2:=
    Complex.continuous_re.comp_continuousOn (Q.boundaryWeyl_cont S P hD)
  have cf:ContinuousOn f closedOrbitRect2:=
    (((continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul S.a_smooth.continuous)).continuousOn).mul
      ((V_smooth S).continuous.continuousOn.pow 4)).mul (realC.sub continuousOn_const))
  have cg:ContinuousOn g closedOrbitRect2:=
    (((continuous_const.mul ((V_smooth S).continuous.pow 3)).mul
      (lapseCross_smooth S B (V_smooth S)).continuous).add (dot_cont S T.smooth T.smooth)).continuousOn
  apply extend_eq cf cg _ hp
  intro q hq
  change f q=g q
  dsimp only [f,g]
  rw [Q.boundaryWeyl_eq_twist S P T q hq,lapseCross_interior S B q hq]
  have u0: S.U q≠0:=(U_pos S hq).ne'
  have v0: S.V q≠0:=(V_pos S hq).ne'
  have e:=(wirtingerSelfDualWeyl_re_im_eq S.μ_pos.ne' (Y:=T.Y) (a:=S.a) (Λ:=S.Λ) u0 v0).1
  unfold conformalEqA at e
  rw [dot_eq S,dot_eq S] at e
  calc _=4*S.V q^4*(Real.exp (2*S.a q)*(wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a T.Y q).re-
      (S.Λ/3)*Real.exp (2*S.a q)):=by ring
    _=_:=by rw [e];field_simp [u0,v0];ring

theorem imag_weyl_regularized (T:GlobalTwist S)(B:SinNormalDerivative T.Y)
    (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
    2*Real.exp (2*S.a p)*S.V p^3*(Q.boundaryWeyl S P p).im=
      -dot S.μ S.V T.Y p+S.V p*lapseCross S B p:=by
  let f:=fun p=>2*Real.exp (2*S.a p)*S.V p^3*(Q.boundaryWeyl S P p).im
  let g:=fun p=> -dot S.μ S.V T.Y p+S.V p*lapseCross S B p
  have imC:ContinuousOn (fun p=>(Q.boundaryWeyl S P p).im) closedOrbitRect2:=
    Complex.continuous_im.comp_continuousOn (Q.boundaryWeyl_cont S P hD)
  have cf:ContinuousOn f closedOrbitRect2:=
    (((continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul S.a_smooth.continuous)).continuousOn).mul
      ((V_smooth S).continuous.continuousOn.pow 3)).mul imC)
  have cg:ContinuousOn g closedOrbitRect2:=
    ((dot_cont S (V_smooth S) T.smooth).neg.add ((V_smooth S).continuous.mul
      (lapseCross_smooth S B T.smooth).continuous)).continuousOn
  apply extend_eq cf cg _ hp
  intro q hq
  change f q=g q
  dsimp only [f,g]
  rw [Q.boundaryWeyl_eq_twist S P T q hq,lapseCross_interior S B q hq]
  have u0: S.U q≠0:=(U_pos S hq).ne'
  have v0: S.V q≠0:=(V_pos S hq).ne'
  have e:=(wirtingerSelfDualWeyl_re_im_eq S.μ_pos.ne' (Y:=T.Y) (a:=S.a) (Λ:=S.Λ) u0 v0).2
  calc _=2*S.V q^3*(Real.exp (2*S.a q)*(wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a T.Y q).im):=by ring
    _=_:=by rw [e];unfold dot
            change _ = - (S.μ⁻¹^2*dxConformal S.V q*dxConformal T.Y q+dyConformal S.V q*dyConformal T.Y q)+
              S.V q*((S.μ⁻¹^2*dxConformal S.U q*dxConformal T.Y q+dyConformal S.U q*dyConformal T.Y q)/S.U q)
            field_simp [u0,v0,S.μ_pos.ne'];ring

theorem horizon_weyl_tangential (T:GlobalTwist S)
    (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi):
    let p:OrbitPlane:=(x,y)
    2*Real.exp (2*S.a p)*S.V p*((Q.boundaryWeyl S P p).re+S.Λ/6)=
      -orbDD 1 1 S.V p+orbD 1 S.a p*orbD 1 S.V p ∧
    4*Real.exp (2*S.a p)*S.V p^3*(Q.boundaryWeyl S P p).im=
      -(S.V p)*orbDD 1 1 T.Y p+
        (S.V p*orbD 1 S.a p+orbD 1 S.V p)*orbD 1 T.Y p:=by
  dsimp only
  obtain ⟨BV⟩:=axial_sine_derivative S
  obtain ⟨BY⟩:=twist_sine_derivative S T
  have hxc:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have hp:(x,y)∈closedOrbitRect2:=⟨hxc,Ioo_subset_Icc_self hy⟩
  have v0:0<S.V (x,y):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  have sx:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  have hr:=Q.real_weyl_regularized S P T BV hD (x,y) hp
  have hi:=Q.imag_weyl_regularized S P T BY hD (x,y) hp
  have hv:=scalar_V_horizon S T hx hy
  have hyc:=scalar_Y_horizon S T hx hy
  rw [lapseCross_horizon S BV hx hy] at hr
  rw [lapseCross_horizon S BY hx hy] at hi
  unfold dot at hr hi
  rw [BY.factor _] at hr
  rw [BV.factor _,BY.factor _] at hi
  dsimp only at hr hi hv hyc
  rw [sx] at hr hi
  constructor
  · apply mul_left_cancel₀ (a:=2*S.V (x,y)^3)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ v0.ne'))
    linear_combination hr+hv
  · linear_combination 2*hi+hyc

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
