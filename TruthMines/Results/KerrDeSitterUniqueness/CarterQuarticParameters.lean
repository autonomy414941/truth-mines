module

public import TruthMines.Results.KerrDeSitterUniqueness.SeparatedGaussLaplacian
public import TruthMines.Results.KerrDeSitterUniqueness.CarterCoefficientRigidity
import Mathlib.Tactic

/-! # Mass, absence of NUT, and common quartic constant from the genuine Weyl equation -/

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

theorem weyl_real_separated (ht:Q.cT.im=0)(hp:Q.cP.im=0)(p:OrbitPlane)(h:p∈Exterior):
    (E S P p).re=
      ((Q.radialCoordinate S P p.1)^3-3*Q.radialCoordinate S P p.1*(Q.polarCoordinate S P p.2)^2)/
        (Q.sigma S P p)^3:=by
  have e:E S P p=(Q.phi p^3)⁻¹:=eq_inv_of_mul_eq_one_right (Q.cube p h)
  rw [e,Q.separated_on_exterior S P ht hp h,Complex.inv_re]
  let r:=Q.radialCoordinate S P p.1
  let s:=Q.polarCoordinate S P p.2
  change (((r:ℂ)+Complex.I*(s:ℂ))^3).re/Complex.normSq (((r:ℂ)+Complex.I*(s:ℂ))^3)=
    (r^3-3*r*s^2)/(r^2+s^2)^3
  have hr:(((r:ℂ)+Complex.I*(s:ℂ))^3).re=r^3-3*r*s^2:=by
    norm_num [pow_succ,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hn:Complex.normSq (((r:ℂ)+Complex.I*(s:ℂ))^3)=(r^2+s^2)^3:=by
    simp only [pow_succ,pow_zero,one_mul,Complex.normSq_mul,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero]
    ring
  rw [hr,hn]

theorem separated_gauss_polynomial (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)
    {C ε A B D K:ℝ}(hc:0<C)
    (he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p)
    (ra:∀x∈Ioo 0 Real.pi,Q.Rxx S P x= -2*(S.Λ*C)/3*(Q.radialCoordinate S P x)^3+
        ε*Q.radialCoordinate S P x+A)
    (pa:∀y∈Ioo 0 Real.pi,Q.Pyy S P y= -2*(S.Λ*C)/3*(Q.polarCoordinate S P y)^3-
        ε*Q.polarCoordinate S P y+D)
    (rb:∀x∈Icc 0 Real.pi,(Q.Rx S P x)^2=
        -(S.Λ*C)/3*(Q.radialCoordinate S P x)^4+ε*(Q.radialCoordinate S P x)^2+
          2*A*Q.radialCoordinate S P x+B)
    (pb:∀y∈Icc 0 Real.pi,(Q.Py S P y)^2=
        -(S.Λ*C)/3*(Q.polarCoordinate S P y)^4-ε*(Q.polarCoordinate S P y)^2+
          2*D*Q.polarCoordinate S P y+K)
    (p:OrbitPlane)(h:p∈Exterior):
    let r:=Q.radialCoordinate S P p.1
    let s:=Q.polarCoordinate S P p.2
    (A+C)*(r^3-3*r*s^2)-D*(3*r^2*s-s^3)-(B-K)*(s^2-r^2)=0:=by
  have pc:p∈closedOrbitRect2:=⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  obtain ⟨_,_,Ω,u,v,l,jx,jy,O,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,dxY,dyY,xa,ya,xv,yu,hV,hU,hY,hA,_⟩:=P.smooth_conformal
  have re:=(wirtingerSelfDualWeyl_re_im_eq S.μ_pos.ne' (Λ:=S.Λ) (a:=S.a) (Y:=P.Y)
    (U_pos S h).ne' (V_pos S h).ne').1
  rw [hA p h,sub_zero] at re
  have re0:Real.exp (2*S.a p)*(E S P p).re=S.Λ/3*Real.exp (2*S.a p)+conformalLaplacian S.μ S.a p:=re
  let sig:=Q.sigma S P p
  let r:=Q.radialCoordinate S P p.1
  let s:=Q.polarCoordinate S P p.2
  let R:=Q.Rx S P p.1
  let W:=Q.Py S P p.2
  let r2:=Q.Rxx S P p.1
  let s2:=Q.Pyy S P p.2
  have sig0:sig≠0:=by
    intro z
    have e:=he p pc
    change Real.exp (2*S.a p)=C*sig at e
    rw [z,mul_zero] at e
    exact (Real.exp_pos _).ne' e
  have e1:=Q.weyl_real_separated S P ht hp p h
  change (E S P p).re=(r^3-3*r*s^2)/sig^3 at e1
  have e2:=Q.conformal_laplacian_separated S P hc he p h
  change conformalLaplacian S.μ S.a p=((R^2+W^2+r*r2+s*s2)*sig-2*(r^2*R^2+s^2*W^2))/sig^2 at e2
  have e3:=he p pc
  change Real.exp (2*S.a p)=C*sig at e3
  have cleared:C*(r^3-3*r*s^2)=
      S.Λ*C/3*sig^3+(R^2+W^2+r*r2+s*s2)*sig-2*(r^2*R^2+s^2*W^2):=by
    calc
      _=sig^2*(Real.exp (2*S.a p)*(E S P p).re):=by
        rw [e1,e3]
        field_simp [sig0]
      _=sig^2*(S.Λ/3*Real.exp (2*S.a p)+conformalLaplacian S.μ S.a p):=by rw [re0]
      _=_:=by rw [e2,e3];field_simp [sig0];ring
  have rQ:=rb p.1 pc.1
  have sQ:=pb p.2 pc.2
  have rr:=ra p.1 h.1
  have ss:=pa p.2 h.2
  change R^2= -(S.Λ*C)/3*r^4+ε*r^2+2*A*r+B at rQ
  change W^2= -(S.Λ*C)/3*s^4-ε*s^2+2*D*s+K at sQ
  change r2= -2*(S.Λ*C)/3*r^3+ε*r+A at rr
  change s2= -2*(S.Λ*C)/3*s^3-ε*s+D at ss
  rw [rQ,sQ,rr,ss] at cleared
  have se:sig=r^2+s^2:=rfl
  rw [se] at cleared
  change (A+C)*(r^3-3*r*s^2)-D*(3*r^2*s-s^3)-(B-K)*(s^2-r^2)=0
  linear_combination cleared

theorem carter_quartic_parameters (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    {C:ℝ}(hc:0<C)(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p):
    ∃ε B:ℝ,
      (∀x∈Icc 0 Real.pi,(Q.Rx S P x)^2= -(S.Λ*C)/3*(Q.radialCoordinate S P x)^4+
        ε*(Q.radialCoordinate S P x)^2-2*C*Q.radialCoordinate S P x+B) ∧
      (∀y∈Icc 0 Real.pi,(Q.Py S P y)^2= -(S.Λ*C)/3*(Q.polarCoordinate S P y)^4-
        ε*(Q.polarCoordinate S P y)^2+B) ∧
      (∀x∈Icc 0 Real.pi,Q.Rxx S P x= -(2*S.Λ*C)/3*(Q.radialCoordinate S P x)^3+
        ε*Q.radialCoordinate S P x-C) ∧
      (∀y∈Icc 0 Real.pi,Q.Pyy S P y= -(2*S.Λ*C)/3*(Q.polarCoordinate S P y)^3-
        ε*Q.polarCoordinate S P y):=by
  obtain ⟨ε,A,B,D,K,ra,pa,rb,pb⟩:=Q.separated_quartics S P hD ht hp hJ hT he
  have rn(x:ℝ)(hx:x∈Ioo 0 Real.pi):deriv (Q.radialCoordinate S P) x≠0:=by
    rw [Q.radial_rate S P]
    exact mul_ne_zero S.μ_pos.ne' (Q.Rx_ne S P hT hx)
  have sn(y:ℝ)(hy:y∈Ioo 0 Real.pi):deriv (Q.polarCoordinate S P) y≠0:=
    Q.Py_ne S P hD hJ ht hp hy
  obtain ⟨a0,d0,b0⟩:=carter_polynomial_coefficients (Q.radial_smooth S P) (Q.polar_smooth S P)
    rn sn (a:=A+C) (b:=D) (c:=B-K)
    (fun x hx y hy=>Q.separated_gauss_polynomial S P hD ht hp hc he ra pa rb pb (x,y) ⟨hx,hy⟩)
  have aa:A= -C:=by linarith
  have bb:K=B:=by linarith
  refine ⟨ε,B,?_,?_,?_,?_⟩
  · intro x hx
    have e:=rb x hx
    rw [aa] at e
    linear_combination e
  · intro y hy
    have e:=pb y hy
    rw [d0,bb] at e
    linear_combination e
  · have es:EqOn (Q.Rxx S P) (fun x=> -(2*S.Λ*C)/3*(Q.radialCoordinate S P x)^3+
        ε*Q.radialCoordinate S P x-C) (Ioo 0 Real.pi):=by
      intro x hx
      have e:=ra x hx
      rw [aa] at e
      linear_combination e
    have hs:Continuous (Q.Rxx S P):=continuous_const.mul
      (contDiff_infty_iff_deriv.mp (Q.Rx_smooth S P)).2.continuous
    have rs:Continuous (Q.radialCoordinate S P):=(Q.radial_smooth S P).continuous
    exact es.of_subset_closure hs.continuousOn
      (((continuous_const.mul (rs.pow 3)).add (continuous_const.mul rs)).sub continuous_const).continuousOn
      Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])
  · have es:EqOn (Q.Pyy S P) (fun y=> -(2*S.Λ*C)/3*(Q.polarCoordinate S P y)^3-
        ε*Q.polarCoordinate S P y) (Ioo 0 Real.pi):=by
      intro y hy
      have e:=pa y hy
      rw [d0] at e
      linear_combination e
    have hs:Continuous (Q.Pyy S P):=
      (contDiff_infty_iff_deriv.mp (Q.Py_smooth S P)).2.continuous
    have rs:Continuous (Q.polarCoordinate S P):=(Q.polar_smooth S P).continuous
    exact es.of_subset_closure hs.continuousOn
      ((continuous_const.mul (rs.pow 3)).sub (continuous_const.mul rs)).continuousOn
      Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
