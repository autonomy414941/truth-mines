module

public import TruthMines.Results.KerrDeSitterUniqueness.SeparatedQuarticTransport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Genuine radial and polar quartics from scalar Einstein transport

Integrate the separated third-derivative equations twice, using only
the already constructed smooth coordinates. Their derivative squares
are quartic on the whole closed interval. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

/-- Integrate the true separated scalar equation in the original
smooth parameter, without assuming inverse coordinates. -/
theorem quartic_integrate {r v:ℝ→ℝ}(rs:ContDiff ℝ ∞ r)(vs:ContDiff ℝ ∞ v)
    {ν K ε:ℝ}(hν:ν≠0)(rate:∀x,ν*deriv r x=v x)
    (nz:∀x∈Ioo 0 Real.pi,v x≠0)
    (ode:∀x∈Ioo 0 Real.pi,ν^2*deriv (deriv v) x/v x+2*K*r x^2=ε):
    ∃A B:ℝ, (∀x∈Ioo 0 Real.pi,ν*deriv v x= -2*K/3*r x^3+ε*r x+A) ∧
      ∀x∈Icc 0 Real.pi,v x^2= -K/3*r x^4+ε*r x^2+2*A*r x+B:=by
  let F:=fun x=>ν*deriv v x+2*K/3*r x^3-ε*r x
  have Fc:ContDiff ℝ ∞ F:=((contDiff_const.mul (contDiff_infty_iff_deriv.mp vs).2).add
    (contDiff_const.mul (rs.pow 3))).sub (contDiff_const.mul rs)
  have rD(x:ℝ):HasDerivAt r (deriv r x) x:=(rs.differentiable (by simp) x).hasDerivAt
  have vD(x:ℝ):HasDerivAt v (deriv v x) x:=(vs.differentiable (by simp) x).hasDerivAt
  have F0(x:ℝ)(hx:x∈Ioo 0 Real.pi):HasDerivAt F 0 x:=by
    have dv:=((contDiff_infty_iff_deriv.mp vs).2.differentiable (by simp) x).hasDerivAt
    have d:=((dv.const_mul ν).add (((rD x).pow 3).const_mul (2*K/3))).sub ((rD x).const_mul ε)
    have h:=ode x hx
    have h1:ν^2*deriv (deriv v) x=(ε-2*K*r x^2)*v x:=by
      apply (div_eq_iff (nz x hx)).mp
      linarith
    have h2:ν*deriv (deriv v) x=(ε-2*K*r x^2)*deriv r x:=by
      apply mul_left_cancel₀ hν
      rw [←rate x] at h1
      linear_combination h1
    convert d using 1
    norm_num
    linear_combination -h2
  obtain ⟨A,hA⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected (Fc.differentiable (by simp)).differentiableOn
    (fun x hx=>(F0 x hx).deriv)
  have hA'(x:ℝ)(hx:x∈Ioo 0 Real.pi):ν*deriv v x= -2*K/3*r x^3+ε*r x+A:=by
    have e:=hA x hx
    unfold F at e
    linear_combination e
  let G:=fun x=>v x^2+K/3*r x^4-ε*r x^2-2*A*r x
  have Gc:ContDiff ℝ ∞ G:=(((vs.pow 2).add (contDiff_const.mul (rs.pow 4))).sub
    (contDiff_const.mul (rs.pow 2))).sub (contDiff_const.mul rs)
  have G0(x:ℝ)(hx:x∈Ioo 0 Real.pi):HasDerivAt G 0 x:=by
    have d:=((((vD x).pow 2).add (((rD x).pow 4).const_mul (K/3))).sub
      (((rD x).pow 2).const_mul ε)).sub ((rD x).const_mul (2*A))
    have e: v x*deriv v x=deriv r x*(-2*K/3*r x^3+ε*r x+A):=by
      rw [←rate x,←hA' x hx]
      ring
    convert d using 1
    norm_num
    linear_combination (-2)*e
  obtain ⟨B,hB⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected (Gc.differentiable (by simp)).differentiableOn
    (fun x hx=>(G0 x hx).deriv)
  have he:EqOn G (fun _=>B) (Ioo 0 Real.pi):=hB
  have hb:=he.of_subset_closure Gc.continuous.continuousOn continuous_const.continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])
  refine ⟨A,B,hA',?_⟩
  intro x hx
  have e:=hb hx
  change G x=B at e
  unfold G at e
  linear_combination e

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem separated_quartics (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    {C:ℝ}(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=
      C*((Q.radialCoordinate S P p.1)^2+(Q.polarCoordinate S P p.2)^2)):
    ∃ε A B D E:ℝ,
      (∀x∈Ioo 0 Real.pi,Q.Rxx S P x= -2*(S.Λ*C)/3*(Q.radialCoordinate S P x)^3+
        ε*Q.radialCoordinate S P x+A) ∧
      (∀y∈Ioo 0 Real.pi,Q.Pyy S P y= -2*(S.Λ*C)/3*(Q.polarCoordinate S P y)^3-
        ε*Q.polarCoordinate S P y+D) ∧
      (∀x∈Icc 0 Real.pi,(Q.Rx S P x)^2=
        -(S.Λ*C)/3*(Q.radialCoordinate S P x)^4+ε*(Q.radialCoordinate S P x)^2+
          2*A*Q.radialCoordinate S P x+B) ∧
      (∀y∈Icc 0 Real.pi,(Q.Py S P y)^2=
        -(S.Λ*C)/3*(Q.polarCoordinate S P y)^4-ε*(Q.polarCoordinate S P y)^2+
          2*D*Q.polarCoordinate S P y+E):=by
  obtain ⟨ε,rx,py⟩:=Q.separated_scalar_sum S P hD ht hp hJ hT he
  obtain ⟨A,B,ra,rb⟩:=quartic_integrate (Q.radial_smooth S P) (Q.Rx_smooth S P)
    (ν:=S.μ⁻¹) (K:=S.Λ*C) (ε:=ε) (inv_ne_zero S.μ_pos.ne')
    (fun _=>rfl) (fun x hx=>Q.Rx_ne S P hT hx) (fun x hx=>by simpa [mul_assoc] using rx x hx)
  obtain ⟨D,E,pa,pb⟩:=quartic_integrate (Q.polar_smooth S P) (Q.Py_smooth S P)
    (ν:=1) (K:=S.Λ*C) (ε:=-ε) one_ne_zero
    (fun x=>one_mul _) (fun y hy=>Q.Py_ne S P hD hJ ht hp hy) (fun y hy=>by simpa [mul_assoc] using py y hy)
  refine ⟨ε,A,B,D,E,ra,?_,rb,?_⟩
  · intro y hy
    have e:=pa y hy
    rw [one_mul] at e
    unfold Pyy
    linear_combination e
  · intro y hy
    have e:=pb y hy
    linear_combination e

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
