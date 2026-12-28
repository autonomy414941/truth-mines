module

public import TruthMines.Results.KerrDeSitterUniqueness.SeparatedDensityProduct
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonEquations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Exact separated quartic differential equations

Use the genuine scalar Einstein sum on the actual cyclic-orbit
density, together with its proven product law. No model quartic
or radial coordinate inverse is assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

private theorem product_dx {f g:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)
    (p:OrbitPlane):dxConformal (fun q=>f q.1*g q.2) p=deriv f p.1*g p.2:=by
  have h:=orbD_mul (hf.comp contDiff_fst) (hg.comp contDiff_snd) p 0
  change dxConformal (fun q=>f q.1*g q.2) p=
    dxConformal (fun q=>f q.1) p*g p.2+f p.1*dxConformal (fun q=>g q.2) p at h
  rwa [(derivatives_first (hf.differentiable (by simp) p.1)).1,
    (derivatives_second (hg.differentiable (by simp) p.2)).1,mul_zero,add_zero] at h

private theorem product_dy {f g:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)
    (p:OrbitPlane):dyConformal (fun q=>f q.1*g q.2) p=f p.1*deriv g p.2:=by
  have h:=orbD_mul (hf.comp contDiff_fst) (hg.comp contDiff_snd) p 1
  change dyConformal (fun q=>f q.1*g q.2) p=
    dyConformal (fun q=>f q.1) p*g p.2+f p.1*dyConformal (fun q=>g q.2) p at h
  rwa [(derivatives_first (hf.differentiable (by simp) p.1)).2,
    (derivatives_second (hg.differentiable (by simp) p.2)).2,zero_mul,zero_add] at h

private theorem product_lap (μ:ℝ){f g:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)
    (p:OrbitPlane):conformalLaplacian μ (fun q=>f q.1*g q.2) p=
      μ⁻¹^2*deriv (deriv f) p.1*g p.2+f p.1*deriv (deriv g) p.2:=by
  have e:dxConformal (fun q=>f q.1*g q.2)=fun q=>deriv f q.1*g q.2:=funext (product_dx hf hg)
  have e':dyConformal (fun q=>f q.1*g q.2)=fun q=>f q.1*deriv g q.2:=funext (product_dy hf hg)
  unfold conformalLaplacian
  rw [e,e',product_dx (contDiff_infty_iff_deriv.mp hf).2 hg,
    product_dy hf (contDiff_infty_iff_deriv.mp hg).2]
  ring

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem separated_scalar_sum (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    {C:ℝ}(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=
      C*((Q.radialCoordinate S P p.1)^2+(Q.polarCoordinate S P p.2)^2)):
    ∃ε:ℝ,
      (∀x∈Ioo 0 Real.pi,S.μ⁻¹^2*deriv (deriv (Q.Rx S P)) x/Q.Rx S P x+
        2*S.Λ*C*(Q.radialCoordinate S P x)^2=ε) ∧
      (∀y∈Ioo 0 Real.pi,deriv (deriv (Q.Py S P)) y/Q.Py S P y+
        2*S.Λ*C*(Q.polarCoordinate S P y)^2= -ε):=by
  obtain ⟨k,k0,prod⟩:=Q.separated_area_product S P hD ht hp hJ hT
  obtain ⟨T⟩:=globalTwist_exists S
  let r:=Q.Rx S P
  let s:=Q.Py S P
  let f:=fun x=>k*r x
  have fs:ContDiff ℝ ∞ f:=contDiff_const.mul (Q.Rx_smooth S P)
  have ss:ContDiff ℝ ∞ s:=Q.Py_smooth S P
  have fder:deriv f=fun x=>k*deriv r x:=by
    funext x
    exact (((Q.Rx_smooth S P).differentiable (by simp) x).hasDerivAt.const_mul k).deriv
  have fder2(x:ℝ):deriv (deriv f) x=k*deriv (deriv r) x:=by
    rw [fder]
    exact ((((contDiff_infty_iff_deriv.mp (Q.Rx_smooth S P)).2).differentiable (by simp) x).hasDerivAt.const_mul k).deriv
  have lapEq(p:OrbitPlane)(hq:p∈Exterior):
      conformalLaplacian S.μ (fun q=>S.U q*S.V q) p=
        conformalLaplacian S.μ (fun q=>f q.1*s q.2) p:=by
    let F:=fun q=>S.U q*S.V q
    let G:=fun q:OrbitPlane=>f q.1*s q.2
    have eq:∀q∈Exterior,F q=G q:=fun q hq=>prod q ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
    have hd(q:OrbitPlane)(hq:q∈Exterior):F=ᶠ[𝓝 q] G:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq] with z hz using eq z hz
    have ex:dxConformal F=ᶠ[𝓝 p] dxConformal G:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq] with q hq
      exact directional_congr (directions 0) (hd q hq)
    have ey:dyConformal F=ᶠ[𝓝 p] dyConformal G:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq] with q hq
      exact directional_congr (directions 1) (hd q hq)
    change conformalLaplacian S.μ F p=conformalLaplacian S.μ G p
    unfold conformalLaplacian
    unfold dxConformal dyConformal
    rw [directional_congr (directions 0) ex,directional_congr (directions 1) ey]
  let X:=fun x=>S.μ⁻¹^2*deriv (deriv r) x/r x+2*S.Λ*C*(Q.radialCoordinate S P x)^2
  let Y:=fun y=>deriv (deriv s) y/s y+2*S.Λ*C*(Q.polarCoordinate S P y)^2
  have hxy(x y:ℝ)(hx:x∈Ioo 0 Real.pi)(hy:y∈Ioo 0 Real.pi):X x+Y y=0:=by
    have pp:(x,y)∈Exterior:=⟨hx,hy⟩
    have pc:(x,y)∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hx,Ioo_subset_Icc_self hy⟩
    have eq:=conformal_areaEigen_of_eqV_eqU S.μ S.Λ (Y:=T.Y) (a:=S.a)
      (((U_smooth S).of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 S.U (x,y))
      (((V_smooth S).of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 S.V (x,y))
      (U_pos S pp).ne' (V_pos S pp).ne'
    rw [scalar_V S T pp,scalar_U S T pp,mul_zero,mul_zero,zero_add,lapEq (x,y) pp,
      product_lap S.μ fs ss,he (x,y) pc] at eq
    rw [prod (x,y) pc] at eq
    have r0:r x≠0:=Q.Rx_ne S P hT hx
    have s0:s y≠0:=Q.Py_ne S P hD hJ ht hp hy
    dsimp only at eq
    rw [fder2 x] at eq
    change 0=S.μ⁻¹^2*(k*deriv (deriv r) x)*s y+f x*deriv (deriv s) y+
      2*S.Λ*(C*((Q.radialCoordinate S P x)^2+(Q.polarCoordinate S P y)^2))*
        (k*r x*s y) at eq
    unfold f at eq
    unfold X Y
    apply mul_left_cancel₀ (mul_ne_zero k0 (mul_ne_zero r0 s0))
    calc
      _ = S.μ⁻¹^2*(k*deriv (deriv r) x)*s y+(k*r x)*deriv (deriv s) y+
        2*S.Λ*(C*((Q.radialCoordinate S P x)^2+(Q.polarCoordinate S P y)^2))*(k*r x*s y):=by
        field_simp [r0,s0]
        ring
      _=k*(r x*s y)*0:=by rw [←eq,mul_zero]
  let p0:=Real.pi/2
  have p0m:p0∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  refine ⟨-Y p0,?_ ,?_⟩
  · intro x hx
    change X x= -Y p0
    linarith [hxy x p0 hx p0m]
  · intro y hy
    change Y y= - -Y p0
    linarith [hxy p0 p0 p0m p0m,hxy p0 y p0m hy]

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
