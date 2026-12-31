module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentSeparatedLapse
import Mathlib.Tactic

/-! # The exact separated scalar Einstein equation on the confluent branch -/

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
variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem confluent_area_product (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):
    S.U p*S.V p=(-1/Q.cP.re)*confluentLapse S p.1*Q.Py S P p.2:=by
  rw [Q.confluent_lapse_separated S P hD ht hp hJ hT p h,
    (Q.confluent_boost_and_polar S P hD ht hp hJ hT p h).2]
  field_simp [Q.confluent_cyclic_ne S P hD ht hp hJ hT]

theorem confluent_scalar_separation (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    {C:ℝ}(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p):
    ∃ell ε:ℝ,ell+ε+2*S.Λ*C*(Q.radialCoordinate S P 0)^2=0 ∧
      (∀x∈Ioo 0 Real.pi,deriv (deriv (confluentLapse S)) x=S.μ^2*ell*confluentLapse S x) ∧
      (∀y∈Ioo 0 Real.pi,deriv (deriv (Q.Py S P)) y/Q.Py S P y+
        2*S.Λ*C*(Q.polarCoordinate S P y)^2=ε):=by
  let r:=confluentLapse S
  let s:=Q.Py S P
  let k:ℝ:= -1/Q.cP.re
  let f:=fun x=>k*r x
  have k0:k≠0:=div_ne_zero (by norm_num) (Q.confluent_cyclic_ne S P hD ht hp hJ hT)
  have rs:ContDiff ℝ ∞ r:=confluentLapse_smooth S
  have fs:ContDiff ℝ ∞ f:=contDiff_const.mul rs
  have ss:ContDiff ℝ ∞ s:=Q.Py_smooth S P
  have f1:deriv f=fun x=>k*deriv r x:=funext fun x=>((rs.differentiable (by simp) x).hasDerivAt.const_mul k).deriv
  have f2(x:ℝ):deriv (deriv f) x=k*deriv (deriv r) x:=by
    rw [f1]
    exact ((((contDiff_infty_iff_deriv.mp rs).2).differentiable (by simp) x).hasDerivAt.const_mul k).deriv
  have lapEq(p:OrbitPlane)(h:p∈Exterior):
      conformalLaplacian S.μ (fun q=>S.U q*S.V q) p=
        conformalLaplacian S.μ (fun q=>f q.1*s q.2) p:=by
    let F:=fun q=>S.U q*S.V q
    let G:=fun q:OrbitPlane=>f q.1*s q.2
    have hd(q:OrbitPlane)(hq:q∈Exterior):F=ᶠ[𝓝 q] G:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq] with z hz using
        Q.confluent_area_product S P hD ht hp hJ hT z hz
    have ex:dxConformal F=ᶠ[𝓝 p] dxConformal G:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with q hq
      exact directional_congr (directions 0) (hd q hq)
    have ey:dyConformal F=ᶠ[𝓝 p] dyConformal G:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with q hq
      exact directional_congr (directions 1) (hd q hq)
    change conformalLaplacian S.μ F p=conformalLaplacian S.μ G p
    unfold conformalLaplacian dxConformal dyConformal
    rw [directional_congr (directions 0) ex,directional_congr (directions 1) ey]
  obtain ⟨T⟩:=globalTwist_exists S
  let X:=fun x=>S.μ⁻¹^2*deriv (deriv r) x/r x
  let Y:=fun y=>deriv (deriv s) y/s y+2*S.Λ*C*(Q.polarCoordinate S P y)^2
  have hxy(x y:ℝ)(hx:x∈Ioo 0 Real.pi)(hy:y∈Ioo 0 Real.pi):
      X x+Y y+2*S.Λ*C*(Q.radialCoordinate S P 0)^2=0:=by
    have pp:(x,y)∈Exterior:=⟨hx,hy⟩
    have pc:(x,y)∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hx,Ioo_subset_Icc_self hy⟩
    have eq:=conformal_areaEigen_of_eqV_eqU S.μ S.Λ (Y:=T.Y) (a:=S.a)
      (((U_smooth S).of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 S.U (x,y))
      (((V_smooth S).of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 S.V (x,y))
      (U_pos S pp).ne' (V_pos S pp).ne'
    rw [scalar_V S T pp,scalar_U S T pp,mul_zero,mul_zero,zero_add,lapEq (x,y) pp,
      product_lap S.μ fs ss,he (x,y) pc,Q.confluent_area_product S P hD ht hp hJ hT (x,y) pp] at eq
    unfold sigma at eq
    dsimp only at eq
    rw [f2 x,Q.confluent_radius_constant S P hT x] at eq
    have r0:r x≠0:=(confluentLapse_pos S hx).ne'
    have s0:s y≠0:=Q.Py_ne S P hD hJ ht hp hy
    change 0=S.μ⁻¹^2*(k*deriv (deriv r) x)*s y+f x*deriv (deriv s) y+
      2*S.Λ*(C*((Q.radialCoordinate S P 0)^2+(Q.polarCoordinate S P y)^2))*(k*r x*s y) at eq
    unfold f at eq
    unfold X Y
    apply mul_left_cancel₀ (mul_ne_zero k0 (mul_ne_zero r0 s0))
    calc
      _ = S.μ⁻¹^2*(k*deriv (deriv r) x)*s y+(k*r x)*deriv (deriv s) y+
        2*S.Λ*(C*((Q.radialCoordinate S P 0)^2+(Q.polarCoordinate S P y)^2))*(k*r x*s y):=by
        field_simp [r0,s0]
        ring
      _=k*(r x*s y)*0:=by rw [←eq,mul_zero]
  let m:=Real.pi/2
  have hm:m∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  refine ⟨X m,Y m,hxy m m hm hm,?_,?_⟩
  · intro x hx
    have e:X x=X m:=by linarith [hxy x m hx hm,hxy m m hm hm]
    change S.μ⁻¹^2*deriv (deriv r) x/r x=X m at e
    apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 S.μ_pos.ne'))
    have e':S.μ⁻¹^2*deriv (deriv r) x=X m*r x:=(div_eq_iff ((confluentLapse_pos S hx).ne')).mp e
    rw [←inv_pow]
    change S.μ⁻¹^2*deriv (deriv r) x=S.μ⁻¹^2*(S.μ^2*X m*r x)
    rw [e']
    field_simp [S.μ_pos.ne']
  · intro y hy
    change Y y=Y m
    linarith [hxy m y hm hy,hxy m m hm hm]

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
