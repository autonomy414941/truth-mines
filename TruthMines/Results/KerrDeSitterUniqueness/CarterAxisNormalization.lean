module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterAxisRegularity
import Mathlib.Tactic

/-! # The strut-free axes fix the cyclic normalization -/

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

theorem carter_axis_normalization (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    {K k b:ℝ}(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=K*Q.sigma S P p)
    (pol:∀p∈Exterior,Q.radialAxial S P p=b-K*k*Q.cT.re*(Q.polarCoordinate S P p.2)^2 ∧
      Q.polarAxial S P p=b+K*k*Q.cT.re*(Q.radialCoordinate S P p.1)^2):
    b=K*k*Q.cT.re*(Q.polarCoordinate S P 0)^2 ∧
      K*k*Q.cT.re*Q.Pyy S P 0=K:=by
  let x:=Real.pi/2
  have hx:x∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hxc:=Ioo_subset_Icc_self hx
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  let L:=K*k*Q.cT.re
  let c:=Q.polarSlopeCoefficient S P
  let g:=fun y:ℝ=>(x,y)
  have gc:Continuous g:=continuous_const.prodMk continuous_id
  have gm:MapsTo g (Icc 0 Real.pi) closedOrbitRect2:=fun y hy=>⟨hxc,hy⟩
  obtain ⟨sc,cc⟩:=axis_boost_continuous S P
  have sC:ContinuousOn (fun y=>halfSinh S P (x,y)) (Icc 0 Real.pi):=sc.comp gc.continuousOn gm
  have cC:ContinuousOn (fun y=>halfCosh S P (x,y)) (Icc 0 Real.pi):=cc.comp gc.continuousOn gm
  have ax:Continuous (fun y=>Real.exp (S.a (x,y))):=
    Real.continuous_exp.comp (S.a_smooth.continuous.comp gc)
  have v:Continuous (fun y=>S.V (x,y)):=(V_smooth S).continuous.comp gc
  have rd:ContinuousOn (fun y=>Q.radialAxial S P (x,y)) (Icc 0 Real.pi):=by
    unfold radialAxial
    simpa only [Pi.mul_apply] using ((ax.continuousOn.mul v.continuousOn).mul sC).div_const (Q.Rx S P x)
  have eqr:EqOn (fun y=>Q.radialAxial S P (x,y))
      (fun y=>b-L*(Q.polarCoordinate S P y)^2) (Ioo 0 Real.pi):=
    fun y hy=>(pol (x,y) ⟨hx,hy⟩).1
  have rcc:=eqr.of_subset_closure rd
    (continuous_const.sub (continuous_const.mul ((Q.polar_smooth S P).continuous.pow 2))).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])
  have r0:=rcc z0
  change Q.radialAxial S P (x,0)=b-L*(Q.polarCoordinate S P 0)^2 at r0
  unfold radialAxial at r0
  rw [(axis_boost_values S P x hxc).1,mul_zero,zero_div] at r0
  have be:b=L*(Q.polarCoordinate S P 0)^2:=by linarith
  refine ⟨be,?_⟩
  have c0:c≠0:=Q.polarSlopeCoefficient_ne S P hD ht hp hJ
  let f:=fun y:ℝ=>Real.exp (S.a (x,y))*S.v₀ (x,y)*halfCosh S P (x,y)/
    (c*Real.exp (S.a (0,y))*S.v₀ (0,y))
  have numC:ContinuousOn (fun y=>Real.exp (S.a (x,y))*S.v₀ (x,y)*halfCosh S P (x,y))
      (Icc 0 Real.pi):=(ax.continuousOn.mul (S.v₀_smooth.continuous.comp gc).continuousOn).mul cC
  have denC:Continuous (fun y=>c*Real.exp (S.a (0,y))*S.v₀ (0,y)):=
    (continuous_const.mul (Real.continuous_exp.comp
      (S.a_smooth.continuous.comp (continuous_const.prodMk continuous_id)))).mul
      (S.v₀_smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have den0(y:ℝ)(hy:y∈Icc 0 Real.pi):c*Real.exp (S.a (0,y))*S.v₀ (0,y)≠0:=
    mul_ne_zero (mul_ne_zero c0 (Real.exp_pos _).ne') (S.quotient_pos (0,y) ⟨z0,hy⟩).2.ne'
  have fc:ContinuousOn f (Icc 0 Real.pi):=numC.div denC.continuousOn den0
  have eqp:EqOn f (fun _=>b+L*(Q.radialCoordinate S P x)^2) (Ioo 0 Real.pi):=by
    intro y hy
    have e:Q.polarAxial S P (x,y)=f y:=by
      unfold polarAxial f
      rw [Q.Py_formula S P]
      change Real.exp (S.a (x,y))*S.V (x,y)*halfCosh S P (x,y)/
        (c*horizonDensity S 0 y)=_
      unfold horizonDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
      field_simp [c0,(Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne',
        (S.quotient_pos (0,y) ⟨z0,Ioo_subset_Icc_self hy⟩).2.ne']
    exact e.symm.trans (pol (x,y) ⟨hx,hy⟩).2
  have pcc:=eqp.of_subset_closure fc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo Real.pi_pos.ne])
  have p0:=pcc z0
  change f 0=b+L*(Q.radialCoordinate S P x)^2 at p0
  unfold f at p0
  rw [(axis_boost_values S P x hxc).2,(S.strut_free_axes x hxc).1,(S.strut_free_axes 0 z0).1,mul_one,be] at p0
  have hpow(t:ℝ):Real.exp (S.a (t,0))*Real.exp (S.a (t,0))=Real.exp (2*S.a (t,0)):=by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [hpow x,show c*Real.exp (S.a (0,0))*Real.exp (S.a (0,0))=Q.Pyy S P 0 by
    rw [Q.polar_axis_slope S P,←hpow 0];ring,
    he (x,0) ⟨hxc,z0⟩] at p0
  have pyy0:Q.Pyy S P 0≠0:=by
    rw [Q.polar_axis_slope S P]
    exact mul_ne_zero c0 (Real.exp_pos _).ne'
  have sig0:Q.sigma S P (x,0)≠0:=by
    intro h
    have e:=he (x,0) ⟨hxc,z0⟩
    rw [h,mul_zero] at e
    exact (Real.exp_pos _).ne' e
  apply mul_left_cancel₀ sig0
  have e:K*Q.sigma S P (x,0)=
      (L*(Q.polarCoordinate S P 0)^2+L*(Q.radialCoordinate S P x)^2)*Q.Pyy S P 0:=
    (div_eq_iff pyy0).mp p0
  unfold sigma at e ⊢
  change _=_
  linear_combination -e

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
