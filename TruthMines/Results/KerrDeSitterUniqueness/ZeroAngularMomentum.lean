module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsSlowRotationRigidity
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeTwistRange
import Mathlib.Tactic

/-! # Zero angular momentum gives an actual static representative

The weighted twist maximum principle uses the full reflected
regularity at both horizons. No constancy of the shift is assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

theorem zero_spin_derivatives (S:Space)(P:ReducedConformalRouthianPackage S)(hJ:P.J=0):
    ∀p∈Exterior,
      dxConformal P.Y p=0∧dyConformal P.Y p=0∧
      dxConformal S.drag p=0∧dyConformal S.drag p=0:=by
  obtain ⟨T⟩:=globalTwist_exists S
  let x:=Real.pi/2
  have hx:x∈Ioo (0:ℝ) Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have eqT:T.J=0:=(T.komar x hx).symm.trans ((P.komar_const x hx).trans hJ)
  have B:=native_twist_range (comparisonFields_solve S T) S.u₀_smooth S.v₀_smooth T.smooth.neg
    (fun _=>rfl) (fun _=>rfl) (fun p hp=>(S.quotient_pos p hp).1)
    (fun p hp=>(S.quotient_pos p hp).2) (fun x _=>comparisonFields_axis S T x)
  have Ty:∀p∈Exterior,T.Y p=0:=by
    intro p hp
    have b:=B p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    change |-T.Y p|≤4*|-T.J| at b
    rw [eqT,neg_zero,abs_zero,mul_zero,abs_neg] at b
    exact abs_eq_zero.mp (le_antisymm b (abs_nonneg _))
  intro p hp
  have e:T.Y=ᶠ[𝓝 p] fun _=>0:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using Ty q hq
  have xx:dxConformal T.Y p=0:=by
    unfold dxConformal
    rw [directional_congr _ e,directional_const]
  have yy:dyConformal T.Y p=0:=by
    unfold dyConformal
    rw [directional_congr _ e,directional_const]
  have rates:=same_twist_rates S T P p hp
  have X:dxConformal P.Y p=0:=rates.1.trans xx
  have Y:dyConformal P.Y p=0:=rates.2.trans yy
  have ex:=P.twist_dx p hp
  have ey:=P.twist_dy p hp
  rw [X,mul_zero] at ex
  rw [Y] at ey
  have Wy:((S.V p)^3/S.U p)≠0:=div_ne_zero (pow_ne_zero _ (V_pos S hp).ne') (U_pos S hp).ne'
  have Wx:-(S.μ⁻¹*(S.V p)^3/S.U p)≠0:=neg_ne_zero.mpr
    (div_ne_zero (mul_ne_zero (inv_ne_zero S.μ_pos.ne') (pow_ne_zero _ (V_pos S hp).ne')) (U_pos S hp).ne')
  exact ⟨X,Y,(mul_eq_zero.mp ey.symm).resolve_left Wx,(mul_eq_zero.mp ex.symm).resolve_left Wy⟩

theorem zero_spin_unboosted_package (S:Space)(P:ReducedConformalRouthianPackage S)(hJ:P.J=0):
    ∃Q:ReducedConformalRouthianPackage S,Q.J=P.J∧Q.Y=P.Y∧Q.lam=(fun _=>0)∧
      SatisfiesPetrovTypeDOnExterior S Q.Y Q.lam:=by
  have d:=zero_spin_derivatives S P hJ
  have smooth:SmoothTwoHorizonConformalEinstein S.μ S.Λ S.U S.V S.a P.Y (fun _=>0):=by
    rcases P.smooth_conformal with ⟨hm,hΛ,Ω,u,v,l,jx,jy,O,sub,u3,v3,a3,l3,jx1,jy1,Y3,
      up,vp,Uf,Vf,lf,dxY,dyY,xa,ya,xv,yu,hV,hU,hY,hA,hRS,hRI,hCoul,strut⟩
    refine ⟨hm,hΛ,Ω,u,v,(fun _=>0),jx,jy,O,sub,u3,v3,a3,contDiffOn_const,jx1,jy1,Y3,
      up,vp,Uf,Vf,(fun _ _=>by simp),dxY,dyY,xa,ya,xv,yu,hV,hU,hY,hA,hRS,hRI,?_,strut⟩
    intro p hp
    have x0:dxConformal (fun _=>0)=fun _=>0:=funext (fun _=>directional_const 0)
    have y0:dyConformal (fun _=>0)=fun _=>0:=funext (fun _=>directional_const 0)
    unfold coulombGaugeEq conformalLaplacian
    rw [x0,y0,x0,y0,(d p hp).1,(d p hp).2.1]
    ring
  let Q:ReducedConformalRouthianPackage S:={P with lam:=fun _=>0,smooth_conformal:=smooth}
  refine ⟨Q,rfl,rfl,rfl,slow_rotation_petrovTypeD S Q ?_⟩
  change |P.J|≤slowRotationThresholdJ0 S.Λ S.horizonAreaLeft S.horizonAreaRight
  rw [hJ,abs_zero]
  unfold slowRotationThresholdJ0
  have := S.Λ_pos
  positivity

end TruthMines.Results.KerrDeSitterUniqueness
