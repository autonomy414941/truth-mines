module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonMomentEvaluation
import Mathlib.Tactic

/-! # Exact real and imaginary endpoint normalizations

The two integral identities fix the cube of the endpoint product
as a positive real number. Multiplication of the potential by one
cube root of unity makes the endpoints complex conjugates, with
the signed half-difference determined by the actual Komar J. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem horizon_areaCoord_pos (x:ℝ):0<areaCoord S x Real.pi:=by
  have ha:=horizonArea_pos S x
  have e:(∫ y in (0:ℝ)..Real.pi,S.V (x,y)*Real.exp (S.a (x,y)))=areaCoord S x Real.pi:=by
    unfold areaCoord
    apply intervalIntegral.integral_congr
    intro y _
    exact mul_comm _ _
  rw [e] at ha
  by_contra! hh
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*Real.pi) hh)) ha

structure EndpointPhase (x:ℝ) where
  ζ : ℂ
  k : ℝ
  s : ℝ
  t : ℝ
  ζcube : ζ^3=1
  kpos : 0<k
  north : ζ*Q.boundaryPhi S P (x,0)=(s:ℂ)+Complex.I*(t:ℂ)
  south : ζ*Q.boundaryPhi S P (x,Real.pi)=(s:ℂ)-Complex.I*(t:ℂ)
  s_eq : s=(1/areaCoord S x Real.pi-S.Λ/6)*k^2
  t_eq : t=4*P.J*k^2/(areaCoord S x Real.pi)^2

theorem endpoint_phase (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    {x:ℝ}(hx:x=0∨x=Real.pi):Nonempty (EndpointPhase S P Q x):=by
  let a:=Q.boundaryPhi S P (x,0)
  let b:=Q.boundaryPhi S P (x,Real.pi)
  let L:=areaCoord S x Real.pi
  let p:=a*b
  let f:=2*(1/L-S.Λ/6)
  let d:=8*P.J/L^2
  have L0:0<L:=horizon_areaCoord_pos S x
  have xC:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have a0:a≠0:=Q.boundaryPhi_ne S P hD ⟨xC,⟨le_rfl,Real.pi_pos.le⟩⟩
  have b0:b≠0:=Q.boundaryPhi_ne S P hD ⟨xC,⟨Real.pi_pos.le,le_rfl⟩⟩
  have p0:p≠0:=mul_ne_zero a0 b0
  have Lc:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr L0.ne'
  obtain ⟨hS,hD'⟩:=Q.horizon_moment_evaluation S P hD hx
  have hs:a+b=(f:ℂ)*p^2:=by
    change (L:ℂ)*(a+b)/(2*p^2)=(1-S.Λ*L/6:ℝ) at hS
    have hh:=hS
    unfold f
    push_cast at hh ⊢
    field_simp [p0,Lc] at hh ⊢
    linear_combination hh
  have hd:a-b=Complex.I*(d:ℂ)*p^2:=by
    change (L:ℂ)^2*(a-b)/(4*p^2)=Complex.I*(2*P.J:ℝ) at hD'
    unfold d
    push_cast at hD' ⊢
    field_simp [p0,Lc] at hD' ⊢
    linear_combination hD'
  have e:((f^2+d^2:ℝ):ℂ)*p^3=4:=by
    push_cast
    apply mul_left_cancel₀ p0
    have h0:((f:ℂ)*p^2)^2-(Complex.I*(d:ℂ)*p^2)^2=4*p:=by
      rw [←hs,←hd]
      unfold p
      ring
    simp only [mul_pow,Complex.I_sq] at h0
    linear_combination h0
  have fd0:0<f^2+d^2:=by
    have pos:0≤f^2+d^2:=by positivity
    by_contra! h
    have eq:f^2+d^2=0:=le_antisymm h pos
    rw [eq,Complex.ofReal_zero,zero_mul] at e
    norm_num at e
  let R:=4/(f^2+d^2)
  have R0:0<R:=div_pos (by norm_num) fd0
  have cube:p^3=(R:ℂ):=by
    unfold R
    push_cast
    have den:(f:ℂ)^2+(d:ℂ)^2≠0:=by exact_mod_cast fd0.ne'
    apply (eq_div_iff den).2
    rw [mul_comm]
    push_cast at e
    exact e
  let k:=‖p‖
  have kp:0<k:=norm_pos_iff.mpr p0
  have kc:(k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr kp.ne'
  have kcube:k^3=R:=by
    have h:=congrArg norm cube
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R0] at h
    exact h
  have pc:p^3=(k:ℂ)^3:=by rw [←Complex.ofReal_pow,kcube,cube]
  let ζ:=p/(k:ℂ)
  have zcube:ζ^3=1:=by
    unfold ζ
    rw [div_pow,pc,div_self (pow_ne_zero _ kc)]
  have zprod:ζ*p^2=(k:ℂ)^2:=by
    unfold ζ
    field_simp [kc]
    exact pc
  let s:ℝ:=f*k^2/2
  let t:ℝ:=d*k^2/2
  have hS0:ζ*(a+b)=2*(s:ℂ):=by
    rw [hs]
    unfold s
    push_cast
    linear_combination (f:ℂ)*zprod
  have hD0:ζ*(a-b)=2*Complex.I*(t:ℂ):=by
    rw [hd]
    unfold t
    push_cast
    linear_combination (Complex.I*(d:ℂ))*zprod
  refine ⟨⟨ζ,k,s,t,zcube,kp,?_,?_,?_,?_⟩⟩
  · change ζ*a=(s:ℂ)+Complex.I*(t:ℂ)
    linear_combination (hS0+hD0)/2
  · change ζ*b=(s:ℂ)-Complex.I*(t:ℂ)
    linear_combination (hS0-hD0)/2
  · unfold s f
    change  _=(1/L-S.Λ/6)*k^2
    ring
  · unfold t d
    change _=4*P.J*k^2/L^2
    ring

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
