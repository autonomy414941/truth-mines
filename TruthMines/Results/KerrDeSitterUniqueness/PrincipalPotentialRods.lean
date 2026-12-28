module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalPotentialBoundary
public import TruthMines.Results.KerrDeSitterUniqueness.TypeDModulus
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonDragging
import Mathlib.Tactic

/-! # Nonvanishing and linearity of the actual principal potential on the rods -/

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

theorem boundaryPhi_norm (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam):
    ∃k:ℝ,0<k∧∀p∈closedOrbitRect2,k*Complex.normSq (Q.boundaryPhi S P p)^3=Real.exp (6*S.a p):=by
  obtain ⟨k,hk,mod⟩:=typeD_weyl_modulus S P hD
  refine ⟨k,hk,?_⟩
  have C: Continuous (fun p=>k*Complex.normSq (Q.boundaryPhi S P p)^3):=
    continuous_const.mul ((Complex.continuous_normSq.comp (Q.boundaryPhi_cont S P)).pow 3)
  have Ce:Continuous (fun p=>Real.exp (6*S.a p)):=
    Real.continuous_exp.comp (continuous_const.mul S.a_smooth.continuous)
  have eq:EqOn (fun p=>k*Complex.normSq (Q.boundaryPhi S P p)^3)
      (fun p=>Real.exp (6*S.a p)) Exterior:=by
    intro p hp
    have c:=congrArg Complex.normSq (Q.cube p hp)
    simp only [pow_succ,pow_zero,one_mul,Complex.normSq_mul,Complex.normSq_one] at c
    have m:=mod p hp
    change Real.exp (6*S.a p)*Complex.normSq (E S P p)=k at m
    change k*Complex.normSq (Q.boundaryPhi S P p)^3=Real.exp (6*S.a p)
    rw [Q.boundaryPhi_eq S P hp,←m]
    linear_combination Real.exp (6*S.a p)*c
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact eq.of_subset_closure C.continuousOn Ce.continuousOn
    (show Exterior⊆closedOrbitRect2 from cl ▸ subset_closure) (cl ▸ subset_rfl)

theorem boundaryPhi_ne (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    {p:OrbitPlane}(hp:p∈closedOrbitRect2):Q.boundaryPhi S P p≠0:=by
  obtain ⟨k,hk,c⟩:=Q.boundaryPhi_norm S P hD
  intro z
  have e:=c p hp
  rw [z,Complex.normSq_zero] at e
  simp only [zero_pow (by decide : 3≠0),mul_zero] at e
  exact (Real.exp_pos _).ne' e.symm

theorem horizon_shift_constant {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Icc 0 Real.pi):
    S.drag (x,y)=S.drag (x,0):=
  constant_of_has_deriv_right_zero (f:=fun t=>S.drag (x,t))
    ((S.drag_smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (fun t ht=>(horizon_drag_derivative_zero S hx (Ico_subset_Icc_self ht) ▸
      sliceY_hasDeriv S.drag_smooth x t).hasDerivWithinAt) y hy

def areaCoord (x y:ℝ):ℝ:=∫t in (0:ℝ)..y,Real.exp (S.a (x,t))*S.V (x,t)

def axisLength (y:ℝ):ℝ:=∫t in (0:ℝ)..Real.pi,S.μ*Real.exp (S.a (t,y))*S.U (t,y)

theorem horizon_line {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Icc 0 Real.pi):
    Q.boundaryPhi S P (x,y)-Q.boundaryPhi S P (x,0)=
      (-Complex.I*(Q.cP+(S.drag (x,0):ℂ)*Q.cT))*(areaCoord S x y:ℂ):=by
  have hxc:x∈Icc 0 Real.pi:=by rcases hx with e|e <;> simp [e,Real.pi_pos.le]
  have h0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  rw [Q.boundaryPhi_y S P h0 hy hxc]
  have e:EqOn (fun t=>Q.Y S P (x,t))
      (fun t=>(-Complex.I*(Q.cP+(S.drag (x,0):ℂ)*Q.cT))*
        ((Real.exp (S.a (x,t))*S.V (x,t):ℝ):ℂ)) (uIcc 0 y):=by
    intro t ht
    rw [uIcc_of_le hy.1] at ht
    have hyt:t∈Icc 0 Real.pi:=⟨ht.1,ht.2.trans hy.2⟩
    have sin:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
    dsimp only
    rw [(Q.horizon_gradient S P (x,t) ⟨hxc,hyt⟩ sin).2]
    unfold cyclic
    rw [horizon_shift_constant S hx hyt,Complex.ofReal_mul]
    ring
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  rfl

theorem axis_line {y:ℝ}(hy:y=0∨y=Real.pi):
    Q.boundaryPhi S P (Real.pi,y)-Q.boundaryPhi S P (0,y)=
      (axisLength S y:ℂ)*Q.cT:=by
  have hyc:y∈Icc 0 Real.pi:=by rcases hy with e|e <;> simp [e,Real.pi_pos.le]
  have h0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have hp:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  rw [Q.boundaryPhi_x S P h0 hp hyc]
  have e:EqOn (fun t=>(S.μ:ℂ)*Q.X S P (t,y))
      (fun t=>((S.μ*Real.exp (S.a (t,y))*S.U (t,y):ℝ):ℂ)*Q.cT) (uIcc 0 Real.pi):=by
    intro t ht
    rw [uIcc_of_le Real.pi_pos.le] at ht
    have sin:Real.sin y=0:=by rcases hy with h|h <;> simp [h]
    dsimp only
    rw [(Q.axis_gradient S P (t,y) ⟨ht,hyc⟩ sin).1]
    push_cast
    ring
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal]
  rfl

theorem axisLength_positive (y:ℝ):0<axisLength S y:=by
  unfold axisLength
  apply intervalIntegral.integral_pos Real.pi_pos
  · exact (continuous_const.mul
      (Real.continuous_exp.comp (S.a_smooth.continuous.comp (continuous_id.prodMk continuous_const))) |>.mul
      ((U_smooth S).continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
  · intro t ht
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    exact mul_nonneg (mul_pos S.μ_pos (Real.exp_pos _)).le
      (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2) (uProfile_pos S _).le)
  · refine ⟨Real.pi/2,⟨(half_pos Real.pi_pos).le,(half_lt_self Real.pi_pos).le⟩,?_⟩
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    exact mul_pos (mul_pos S.μ_pos (Real.exp_pos _))
      (mul_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)) (uProfile_pos S _))

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
