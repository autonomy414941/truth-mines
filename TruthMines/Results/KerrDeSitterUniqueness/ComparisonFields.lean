module

public import TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
public import TruthMines.Results.KerrDeSitterUniqueness.TwistReflection
import Mathlib.Tactic

/-! # Exact orientation bridge to the adopted Routhian fields

The comparison package chooses the opposite twist convention.
Negating the already constructed genuine primitive and its signed
angular momentum keeps every axis value, scalar equation and actual
shift differential. No auxiliary shift or angular momentum is chosen. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def comparisonFields (S:Space)(T:GlobalTwist S):Routhian.VacuumFields :=
  ⟨S.U,S.V,S.a,fun p=>-T.Y p⟩

theorem comparison_dx_neg (f:OrbitPlane→ℝ)(p:OrbitPlane):
    dxConformal (fun z=>-f z) p= -dxConformal f p:=by
  unfold dxConformal directional
  rw [fderiv_fun_neg]
  rfl

theorem comparison_dy_neg (f:OrbitPlane→ℝ)(p:OrbitPlane):
    dyConformal (fun z=>-f z) p= -dyConformal f p:=by
  unfold dyConformal directional
  rw [fderiv_fun_neg]
  rfl

private theorem dot_neg_neg (μ:ℝ)(f:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot μ (fun z=>-f z) (fun z=>-f z) p=conformalDot μ f f p:=by
  unfold conformalDot
  rw [comparison_dx_neg,comparison_dy_neg]
  ring

private theorem div_neg (μ:ℝ)(w f:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDiv μ w (fun z=>-f z) p= -conformalDiv μ w f p:=by
  unfold conformalDiv
  have E:(fun z=>w z*dxConformal (fun z=>-f z) z)=fun z=>-(w z*dxConformal f z):=by
    funext z;rw [comparison_dx_neg];ring
  have H:(fun z=>w z*dyConformal (fun z=>-f z) z)=fun z=>-(w z*dyConformal f z):=by
    funext z;rw [comparison_dy_neg];ring
  rw [E,H,comparison_dx_neg,comparison_dy_neg]
  ring

theorem comparisonFields_solve (S:Space)(T:GlobalTwist S):
    (comparisonFields S T).Solves S.μ S.Λ Exterior:=by
  refine ⟨(U_smooth S |>.of_le (by simp)).contDiffOn,(V_smooth S |>.of_le (by simp)).contDiffOn,
    (S.a_smooth.of_le (by simp)).contDiffOn,(T.smooth.neg.of_le (by simp)).contDiffOn,
    (fun p hp=>⟨U_pos S hp,V_pos S hp⟩),?_,?_,?_,?_⟩
  · intro p hp
    change conformalEqA S.μ S.U S.V S.a (fun z=>-T.Y z) p=0
    unfold conformalEqA
    rw [dot_neg_neg]
    exact scalar_A S T hp
  · intro p hp
    change conformalEqU S.μ S.Λ S.U S.V S.a (fun z=>-T.Y z) p=0
    unfold conformalEqU
    rw [dot_neg_neg]
    exact scalar_U S T hp
  · intro p hp
    change conformalEqV S.μ S.Λ S.U S.V S.a (fun z=>-T.Y z) p=0
    unfold conformalEqV
    rw [dot_neg_neg]
    exact scalar_V S T hp
  · intro p hp
    change conformalEqY S.μ S.U S.V (fun z=>-T.Y z) p=0
    unfold conformalEqY
    rw [div_neg,show conformalDiv S.μ (fun z=>S.U z/S.V z^3) T.Y p=0 from scalar_Y S T hp,neg_zero]

theorem comparisonFields_shift (S:Space)(T:GlobalTwist S):
    (comparisonFields S T).IsShift S.μ S.drag Exterior:=by
  intro p hp
  have D:HasFDerivAt S.drag (fderiv ℝ S.drag p) p:=
    (S.drag_smooth.differentiable (by simp) p).hasFDerivAt
  have E:fderiv ℝ S.drag p=(comparisonFields S T).dragForm S.μ p:=by
    apply ContinuousLinearMap.ext
    intro u
    have V:u=u.1 • planarBasis 0+u.2 • planarBasis 1:=by
      ext <;> simp [planarBasis]
    nth_rw 1 [V]
    rw [map_add,map_smul,map_smul]
    change u.1*orbD 0 S.drag p+u.2*orbD 1 S.drag p=_
    unfold Routhian.VacuumFields.dragForm comparisonFields
    simp only [ContinuousLinearMap.add_apply,_root_.smul_apply,smul_eq_mul]
    rw [comparison_dx_neg,comparison_dy_neg]
    change _=S.μ*(S.U p/S.V p^3*(-orbD 1 T.Y p))*u.1+
      -S.μ⁻¹*(S.U p/S.V p^3*(-orbD 0 T.Y p))*u.2
    rw [twist_dx_eq S T hp,twist_dy_eq S T hp]
    unfold weight
    field_simp [(U_pos S hp).ne',(V_pos S hp).ne',S.μ_pos.ne']
  rwa [←E]

theorem comparisonFields_axis (S:Space)(T:GlobalTwist S)(x:ℝ):
    (comparisonFields S T).twist (x,0) = -4*(-T.J) ∧
      (comparisonFields S T).twist (x,Real.pi)=4*(-T.J):=by
  change -(T.Y (x,0))= -4*(-T.J) ∧ -(T.Y (x,Real.pi))=4*(-T.J)
  rw [T.axisLeft,T.axisRight]
  constructor <;> ring

theorem comparisonFields_twist_reflected (S:Space)(T:GlobalTwist S)(x y:ℝ):
    (comparisonFields S T).twist (-x,y)=(comparisonFields S T).twist (x,y) ∧
    (comparisonFields S T).twist (2*Real.pi-x,y)=(comparisonFields S T).twist (x,y):=by
  change -T.Y (-x,y)= -T.Y (x,y) ∧ -T.Y (2*Real.pi-x,y)= -T.Y (x,y)
  rw [T.reflectX,T.reflectRight]
  exact ⟨rfl,rfl⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
