module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonScalarLimit
public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalPotentialRods
public import TruthMines.Results.KerrDeSitterUniqueness.ConeCoordinates
import Mathlib.Tactic

/-! # Weyl limits at the open horizon rods

These equations use the actual globally normalized twist and
the exact nonzero principal potential. The normal derivatives in
the regularized Einstein equations cancel, leaving only tangential
horizon derivatives. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

theorem dot_cont {f g:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g):
    Continuous (dot S.μ f g):=
  ((continuous_const.mul (orbD_smooth hf 0).continuous).mul (orbD_smooth hg 0).continuous).add
    ((orbD_smooth hf 1).continuous.mul (orbD_smooth hg 1).continuous)

private theorem lap_cont {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f):
    Continuous (lap S.μ f):=
  (continuous_const.mul (orbD_smooth (orbD_smooth hf 0) 0).continuous).add
    (orbD_smooth (orbD_smooth hf 1) 1).continuous

private theorem extend_zero {f:OrbitPlane→ℝ}(hf:Continuous f)(h:∀p∈Exterior,f p=0):
    ∀p∈closedOrbitRect2,f p=0:=by
  have eq:EqOn f (fun _=>0) Exterior:=h
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact eq.of_subset_closure hf.continuousOn continuous_const.continuousOn
    (show Exterior⊆closedOrbitRect2 from cl ▸ subset_closure) (cl ▸ subset_rfl)

theorem scalar_V_horizon (T:GlobalTwist S){x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi):
    let p:OrbitPlane:=(x,y)
    2*S.V p^3*(2*S.μ⁻¹^2*orbDD 0 0 S.V p+orbDD 1 1 S.V p+
      orbD 1 S.a p*orbD 1 S.V p+S.Λ*Real.exp (2*S.a p)*S.V p)+(orbD 1 T.Y p)^2=0:=by
  obtain ⟨BV⟩:=axial_sine_derivative S
  obtain ⟨BY⟩:=twist_sine_derivative S T
  let f:=fun p=>2*S.V p^3*(lap S.μ S.V p+lapseCross S BV p+
      S.Λ*Real.exp (2*S.a p)*S.V p)+dot S.μ T.Y T.Y p
  have C:Continuous f:=
    ((continuous_const.mul ((V_smooth S).continuous.pow 3)).mul
      (((lap_cont S (V_smooth S)).add (lapseCross_smooth S BV (V_smooth S)).continuous).add
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul S.a_smooth.continuous))).mul
          (V_smooth S).continuous))).add (dot_cont S T.smooth T.smooth)
  have eq:∀p∈Exterior,f p=0:=by
    intro p hp
    have h:=scalar_V S T hp
    have D (f g:OrbitPlane→ℝ):conformalDot S.μ f g p=dot S.μ f g p:=by
      change S.μ⁻¹^2*(orbD 0 f p*orbD 0 g p)+orbD 1 f p*orbD 1 g p=_
      unfold dot
      ring
    unfold conformalEqV at h
    rw [D,D] at h
    change lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+dot S.μ T.Y T.Y p/(2*S.V p^3)+
      S.Λ*Real.exp (2*S.a p)*S.V p=0 at h
    dsimp only [f]
    rw [lapseCross_interior S BV p hp]
    have v0: S.V p≠0:=(V_pos S hp).ne'
    calc _=(2*S.V p^3)*(lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+dot S.μ T.Y T.Y p/(2*S.V p^3)+
      S.Λ*Real.exp (2*S.a p)*S.V p):=by field_simp [v0];ring
      _=0:=by rw [h,mul_zero]
  have hxc:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have h:=extend_zero C eq (x,y) ⟨hxc,Ioo_subset_Icc_self hy⟩
  have sx:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  dsimp only [f] at h
  rw [lapseCross_horizon S BV hx hy] at h
  unfold lap dot at h
  rw [BY.factor _] at h
  dsimp only at h
  rw [sx] at h
  linear_combination h

theorem scalar_Y_horizon (T:GlobalTwist S){x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi):
    let p:OrbitPlane:=(x,y)
    S.V p*(2*S.μ⁻¹^2*orbDD 0 0 T.Y p+orbDD 1 1 T.Y p+orbD 1 S.a p*orbD 1 T.Y p)-
      3*orbD 1 S.V p*orbD 1 T.Y p=0:=by
  obtain ⟨BV⟩:=axial_sine_derivative S
  obtain ⟨BY⟩:=twist_sine_derivative S T
  let f:=fun p=>S.V p*(lap S.μ T.Y p+lapseCross S BY p)-3*dot S.μ S.V T.Y p
  have C:Continuous f:=((V_smooth S).continuous.mul
    ((lap_cont S T.smooth).add (lapseCross_smooth S BY T.smooth).continuous)).sub
    (continuous_const.mul (dot_cont S (V_smooth S) T.smooth))
  have eq:∀p∈Exterior,f p=0:=by
    intro p hp
    have h:=twist_equation_expanded S T p hp
    dsimp only [f]
    rw [lapseCross_interior S BY p hp]
    have v0:S.V p≠0:=(V_pos S hp).ne'
    calc _=S.V p*(lap S.μ T.Y p+dot S.μ S.U T.Y p/S.U p-3*dot S.μ S.V T.Y p/S.V p):=by field_simp [v0]
      _=0:=by rw [h,mul_zero]
  have hxc:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have h:=extend_zero C eq (x,y) ⟨hxc,Ioo_subset_Icc_self hy⟩
  have sx:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  dsimp only [f] at h
  rw [lapseCross_horizon S BY hx hy] at h
  unfold lap dot at h
  rw [BV.factor _,BY.factor _] at h
  dsimp only at h
  rw [sx] at h
  linear_combination h

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
