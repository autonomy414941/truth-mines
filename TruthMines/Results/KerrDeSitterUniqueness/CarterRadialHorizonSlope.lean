module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterPositiveRadial
import Mathlib.Tactic

/-! # The true nondegenerate horizon makes the smaller radial zero simple -/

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

theorem radial_endpoint_difference (ht:Q.cT.im=0)(hp:Q.cP.im=0):
    Q.radialCoordinate S P Real.pi-Q.radialCoordinate S P 0=axisLength S 0*Q.cT.re:=by
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have zπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  have e:=Q.axis_line S P (y:=0) (Or.inl rfl)
  rw [Q.real_separated_on_boundary S P ht hp (Real.pi,0) ⟨zπ,z0⟩,
    Q.real_separated_on_boundary S P ht hp (0,0) ⟨z0,z0⟩] at e
  have h:=congrArg Complex.re e
  simpa only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero] using h

theorem radial_horizon_slope (x:ℝ)(hx:x=0∨x=Real.pi):
    Q.Rxx S P x=S.μ⁻¹*Q.cT.re*Real.exp (S.a (x,0))*Real.cos x*S.u₀ (x,0):=by
  have a:=sliceX_hasDeriv S.a_smooth x 0
  have u:=sliceX_hasDeriv S.u₀_smooth x 0
  have D:=(((a.exp).mul ((Real.hasDerivAt_sin x).mul u)).const_mul Q.cT.re)
  have e:Q.Rx S P=fun x=>Q.cT.re*(Real.exp (S.a (x,0))*(Real.sin x*S.u₀ (x,0))):=by
    funext t
    rw [Q.Rx_formula S P]
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    ring
  change HasDerivAt (fun t=>Q.cT.re*(Real.exp (S.a (t,0))*(Real.sin t*S.u₀ (t,0)))) _ x at D
  unfold Rxx
  rw [e,D.deriv]
  simp only [Pi.mul_apply]
  have z:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  rw [z]
  ring

theorem lower_radial_root_slope (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hT:Q.cT.re≠0)
    {K C ε:ℝ}
    (ra:∀x∈Icc 0 Real.pi,Q.Rxx S P x=-2*K*(Q.radialCoordinate S P x)^3+
        ε*Q.radialCoordinate S P x-C):
    let b:=min (Q.radialCoordinate S P 0) (Q.radialCoordinate S P Real.pi)
    0< -4*K*b^3+2*ε*b-2*C:=by
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have zπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  have e:=Q.radial_endpoint_difference S P ht hp
  have l:=axisLength_positive S 0
  rcases lt_or_gt_of_ne hT with h|h
  · have z:Q.radialCoordinate S P Real.pi<Q.radialCoordinate S P 0:=
      sub_neg.mp (e.symm ▸ mul_neg_of_pos_of_neg l h)
    dsimp only
    rw [min_eq_right z.le]
    have a:=ra Real.pi zπ
    have d:=Q.radial_horizon_slope S P Real.pi (Or.inr rfl)
    rw [Real.cos_pi] at d
    have p:0<Q.Rxx S P Real.pi:=by
      rw [d]
      have u:0<S.u₀ (Real.pi,0):=uProfile_pos S _
      have c:0<S.μ⁻¹*Q.cT.re*Real.exp (S.a (Real.pi,0))*(-1):=
        mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (inv_pos.mpr S.μ_pos) h)
          (Real.exp_pos _)) (by norm_num)
      exact mul_pos c u
    linarith
  · have z:Q.radialCoordinate S P 0<Q.radialCoordinate S P Real.pi:=
      sub_pos.mp (e.symm ▸ mul_pos l h)
    dsimp only
    rw [min_eq_left z.le]
    have a:=ra 0 z0
    have d:=Q.radial_horizon_slope S P 0 (Or.inl rfl)
    rw [Real.cos_zero,mul_one] at d
    have p:0<Q.Rxx S P 0:=by
      rw [d]
      exact mul_pos (mul_pos (mul_pos (inv_pos.mpr S.μ_pos) h) (Real.exp_pos _)) (uProfile_pos S _)
    linarith

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
