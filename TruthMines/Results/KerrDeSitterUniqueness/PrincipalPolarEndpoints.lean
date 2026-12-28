module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterQuarticParameters
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Opposite polar endpoints and their true orientation -/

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

theorem polar_endpoint_orientation (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    Q.polarCoordinate S P Real.pi= -Q.polarCoordinate S P 0 ∧
      0<P.J*Q.polarCoordinate S P 0:=by
  obtain ⟨e⟩:=Q.endpoint_phase S P hD (x:=0) (Or.inl rfl)
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have zπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  have hn:=e.north
  have hs:=e.south
  rw [Q.real_separated_on_boundary S P ht hp (0,0) ⟨z0,z0⟩] at hn
  rw [Q.real_separated_on_boundary S P ht hp (0,Real.pi) ⟨z0,zπ⟩] at hs
  have nr:=congrArg Complex.re hn
  have sr:=congrArg Complex.re hs
  have ni:=congrArg Complex.im hn
  have si:=congrArg Complex.im hs
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero] at nr sr ni si
  have t0:e.t≠0:=by
    rw [e.t_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hJ) (pow_ne_zero 2 e.kpos.ne'))
      (pow_ne_zero 2 (horizon_areaCoord_pos S 0).ne')
  have pd:Q.polarCoordinate S P 0-Q.polarCoordinate S P Real.pi≠0:=by
    intro w
    have eq:=sub_eq_zero.mp w
    rw [eq] at ni
    exact t0 (by linarith)
  have zi:e.ζ.im=0:=by
    have eq:e.ζ.im*(Q.polarCoordinate S P 0-Q.polarCoordinate S P Real.pi)=0:=by
      linear_combination sr-nr
    exact (mul_eq_zero.mp eq).resolve_right pd
  have zr:e.ζ.re=1:=by
    have c:=congrArg Complex.re e.ζcube
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im,Complex.one_re,zi,
      zero_mul,mul_zero,zero_add,sub_zero] at c
    have z:(e.ζ.re-1)*(e.ζ.re^2+e.ζ.re+1)=0:=by linear_combination c
    rcases mul_eq_zero.mp z with h|h
    · linarith
    · nlinarith [sq_nonneg (e.ζ.re+1/2)]
  rw [zr,zi] at ni si
  simp only [one_mul,zero_mul,zero_add] at ni si
  refine ⟨by linarith,?_⟩
  rw [show Q.polarCoordinate S P 0=e.t by linarith,e.t_eq]
  rw [←mul_div_assoc]
  apply div_pos _ (sq_pos_of_ne_zero (horizon_areaCoord_pos S 0).ne')
  have j:P.J^2>0:=sq_pos_of_ne_zero hJ
  have k:e.k^2>0:=sq_pos_of_ne_zero e.kpos.ne'
  nlinarith [mul_pos j k]

theorem radial_strict_order (hT:Q.cT.re≠0):
    StrictMonoOn (Q.radialCoordinate S P) (Icc 0 Real.pi) ∨
      StrictAntiOn (Q.radialCoordinate S P) (Icc 0 Real.pi):=by
  rcases lt_or_gt_of_ne hT with h|h
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) (Q.radial_smooth S P).continuous.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(Q.radial_derivative S P x).deriv]
    have u:0<S.U (x,0):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (uProfile_pos S _)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg S.μ_pos h) (Real.exp_pos _)) u
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (Q.radial_smooth S P).continuous.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(Q.radial_derivative S P x).deriv]
    have u:0<S.U (x,0):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (uProfile_pos S _)
    exact mul_pos (mul_pos (mul_pos S.μ_pos h) (Real.exp_pos _)) u

theorem polar_strict_order (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    StrictMonoOn (Q.polarCoordinate S P) (Icc 0 Real.pi) ∨
      StrictAntiOn (Q.polarCoordinate S P) (Icc 0 Real.pi):=by
  let c:= -(Q.cP.re+S.drag (0,0)*Q.cT.re)
  have c0:c≠0:=by
    intro z
    have eq:=Q.Py_formula S P (Real.pi/2)
    change Q.Py S P (Real.pi/2)=c*horizonDensity S 0 (Real.pi/2) at eq
    rw [z,zero_mul] at eq
    exact Q.Py_ne S P hD hJ ht hp ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩ eq
  have den(y:ℝ)(hy:y∈Ioo 0 Real.pi):0<horizonDensity S 0 y:=
    mul_pos (Real.exp_pos _) (mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _))
  rcases lt_or_gt_of_ne c0 with h|h
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) (Q.polar_smooth S P).continuous.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    change Q.Py S P y<0
    rw [Q.Py_formula S P]
    exact mul_neg_of_neg_of_pos h (den y hy)
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (Q.polar_smooth S P).continuous.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    change 0<Q.Py S P y
    rw [Q.Py_formula S P]
    exact mul_pos h (den y hy)

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
