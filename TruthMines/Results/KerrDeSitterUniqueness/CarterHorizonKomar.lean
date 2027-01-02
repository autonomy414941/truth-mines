module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterHorizonArea
import Mathlib.Tactic

/-! # The genuine signed Komar invariant of the input exterior -/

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

theorem horizon_real_moment (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0){x:ℝ}(hx:x=0∨x=Real.pi):
    (areaCoord S x Real.pi)^2*Q.polarCoordinate S P 0=
      4*P.J*((Q.radialCoordinate S P x)^2+(Q.polarCoordinate S P 0)^2)^2:=by
  have xc:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have zπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  let r:=Q.radialCoordinate S P x
  let p:=Q.polarCoordinate S P 0
  let d:=r^2+p^2
  let L:=areaCoord S x Real.pi
  have p0:p≠0:=by
    intro z
    have e:0<P.J*p:=(Q.polar_endpoint_orientation S P hD ht hp hJ).2
    rw [z,mul_zero] at e
    exact (lt_irrefl _) e
  have d0:d≠0:=(add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_ne_zero p0)).ne'
  have m:=(Q.horizon_moment_evaluation S P hD hx).2
  rw [Q.real_separated_on_boundary S P ht hp (x,0) ⟨xc,z0⟩,
    Q.real_separated_on_boundary S P ht hp (x,Real.pi) ⟨xc,zπ⟩,
    (Q.polar_endpoint_orientation S P hD ht hp hJ).1] at m
  change (L:ℂ)^2*((r:ℂ)+Complex.I*(p:ℂ)-((r:ℂ)+Complex.I*((-p:ℝ):ℂ)))/
    (4*(((r:ℂ)+Complex.I*(p:ℂ))*((r:ℂ)+Complex.I*((-p:ℝ):ℂ)))^2)=Complex.I*(2*P.J:ℝ) at m
  have prod:((r:ℂ)+Complex.I*(p:ℂ))*((r:ℂ)+Complex.I*((-p:ℝ):ℂ))=(d:ℂ):=by
    unfold d
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [prod] at m
  field_simp [Complex.ofReal_ne_zero.mpr d0] at m
  have e:=congrArg Complex.im m
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im,Complex.neg_re,Complex.neg_im,zero_mul,mul_zero,one_mul,zero_add,add_zero,
    sub_zero,zero_sub] at e
  norm_num at e
  change L^2*p=4*P.J*d^2
  linear_combination e/2

namespace RotatingCarterModel
variable (H:RotatingCarterModel S P Q)

theorem input_komar_scale (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    P.J*(H.xi S P Q)^2=H.α^4*Q.polarCoordinate S P 0:=by
  let L:=areaCoord S 0 Real.pi
  let a:=Q.polarCoordinate S P 0
  let d:=(Q.radialCoordinate S P 0)^2+a^2
  let ξ:=H.xi S P Q
  have m:L^2*a=4*P.J*d^2:=Q.horizon_real_moment S P hD ht hp hJ (x:=0) (Or.inl rfl)
  have b:L*ξ=2*H.α^2*d:=H.horizon_area_length_formula S P Q hD ht hp hJ 0 (Or.inl rfl)
  have e:=congrArg (fun z:ℝ=>z^2) b
  have p0:a≠0:=by
    intro z
    have e:0<P.J*a:=(Q.polar_endpoint_orientation S P hD ht hp hJ).2
    rw [z,mul_zero] at e
    exact (lt_irrefl _) e
  have d0:d≠0:=(add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero p0)).ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 d0)
  change d^2*(P.J*ξ^2)=d^2*(H.α^4*a)
  linear_combination (a*e-ξ^2*m)/4

theorem reconstructed_signed_komar (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    H.model.komarAngularMomentum=Q.radialSign S P*P.J:=by
  unfold SubextremalKerrDeSitterParams.komarAngularMomentum
  rw [H.mass]
  change H.α^3*H.model.a/(H.xi S P Q)^2=_
  rw [H.spin]
  field_simp [(H.xi_pos S P Q).ne']
  linear_combination -(Q.radialSign S P)*(H.input_komar_scale S P Q hD ht hp hJ)

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
