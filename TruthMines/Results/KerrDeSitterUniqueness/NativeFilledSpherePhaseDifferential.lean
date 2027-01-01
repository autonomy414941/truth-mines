/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledSpherePolarAtlas
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFilledSpherePolarAtlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic

/-! # Genuine phase differentials on the circle and normal disk

Angular velocity is read from the real tangent of the actual unit
circle in the complex plane. Differentiating the genuine norm and
the identity x = ‖x‖ times its unit direction gives the radial
and angular velocities of the normal Cartesian disk. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex
open scoped ContDiff Manifold Topology InnerProductSpace ComplexConjugate
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local instance : Fact (Module.finrank ℝ ℂ=1+1) := ⟨Complex.finrank_real_complex⟩

/-- Cartesian radial and oriented angular pairings in the actual complex plane. -/
def planeDot (x:ℂ):ℂ→L[ℝ]ℝ:=x.re • Complex.reCLM+x.im • Complex.imCLM
def planeCross (x:ℂ):ℂ→L[ℝ]ℝ:=x.re • Complex.imCLM-x.im • Complex.reCLM

theorem planeDot_apply (x u:ℂ):planeDot x u=x.re*u.re+x.im*u.im:=rfl
theorem planeCross_apply (x u:ℂ):planeCross x u=x.re*u.im-x.im*u.re:=rfl

theorem planeDot_inner (x u:ℂ):planeDot x u=⟪x,u⟫_ℝ:=by
  rw [planeDot_apply,Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem planeCross_conj (x u:ℂ):planeCross x u=(conj x*u).im:=by
  rw [planeCross_apply,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem planeDot_self (x:ℂ):planeDot x x=‖x‖^2:=by
  rw [planeDot_inner,real_inner_self_eq_norm_sq]

@[simp] theorem planeCross_self (x:ℂ):planeCross x x=0:=by rw [planeCross_apply];ring

theorem planeDot_smul_base (r:ℝ)(x u:ℂ):planeDot (r • x) u=r*planeDot x u:=by
  rw [planeDot_inner,planeDot_inner,real_inner_smul_left]

theorem planeCross_smul_base (r:ℝ)(x u:ℂ):planeCross (r • x) u=r*planeCross x u:=by
  simp only [planeCross_apply,Complex.smul_re,Complex.smul_im]
  ring

theorem planeDotCross_squares (x u:ℂ):
    (planeDot x u)^2+(planeCross x u)^2=‖x‖^2*‖u‖^2:=by
  rw [planeDot_apply,planeCross_apply,Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]
  ring

/-- The native differential of the unit circle inclusion. -/
def circleTangent (c:Circle):TangentSpace (𝓡 1) c→L[ℝ]ℂ:=
  mvfderiv (𝓡 1) (fun z:Circle=>(z:ℂ)) c

/-- The genuine oriented angular component of a circle tangent. -/
def circlePhase (c:Circle):TangentSpace (𝓡 1) c→L[ℝ]ℝ:=
  (planeCross (c:ℂ)).comp (circleTangent c)

theorem circleTangent_orthogonal (c:Circle)(u:TangentSpace (𝓡 1) c):
    planeDot (c:ℂ) (circleTangent c u)=0:=by
  have hu:circleTangent c u∈(circleTangent c).range:=⟨u,rfl⟩
  have he:(circleTangent c).range=(ℝ ∙ (c:ℂ))ᗮ:=
    range_mvfderiv_subtypeVal (n:=1) c
  rw [he] at hu
  rw [planeDot_inner]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu

theorem circlePhase_norm (c:Circle)(u:TangentSpace (𝓡 1) c):
    |circlePhase c u|=‖circleTangent c u‖:=by
  have H:=planeDotCross_squares (c:ℂ) (circleTangent c u)
  rw [circleTangent_orthogonal,zero_pow (by norm_num : (2:ℕ)≠0),zero_add,
    Circle.norm_coe,one_pow,one_mul] at H
  change |planeCross (c:ℂ) (circleTangent c u)|=_
  nlinarith [sq_abs (planeCross (c:ℂ) (circleTangent c u)),abs_nonneg (planeCross (c:ℂ) (circleTangent c u)),
    norm_nonneg (circleTangent c u)]

theorem circlePhase_injective (c:Circle):Injective (circlePhase c):=by
  have hI:Injective (circleTangent c):=injective_mvfderiv_subtypeVal_sphere (n:=1) c
  intro u v huv
  have he:circlePhase c (u-v)=0:=by rw [map_sub,huv,sub_self]
  have H:=circlePhase_norm c (u-v)
  rw [he,abs_zero] at H
  have hh:circleTangent c (u-v)=0:=norm_eq_zero.mp H.symm
  have h0:u-v=0:=hI (by rw [map_zero];exact hh)
  exact sub_eq_zero.mp h0

/-- The derivative of the literal polar radius. -/
theorem norm_fderiv_planeDot {x:ℂ}(hx:x≠0)(u:ℂ):
    fderiv ℝ (fun z:ℂ=>‖z‖) x u=planeDot x u/‖x‖:=by
  rw [(hasFDerivAt_norm_away x hx).fderiv,smul_apply,
    smul_eq_mul,innerSL_apply_apply,←planeDot_inner]
  ring

theorem direction_smoothAt {x:ℂ}(hx:x≠0):
    ContDiffAt ℝ ∞ (fun y:ℂ=>(normalizeCircle y:ℂ)) x:=
  ((contMDiff_coe_sphere (E:=ℂ) (n:=1) (m:=∞)).contMDiffAt.comp x
    (normalizeCircle_smoothAt hx)).contDiffAt

/-- Differentiating the exact identity x = radius times unit direction
gives the angular component of the normalized complex direction. -/
theorem direction_fderiv_cross {x:ℂ}(hx:x≠0)(u:ℂ):
    planeCross (normalizeCircle x:ℂ)
      (fderiv ℝ (fun y:ℂ=>(normalizeCircle y:ℂ)) x u)=planeCross x u/‖x‖^2:=by
  let n:ℂ→ℂ:=fun y=>(normalizeCircle y:ℂ)
  let r:=‖x‖
  have hr:0<r:=norm_pos_iff.mpr hx
  have hnorm:=hasFDerivAt_norm_away x hx
  have hDir:HasFDerivAt n (fderiv ℝ n x) x:=
    ((direction_smoothAt hx).differentiableAt (by simp)).hasFDerivAt
  have H: (fun y:ℂ=>‖y‖ • n y)=id:=funext norm_smul_normalizeCircle
  have D: u = r • (fderiv ℝ n x u)+( (‖x‖⁻¹ • innerSL ℝ x) u) • n x:=by
    have J:=(hnorm.smul hDir).fderiv
    change fderiv ℝ (fun y:ℂ=>‖y‖ • n y) x=_ at J
    rw [H,fderiv_id] at J
    exact congrArg (fun L:ℂ→L[ℝ]ℂ=>L u) J
  have J:=congrArg (fun v:ℂ=>planeCross (n x) v) D
  rw [map_add,map_smul,map_smul,planeCross_self,smul_zero,add_zero,smul_eq_mul] at J
  have hn:n x=r⁻¹ • x:=normalizeCircle_coe hx
  have J':r⁻¹*planeCross x u=r*planeCross (n x) (fderiv ℝ n x u):=by
    rwa [show planeCross (n x) u=r⁻¹*planeCross x u by rw [hn,planeCross_smul_base]] at J
  change planeCross (n x) (fderiv ℝ n x u)=planeCross x u/r^2
  apply (eq_div_iff (pow_ne_zero 2 hr.ne')).mpr
  calc
    _ = r*(r*planeCross (n x) (fderiv ℝ n x u)):=by ring
    _ = r*(r⁻¹*planeCross x u):=by rw [←J']
    _ = planeCross x u:=by rw [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

/-- The actual sphere tangent of normalizeCircle has the same
angular velocity, using precisely the derivative of the inclusion. -/
theorem normalizeCircle_phase_derivative {x:ℂ}(hx:x≠0)(u:ℂ):
    circlePhase (normalizeCircle x) (mfderiv 𝓘(ℝ,ℂ) (𝓡 1) normalizeCircle x u)=
      planeCross x u/‖x‖^2:=by
  have hC:MDifferentiableAt (𝓡 1) 𝓘(ℝ,ℂ) (fun c:Circle=>(c:ℂ)) (normalizeCircle x):=
    (contMDiff_coe_sphere (E:=ℂ) (n:=1) (m:=∞)).mdifferentiableAt (by simp)
  have hN:MDifferentiableAt 𝓘(ℝ,ℂ) (𝓡 1) normalizeCircle x:=
    (normalizeCircle_smoothAt hx).mdifferentiableAt (by simp)
  change planeCross (normalizeCircle x:ℂ) (circleTangent (normalizeCircle x) (mfderiv _ _ normalizeCircle x u))=_
  have J:=mvfderiv_comp_apply x hC hN u
  change mvfderiv (𝓘(ℝ,ℂ)) (fun y:ℂ=>(normalizeCircle y:ℂ)) x u=
    circleTangent (normalizeCircle x) (mfderiv _ _ normalizeCircle x u) at J
  rw [←J,mvfderiv_eq_fderiv]
  exact direction_fderiv_cross hx u

/-- A Cartesian velocity decomposes into the actual radius and
angular component; this implication detects the zero velocity. -/
theorem planePolar_velocity_zero {x:ℂ}(hx:x≠0){u:ℂ}
    (hd:planeDot x u/‖x‖=0)(ha:planeCross x u/‖x‖^2=0):u=0:=by
  have hn:0<‖x‖:=norm_pos_iff.mpr hx
  have he:planeDot x u=0:=(div_eq_zero_iff.mp hd).resolve_right hn.ne'
  have hc:planeCross x u=0:=(div_eq_zero_iff.mp ha).resolve_right (pow_ne_zero 2 hn.ne')
  have H:=planeDotCross_squares x u
  rw [he,hc] at H
  have H0:‖x‖^2*‖u‖^2=0:=by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp H0).resolve_left (pow_ne_zero 2 hn.ne')))

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
