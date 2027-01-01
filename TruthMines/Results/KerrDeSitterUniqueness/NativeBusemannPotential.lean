/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannWeights
import Mathlib.Tactic

/-! # The two-pole logarithmic Busemann potential

Its target Hessian inequality and strictly positive gradient gap are
actual differential statements on the hyperbolic plane. They use
the square-root kernel sum itself, without a field equation or an
assumed gradient bound. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

local notation "D" => partialDeriv (n:=2)

def targetWeightSum (c d:ℝ)(z:Plane):ℝ := targetWeight c z+targetWeight d z

def targetPotential (c d:ℝ)(z:Plane):ℝ := -2*Real.log (targetWeightSum c d z)

theorem targetWeightSum_pos (c d:ℝ){z:Plane}(hz:0<z 0):0<targetWeightSum c d z:=
  add_pos (targetWeight_pos c hz) (targetWeight_pos d hz)

theorem targetWeightSum_diff (c d:ℝ){z:Plane}(hz:0<z 0):
    DifferentiableAt ℝ (targetWeightSum c d) z:=
  (targetWeight_diff c hz).add (targetWeight_diff d hz)

private theorem sum_partial (c d:ℝ){z:Plane}(hz:0<z 0)(i:Fin 2):
    D i (targetWeightSum c d) z=D i (targetWeight c) z+D i (targetWeight d) z:=
  partialDeriv_add (targetWeight_diff c hz) (targetWeight_diff d hz)

private theorem sum_partial_germ (c d:ℝ){z:Plane}(hz:0<z 0)(j:Fin 2):
    D j (targetWeightSum c d)=ᶠ[𝓝 z] fun x=>D j (targetWeight c) x+D j (targetWeight d) x:=
  (show ∀ᶠ x in 𝓝 z,x∈targetPositive from targetPositive_open.mem_nhds hz).mono
    (fun _ hx=>sum_partial c d hx j)

private theorem sum_partial_diff (c d:ℝ){z:Plane}(hz:0<z 0)(j:Fin 2):
    DifferentiableAt ℝ (D j (targetWeightSum c d)) z:=
  ((targetWeight_partial_diff c hz j).add (targetWeight_partial_diff d hz j)).congr_of_eventuallyEq
    (sum_partial_germ c d hz j)

private theorem sum_hessian (c d:ℝ){z:Plane}(hz:0<z 0)(i j:Fin 2):
    targetHessian (targetWeightSum c d) z i j=
      targetHessian (targetWeight c) z i j+targetHessian (targetWeight d) z i j:=by
  unfold targetHessian
  rw [target_partial_eq_of_germ (sum_partial_germ c d hz j),
    partialDeriv_add (targetWeight_partial_diff c hz j) (targetWeight_partial_diff d hz j)]
  simp_rw [sum_partial c d hz]
  simp only [Fin.sum_univ_two]
  ring

theorem targetWeightSum_hessian_le (c d:ℝ){z:Plane}(hz:0<z 0)(v:Plane):
    targetQuadratic (targetHessian (targetWeightSum c d) z) v≤
      (1/4:ℝ)*targetWeightSum c d z*targetQuadratic (targetMetric z) v:=by
  have E:targetQuadratic (targetHessian (targetWeightSum c d) z) v=
      targetQuadratic (targetHessian (targetWeight c) z) v+
        targetQuadratic (targetHessian (targetWeight d) z) v:=by
    unfold targetQuadratic
    simp_rw [sum_hessian c d hz]
    simp only [Fin.sum_univ_two]
    ring
  rw [E]
  unfold targetWeightSum
  linarith only [targetWeight_hessian_le c hz v,targetWeight_hessian_le d hz v]

theorem targetPotential_smoothOn (c d:ℝ):ContDiffOn ℝ ∞ (targetPotential c d) targetPositive:=by
  have H:ContDiffOn ℝ ∞ (targetWeightSum c d) targetPositive:=
    (targetWeight_smoothOn c).add (targetWeight_smoothOn d)
  exact contDiffOn_const.mul (H.log (fun z hz=>(targetWeightSum_pos c d hz).ne'))

theorem targetPotential_diff (c d:ℝ){z:Plane}(hz:0<z 0):
    DifferentiableAt ℝ (targetPotential c d) z:=
  (target_log_diff (targetWeightSum_diff c d hz) (targetWeightSum_pos c d hz).ne').const_mul _

theorem targetPotential_partial (c d:ℝ){z:Plane}(hz:0<z 0)(i:Fin 2):
    D i (targetPotential c d) z= -2*(D i (targetWeightSum c d) z/targetWeightSum c d z):=by
  unfold targetPotential
  rw [partialDeriv_smul (target_log_diff (targetWeightSum_diff c d hz) (targetWeightSum_pos c d hz).ne'),
    target_partial_log (targetWeightSum_diff c d hz) (targetWeightSum_pos c d hz).ne']

theorem targetPotential_partial_weighted (c d:ℝ){z:Plane}(hz:0<z 0)(i:Fin 2):
    D i (targetPotential c d) z=
      (targetWeight c z*D i (targetBusemann c) z+targetWeight d z*D i (targetBusemann d) z)/
        targetWeightSum c d z:=by
  rw [targetPotential_partial c d hz,sum_partial c d hz,targetWeight_partial c hz,targetWeight_partial d hz]
  ring

private theorem potential_second (c d:ℝ){z:Plane}(hz:0<z 0)(i j:Fin 2):
    D i (D j (targetPotential c d)) z=
      -2*((D i (D j (targetWeightSum c d)) z*targetWeightSum c d z-
        D j (targetWeightSum c d) z*D i (targetWeightSum c d) z)/(targetWeightSum c d z)^2):=by
  have E:D j (targetPotential c d)=ᶠ[𝓝 z] fun x=> -2*(D j (targetWeightSum c d) x/targetWeightSum c d x):=
    (show ∀ᶠ x in 𝓝 z,x∈targetPositive from targetPositive_open.mem_nhds hz).mono
      (fun x hx=>targetPotential_partial c d hx j)
  rw [target_partial_eq_of_germ E,
    partialDeriv_smul (target_div_diff (sum_partial_diff c d hz j) (targetWeightSum_diff c d hz) (targetWeightSum_pos c d hz).ne'),
    target_partial_div (sum_partial_diff c d hz j) (targetWeightSum_diff c d hz) (targetWeightSum_pos c d hz).ne']

theorem targetPotential_hessian (c d:ℝ){z:Plane}(hz:0<z 0)(i j:Fin 2):
    targetHessian (targetPotential c d) z i j=
      -2*targetHessian (targetWeightSum c d) z i j/targetWeightSum c d z+
        2*D i (targetWeightSum c d) z*D j (targetWeightSum c d) z/(targetWeightSum c d z)^2:=by
  unfold targetHessian
  rw [potential_second c d hz]
  simp_rw [targetPotential_partial c d hz]
  simp only [Fin.sum_univ_two]
  field_simp [(targetWeightSum_pos c d hz).ne']
  ring

/-- Genuine target Hessian lower bound, tested on every tangent. -/
theorem targetPotential_hessian_ge (c d:ℝ){z:Plane}(hz:0<z 0)(v:Plane):
    -(1/2:ℝ)*(targetQuadratic (targetMetric z) v-(targetDerivative (targetPotential c d) z v)^2)≤
      targetQuadratic (targetHessian (targetPotential c d) z) v:=by
  let W:=targetWeightSum c d z
  have W0:0<W:=targetWeightSum_pos c d hz
  have E:targetQuadratic (targetHessian (targetPotential c d) z) v=
      (-2/W)*targetQuadratic (targetHessian (targetWeightSum c d) z) v+
        2/W^2*(targetDerivative (targetWeightSum c d) z v)^2:=by
    unfold targetQuadratic targetDerivative
    simp_rw [targetPotential_hessian c d hz]
    simp only [Fin.sum_univ_two]
    dsimp [W]
    field_simp [(targetWeightSum_pos c d hz).ne']
    ring
  have Q:targetDerivative (targetPotential c d) z v=(-2/W)*targetDerivative (targetWeightSum c d) z v:=by
    unfold targetDerivative
    simp_rw [targetPotential_partial c d hz]
    simp only [Fin.sum_univ_two]
    dsimp [W]
    ring
  have H: (-2/W)*((1/4:ℝ)*W*targetQuadratic (targetMetric z) v)≤
      (-2/W)*targetQuadratic (targetHessian (targetWeightSum c d) z) v:=
    mul_le_mul_of_nonpos_left (targetWeightSum_hessian_le c d hz v) (div_nonpos_of_nonpos_of_nonneg (by norm_num) W0.le)
  calc _=(-2/W)*((1/4:ℝ)*W*targetQuadratic (targetMetric z) v)+
        2/W^2*(targetDerivative (targetWeightSum c d) z v)^2:=by rw [Q];field_simp [W0.ne'];ring
       _≤_ := by rw [E];exact add_le_add H le_rfl

/-- Exact squared-gradient gap of the two-pole potential. The product
of the two weights cubed is ((P_0P_1)^{3/2}). -/
theorem targetPotential_gradient_gap (c d:ℝ){z:Plane}(hz:0<z 0):
    1-targetGradientPair (targetPotential c d) (targetPotential c d) z=
      4*(targetWeight c z)^3*(targetWeight d z)^3*(c-d)^2/(targetWeightSum c d z)^2:=by
  let W:=targetWeightSum c d z
  let u:=targetWeight c z
  let v:=targetWeight d z
  have W0:0<W:=targetWeightSum_pos c d hz
  have Wsum:W=u+v:=rfl
  have R0:targetR c z≠0:=(targetR_pos c hz).ne'
  have R1:targetR d z≠0:=(targetR_pos d hz).ne'
  have E:targetGradientPair (targetPotential c d) (targetPotential c d) z=
      (u^2*targetGradientPair (targetBusemann c) (targetBusemann c) z+
        2*u*v*targetGradientPair (targetBusemann c) (targetBusemann d) z+
        v^2*targetGradientPair (targetBusemann d) (targetBusemann d) z)/W^2:=by
    unfold targetGradientPair
    simp_rw [targetPotential_partial_weighted c d hz,targetMetric_inv hz]
    simp [Fin.sum_univ_two,Matrix.diagonal_apply]
    dsimp [u,v,W]
    field_simp [(targetWeightSum_pos c d hz).ne']
    ring
  have cross:targetGradientPair (targetBusemann c) (targetBusemann d) z=
      1-2*(z 0)^2*(c-d)^2/(targetR c z*targetR d z):=by
    linarith only [targetBusemann_gradient_pair_gap c d hz]
  rw [E,targetBusemann_gradient_unit c hz,targetBusemann_gradient_unit d hz,cross]
  have N:1-(u^2*1+2*u*v*(1-2*(z 0)^2*(c-d)^2/(targetR c z*targetR d z))+v^2*1)/W^2=
      4*u*v*(z 0)^2*(c-d)^2/(targetR c z*targetR d z*W^2):=by
    field_simp [W0.ne',R0,R1]
    rw [Wsum]
    ring
  rw [N]
  calc _=4*u*v*(u^2*v^2)*(c-d)^2/W^2:=by
        dsimp [u,v]
        rw [targetWeight_sq c hz,targetWeight_sq d hz]
        unfold targetP
        field_simp [R0,R1,W0.ne']
       _=_:=by dsimp [u,v,W];ring

theorem targetPotential_gradient_gap_strict (c d:ℝ)(hc:c≠d){z:Plane}(hz:0<z 0):
    0<1-targetGradientPair (targetPotential c d) (targetPotential c d) z:=by
  rw [targetPotential_gradient_gap c d hz]
  have hu:=targetWeight_pos c hz
  have hv:=targetWeight_pos d hz
  have hW:=targetWeightSum_pos c d hz
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hu _)) (pow_pos hv _))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hc))) (pow_pos hW _)

theorem targetPotential_gradient_lt_one (c d:ℝ)(hc:c≠d){z:Plane}(hz:0<z 0):
    targetGradientPair (targetPotential c d) (targetPotential c d) z<1:=
  sub_pos.mp (targetPotential_gradient_gap_strict c d hc hz)

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
