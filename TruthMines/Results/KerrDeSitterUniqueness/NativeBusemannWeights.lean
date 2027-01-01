/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannTarget
import Mathlib.Tactic

/-! # Square-root Busemann weights

The positive weights are the literal square roots of the two Poisson
kernels. Their Hessian defect is the exact negative square on the
hyperbolic target, computed with the actual inverse metric and connection. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

local notation "D" => partialDeriv (n:=2)

theorem targetWeight_sq (c:ℝ){z:Plane}(hz:0<z 0):
    (targetWeight c z)^2=targetP c z:=
  Real.sq_sqrt (targetP_pos c hz).le

theorem targetWeight_eq_exp (c:ℝ){z:Plane}(hz:0<z 0):
    targetWeight c z=Real.exp (-(1/2:ℝ)*targetBusemann c z):=by
  have E:(Real.exp (-(1/2:ℝ)*targetBusemann c z))^2=targetP c z:=by
    rw [pow_two,←Real.exp_add,show -(1/2:ℝ)*targetBusemann c z+(-(1/2:ℝ)*targetBusemann c z)=
      -targetBusemann c z by ring,targetBusemann_eq_neg_logP c hz,neg_neg,Real.exp_log (targetP_pos c hz)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((targetWeight_sq c hz).trans E.symm) with h|h
  · exact h
  · have A:=targetWeight_pos c hz
    have B:=Real.exp_pos (-(1/2:ℝ)*targetBusemann c z)
    linarith only [A,B,h]

theorem targetWeight_smoothOn (c:ℝ):ContDiffOn ℝ ∞ (targetWeight c) targetPositive:=by
  have H:ContDiffOn ℝ ∞ (fun z=>Real.exp (-(1/2:ℝ)*targetBusemann c z)) targetPositive:=
    (contDiffOn_const.mul (targetBusemann_smoothOn c)).exp
  exact H.congr (fun z hz=>targetWeight_eq_exp c hz)

theorem targetWeight_diff (c:ℝ){z:Plane}(hz:0<z 0):DifferentiableAt ℝ (targetWeight c) z:=by
  have E:targetWeight c=ᶠ[𝓝 z] fun x=>Real.exp (-(1/2:ℝ)*targetBusemann c x):=
    (show ∀ᶠ x in 𝓝 z,x∈targetPositive from targetPositive_open.mem_nhds hz).mono
      (fun x hx=>targetWeight_eq_exp c hx)
  have h:DifferentiableAt ℝ (fun x=> -(1/2:ℝ)*targetBusemann c x) z:=
    (targetBusemann_diff c hz).const_mul _
  exact (((Real.hasDerivAt_exp _).comp_hasFDerivAt z h.hasFDerivAt).differentiableAt).congr_of_eventuallyEq E

theorem targetWeight_partial (c:ℝ){z:Plane}(hz:0<z 0)(i:Fin 2):
    D i (targetWeight c) z= -(1/2:ℝ)*(targetWeight c z*D i (targetBusemann c) z):=by
  have E:targetWeight c=ᶠ[𝓝 z] fun x=>Real.exp (-(1/2:ℝ)*targetBusemann c x):=
    (show ∀ᶠ x in 𝓝 z,x∈targetPositive from targetPositive_open.mem_nhds hz).mono
      (fun x hx=>targetWeight_eq_exp c hx)
  have h:DifferentiableAt ℝ (fun x=> -(1/2:ℝ)*targetBusemann c x) z:=
    (targetBusemann_diff c hz).const_mul _
  rw [target_partial_eq_of_germ E,target_partial_exp h,partialDeriv_smul (targetBusemann_diff c hz),
    ←targetWeight_eq_exp c hz]
  ring

theorem targetWeight_partial_diff (c:ℝ){z:Plane}(hz:0<z 0)(j:Fin 2):
    DifferentiableAt ℝ (D j (targetWeight c)) z:=by
  have E:D j (targetWeight c)=ᶠ[𝓝 z] fun x=> -(1/2:ℝ)*(targetWeight c x*D j (targetBusemann c) x):=
    (show ∀ᶠ x in 𝓝 z,x∈targetPositive from targetPositive_open.mem_nhds hz).mono
      (fun x hx=>targetWeight_partial c hx j)
  exact (((targetWeight_diff c hz).mul (targetBusemann_partial_diff c hz j)).const_mul _).congr_of_eventuallyEq E

private theorem weight_second (c:ℝ){z:Plane}(hz:0<z 0)(i j:Fin 2):
    D i (D j (targetWeight c)) z=
      (1/4:ℝ)*targetWeight c z*D i (targetBusemann c) z*D j (targetBusemann c) z-
      (1/2:ℝ)*targetWeight c z*D i (D j (targetBusemann c)) z:=by
  have E:D j (targetWeight c)=ᶠ[𝓝 z] fun x=> -(1/2:ℝ)*(targetWeight c x*D j (targetBusemann c) x):=
    (show ∀ᶠ x in 𝓝 z,x∈targetPositive from targetPositive_open.mem_nhds hz).mono
      (fun x hx=>targetWeight_partial c hx j)
  have hp:DifferentiableAt ℝ (fun x=>targetWeight c x*D j (targetBusemann c) x) z:=
    (targetWeight_diff c hz).mul (targetBusemann_partial_diff c hz j)
  rw [target_partial_eq_of_germ E,
    partialDeriv_smul hp,
    partialDeriv_mul (targetWeight_diff c hz) (targetBusemann_partial_diff c hz j),targetWeight_partial c hz]
  ring

theorem targetWeight_hessian (c:ℝ){z:Plane}(hz:0<z 0)(i j:Fin 2):
    targetHessian (targetWeight c) z i j=
      (3/4:ℝ)*targetWeight c z*D i (targetBusemann c) z*D j (targetBusemann c) z-
        (1/2:ℝ)*targetWeight c z*targetMetric z i j:=by
  have H:targetHessian (targetWeight c) z i j=
      (1/4:ℝ)*targetWeight c z*D i (targetBusemann c) z*D j (targetBusemann c) z-
        (1/2:ℝ)*targetWeight c z*targetHessian (targetBusemann c) z i j:=by
    unfold targetHessian
    rw [weight_second c hz]
    simp_rw [targetWeight_partial c hz]
    simp only [Fin.sum_univ_two]
    ring
  rw [H,targetBusemann_hessian c hz]
  ring

theorem targetWeight_hessian_defect_factorized (c:ℝ){z:Plane}(hz:0<z 0)(v:Plane):
    targetQuadratic (fun i j=>targetHessian (targetWeight c) z i j-
      (1/4:ℝ)*targetWeight c z*targetMetric z i j) v=
      -(3/4:ℝ)*targetWeight c z*
        (targetQuadratic (targetMetric z) v-(targetDerivative (targetBusemann c) z v)^2):=by
  unfold targetQuadratic targetDerivative
  simp_rw [targetWeight_hessian c hz]
  simp only [Fin.sum_univ_two]
  ring

/-- The exact negative square. The positive denominator
`X * sqrt X * R^2 * sqrt R` is (X^{3/2}R^{5/2}). -/
theorem targetWeight_hessian_negative_square (c:ℝ){z:Plane}(hz:0<z 0)(v:Plane):
    targetQuadratic (fun i j=>targetHessian (targetWeight c) z i j-
      (1/4:ℝ)*targetWeight c z*targetMetric z i j) v=
      -3*(2*z 0*(z 1-c)*v 0+((z 1-c)^2-(z 0)^2)*v 1)^2/
        (4*(z 0*Real.sqrt (z 0))*((targetR c z)^2*Real.sqrt (targetR c z))):=by
  rw [targetWeight_hessian_defect_factorized c hz,targetBusemann_quadratic_complement c hz]
  let X:=z 0
  let R:=targetR c z
  have X0:0<X:=hz
  have R0:0<R:=targetR_pos c hz
  have SX:0<Real.sqrt X:=Real.sqrt_pos.mpr X0
  have SR:0<Real.sqrt R:=Real.sqrt_pos.mpr R0
  have W:targetWeight c z=Real.sqrt X/Real.sqrt R:=by
    unfold targetWeight targetP
    exact Real.sqrt_div X0.le _
  have E:(Real.sqrt X/Real.sqrt R)/(X^2*R^2)=1/(X*Real.sqrt X*R^2*Real.sqrt R):=by
    field_simp [X0.ne',R0.ne',SX.ne',SR.ne']
    nlinarith only [Real.sq_sqrt X0.le]
  change -(3/4:ℝ)*targetWeight c z*
      ((2*X*(z 1-c)*v 0+((z 1-c)^2-X^2)*v 1)^2/(X^2*R^2))=_
  rw [W]
  calc _= -(3/4:ℝ)*(2*X*(z 1-c)*v 0+((z 1-c)^2-X^2)*v 1)^2*
          ((Real.sqrt X/Real.sqrt R)/(X^2*R^2)):=by ring
       _= _:=by rw [E];change _= -(3:ℝ)*(2*X*(z 1-c)*v 0+((z 1-c)^2-X^2)*v 1)^2/(4*(X*Real.sqrt X)*(R^2*Real.sqrt R));ring

/-- The target Hessian bound, expressed on actual tangent vectors. -/
theorem targetWeight_hessian_le (c:ℝ){z:Plane}(hz:0<z 0)(v:Plane):
    targetQuadratic (targetHessian (targetWeight c) z) v≤
      (1/4:ℝ)*targetWeight c z*targetQuadratic (targetMetric z) v:=by
  have H:=targetWeight_hessian_negative_square c hz v
  have N: -3*(2*z 0*(z 1-c)*v 0+((z 1-c)^2-(z 0)^2)*v 1)^2/
        (4*(z 0*Real.sqrt (z 0))*((targetR c z)^2*Real.sqrt (targetR c z)))≤0:=by
    have hR:=targetR_pos c hz
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (by positivity)
  have E:targetQuadratic (fun i j=>targetHessian (targetWeight c) z i j-
      (1/4:ℝ)*targetWeight c z*targetMetric z i j) v=
        targetQuadratic (targetHessian (targetWeight c) z) v-
          (1/4:ℝ)*targetWeight c z*targetQuadratic (targetMetric z) v:=by
    unfold targetQuadratic
    simp only [Fin.sum_univ_two]
    ring
  rw [E] at H
  linarith only [H,N]

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
