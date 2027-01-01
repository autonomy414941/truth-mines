/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.Product
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # Genuine nonlinear coefficients of the bordered Hölder equation

We use the bounded regular representation of the scalar Hölder space
in its Banach algebra of continuous linear endomorphisms. This avoids
pretending that the unrescaled Hölder norm is submultiplicative. The
operator exponential and unit inverse, evaluated at the constant one,
are the actual pointwise exponential and reciprocal. The resulting
maps are smooth in the Banach topology.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter Function
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

section BoundedMaps
variable {E₀ F₀:Type*}[NormedAddCommGroup E₀][NormedSpace ℝ E₀]
  [NormedAddCommGroup F₀][NormedSpace ℝ F₀]

def boundedMap (L:E₀→ₗ[ℝ]F₀)(C:ℝ)(h:∀u,‖L u‖≤C*‖u‖):E₀→L[ℝ]F₀:=
  L.mkContinuous C h

@[simp] theorem boundedMap_apply (L:E₀→ₗ[ℝ]F₀)(C:ℝ)(h:∀u,‖L u‖≤C*‖u‖)(u:E₀):
    boundedMap L C h u=L u:=rfl

end BoundedMaps

section RegularRepresentation
variable {H₀:Type*}[NormedAddCommGroup H₀][NormedSpace ℝ H₀][CompleteSpace H₀]
omit [CompleteSpace H₀] in
def boundedLinearRepresentation (L:H₀→ₗ[ℝ](H₀→L[ℝ]H₀)) (C:ℝ)
    (h:∀u,‖L u‖≤C*‖u‖):H₀→L[ℝ](H₀→L[ℝ]H₀):=
  L.mkContinuous C h

omit [CompleteSpace H₀] in
theorem boundedLinearRepresentation_apply (L:H₀→ₗ[ℝ](H₀→L[ℝ]H₀)) (C:ℝ)
    (h:∀u,‖L u‖≤C*‖u‖)(u:H₀):
    boundedLinearRepresentation L C h u=L u:=rfl

variable (R:H₀→L[ℝ](H₀→L[ℝ]H₀))(ev:H₀→L[ℝ]ℝ)(one:H₀)

def representationExpMap (u:H₀):H₀:=NormedSpace.exp (R u) one

theorem representationUnitDomain_open:
    IsOpen {u:H₀|IsUnit (R u)}:=by
  exact Units.isOpen.preimage R.continuous

omit [CompleteSpace H₀] in
private theorem eval_repPow (hprod:∀u v,ev (R u v)=ev u*ev v) (u v:H₀)(n:ℕ):
    ev (((R u)^n) v)=(ev u)^n*ev v:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change ev (R u (((R u)^n) v))=_
    rw [hprod,ih,pow_succ']
    ring

/-- The operator exponential applied to the constant one is the
 pointwise exponential for any bounded regular representation. -/
theorem representationExp_eval (he:ev one=1)(hprod:∀u v,ev (R u v)=ev u*ev v) (u:H₀):
    ev (NormedSpace.exp (R u) one)=Real.exp (ev u):=by
  let L:(H₀→L[ℝ]H₀)→L[ℝ]ℝ:=ev.comp (ContinuousLinearMap.apply ℝ H₀ one)
  change L (NormedSpace.exp (R u))=Real.exp (ev u)
  rw [Real.exp_eq_exp_ℝ,congrFun (NormedSpace.exp_eq_tsum ℝ) (R u),
    L.map_tsum (NormedSpace.expSeries_summable' (𝕂:=ℝ) (R u)),
    congrFun (NormedSpace.exp_eq_tsum ℝ) (ev u)]
  apply tsum_congr
  intro n
  rw [map_smul]
  change _ • ev (((R u)^n) one)=_
  rw [eval_repPow R ev hprod,he,mul_one]

theorem representationExp_smooth:
    ContDiff ℝ ∞ (fun u:H₀=>NormedSpace.exp (R u) one):=by
  have h:ContDiff ℝ ∞ (NormedSpace.exp:(H₀→L[ℝ]H₀)→(H₀→L[ℝ]H₀)):=
    contDiff_iff_contDiffAt.mpr fun u=>(NormedSpace.exp_analytic (𝕂:=ℝ) u).contDiffAt
  exact (ContinuousLinearMap.apply ℝ H₀ one).contDiff.comp (h.comp R.contDiff)

omit [CompleteSpace H₀] in
/-- At a unit of the bounded regular representation, evaluating its
inverse on the constant one gives the true pointwise reciprocal. -/
theorem representationInverse_eval (he:ev one=1)(hprod:∀u v,ev (R u v)=ev u*ev v) (u:H₀)(hu:IsUnit (R u)):
    ev (Ring.inverse (R u) one)=(ev u)⁻¹:=by
  have M:=Ring.mul_inverse_cancel (R u) hu
  have h:=congrArg (fun A:H₀→L[ℝ]H₀=>ev (A one)) M
  change ev (R u (Ring.inverse (R u) one))=ev one at h
  rw [hprod,he] at h
  have hn:ev u≠0:=by intro e;rw [e,zero_mul] at h;norm_num at h
  rw [← one_div]
  exact (eq_div_iff hn).2 (by rw [mul_comm];exact h)

theorem representationInverse_smoothAt (u:H₀)(hu:IsUnit (R u)):
    ContDiffAt ℝ ∞ (fun v:H₀=>Ring.inverse (R v) one) u:=by
  have h:ContDiffAt ℝ ∞ (Ring.inverse:(H₀→L[ℝ]H₀)→(H₀→L[ℝ]H₀)) (R u):=
    contDiffAt_ringInverse ℝ (IsUnit.unit hu)
  exact (ContinuousLinearMap.apply ℝ H₀ one).contDiff.contDiffAt.comp u
    (h.comp u R.contDiff.contDiffAt)

end RegularRepresentation

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
