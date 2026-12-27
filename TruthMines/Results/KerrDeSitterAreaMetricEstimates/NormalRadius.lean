module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AreaRiemannian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Smooth regularizations of the true radial distance in a Gauss chart

The potential sqrt(g_p(v,v)+ε²)-ε avoids differentiating the norm
at the zero vector. Its differential is dominated by the actual
conformal area metric by the existing intrinsic Gauss pairing.
-/
@[expose] public noncomputable section
open Filter Set Bundle
open scoped Topology Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ × ℝ)

private theorem pair_eval (μ : ℝ) (a : Plane→ℝ) (q v w : Plane) :
    conformalAreaPair μ a q v w=Real.exp (2*a q)*(μ^2*v.1*w.1+v.2*w.2) := rfl

theorem pair_nonneg (μ : ℝ) (a : Plane→ℝ) (q v : Plane) :
    0≤conformalAreaPair μ a q v v := by
  rw [pair_eval,show μ^2*v.1*v.1+v.2*v.2=(μ*v.1)^2+v.2^2 by ring]; positivity

theorem pair_Cauchy (μ : ℝ) (a : Plane→ℝ) (q v w : Plane) :
    |conformalAreaPair μ a q v w|≤
      Real.sqrt (conformalAreaPair μ a q v v)*Real.sqrt (conformalAreaPair μ a q w w) := by
  have S : (conformalAreaPair μ a q v w)^2≤conformalAreaPair μ a q v v*conformalAreaPair μ a q w w := by
    have E:=sq_nonneg (Real.exp (2*a q)*μ*(v.1*w.2-v.2*w.1))
    simp only [pair_eval]
    nlinarith only [E]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤Real.sqrt (conformalAreaPair μ a q v v)*Real.sqrt (conformalAreaPair μ a q w w))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (pair_nonneg μ a q v),Real.sq_sqrt (pair_nonneg μ a q w)]
  exact S

private theorem square_hasFDeriv (μ : ℝ) (a : Plane→ℝ) (p v : Plane) :
    HasFDerivAt (fun z:Plane=>conformalAreaPair μ a p z z) ((2:ℝ)•conformalAreaPair μ a p v) v := by
  let B:=conformalAreaPair μ a p
  have T:HasFDerivAt (fun z:Plane=>B z z) ((B v).comp (ContinuousLinearMap.id ℝ Plane)+B.flip v) v :=
    B.hasFDerivAt.clm_apply (hasFDerivAt_id v)
  convert T using 1
  apply ContinuousLinearMap.ext;intro w
  simp only [B,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.add_apply,smul_apply,smul_eq_mul,pair_eval]
  ring

/-- A local calculation with the native radial pairing, written with
ordinary coordinate derivatives on the model plane. The hypotheses
are exactly the differentiable normal-chart identity obtained from
the intrinsic Gauss lemma, not a length-minimization hypothesis. -/
theorem normal_radius_derivative_bound {μ : ℝ} {a : Plane→ℝ}
    {exp : OpenPartialHomeomorph Plane Plane} {p : Plane}
    {x : Plane} (hx : x∈exp.target)
    (he : DifferentiableAt ℝ exp (exp.symm x))
    (hl : DifferentiableAt ℝ exp.symm x)
    (gauss : ∀ w : Plane,
      conformalAreaPair μ a x (fderiv ℝ exp (exp.symm x) (exp.symm x))
        (fderiv ℝ exp (exp.symm x) w)=conformalAreaPair μ a p (exp.symm x) w)
    {ε : ℝ} (hε : 0<ε) (w:Plane) :
    |fderiv ℝ (fun y=>Real.sqrt (conformalAreaPair μ a p (exp.symm y) (exp.symm y)+ε^2)-ε) x w|≤
      Real.sqrt (conformalAreaPair μ a x w w) := by
  let v:=exp.symm x
  let q:=conformalAreaPair μ a p v v
  let R:=Real.sqrt (q+ε^2)
  let L:=fderiv ℝ exp v
  let M:=fderiv ℝ exp.symm x
  have nz:0<q+ε^2 := add_pos_of_nonneg_of_pos (pair_nonneg μ a p v) (sq_pos_of_pos hε)
  have hr:0<R := Real.sqrt_pos.2 nz
  have hcomp : HasFDerivAt (fun y=>exp (exp.symm y)) (L.comp M) x :=
    he.hasFDerivAt.comp x hl.hasFDerivAt
  have e:(fun y=>exp (exp.symm y))=ᶠ[𝓝 x] id := by
    filter_upwards [exp.open_target.mem_nhds hx] with y hy
    exact exp.right_inv hy
  have LM:L.comp M=ContinuousLinearMap.id ℝ Plane :=
    hcomp.unique ((hasFDerivAt_id x).congr_of_eventuallyEq e)
  have inv (w:Plane):L (M w)=w := DFunLike.congr_fun LM w
  have G1:conformalAreaPair μ a x (L v) w=conformalAreaPair μ a p v (M w) := by
    have h:=gauss (M w)
    change conformalAreaPair μ a x (L v) (L (M w))=_ at h
    rw [inv] at h;exact h
  have G2:conformalAreaPair μ a x (L v) (L v)=q := gauss v
  have dS:=square_hasFDeriv μ a p v
  have dR:=((dS.add_const (ε^2)).sqrt nz.ne').sub_const ε
  have D:=dR.comp x hl.hasFDerivAt
  have value : fderiv ℝ (fun y=>Real.sqrt (conformalAreaPair μ a p (exp.symm y) (exp.symm y)+ε^2)-ε) x w=
      conformalAreaPair μ a p v (M w)/R := by
    change HasFDerivAt (fun y=>Real.sqrt (conformalAreaPair μ a p (exp.symm y) (exp.symm y)+ε^2)-ε) _ x at D
    rw [D.fderiv]
    simp only [ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul]
    change (1/(2*R))*(2*conformalAreaPair μ a p v (M w))=_
    field_simp [hr.ne']
  rw [value,←G1,abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  have C:=pair_Cauchy μ a x (L v) w
  rw [G2] at C
  have Rq:Real.sqrt q≤R := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  exact C.trans (by
    rw [mul_comm (Real.sqrt (conformalAreaPair μ a x w w)) R]
    exact mul_le_mul_of_nonneg_right Rq (Real.sqrt_nonneg _))

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
