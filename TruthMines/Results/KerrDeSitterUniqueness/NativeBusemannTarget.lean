/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityRellich
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Actual hyperbolic target derivatives

Use the Euclidean upper-half-plane coordinates and the connection
obtained from the actual inverse of its positive metric. In particular,
the Busemann derivative and Hessian identities are statements about
ordinary Fréchet derivatives and that Levi-Civita connection. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

abbrev Plane := EuclideanSpace ℝ (Fin 2)

local notation "D" => partialDeriv (n:=2)

/-- The target metric (on the region where its first coordinate is positive). -/
def targetMetric (z:Plane):Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun _=>(z 0)⁻¹^2)

def targetChristoffel (z:Plane)(k i j:Fin 2):ℝ :=
  christoffel D targetMetric z k i j

def targetHessian (f:Plane→ℝ)(z:Plane):Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j=>D i (D j f) z-∑ k, targetChristoffel z k i j*D k f z

def targetQuadratic (B:Matrix (Fin 2) (Fin 2) ℝ)(v:Plane):ℝ :=
  ∑ i,∑ j,B i j*v i*v j

def targetDerivative (f:Plane→ℝ)(z v:Plane):ℝ :=
  ∑ i,D i f z*v i

def targetGradientPair (f g:Plane→ℝ)(z:Plane):ℝ :=
  ∑ i,∑ j,(targetMetric z)⁻¹ i j*D i f z*D j g z

def targetR (c:ℝ)(z:Plane):ℝ := (z 0)^2+(z 1-c)^2

def targetP (c:ℝ)(z:Plane):ℝ := z 0/targetR c z

def targetBusemann (c:ℝ)(z:Plane):ℝ := Real.log (targetR c z)-Real.log (z 0)

def targetWeight (c:ℝ)(z:Plane):ℝ := Real.sqrt (targetP c z)

def targetPositive : Set Plane := {z|0<z 0}

theorem targetPositive_open:IsOpen targetPositive :=
  isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous

theorem targetR_pos (c:ℝ){z:Plane}(hz:0<z 0):0<targetR c z:=by
  unfold targetR
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) (sq_nonneg _)

theorem targetP_pos (c:ℝ){z:Plane}(hz:0<z 0):0<targetP c z:=
  div_pos hz (targetR_pos c hz)

theorem targetWeight_pos (c:ℝ){z:Plane}(hz:0<z 0):0<targetWeight c z:=
  Real.sqrt_pos.mpr (targetP_pos c hz)

theorem targetMetric_det_ne {z:Plane}(hz:0<z 0):(targetMetric z).det≠0:=by
  rw [targetMetric,Matrix.det_diagonal,Fin.prod_univ_two]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz.ne')) (pow_ne_zero _ (inv_ne_zero hz.ne'))

theorem targetMetric_inv {z:Plane}(hz:0<z 0):(targetMetric z)⁻¹=Matrix.diagonal (fun _=>(z 0)^2):=by
  apply Matrix.inv_eq_right_inv
  rw [targetMetric,Matrix.diagonal_mul_diagonal]
  have H:(fun i:Fin 2=>(z 0)⁻¹^2*(z 0)^2)=fun _=>1:=by
    funext i
    field_simp [hz.ne']
  rw [H,Matrix.diagonal_one]

theorem target_partial_eq_of_germ {f g:Plane→ℝ}{z:Plane}(h:f=ᶠ[𝓝 z]g)(i:Fin 2):
    D i f z=D i g z:=by unfold partialDeriv;rw [h.fderiv_eq]

theorem target_coord_diff (i:Fin 2)(z:Plane):DifferentiableAt ℝ (fun x:Plane=>x i) z:=
  (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt

theorem target_inv_diff {f:Plane→ℝ}{z:Plane}(hf:DifferentiableAt ℝ f z)(hn:f z≠0):
    DifferentiableAt ℝ (fun x=>(f x)⁻¹) z:=
  ((hasDerivAt_inv hn).comp_hasFDerivAt z hf.hasFDerivAt).differentiableAt

theorem target_div_diff {f g:Plane→ℝ}{z:Plane}(hf:DifferentiableAt ℝ f z)
    (hg:DifferentiableAt ℝ g z)(hn:g z≠0):DifferentiableAt ℝ (fun x=>f x/g x) z:=by
  rw [show (fun x=>f x/g x)=(fun x=>f x*(g x)⁻¹) from funext (fun _=>div_eq_mul_inv _ _)]
  exact hf.mul (target_inv_diff hg hn)

theorem target_log_diff {f:Plane→ℝ}{z:Plane}(hf:DifferentiableAt ℝ f z)(hn:f z≠0):
    DifferentiableAt ℝ (fun x=>Real.log (f x)) z:=
  ((Real.hasDerivAt_log hn).comp_hasFDerivAt z hf.hasFDerivAt).differentiableAt

theorem target_partial_inv {f:Plane→ℝ}{z:Plane}(hf:DifferentiableAt ℝ f z)(hn:f z≠0)(i:Fin 2):
    D i (fun x=>(f x)⁻¹) z=-D i f z*(f z)⁻¹^2:=by
  have h:=(hasDerivAt_inv hn).comp_hasFDerivAt z hf.hasFDerivAt
  change (fderiv ℝ (Inv.inv ∘ f) z) (stdBasis i)=_
  rw [h.fderiv]
  simp [partialDeriv]
  ring

theorem target_partial_div {f g:Plane→ℝ}{z:Plane}(hf:DifferentiableAt ℝ f z)
    (hg:DifferentiableAt ℝ g z)(hn:g z≠0)(i:Fin 2):
    D i (fun x=>f x/g x) z=(D i f z*g z-f z*D i g z)/(g z)^2:=by
  have hi: DifferentiableAt ℝ (fun x=>(g x)⁻¹) z:=
    ((hasDerivAt_inv hn).comp_hasFDerivAt z hg.hasFDerivAt).differentiableAt
  rw [show (fun x=>f x/g x)=(fun x=>f x*(g x)⁻¹) from funext (fun _=>div_eq_mul_inv _ _),
    partialDeriv_mul hf hi,target_partial_inv hg hn]
  field_simp [hn]
  ring

theorem target_partial_log {f:Plane→ℝ}{z:Plane}(hf:DifferentiableAt ℝ f z)
    (hn:f z≠0)(i:Fin 2):
    D i (fun x=>Real.log (f x)) z=D i f z/f z:=by
  change (fderiv ℝ (Real.log ∘ f) z) (stdBasis i)=_
  rw [((Real.hasDerivAt_log hn).comp_hasFDerivAt z hf.hasFDerivAt).fderiv]
  simp [partialDeriv,div_eq_mul_inv,mul_comm]

theorem target_partial_exp {f:Plane→ℝ}{z:Plane}(hf:DifferentiableAt ℝ f z)(i:Fin 2):
    D i (fun x=>Real.exp (f x)) z=Real.exp (f z)*D i f z:=by
  change (fderiv ℝ (Real.exp ∘ f) z) (stdBasis i)=_
  rw [((Real.hasDerivAt_exp _).comp_hasFDerivAt z hf.hasFDerivAt).fderiv]
  simp [partialDeriv]

private def δ (i j:Fin 2):ℝ := if i=j then 1 else 0

private def shift (c:ℝ)(i:Fin 2)(z:Plane):ℝ := z i-(if i=0 then 0 else c)

private theorem shift_diff (c:ℝ)(i:Fin 2)(z:Plane):DifferentiableAt ℝ (shift c i) z:=
  (target_coord_diff i z).sub_const _

private theorem shift_partial (c:ℝ)(i j:Fin 2)(z:Plane):
    D i (shift c j) z=δ i j:=by
  unfold shift δ
  rw [partialDeriv_sub (target_coord_diff j z) (differentiableAt_const _),partialDeriv_const,sub_zero,partialDeriv_coord]

theorem targetR_diff (c:ℝ)(z:Plane):DifferentiableAt ℝ (targetR c) z:=
  ((target_coord_diff 0 z).pow 2).add (((target_coord_diff 1 z).sub_const c).pow 2)

private theorem R_partial (c:ℝ)(i:Fin 2)(z:Plane):
    D i (targetR c) z=2*shift c i z:=by
  unfold targetR
  have h0:DifferentiableAt ℝ (fun x:Plane=>(x 0)^2) z:=(target_coord_diff 0 z).pow 2
  have h1:DifferentiableAt ℝ (fun x:Plane=>(x 1-c)^2) z:=((target_coord_diff 1 z).sub_const c).pow 2
  rw [partialDeriv_add h0 h1,
    partialDeriv_sq (target_coord_diff 0 z),partialDeriv_sq ((target_coord_diff 1 z).sub_const c),
    partialDeriv_sub (target_coord_diff 1 z) (differentiableAt_const c),partialDeriv_const,sub_zero,
    partialDeriv_coord,partialDeriv_coord]
  fin_cases i <;> simp [shift]

theorem targetBusemann_diff (c:ℝ){z:Plane}(hz:0<z 0):
    DifferentiableAt ℝ (targetBusemann c) z:=
  (target_log_diff (targetR_diff c z) (targetR_pos c hz).ne').sub
    (target_log_diff (target_coord_diff 0 z) hz.ne')

theorem targetBusemann_smoothOn (c:ℝ):ContDiffOn ℝ ∞ (targetBusemann c) targetPositive:=by
  have hX:ContDiff ℝ ∞ (fun z:Plane=>z 0):=(EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff
  have hY:ContDiff ℝ ∞ (fun z:Plane=>z 1):=(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  have hR:ContDiff ℝ ∞ (targetR c):=(hX.pow 2).add ((hY.sub contDiff_const).pow 2)
  exact (hR.contDiffOn.log (fun z hz=>(targetR_pos c hz).ne')).sub
    (hX.contDiffOn.log (fun z hz=>(show 0<z 0 from hz).ne'))

theorem targetBusemann_eq_neg_logP (c:ℝ){z:Plane}(hz:0<z 0):
    targetBusemann c z= -Real.log (targetP c z):=by
  unfold targetBusemann targetP
  rw [Real.log_div hz.ne' (targetR_pos c hz).ne']
  ring

private theorem b_partial (c:ℝ){z:Plane}(hz:0<z 0)(i:Fin 2):
    D i (targetBusemann c) z=2*shift c i z/targetR c z-δ i 0/z 0:=by
  unfold targetBusemann
  rw [partialDeriv_sub (target_log_diff (targetR_diff c z) (targetR_pos c hz).ne')
    (target_log_diff (target_coord_diff 0 z) hz.ne'),
    target_partial_log (targetR_diff c z) (targetR_pos c hz).ne',
    target_partial_log (target_coord_diff 0 z) hz.ne',R_partial,partialDeriv_coord]
  rfl

theorem targetBusemann_partial_zero (c:ℝ){z:Plane}(hz:0<z 0):
    D 0 (targetBusemann c) z=2*z 0/targetR c z-1/z 0:=by
  rw [b_partial c hz]
  simp [δ,shift]

theorem targetBusemann_partial_one (c:ℝ){z:Plane}(hz:0<z 0):
    D 1 (targetBusemann c) z=2*(z 1-c)/targetR c z:=by
  rw [b_partial c hz]
  simp [δ,shift]

theorem targetBusemann_partial_diff (c:ℝ){z:Plane}(hz:0<z 0)(j:Fin 2):
    DifferentiableAt ℝ (D j (targetBusemann c)) z:=by
  let g:=fun x:Plane=>2*shift c j x/targetR c x-δ j 0/x 0
  have E:D j (targetBusemann c)=ᶠ[𝓝 z]g:=
    (show ∀ᶠ x in 𝓝 z,x∈targetPositive from targetPositive_open.mem_nhds hz).mono
      (fun x hx=>b_partial c hx j)
  have hshift:DifferentiableAt ℝ (fun x=>2*shift c j x) z:=(shift_diff c j z).const_mul _
  exact ((target_div_diff hshift (targetR_diff c z) (targetR_pos c hz).ne').sub
    (target_div_diff (differentiableAt_const _) (target_coord_diff 0 z) hz.ne')).congr_of_eventuallyEq E

private theorem b_second (c:ℝ){z:Plane}(hz:0<z 0)(i j:Fin 2):
    D i (D j (targetBusemann c)) z=
      2*δ i j/targetR c z-4*shift c i z*shift c j z/(targetR c z)^2+
      δ i 0*δ j 0/(z 0)^2:=by
  let g:=fun x:Plane=>2*shift c j x/targetR c x-δ j 0/x 0
  have E:D j (targetBusemann c)=ᶠ[𝓝 z]g:=
    (show ∀ᶠ x in 𝓝 z,x∈targetPositive from targetPositive_open.mem_nhds hz).mono
      (fun x hx=>b_partial c hx j)
  rw [target_partial_eq_of_germ E]
  unfold g
  have hd:=targetR_diff c z
  have hn:targetR c z≠0:=(targetR_pos c hz).ne'
  have hshift: DifferentiableAt ℝ (fun x=>2*shift c j x) z:=
    (shift_diff c j z).const_mul _
  have hcoord:=target_coord_diff 0 z
  have hconst:DifferentiableAt ℝ (fun _:Plane=>δ j 0) z:=differentiableAt_const _
  rw [partialDeriv_sub (target_div_diff hshift hd hn) (target_div_diff hconst hcoord hz.ne'),
    target_partial_div hshift hd hn,target_partial_div hconst hcoord hz.ne',
    partialDeriv_smul (shift_diff c j z),shift_partial,R_partial,partialDeriv_const,partialDeriv_coord]
  unfold δ
  field_simp [hn,hz.ne']
  ring

private theorem metric_partial {z:Plane}(hz:0<z 0)(i j k:Fin 2):
    D i (fun p=>targetMetric p j k) z= -2*δ i 0*δ j k*(z 0)⁻¹^3:=by
  by_cases e:j=k
  · subst k
    have H:(fun p=>targetMetric p j j)=(fun p:Plane=>(p 0)⁻¹^2):=by
      funext p;simp [targetMetric]
    rw [H,partialDeriv_sq (target_inv_diff (target_coord_diff 0 z) hz.ne'),
      target_partial_inv (target_coord_diff 0 z) hz.ne',partialDeriv_coord]
    by_cases hi:i=0 <;> simp [δ,hi]
    ring
  · have H:(fun p=>targetMetric p j k)=(fun _ :Plane=>0):=by
      funext p;simp [targetMetric,e]
    rw [H,partialDeriv_const]
    simp [δ,e]

private theorem christoffel_formula {z:Plane}(hz:0<z 0)(k i j:Fin 2):
    targetChristoffel z k i j=(-δ i 0*δ k j-δ j 0*δ k i+δ k 0*δ i j)/(z 0):=by
  unfold targetChristoffel christoffel
  simp_rw [metric_partial hz,targetMetric_inv hz]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [δ,Matrix.diagonal_apply] <;>
    field_simp [hz.ne']

/-- The actual coordinate connection coefficients of the half-plane metric. -/
theorem targetChristoffel_components {z:Plane}(hz:0<z 0)(k i j:Fin 2):
    targetChristoffel z k i j=
      (-(if i=0 then (1:ℝ) else 0)*(if k=j then 1 else 0)-
        (if j=0 then 1 else 0)*(if k=i then 1 else 0)+
        (if k=0 then 1 else 0)*(if i=j then 1 else 0))/(z 0):=by
  simpa only [δ] using christoffel_formula hz k i j

/-- Covector contraction using the genuine inverse metric. -/
theorem targetGradientPair_eq (f g:Plane→ℝ){z:Plane}(hz:0<z 0):
    targetGradientPair f g z=(z 0)^2*(D 0 f z*D 0 g z+D 1 f z*D 1 g z):=by
  unfold targetGradientPair
  rw [targetMetric_inv hz]
  simp [Fin.sum_univ_two,Matrix.diagonal_apply]
  ring

/-- Metric contraction on a genuine coordinate tangent vector. -/
theorem targetQuadratic_metric (z v:Plane):
    targetQuadratic (targetMetric z) v=(z 0)⁻¹^2*((v 0)^2+(v 1)^2):=by
  unfold targetQuadratic targetMetric
  simp [Fin.sum_univ_two,Matrix.diagonal_apply]
  ring

theorem targetBusemann_hessian (c:ℝ){z:Plane}(hz:0<z 0)(i j:Fin 2):
    targetHessian (targetBusemann c) z i j=
      targetMetric z i j-D i (targetBusemann c) z*D j (targetBusemann c) z:=by
  unfold targetHessian
  rw [b_second c hz]
  simp_rw [christoffel_formula hz,b_partial c hz]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two,δ,shift,targetMetric] <;>
    unfold targetR <;> field_simp [hz.ne',(targetR_pos c hz).ne',show (z 0)^2+(z 1-c)^2≠0 from (targetR_pos c hz).ne'] <;> ring

theorem targetBusemann_gradient_pair_gap (c d:ℝ){z:Plane}(hz:0<z 0):
    1-targetGradientPair (targetBusemann c) (targetBusemann d) z=
      2*(z 0)^2*(c-d)^2/(targetR c z*targetR d z):=by
  unfold targetGradientPair
  simp_rw [targetMetric_inv hz,b_partial c hz,b_partial d hz]
  simp [Fin.sum_univ_two,δ,shift,Matrix.diagonal_apply]
  unfold targetR
  field_simp [hz.ne',show (z 0)^2+(z 1-c)^2≠0 from (targetR_pos c hz).ne',
    show (z 0)^2+(z 1-d)^2≠0 from (targetR_pos d hz).ne']
  ring

theorem targetBusemann_gradient_unit (c:ℝ){z:Plane}(hz:0<z 0):
    targetGradientPair (targetBusemann c) (targetBusemann c) z=1:=by
  have H:=targetBusemann_gradient_pair_gap c c hz
  simp only [sub_self,zero_pow (by decide:2≠0),mul_zero,zero_div] at H
  linarith only [H]

theorem targetBusemann_quadratic_complement (c:ℝ){z:Plane}(hz:0<z 0)(v:Plane):
    targetQuadratic (targetMetric z) v-(targetDerivative (targetBusemann c) z v)^2=
      (2*z 0*(z 1-c)*v 0+((z 1-c)^2-(z 0)^2)*v 1)^2/((z 0)^2*(targetR c z)^2):=by
  unfold targetQuadratic targetDerivative
  simp_rw [b_partial c hz]
  simp [Fin.sum_univ_two,targetMetric,δ,shift,Matrix.diagonal_apply]
  unfold targetR
  field_simp [hz.ne',show (z 0)^2+(z 1-c)^2≠0 from (targetR_pos c hz).ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
