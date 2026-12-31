/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalGeometry
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Actual ambient calculus of the normalized zonal coordinate -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set InnerProductSpace
open scoped ContDiff Laplacian Topology RealInnerProductSpace BigOperators

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual affine line for directional derivatives. -/
def ambientLine (x e : E) (t : ℝ) : E := x+t • e

theorem ambientLine_hasDerivAt (x e : E) (t : ℝ) : HasDerivAt (ambientLine x e) e t := by
  rw [show ambientLine x e = ((fun _ : ℝ => x) + fun y => id y • e) from rfl]
  simpa only [zero_add,one_smul] using (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const e)

theorem ambientLine_contDiff (x e : E) : ContDiff ℝ ω (ambientLine x e) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- The true second directional derivative is the Hessian evaluation. -/
theorem ambientLine_second {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (e : E) :
    iteratedDeriv 2 (f ∘ ambientLine x e) 0 = iteratedFDeriv ℝ 2 f x (fun _ => e) := by
  have h0 : ambientLine x e 0 = x := by simp [ambientLine]
  have hd : deriv (ambientLine x e) = fun _ => e := funext fun t => (ambientLine_hasDerivAt x e t).deriv
  have h2 : iteratedDeriv 2 (ambientLine x e) 0 = 0 := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hd,deriv_const]
  rw [iteratedDeriv_vcomp_two (by rwa [h0]) ((ambientLine_contDiff x e).of_le (by simp)).contDiffAt,
    h0,hd,h2,map_zero,add_zero]

private theorem normLine_hasDerivAt (x e : E) (t : ℝ) (hx : ambientLine x e t ≠ 0) :
    HasDerivAt (fun t => ‖ambientLine x e t‖)
      (⟪ambientLine x e t,e⟫_ℝ / ‖ambientLine x e t‖) t := by
  have h := (ambientLine_hasDerivAt x e t).norm_sq
  have hr : 0 < ‖ambientLine x e t‖ := norm_pos_iff.mpr hx
  have hh := (Real.hasDerivAt_sqrt (show ‖ambientLine x e t‖^2 ≠ 0 by positivity)).comp t h
  rw [show (Real.sqrt ∘ fun y => ‖ambientLine x e y‖^2) = fun y => ‖ambientLine x e y‖ from
    funext fun y => Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at hh
  convert hh using 1
  field_simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "Z" => ZonalSpace V

/-- The actual unit axial vector. -/
def axisUnit : Z := WithLp.toLp 2 ((1:ℝ),(0:V))

@[simp] theorem axisUnit_inner (z : Z) : ⟪axisUnit,z⟫_ℝ = z.fst := by
  simp [axisUnit,WithLp.prod_inner_apply]

omit [InnerProductSpace ℝ V] in
@[simp] theorem axisUnit_norm : ‖(axisUnit : Z)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [axisUnit]

theorem zonalCos_smooth {x : Z} (hx : x ≠ 0) : ContDiffAt ℝ ∞ zonalCos x :=
  (WithLp.fstL 2 ℝ ℝ V).contDiff.contDiffAt.div (contDiffAt_norm ℝ hx) (norm_pos_iff.mpr hx).ne'

private theorem axisLine_hasDerivAt (x e : Z) (t : ℝ) :
    HasDerivAt (fun t => (ambientLine x e t).fst) e.fst t :=
  ((WithLp.fstL 2 ℝ ℝ V).hasFDerivAt).comp_hasDerivAt t (ambientLine_hasDerivAt x e t)

private theorem innerLine_hasDerivAt (x e : E) (t : ℝ) :
    HasDerivAt (fun t => ⟪ambientLine x e t,e⟫_ℝ) (‖e‖^2) t := by
  have h := ((innerSL ℝ e).hasFDerivAt).comp_hasDerivAt t (ambientLine_hasDerivAt x e t)
  convert h using 1
  · funext t
    exact real_inner_comm _ _
  · exact (real_inner_self_eq_norm_sq _).symm

/-- First directional derivative of the true normalized coordinate. -/
theorem zonalCos_line_first (x e : Z) (t : ℝ) (hx : ambientLine x e t ≠ 0) :
    HasDerivAt (zonalCos ∘ ambientLine x e)
      (e.fst/‖ambientLine x e t‖-
        (ambientLine x e t).fst*⟪ambientLine x e t,e⟫_ℝ/‖ambientLine x e t‖^3) t := by
  have hr : 0 < ‖ambientLine x e t‖ := norm_pos_iff.mpr hx
  have h := (axisLine_hasDerivAt x e t).div (normLine_hasDerivAt x e t hx) hr.ne'
  have he : (e.fst*‖ambientLine x e t‖-(ambientLine x e t).fst*(⟪ambientLine x e t,e⟫_ℝ/‖ambientLine x e t‖))/‖ambientLine x e t‖^2 =
      e.fst/‖ambientLine x e t‖-(ambientLine x e t).fst*⟪ambientLine x e t,e⟫_ℝ/‖ambientLine x e t‖^3 := by
    field_simp
  rw [← he]
  exact h

/-- True second derivative of the normalized coordinate. -/
theorem zonalCos_line_second (x e : Z) (hx : x ≠ 0) :
    iteratedDeriv 2 (zonalCos ∘ ambientLine x e) 0 =
      -2*e.fst*⟪x,e⟫_ℝ/‖x‖^3 - x.fst*‖e‖^2/‖x‖^3 +
        3*x.fst*(⟪x,e⟫_ℝ)^2/‖x‖^5 := by
  have h0 : ambientLine x e 0 = x := by simp [ambientLine]
  have hx0 : ambientLine x e 0 ≠ 0 := by rwa [h0]
  have hr := norm_pos_iff.mpr hx0
  let g : ℝ → ℝ := fun t => e.fst/‖ambientLine x e t‖-
    (ambientLine x e t).fst*⟪ambientLine x e t,e⟫_ℝ/‖ambientLine x e t‖^3
  have he : deriv (zonalCos ∘ ambientLine x e) =ᶠ[𝓝 0] g := by
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), ambientLine x e t ≠ 0 :=
      ((isOpen_ne : IsOpen {x : Z | x ≠ 0}).preimage (ambientLine_contDiff x e).continuous).mem_nhds hx0
    filter_upwards [hn] with t ht
    exact (zonalCos_line_first x e t ht).deriv
  have h₁ := (hasDerivAt_const 0 e.fst).div (normLine_hasDerivAt x e 0 hx0) hr.ne'
  have h₂ := ((axisLine_hasDerivAt x e 0).mul (innerLine_hasDerivAt x e 0)).div
    ((normLine_hasDerivAt x e 0 hx0).pow 3) (pow_ne_zero _ hr.ne')
  have hd := (h₁.sub h₂).deriv
  change iteratedDeriv (1+1) (zonalCos ∘ ambientLine x e) 0 = _
  rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  change deriv g 0 = _
  rw [show g = ((fun _ : ℝ=> e.fst) / fun t=> ‖ambientLine x e t‖) -
    ((fun t=>(ambientLine x e t).fst) * fun t=>⟪ambientLine x e t,e⟫_ℝ) /
      (fun t=> ‖ambientLine x e t‖)^3 from rfl, hd]
  simp only [Pi.pow_apply,Pi.mul_apply]
  rw [h0] at hr ⊢
  field_simp [hr.ne']
  ring

theorem zonalCos_fderiv_apply (x e : Z) (hx : x ≠ 0) :
    fderiv ℝ zonalCos x e = e.fst/‖x‖-x.fst*⟪x,e⟫_ℝ/‖x‖^3 := by
  have h := (zonalCos_smooth hx).differentiableAt (by simp)
  have h0 : ambientLine x e 0=x := by simp [ambientLine]
  have hh : HasFDerivAt zonalCos (fderiv ℝ zonalCos x) (ambientLine x e 0) := h0.symm ▸ h.hasFDerivAt
  have hd := hh.comp_hasDerivAt 0 (ambientLine_hasDerivAt x e 0)
  have hd' := (zonalCos_line_first x e 0 (by simpa [ambientLine] using hx)).deriv
  rw [h0] at hd'
  exact hd.deriv.symm.trans hd'

private theorem basis_axis_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Z) :
    ∑ i, (b i).fst^2 = 1 := by
  have h := b.sum_sq_norm_inner_left (axisUnit : Z)
  simpa only [axisUnit_inner,Real.norm_eq_abs,sq_abs,axisUnit_norm,one_pow] using h

private theorem basis_inner_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Z) (x : Z) :
    ∑ i, ⟪x,b i⟫_ℝ^2 = ‖x‖^2 := by
  simpa [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_left x

private theorem basis_axis_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Z) (x : Z) :
    ∑ i, (b i).fst * ⟪x,b i⟫_ℝ = x.fst := by
  have h := b.sum_inner_mul_inner (axisUnit : Z) x
  simpa only [axisUnit_inner,show ∀ i, ⟪b i,x⟫_ℝ = ⟪x,b i⟫_ℝ from fun i => real_inner_comm _ _] using h

/-- Squared gradient trace in any actual orthonormal basis. -/
theorem zonalCos_gradient_square_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Z) {x : Z} (hx : x ≠ 0) :
    (∑ i, (fderiv ℝ zonalCos x (b i))^2) = (1-zonalCos x^2)/‖x‖^2 := by
  have hr := norm_pos_iff.mpr hx
  simp_rw [zonalCos_fderiv_apply _ _ hx]
  calc
    _ = ∑ i, ((b i).fst^2/‖x‖^2 -
        (2*x.fst/‖x‖^4)*((b i).fst*⟪x,b i⟫_ℝ) +
        x.fst^2/‖x‖^6*⟪x,b i⟫_ℝ^2) := by
      exact Finset.sum_congr rfl fun i _ => by field_simp; ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum,
        basis_axis_sq,basis_axis_inner,basis_inner_sq,zonalCos]
      field_simp
      ring

/-- Trace of the actual ambient Hessian in any orthonormal basis. -/
theorem zonalCos_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Z)
    {x : Z} (hx : x ≠ 0) :
    (∑ i, iteratedFDeriv ℝ 2 zonalCos x (fun _ => b i)) =
      -((Fintype.card ι:ℝ)-1)*zonalCos x/‖x‖^2 := by
  have hr := norm_pos_iff.mpr hx
  simp_rw [← ambientLine_second ((zonalCos_smooth hx).of_le (by simp)),zonalCos_line_second _ _ hx]
  have hn (i : ι) : ‖b i‖^2=1 := by simp
  simp only [hn,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he₁ : ∑ i, -2*(b i).fst*⟪x,b i⟫_ℝ/‖x‖^3 = (-2/‖x‖^3)*x.fst := by
    rw [← basis_axis_inner b x,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have he₂ : ∑ i, 3*x.fst*⟪x,b i⟫_ℝ^2/‖x‖^5 = (3*x.fst/‖x‖^5)*‖x‖^2 := by
    rw [← basis_inner_sq b x,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he₁,he₂,zonalCos]
  field_simp
  ring

/-- The zonal Hessian chain rule for arbitrary nonnegative integer powers. -/
theorem zonalPow_hessian (a : ℕ) {x : Z} (hx : x ≠ 0) (e : Z) :
    iteratedFDeriv ℝ 2 (fun y : Z => zonalCos y^a) x (fun _=>e) =
      (a:ℝ)*((a:ℝ)-1)*zonalCos x^(a-2)*(fderiv ℝ zonalCos x e)^2 +
        (a:ℝ)*zonalCos x^(a-1)*iteratedFDeriv ℝ 2 zonalCos x (fun _=>e) := by
  have h0 : ambientLine x e 0=x := by simp [ambientLine]
  have hq : ContDiffAt ℝ 2 zonalCos x := (zonalCos_smooth hx).of_le (by simp)
  have hq' : ContDiffAt ℝ 2 zonalCos (ambientLine x e 0) := h0.symm ▸ hq
  have hl : ContDiffAt ℝ 2 (ambientLine x e) 0 := ((ambientLine_contDiff x e).of_le (by simp)).contDiffAt
  have hcomp := hq'.comp 0 hl
  have hp : ContDiffAt ℝ 2 (fun t : ℝ => t^a) (zonalCos (ambientLine x e 0)) :=
    (contDiff_id.pow a).contDiffAt
  have hd := hq'.differentiableAt (by simp)
  have hd' := (hd.hasFDerivAt.comp_hasDerivAt 0 (ambientLine_hasDerivAt x e 0)).deriv
  rw [h0] at hd'
  rw [← ambientLine_second (hq.pow a),
    show ((fun y : Z=>zonalCos y^a) ∘ ambientLine x e) =
      (fun t : ℝ=>t^a) ∘ (zonalCos ∘ ambientLine x e) from rfl,
    iteratedDeriv_comp_two (g := fun t : ℝ=>t^a) (f := zonalCos ∘ ambientLine x e) (x := 0) hp hcomp,iteratedDeriv_pow,Nat.cast_descFactorial_two,
    show deriv (fun t : ℝ=>t^a) ((zonalCos ∘ ambientLine x e) 0) =
      (a:ℝ)*((zonalCos ∘ ambientLine x e) 0)^(a-1) from (hasDerivAt_pow a _).deriv,
    hd',ambientLine_second hq]
  simp only [Function.comp_apply,h0]

/-- The actual zonal spherical differential expression follows by the
ambient trace, with the true dimension coefficient. -/
theorem zonalPow_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Z)
    (a : ℕ) {x : Z} (hx : x ≠ 0) :
    ‖x‖^2*(∑ i, iteratedFDeriv ℝ 2 (fun y : Z=>zonalCos y^a) x (fun _=>b i)) =
      (a:ℝ)*((a:ℝ)-1)*zonalCos x^(a-2) -
        (a:ℝ)*((a:ℝ)+(Fintype.card ι:ℝ)-2)*zonalCos x^a := by
  simp_rw [zonalPow_hessian a hx]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    zonalCos_gradient_square_sum b hx,zonalCos_laplacian b hx]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  cases a with
  | zero => simp
  | succ a =>
    cases a with
    | zero => norm_num; field_simp; ring
    | succ a =>
      rw [show a.succ.succ-2=a by omega,
        show a.succ.succ-1=a.succ by omega,
        show zonalCos x^a.succ.succ=zonalCos x^a*zonalCos x^2 by rw [← pow_add],
        pow_succ (zonalCos x) a]
      field_simp
      ring

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
