/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SweepLayers
import Mathlib.Tactic

/-! # Variational bounded transform of the single-link Dirichlet operator

All operators here are bounded operators on a complex Hilbert space.
The resolvent is the genuine inverse of I+D, which is invertible
because D is positive. The variational minimum is attained.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset ContinuousLinearMap
open scoped InnerProductSpace
namespace TruthMines.Results.YangMills4DMassGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def sweepQuadratic (D:H→L[ℂ]H)(f:H):ℝ:=(⟪f,D f⟫_ℂ).re

omit [CompleteSpace H] in
private theorem re_inner_self (f:H):(⟪f,f⟫_ℂ).re=‖f‖^2:=
  (norm_sq_eq_re_inner (𝕜:=ℂ) f).symm

omit [CompleteSpace H] in
private theorem re_inner_flip (f g:H):(⟪f,g⟫_ℂ).re=(⟪g,f⟫_ℂ).re:=
  inner_re_symm (𝕜:=ℂ) f g

def linkDirichlet (P:ℕ→H→L[ℂ]H)(N:ℕ):H→L[ℂ]H:=
  ∑j∈range N, (1-P j)

theorem linkDirichlet_nonneg (P:ℕ→H→L[ℂ]H)(N:ℕ)
    (hP:∀j<N,IsStarProjection (P j)):0≤linkDirichlet P N:=by
  unfold linkDirichlet
  exact sum_nonneg (fun j hj=>(hP j (mem_range.mp hj)).one_sub.nonneg)

theorem linkDirichlet_form (P:ℕ→H→L[ℂ]H)(N:ℕ)
    (hP:∀j<N,IsStarProjection (P j))(f:H):
    sweepQuadratic (linkDirichlet P N) f=∑j∈range N,‖f-P j f‖^2:=by
  unfold sweepQuadratic linkDirichlet
  simp only [_root_.sum_apply,inner_sum,Complex.re_sum]
  refine sum_congr rfl fun j hj=>?_
  rw [projection_inner_defect (hP j (mem_range.mp hj)).one_sub]
  simp only [sub_apply,one_apply_eq_self,re_inner_self]

omit [CompleteSpace H] in
theorem sweepQuadratic_nonneg {D:H→L[ℂ]H}(hD:0≤D)(f:H):
    0≤sweepQuadratic D f:=
  (nonneg_iff_isPositive.mp hD).re_inner_nonneg_right f

omit [CompleteSpace H] in
private theorem sweepQuadratic_add {D:H→L[ℂ]H}(hD:0≤D)(f g:H):
    sweepQuadratic D (f+g)=sweepQuadratic D f+sweepQuadratic D g+
      2*(⟪g,D f⟫_ℂ).re:=by
  have heq: (⟪f,D g⟫_ℂ).re=(⟪g,D f⟫_ℂ).re:=by
    rw [←(nonneg_iff_isPositive.mp hD).inner_left_eq_inner_right f g]
    exact re_inner_flip _ _
  unfold sweepQuadratic
  simp only [map_add,inner_add_left,inner_add_right,Complex.add_re]
  linarith

/-- The exact bounded transform D(I+D)⁻¹. -/
def sweepBoundedTransform (D:H→L[ℂ]H):H→L[ℂ]H:=
  D*Ring.inverse (1+D)

/-- Exact minimizer and lower bound for the quadratic energy. -/
theorem sweepBoundedTransform_variational {D:H→L[ℂ]H}(hD:0≤D)(f:H):
    let x:=Ring.inverse (1+D) f
    sweepQuadratic (sweepBoundedTransform D) f=‖f-x‖^2+sweepQuadratic D x ∧
      ∀g:H,sweepQuadratic (sweepBoundedTransform D) f≤‖f-g‖^2+sweepQuadratic D g:=by
  let x:=Ring.inverse (1+D) f
  have hunit:IsUnit (1+D):=
    (isStrictlyPositive_one.of_le (le_add_of_nonneg_right hD)).isUnit
  have hx:=congrArg (fun A:H→L[ℂ]H=>A f) (Ring.mul_inverse_cancel (1+D) hunit)
  change x+D x=f at hx
  have hDx:D x=f-x:=by rw [←hx];abel
  have hVal:sweepQuadratic (sweepBoundedTransform D) f=‖D x‖^2+sweepQuadratic D x:=by
    change (⟪f,D x⟫_ℂ).re=_
    nth_rw 1 [←hx]
    simp only [inner_add_left,Complex.add_re,re_inner_self,sweepQuadratic]
    ring
  refine ⟨by rw [hVal,hDx],?_⟩
  intro g
  let z:=g-x
  have hg:g=x+z:=by dsimp [z];abel
  have hfg:f-g=D x-z:=by rw [hg,←hx];abel
  have Hnorm:‖D x-z‖^2=‖D x‖^2-2*(⟪D x,z⟫_ℂ).re+‖z‖^2:=
    norm_sub_sq (𝕜:=ℂ) _ _
  have Hform:=sweepQuadratic_add hD x z
  rw [hVal,hfg,hg,Hform,Hnorm,re_inner_flip (D x) z]
  linarith [sq_nonneg ‖z‖,sweepQuadratic_nonneg hD z]

theorem twoSweepDefect_nonneg_of_contract (T0 T1:H→L[ℂ]H)
    (h0:∀f:H,‖T0 f‖≤‖f‖)(h1:∀f:H,‖T1 f‖≤‖f‖):
    0≤twoSweepDefect T0 T1:=by
  apply nonneg_iff_isPositive.mpr
  rw [isPositive_def']
  constructor
  · show star (twoSweepDefect T0 T1)=twoSweepDefect T0 T1
    simp [twoSweepDefect,star_mul]
  · intro f
    change 0≤RCLike.re ⟪twoSweepDefect T0 T1 f,f⟫_ℂ
    rw [inner_re_symm]
    change 0≤(⟪f,twoSweepDefect T0 T1 f⟫_ℂ).re
    rw [twoSweepDefect_form]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (h0 f) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h1 f) 2]

private theorem sweepQuadratic_sqrt {D:H→L[ℂ]H}(hD:0≤D)(f:H):
    sweepQuadratic D f=‖CFC.sqrt D f‖^2:=by
  have H:star (CFC.sqrt D)*CFC.sqrt D=D:=by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq,CFC.sqrt_mul_sqrt_self D]
  unfold sweepQuadratic
  nth_rw 1 [←H]
  rw [mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_right,re_inner_self]

/-- Combining a Dirichlet upper bound with the saturated bound I/2
gives the factor 5/2 after actual resolvent minimization. -/
theorem boundedTransform_upper_of_forms {D L:H→L[ℂ]H}(hD:0≤D)(hL:0≤L)
    (hLD:∀f:H,sweepQuadratic L f≤2*sweepQuadratic D f)
    (hLH:∀f:H,sweepQuadratic L f≤‖f‖^2/2)(f:H):
    sweepQuadratic L f≤(5/2)*sweepQuadratic (sweepBoundedTransform D) f:=by
  let g:=Ring.inverse (1+D) f
  let h:=f-g
  let S:=CFC.sqrt L
  have hfg:f=g+h:=by dsimp [h];abel
  have hnorm:‖S f‖≤‖S g‖+‖S h‖:=by
    nth_rw 1 [hfg]
    rw [map_add]
    exact norm_add_le _ _
  have H1:‖S g‖^2≤2*sweepQuadratic D g:=by
    rw [←sweepQuadratic_sqrt hL];exact hLD g
  have H2:‖S h‖^2≤‖h‖^2/2:=by
    rw [←sweepQuadratic_sqrt hL];exact hLH h
  have hVar: sweepQuadratic (sweepBoundedTransform D) f=‖h‖^2+sweepQuadratic D g:=
    (sweepBoundedTransform_variational hD f).1
  rw [sweepQuadratic_sqrt hL,hVar]
  calc
    _≤(‖S g‖+‖S h‖)^2:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _≤(5/4)*‖S g‖^2+5*‖S h‖^2:=by nlinarith only [sq_nonneg (‖S g‖/2-2*‖S h‖)]
    _≤_:=by linarith only [H1,H2]

end TruthMines.Results.YangMills4DMassGap
