/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic

/-! # A genuine scalar differential lower bound on Riemannian distance

The real-valued function is integrated along actual C¹ paths in the
given model with corners. The tangent norm is the supplied genuine
Riemannian bundle norm. A short-path contradiction then gives the
lower bound for the actual infimum of path lengths.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff ENNReal Topology Bundle

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian

variable {E H M:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
  [TopologicalSpace H][TopologicalSpace M][ChartedSpace H M]
  (I:ModelWithCorners ℝ E H)[IsManifold I 1 M]
  [RiemannianBundle (fun z:M=>TangentSpace I z)]
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A true scalar differential bound controls the distance associated
to the actual Riemannian length structure, in the original model. -/
theorem riemannianEDist_lower_of_scalar_differential (f:M→ℝ)(hf:ContMDiff I IR 1 f)
    {c:ℝ}(hc:0<c)(h:∀z:M,∀u:TangentSpace I z,c*|mvfderiv I f z u|≤‖u‖)
    (x y:M):ENNReal.ofReal (c*|f y-f x|)≤riemannianEDist I x y:=by
  by_contra! H
  obtain ⟨γ,hγ0,hγ1,hγ,hγL,_,_⟩:=exists_lt_locally_constant_of_riemannianEDist_lt H
    (show (0:ℝ)<1 by norm_num)
  let g:=f∘γ
  let F:=fun t:ℝ=>c*g t
  have hg:ContDiff ℝ 1 g:=contMDiff_iff_contDiff.mp (hf.comp hγ)
  have hF:ContDiff ℝ 1 F:=contDiff_const.mul hg
  have hder(t:ℝ):deriv g t=mvfderiv I f (γ t) (mfderiv IR I γ t 1):=by
    have D:=mvfderiv_comp_apply t (hf.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) (1:TangentSpace IR t)
    rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply] at D
    change fderiv ℝ (f∘γ) t 1=mvfderiv I f (γ t) (mfderiv IR I γ t 1) at D
    rw [fderiv_apply_one_eq_deriv] at D
    exact D
  have hFder(t:ℝ):deriv F t=c*deriv g t:=
    ((hg.differentiable (by simp) t).hasDerivAt.const_mul c).deriv
  have hNorm(t:ℝ):‖deriv F t‖ₑ≤‖mfderiv IR I γ t 1‖ₑ:=by
    rw [hFder,hder,Real.enorm_eq_ofReal_abs,abs_mul,abs_of_nonneg hc.le,←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h (γ t) (mfderiv IR I γ t 1))
  have hE:ENNReal.ofReal (c*|f y-f x|)=‖F 1-F 0‖ₑ:=by
    rw [Real.enorm_eq_ofReal_abs]
    change _=ENNReal.ofReal |c*f (γ 1)-c*f (γ 0)|
    rw [hγ1,hγ0,←mul_sub,abs_mul,abs_of_nonneg hc.le]
  have hLower:ENNReal.ofReal (c*|f y-f x|)≤pathELength I γ 0 1:=by
    rw [hE,pathELength_eq_lintegral_mfderiv_Icc]
    exact (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hF.contDiffOn zero_le_one).trans
      (lintegral_mono hNorm)
  exact (not_lt_of_ge hLower) hγL

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
end
