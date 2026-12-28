module

public import TruthMines.Results.VacuumPastContinuation.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of the variable radius and the displaced graph -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

namespace Margin

variable (W : Margin G)

theorem low_smooth (h : Near S x) : ContDiffAt ℝ ∞ S.low x :=
  (contDiffAt_id.norm ℝ h.1).div_const _

theorem low_bound (S : Stage O) (x v : Space) : |fderiv ℝ S.low x v| ≤ ‖v‖ := by
  have hk := S.kpos
  have hl : LipschitzWith 1 S.low := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro y z
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,Stage.low,Stage.low,← sub_div,
      abs_div,abs_of_pos (by positivity : 0 < 2*S.K)]
    exact (div_le_self (abs_nonneg _) (by linarith [S.large])).trans (abs_norm_sub_norm_le _ _)
  have hff : ‖fderiv ℝ S.low x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hl
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hff)

theorem radius_smooth (h : Near S x) : ContDiffAt ℝ ∞ W.radius x :=
  ((W.sm h.low.1).comp x (low_smooth h)).pow 2

theorem radius_d (h : Near S x) (v : Space) :
    |fderiv ℝ W.radius x v| ≤ W.w (W.center x) * ‖v‖ := by
  have hd := (((W.sm h.low.1).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt x
    ((low_smooth h).differentiableAt (by simp)).hasFDerivAt).pow 2
  unfold radius
  change |fderiv ℝ (fun y => (W.w ∘ S.low) y ^ (2:ℕ)) x v| ≤ _
  rw [hd.fderiv]
  simp only [Function.comp_apply,smul_apply,nsmul_eq_mul,Nat.cast_ofNat,
    Nat.reduceSub,pow_one,smul_eq_mul]
  simp only [abs_mul,abs_of_pos (W.pos _ h.low.1),abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (W.inc _ h.low.1)]
  have hm := W.mono h.low.1 (W.center_compare h).1
  rw [← mul_assoc]
  refine mul_le_mul ?_ (low_bound _ _ _) (abs_nonneg _) (W.pos _ (W.range h).1).le
  linarith [mul_le_mul_of_nonneg_left (W.speed _ h.low.1) (W.pos _ h.low.1).le,
    W.pos _ h.low.1]

theorem center_smooth (h : Near S x) : ContDiffAt ℝ ∞ W.center x :=
  (S.m_smooth (W.radius_pos h) x).comp (f := fun z => (W.radius z,z)) x ((W.radius_smooth h).prodMk contDiffAt_id)

theorem graph_smooth (h : Near S x) : ContDiffAt ℝ ∞ W.graph x :=
  (W.center_smooth h).sub ((W.sm (W.range h).1).comp x (W.center_smooth h))

theorem center_d (h : Near S x) (v : Space) :
    fderiv ℝ W.center x v = fderiv ℝ S.M (W.radius x,x) (fderiv ℝ W.radius x v,v) := by
  have H := ((S.m_smooth (W.radius_pos h) x).differentiableAt
    (by simp)).hasFDerivAt.comp (f := fun z => (W.radius z,z)) x
      (((W.radius_smooth h).differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id x))
  exact congrArg (fun L : Space →L[ℝ] ℝ => L v) H.fderiv

theorem graph_d (h : Near S x) (v : Space) :
    fderiv ℝ W.graph x v = (1-deriv W.w (W.center x))*fderiv ℝ W.center x v := by
  have hc := ((W.center_smooth h).differentiableAt (by simp)).hasFDerivAt
  have hd := hc.sub (((W.sm (W.range h).1).differentiableAt
    (by simp)).hasDerivAt.comp_hasFDerivAt x hc)
  have he : fderiv ℝ W.graph x v =
      fderiv ℝ W.center x v - deriv W.w (W.center x) * fderiv ℝ W.center x v :=
    congrArg (fun L : Space →L[ℝ] ℝ => L v) hd.fderiv
  rw [he,sub_mul,one_mul]

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
