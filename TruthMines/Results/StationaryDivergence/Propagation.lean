module

public import TruthMines.Results.StationaryDivergence.BoxIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Propagation by the area of the rectangle cut off at a variable corner. The multiplier vanishes to infinite order on the outgoing edges. -/
@[expose] public noncomputable section
open Set
namespace TruthMines.Results.StationaryDivergence

namespace Plane

variable {a b z : Pt} {F G H : Scalar}

private def area (b : Pt) : Scalar :=
  (fun z => b.1 - z.1) * (fun z => b.2 - z.2)

private def weight (b : Pt) (K : ℝ) : Scalar :=
  expNegInvGlue ∘ (fun z => K⁻¹ * area b z)

private theorem weight_diff (b z : Pt) (K : ℝ) :
    ContDiffAt ℝ 1 (weight b K) z := by
  refine (expNegInvGlue.contDiff (n := 1)).contDiffAt.comp z ?_
  simp only [area, Pi.mul_apply]
  fun_prop

private theorem glue_deriv (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

private theorem prod_div (K : ℝ) (hf : ContDiffAt ℝ 1 F z) (hg : ContDiffAt ℝ 1 G z)
    (b : Pt) :
    div (weight b K * F) (weight b K * G) z =
      weight b K z * div F G z -
      (K⁻¹ * area b z)⁻¹ ^ 2 * weight b K z * K⁻¹ *
        ((b.2 - z.2) * F z + (b.1 - z.1) * G z) := by
  have ha := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_sub b.1).mul
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_sub b.2)
  have hw := (glue_deriv (K⁻¹ * area b z)).comp_hasFDerivAt z (ha.const_mul K⁻¹)
  change HasFDerivAt (weight b K) _ _ at hw
  unfold div
  rw [(hw.mul (hf.differentiableAt one_ne_zero).hasFDerivAt).fderiv,
    (hw.mul (hg.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  simp [weight, area]
  ring

private theorem weight_identity {K t h : ℝ} (hk : 0 < K) :
    (K⁻¹ * t)⁻¹ ^ 2 * expNegInvGlue (K⁻¹ * t) * K⁻¹ * (t ^ 2 * h) =
      expNegInvGlue (K⁻¹ * t) * (K * h) := by
  by_cases ht : t = 0
  · simp [ht]
  field_simp

/-- A nonnegative error density with a flux facing both incoming edges cannot
start inside the box. The normal identity may degenerate on the outgoing edges.
The divergence bound is allowed a compact-set constant of either sign. -/
theorem propagate (hab : a ≤ b) (hf : Regular a b F) (hg : Regular a b G)
    {C : ℝ} (hn : ∀ z ∈ Icc a b, 0 ≤ H z)
    (he : ∀ z ∈ Icc a b, 0 ≤ div F G z + C * H z)
    (ht : ∀ z ∈ Icc a b, (b.2 - z.2) * F z + (b.1 - z.1) * G z =
      -(((b.1 - z.1) * (b.2 - z.2)) ^ 2 * H z))
    (hl : ∀ y ∈ Icc a.2 b.2, F (a.1, y) = 0)
    (hd : ∀ x ∈ Icc a.1 b.1, G (x, a.2) = 0)
    (hz : z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) : H z = 0 := by
  let K := |C| + 1
  have hk : 0 < K := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hw : Regular a b (weight b K) := fun w _ => weight_diff b w K
  have heq : ∀ w ∈ Icc a b, div (weight b K * F) (weight b K * G) w =
      weight b K w * (div F G w + K * H w) := by
    intro w hw'
    rw [prod_div K (hf w hw') (hg w hw') b, ht w hw', mul_neg, sub_neg_eq_add,
      mul_add (weight b K w)]
    exact congrArg (weight b K w * div F G w + ·)
      (weight_identity (t := area b w) (h := H w) hk)
  have hb : ∀ w ∈ Icc a b, H w ≤ div F G w + K * H w := by
    intro w hw'
    dsimp [K]
    linarith only [he w hw', mul_le_mul_of_nonneg_right (le_abs_self C) (hn w hw')]
  have hzero := zero_div (F := weight b K * F) (G := weight b K * G) hab
    (fun w h => (hw w h).mul (hf w h)) (fun w h => (hw w h).mul (hg w h))
    (fun w h => (heq w h).symm ▸ mul_nonneg (expNegInvGlue.nonneg _)
      ((hn w h).trans (hb w h)))
    (fun y hy => by simp [hl y hy]) (fun y _ => by simp [weight, area])
    (fun x hx => by simp [hd x hx]) (fun x _ => by simp [weight, area]) hz
  rw [heq _ (inBox hz)] at hzero
  have hpos : 0 < weight b K z := expNegInvGlue.pos_of_pos
    (mul_pos (inv_pos.mpr hk) (mul_pos (sub_pos.mpr hz.1.2) (sub_pos.mpr hz.2.2)))
  have hz' := (mul_eq_zero.mp hzero).resolve_left hpos.ne'
  exact le_antisymm ((hb z (inBox hz)).trans hz'.le) (hn z (inBox hz))

end Plane

end TruthMines.Results.StationaryDivergence
