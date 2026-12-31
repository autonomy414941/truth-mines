/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.LowerCompact
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.CompactExtension
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smooth small-amplitude elliptic coefficient cutoffs

A uniform Lipschitz bound and small amplitude imply small zeroth
Hölder norm at a strictly sub-Lipschitz exponent. The higher norms
are allowed to grow; this is precisely what is needed to freeze
elliptic coefficients near a compact level surface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}

/-- Small amplitude and a fixed Lipschitz constant suffice for small
actual order-zero Hölder norm, without higher Hölder uniformity. -/
theorem exists_norm_zero_small_of_lipschitz (hα : α < 1) (C : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : BoundedHolder E F 0 α, LipschitzWith C u →
      (∀ x, ‖u x‖ ≤ δ) → ‖u‖ ≤ ε := by
  have hβ : 0 < 1-(α:ℝ) := sub_pos.mpr (by exact_mod_cast hα)
  let β := 1-(α:ℝ)
  have hcont : ContinuousAt (fun t : ℝ => (C:ℝ)*t^β) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hβ.le))
  have ht : Tendsto (fun t : ℝ => (C:ℝ)*t^β) (𝓝 0) (𝓝 0) := by
    convert hcont.tendsto using 1
    rw [Real.zero_rpow (show β ≠ 0 from hβ.ne'),mul_zero]
  have he : ∀ᶠ t : ℝ in 𝓝 0, (C:ℝ)*t^β < ε := ht.eventually (gt_mem_nhds hε)
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff_ball.1 he
  let r := a/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrb : (C:ℝ)*r^β < ε := h r (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]; dsimp [r]; linarith)
  let δ := min ε (ε*r^(α:ℝ)/2)
  refine ⟨δ,lt_min hε (by positivity),?_⟩
  intro u hu hs
  have hε' : (ε.toNNReal:ℝ) = ε := Real.coe_toNNReal _ hε.le
  rw [← hε']
  apply (u.norm_le_iff ε.toNNReal).2
  constructor
  · intro j hj x
    have hj' : j=0 := by omega
    subst j
    rw [norm_iteratedFDeriv_zero,hε']
    exact (hs x).trans (min_le_left _ _)
  · apply (holderWith_iff_differenceQuotient_le _ _ _).2
    intro z
    rw [hε']
    have hd : 0 < dist z.val.1 z.val.2 := dist_pos.mpr z.property
    have hpow : 0 < dist z.val.1 z.val.2^(α:ℝ) := Real.rpow_pos_of_pos hd _
    rw [differenceQuotient,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpow.le),mul_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hpow).2
    -- The zeroth multilinear maps are isometric copies of the values.
    have heq : ‖iteratedFDeriv ℝ 0 (u : E → F) z.val.1 - iteratedFDeriv ℝ 0 (u : E → F) z.val.2‖ =
        ‖u z.val.1-u z.val.2‖ := by
      rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,Function.comp_apply,← map_sub,
        LinearIsometryEquiv.norm_map]
    rw [heq]
    by_cases hdist : dist z.val.1 z.val.2 ≤ r
    · have hsmall : (C:ℝ)*dist z.val.1 z.val.2^β ≤ ε :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hdist hβ.le) C.coe_nonneg).trans hrb.le
      have h := hu.dist_le_mul z.val.1 z.val.2
      rw [dist_eq_norm] at h
      refine h.trans ?_
      have hm := mul_le_mul_of_nonneg_right hsmall hpow.le
      rwa [mul_assoc,← Real.rpow_add hd,show β+(α:ℝ)=1 by dsimp [β]; ring,Real.rpow_one] at hm
    · have hbig : r^(α:ℝ) ≤ dist z.val.1 z.val.2^(α:ℝ) :=
        Real.rpow_le_rpow hr.le (le_of_not_ge hdist) α.coe_nonneg
      calc
        _ ≤ 2*δ := (_root_.norm_sub_le _ _).trans (by linarith [hs z.val.1,hs z.val.2])
        _ ≤ ε*r^(α:ℝ) := by linarith [min_le_right ε (ε*r^(α:ℝ)/2)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hbig hε.le

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
