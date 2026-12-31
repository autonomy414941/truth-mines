/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.PeriodicCompact
public import TruthMines.Core.Analysis.HolderSpaces.Inclusion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Compact lower-order inclusion of big Hölder spaces

At a strictly sub-Lipschitz exponent, a uniform bound on the next
derivative and convergence of the uniform jets force convergence in
the lower Hölder norm. No top-order big-Hölder density is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped NNReal ContDiff Topology BoundedContinuousFunction

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ≥0}

/-- The lower actual Hölder norm can be made smaller than any prescribed
positive number by making the uniform lower jets small while keeping a
fixed bound on the next actual derivative. -/
theorem exists_lower_norm_small (hα : α < 1) (C : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : BoundedHolder E F (m+1) α, ‖u‖ ≤ C →
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (u : E → F) x‖ ≤ δ) →
      ‖u.lowerHolder (Nat.le_succ m) hα.le‖ ≤ ε := by
  have hβ : 0 < 1-(α:ℝ) := by exact sub_pos.mpr (by exact_mod_cast hα)
  let β := 1-(α:ℝ)
  have hcont : ContinuousAt (fun t : ℝ => (C:ℝ)*t^β) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hβ.le))
  have ht : Tendsto (fun t : ℝ => (C:ℝ)*t^β) (𝓝 0) (𝓝 0) := by
    convert hcont.tendsto using 1
    rw [Real.zero_rpow (show β ≠ 0 from hβ.ne'),mul_zero]
  have he : ∀ᶠ t : ℝ in 𝓝 0, (C:ℝ)*t^β < ε :=
    ht.eventually (gt_mem_nhds hε)
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff_ball.1 he
  let r := a/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrb : (C:ℝ)*r^β < ε := h r (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]; dsimp [r]; linarith)
  let δ := min ε (ε*r^(α:ℝ)/2)
  have hδ : 0 < δ := lt_min hε (by positivity : 0 < ε*r^(α:ℝ)/2)
  refine ⟨δ,hδ,?_⟩
  intro u hu hs
  let v := u.lowerHolder (Nat.le_succ m) hα.le
  have hε' : (ε.toNNReal:ℝ) = ε := Real.coe_toNNReal _ hε.le
  rw [← hε']
  apply (v.norm_le_iff ε.toNNReal).2
  have hv : (v : E → F) = u := BoundedHolder.coe_lowerHolder _ _ _
  constructor
  · intro j hj x
    rw [hv,hε']
    exact (hs j hj x).trans (min_le_left _ _)
  · apply (holderWith_iff_differenceQuotient_le _ _ _).2
    intro z
    rw [hv,hε']
    have hd : 0 < dist z.val.1 z.val.2 := dist_pos.mpr z.property
    have hpow : 0 < dist z.val.1 z.val.2^(α:ℝ) := Real.rpow_pos_of_pos hd _
    rw [differenceQuotient,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpow.le),mul_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hpow).2
    have hL : LipschitzWith C (iteratedFDeriv ℝ m (u : E → F)) := by
      apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
        (u.contDiff.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m))
      intro x
      rw [← NNReal.coe_le_coe,coe_nnnorm,fderiv_iteratedFDeriv,Function.comp_apply,LinearIsometryEquiv.norm_map]
      exact ((u.norm_le_iff C).1 hu).1 _ le_rfl x
    by_cases hdist : dist z.val.1 z.val.2 ≤ r
    · have hsmall : (C:ℝ)*dist z.val.1 z.val.2^β ≤ ε :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hdist hβ.le) C.coe_nonneg).trans hrb.le
      have h := hL.dist_le_mul z.val.1 z.val.2
      rw [dist_eq_norm] at h
      refine h.trans ?_
      have hm := mul_le_mul_of_nonneg_right hsmall hpow.le
      rwa [mul_assoc,← Real.rpow_add hd,show β+(α:ℝ)=1 by dsimp [β]; ring,Real.rpow_one] at hm
    · have hbig : r^(α:ℝ) ≤ dist z.val.1 z.val.2^(α:ℝ) :=
        Real.rpow_le_rpow hr.le (le_of_not_ge hdist) α.coe_nonneg
      calc
        _ ≤ 2*δ := (_root_.norm_sub_le _ _).trans (by linarith [hs m le_rfl z.val.1,hs m le_rfl z.val.2])
        _ ≤ ε*r^(α:ℝ) := by linarith [min_le_right ε (ε*r^(α:ℝ)/2)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hbig hε.le

/-- The lower-order Hölder norms converge to zero for a sequence with
uniformly bounded higher-order norms and uniform convergence of all the
lower jets to zero. -/
theorem lowerHolder_tendsto_zero (hα : α < 1) (u : ℕ → BoundedHolder E F (m+1) α)
    (C : ℝ≥0) (hu : ∀ n, ‖u n‖ ≤ C)
    (hj : ∀ j : Fin (m+1), Tendsto (fun n => (u n).val.1 j.castSucc) atTop (𝓝 0)) :
    Tendsto (fun n => (u n).lowerHolder (Nat.le_succ m) hα.le) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := exists_lower_norm_small (E := E) (F := F) (m := m) hα C (half_pos hε)
  have he : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (m+1), ‖(u n).val.1 j.castSucc‖ < δ := by
    apply Filter.eventually_all.2
    intro j
    have hh := (hj j).eventually (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [hh] with n hn
    change dist ((u n).val.1 j.castSucc) 0 < δ at hn
    rw [BoundedContinuousFunction.norm_def]
    exact hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_zero_right]
  refine (h (u n) (hu n) ?_).trans_lt (half_lt_self hε)
  intro j hj' x
  let l : Fin (m+1) := ⟨j,by omega⟩
  rw [← show l.castSucc.val = j by rfl, BoundedHolder.iteratedFDeriv_eq_jet]
  exact BoundedContinuousFunction.norm_coe_le_norm _ _ |>.trans (hN n hn l).le

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
