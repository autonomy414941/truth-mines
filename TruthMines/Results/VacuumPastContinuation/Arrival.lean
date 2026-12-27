module

public import TruthMines.Results.VacuumPastContinuation.RadialTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First hitting time from the missing vertex -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

namespace Travel

variable {O : Optics} (S : Stage O) {a b t s : ℝ} {v : ℝ → Space} {x y e : Space}

def Stage.times (x : Space) : Set ℝ := {t | t = S.T ∨ t ≤ S.T ∧ FromTip O t x}

def Stage.f (x : Space) : ℝ := sInf (S.times x)

theorem Stage.times_pos (ht : t ∈ S.times x) : 0 < t := by
  rcases ht with rfl | ⟨_,h⟩
  · exact S.pos
  obtain ⟨a,ha,hh⟩ := h.start
  exact ha.trans_le hh.le

theorem Stage.times_bdd (x : Space) : BddBelow (S.times x) :=
  ⟨0, fun _ ht => (S.times_pos ht).le⟩

theorem Stage.times_nonempty (x : Space) : (S.times x).Nonempty :=
  ⟨S.T,Or.inl rfl⟩

theorem Stage.f_nonneg (x : Space) : 0 ≤ S.f x :=
  le_csInf (S.times_nonempty x) fun _ ht => (S.times_pos ht).le

theorem Stage.f_upper (x : Space) : S.f x ≤ S.T :=
  csInf_le (S.times_bdd x) (show S.T ∈ S.times x from Or.inl rfl)

theorem Stage.f_le (ht : FromTip O t x) : S.f x ≤ t := by
  rcases le_total S.T t with h|h
  · exact (S.f_upper x).trans h
  exact csInf_le (S.times_bdd x) (Or.inr ⟨h,ht⟩)

theorem Stage.above (h : S.f x < t) (ht : t ≤ S.T) : FromTip O t x := by
  obtain ⟨b,hb,hbt⟩ := exists_lt_of_csInf_lt (S.times_nonempty x) h
  rcases hb with rfl | ⟨_,hb⟩
  · exact False.elim (hbt.not_ge ht)
  exact hb.inner S ⟨hbt.le,ht⟩ (by rw [sub_self,norm_zero,mul_zero]; exact sub_nonneg.mpr hbt.le)

theorem Stage.interior (h : S.f x < t) (ht : t ≤ S.T) : S.D t x :=
  (S.above h ht).mem S ht

theorem Stage.f_lower (h : S.f x < S.T) : ‖x‖ ≤ S.K * S.f x := by
  have hk := S.kpos
  apply (div_le_iff₀' hk).mp
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  let b := min s S.T
  have hb : FromTip O b x := S.above (lt_min hs h) (min_le_right _ _)
  exact ((div_lt_iff₀' hk).mpr (hb.far S (min_le_right _ _))).le.trans (min_le_left _ _)

theorem Stage.f_zero : S.f 0 = 0 := by
  apply le_antisymm _ (S.f_nonneg 0)
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  apply S.f_le
  have ha : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [ha,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with a ha hlt
  exact idle ha (le_of_lt hlt)

theorem Stage.f_diff (x y : Space) : S.f y ≤ S.f x + 2*S.K*‖y-x‖ := by
  have hk := S.kpos
  by_contra! bad
  have hg : S.f x < S.f y - 2*S.K*‖y-x‖ := by linarith
  obtain ⟨b,hb,hb'⟩ := exists_between hg
  have hn : 0 ≤ 2*S.K*‖y-x‖ := by positivity
  have hy := S.f_upper y
  have hx := S.above hb (by linarith)
  have ht : b + 2*S.K*‖y-x‖ ∈ Icc b S.T := ⟨by linarith,by linarith⟩
  have h := S.f_le (hx.inner S ht (y := y) (by linarith))
  linarith

theorem Stage.f_abs (x y : Space) : |S.f x - S.f y| ≤ 2*S.K*‖x-y‖ := by
  have h := S.f_diff x y
  rw [norm_sub_rev] at h
  exact abs_le.mpr ⟨by linarith,by linarith [S.f_diff y x]⟩

theorem Stage.f_norm (x : Space) : S.f x ≤ 2*S.K*‖x‖ := by
  simpa only [S.f_zero,sub_zero,zero_add] using S.f_diff 0 x

theorem Stage.f_cts : Continuous S.f := by
  have hn : 0 ≤ 2*S.K := by have := S.kpos; positivity
  have hl : LipschitzWith ⟨2*S.K,hn⟩ S.f := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq,dist_eq_norm]
    exact S.f_abs x y
  exact hl.continuous

end Travel

end TruthMines.Results.VacuumPastContinuation
