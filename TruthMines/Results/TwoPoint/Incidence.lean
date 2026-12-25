module

public import TruthMines.Results.TwoPoint.Parallel
public import TruthMines.Results.TwoPoint.Remainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # No rectifiable double coverage of the lines by a two-point set -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.TwoPoint

namespace Curve

variable {C : Curve} {S : Set Plane} {p : Plane} {r : ℝ}

theorem Embedded.two_sheets (h : C.Embedded S) (hs : IsTwoPoint S) (hf : C.Full)
    {u : Plane} (hu : ‖u‖ = 1) : 4 ≤ ∫⁻ t in C.E, C.count u 0 t := by
  have hn : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra! hz
    simp [Prod.norm_def, hz.1, hz.2] at hu
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hu
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hu.le
  let f := fun t => dot u (C.point t)
  have he : ∀ᵐ c, c ∈ Ioo (-1 : ℝ) 1 → Twice (C.window u 0 ∩ C.E) f c := by
    have hex : ∀ᵐ c, c ∉ proj u.1 u.2 '' (S \ C.trace) := by
      rw [ae_iff]
      simp only [not_not, ofPred_mem_eq]
      exact h.proj_null hs.1 hf u.1 u.2 h₁ h₂
    filter_upwards [hex] with c hc
    intro hi
    have hh (q : Plane) (hq : q ∈ S) (heq : proj u.1 u.2 q = c) :
        ∃ t ∈ C.window u 0 ∩ C.E, C.point t = q ∧ f t = c := by
      have hm : q ∈ C.trace := by_contra fun ht => hc ⟨q,⟨hq,ht⟩,heq⟩
      obtain ⟨t,ht,rfl⟩ := hm
      refine ⟨t,⟨?_,ht⟩,rfl,heq⟩
      simp [window, view, dot, proj, show u.1 * (C.point t).1 + u.2 * (C.point t).2 = c from heq,
        hi.1, hi.2]
    obtain ⟨q,hq,w,hw,hne,hq',hw'⟩ := hs.2 _ _ hn c
    obtain ⟨t,ht,et,ft⟩ := hh q hq hq'
    obtain ⟨s,hz,es,fs⟩ := hh w hw hw'
    exact ⟨t,ht,s,hz,fun h => hne (et.symm.trans ((congr_arg C.point h).trans es)),ft,fs⟩
  have hm : AtMostTwo C.E f := h.atMostTwo hs.1 _ _ hn
  have hd : ∀ t ∈ C.window u 0 ∩ C.E, HasDerivAt f (C.viewD u 0 t) t := by
    intro t ht
    simpa [f, viewD, dot, proj] using C.diff_dot ht.2 u
  unfold count weight
  rw [setLIntegral_indicator (C.measurable_window u 0)]
  refine le_trans ?_ ((hm.subset inter_subset_right).area_ge
    ((C.measurable_window u 0).inter C.mE) (by unfold f dot proj; fun_prop) hd he)
  rw [Real.volume_Ioo]
  norm_num

/-- No parameterized rectifiable part of an arbitrary two-point set can
supply both intersections on almost every level for seven eighths of the slopes in [−1,1]. -/
theorem no_double_coverage (hs : IsTwoPoint S) (h : C.Embedded S) : ¬ C.Full := by
  intro hf
  obtain ⟨u,hu,hle⟩ := h.parallel hs
  have h₄ := (h.two_sheets hs hf hu).trans hle
  norm_num at h₄

end Curve

end TruthMines.Results.TwoPoint
