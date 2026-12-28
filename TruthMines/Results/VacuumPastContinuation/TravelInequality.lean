module

public import TruthMines.Results.VacuumPastContinuation.Arrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Optical and radial inequalities for a Lipschitz arrival graph -/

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

theorem Stage.f_inward (hx : S.f x < S.T) {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    S.f ((1-d) • x) ≤ (1-S.gain*d)*S.f x := by
  have h : 0 < 1-S.gain*d := by
    have := mul_le_mul_of_nonneg_left hd.2.le S.gain_pos.le
    linarith [S.gain_le]
  apply (div_le_iff₀' h).mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  have ht : min b S.T ≤ S.T := min_le_right _ _
  have hv := S.above (lt_min hb hx) ht
  exact ((div_le_iff₀' h).mpr (S.f_le (hv.inward S ht hd))).trans (min_le_left _ _)

theorem Stage.f_radial (hy : S.f y < S.T) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (e : Space) :
    S.f (y - h • e) - S.f y ≤ h * (2*S.K*‖e-y‖ - S.gain*S.f y) := by
  have hm := S.f_diff ((1-h) • y) (y-h • e)
  rw [show y-h • e - (1-h) • y = h • (y-e) by module,
    norm_smul,Real.norm_of_nonneg hh.1.le,norm_sub_rev] at hm
  linarith [S.f_inward hy hh]

/-- A whole short parallelogram of allowed velocities suffices, even
without a path attaining the infimum. -/
theorem Stage.f_advance {h : ℝ} (hh : 0 < h) (ht : S.f x + 2*h ≤ S.T)
    (hf : ∀ s ∈ Icc (S.f x) (S.f x+2*h),
      ∀ r ∈ Icc (0 : ℝ) h, O.F s (x + r • e) e ≤ 1) :
    S.f (x + h • e) ≤ S.f x + h := by
  by_contra! bad
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (lt_add_of_pos_right (S.f x) hh)
    (show S.f x < S.f (x + h • e) - h by linarith))
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  have hu := S.above hb (by linarith)
  suffices ht' : FromTip O (b+h) (x + h • e) by
    linarith [S.f_le ht']
  filter_upwards [hu] with a ha
  have hw (s : ℝ) (hs : s ∈ Icc b (b+h)) : O.F s (x + (s-b) • e) e ≤ 1 := by
    rcases hs with ⟨hs₁,hs₂⟩
    exact hf s ⟨by linarith,by linarith⟩ _ ⟨by linarith,by linarith⟩
  simpa only [add_sub_cancel_left] using ha.forward (by linarith) e hw

end Travel

end TruthMines.Results.VacuumPastContinuation
