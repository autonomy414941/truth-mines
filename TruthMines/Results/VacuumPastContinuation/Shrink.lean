module

public import TruthMines.Results.VacuumPastContinuation.Adjust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # A contraction step uniform over all controls on a compact strip -/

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

theorem Stage.adjust_run (ha : 0 < a) (ht : t ≤ S.T) (hv : Run O a t v)
    {c : Space} (hc : 2*S.K*‖c‖ ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (hd' : ∀ s ∈ Icc a t, 0 ≤ 1-d-d*(t-a)*(4*S.K)*S.cost s)
    {δ : ℝ} (hδ : d*(t-a)*(2*S.K) < δ)
    (hl : ∀ r ∈ Icc a S.T, ∀ x, S.D r x → ∀ y, ‖y-x‖ < δ → ∀ w : Space, ‖w‖ ≤ S.K →
      O.F r y w ≤ O.F r x w + S.cost r * ‖y-x‖) :
    Run O a t (S.adjust a t v c d) := by
  refine ⟨S.adjust_control ha ht hv hc hd hd',fun s hs => ?_⟩
  have hst : s ∈ Ioc 0 S.T := ⟨ha.trans_le hs.1,hs.2.trans ht⟩
  have h0 := S.past a s _ ha hst.2 (hv.short hs)
  have hw := S.adjust_speed ha ht hv hs hc hd (hd' s hs)
  have hz := S.displacement ha ht hv hs hc hd
  have hn := S.nn s hst
  have hp := S.kpos
  have hta := sub_nonneg.mpr hv.1.le
  have hnon : 0 ≤ d*(t-a)*(4*S.K)*S.cost s := by positivity
  have hw' := S.fast _ hst _ h0 _ (hw.trans (by linarith))
  refine (hl s ⟨hs.1,hst.2⟩ _ h0 _ (hz.trans_lt hδ) _ hw').trans
    ((add_le_add hw (mul_le_mul_of_nonneg_left hz hn)).trans ?_)
  linarith

/-- The admissible contraction step depends on the starting strip. It
does not depend on the original path. -/
theorem Stage.step (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ S.T) :
    ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ x : Space, Hits O a t x → ∀ e : Space, 4*S.K*‖e‖ ≤ 1 →
    ∀ d ∈ Icc (0 : ℝ) ε, Hits O a t ((1-d) • x + d • ((t-a) • e)) := by
  obtain ⟨δ,hδ,hl⟩ := S.collar a ha (hat.trans ht)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (S.local_cts ha ht)
  let B := 1+(t-a)*(4*S.K)*|M|
  let C := (t-a)*(2*S.K)
  have hp := S.kpos
  have ht' := sub_nonneg.mpr hat
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  let ε := min (1/2) (min (1/B) (δ/(C+1)))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,⟨hε,lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩ e he d ⟨hd,hde⟩
  have hdB : d*B ≤ 1 := (le_div_iff₀ hb).mp
    (hde.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdC : d*C < δ := by
    have hlt := mul_lt_mul_of_pos_left (show C < C+1 by linarith) hε
    have hle := (le_div_iff₀ (show 0 < C+1 by positivity)).mp
      (show ε ≤ δ/(C+1) from (min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_right hde hc).trans_lt (hlt.trans_le hle)
  have hstep : ∀ s ∈ Icc a t, 0 ≤ 1-d-d*(t-a)*(4*S.K)*S.cost s := by
    intro s hs
    have hm : S.cost s ≤ |M| :=
      (le_abs_self _).trans ((hM s hs).trans (le_abs_self _))
    have hle := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ d*(t-a)*(4*S.K))
    unfold B at hdB
    linarith
  refine ⟨_,S.adjust_run ha ht hv (S.correction_small ha ht hv he) hd hstep
    (show d*(t-a)*(2*S.K) < δ by rw [mul_assoc]; exact hdC) hl,?_⟩
  rw [S.walk_adjust ha ht hv.1 (right_mem_Icc.mpr hat)]
  module

end Travel

end TruthMines.Results.VacuumPastContinuation
