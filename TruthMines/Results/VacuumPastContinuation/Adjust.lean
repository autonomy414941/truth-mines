module

public import TruthMines.Results.VacuumPastContinuation.Tax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr

/-! # Causal margin from a nonuniform contraction -/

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

theorem Stage.displacement (ha : 0 < a) (ht : t ≤ S.T) (hv : Run O a t v)
    (hs : s ∈ Icc a t) {c : Space} (hc : 2*S.K*‖c‖ ≤ 1) {d : ℝ} (hd : 0 ≤ d) :
    ‖walk a (S.adjust a t v c d) s - walk a v s‖ ≤ d*(t-a)*(2*S.K) := by
  have hp := S.kpos
  have hw := (hv.1.distance_zero (hv.slow S ha ht) hs).trans
    (mul_le_mul_of_nonneg_left (show s-a ≤ t-a by linarith [hs.2]) hp.le :
      S.K*(s-a) ≤ S.K*(t-a))
  have hz : ‖S.tax a v s‖ ≤ S.K/2 := S.small_to_k (by
    linarith [S.tax_small ha ht hv hs,mul_nonneg hp.le (norm_nonneg (S.tax a v s))])
  have hst := sub_nonneg.mpr (hs.1.trans hs.2)
  have hsa := sub_nonneg.mpr hs.1
  rw [S.walk_adjust ha ht hv.1 hs]
  have he :
      (1-d) • walk a v s - (d*(t-a)) • S.tax a v s + (s-a) • (d • c) - walk a v s =
      (s-a) • (d • c) - (d • walk a v s + (d*(t-a)) • S.tax a v s) := by module
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hsa,
    Real.norm_of_nonneg hd, Real.norm_of_nonneg (mul_nonneg hd hst)]
  calc
    _ ≤ (t-a)*(d*(S.K/2)) + (d*(S.K*(t-a)) + d*(t-a)*(S.K/2)) := by
      gcongr
      · exact hs.2
      · exact S.small_to_k hc
    _ = _ := by ring

theorem Stage.adjust_speed (ha : 0 < a) (ht : t ≤ S.T) (hv : Run O a t v)
    (hs : s ∈ Icc a t) {c : Space} (hc : 2*S.K*‖c‖ ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (hd' : 0 ≤ 1-d-d*(t-a)*(4*S.K)*S.cost s) :
    O.F s (walk a v s) (S.adjust a t v c d s) ≤ 1-d/2-d*(t-a)*(4*S.K)*S.cost s := by
  have hst : s ∈ Ioc 0 S.T := ⟨ha.trans_le hs.1,hs.2.trans ht⟩
  have hh := S.past a s _ ha hst.2 (hv.short hs)
  have hw : O.F s (walk a v s) ((2:ℝ) • c) ≤ 1 := S.slow s hst _ hh _ (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith)
  have hp := S.kpos
  have hn := S.nn _ hst
  have hta := sub_nonneg.mpr hv.1.le
  have hz : 0 ≤ d*(t-a)*(4*S.K)*S.cost s := by positivity
  rw [S.adjust_eq]
  refine le_trans (O.combine s hst.1 _ _ _ (hv.2 s hs) hw _ (d/2) hd' (by positivity)
    (by linarith)) ?_
  linarith

theorem Stage.adjust_control (ha : 0 < a) (ht : t ≤ S.T) (hv : Run O a t v)
    {c : Space} (hc : 2*S.K*‖c‖ ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (hd' : ∀ s ∈ Icc a t, 0 ≤ 1-d-d*(t-a)*(4*S.K)*S.cost s) :
    Control a t (S.adjust a t v c d) := by
  have hi := hv.1.int.smul (1-d)
  have hj := (S.local_weight hv.1 ha ht).smul (d*(t-a)*(4*S.K))
  refine ⟨hv.1.le,(hi.sub hj).add (intervalIntegrable_const (c := d • c)),⟨S.K,?_⟩,?_⟩
  · intro s hs
    have hst : s ∈ Ioc 0 S.T := ⟨ha.trans_le hs.1,hs.2.trans ht⟩
    refine S.fast s hst _ (S.past a s _ ha hst.2 (hv.short hs)) _
      ((S.adjust_speed ha ht hv hs hc hd (hd' s hs)).trans ?_)
    have hp := S.kpos
    have hn := S.nn _ hst
    have hta := sub_nonneg.mpr hv.1.le
    exact sub_le_self _ (by positivity : 0 ≤ d*(t-a)*(4*S.K)*S.cost s) |>.trans
      (sub_le_self _ (by positivity))
  filter_upwards [hv.1.reg] with r hr hs
  have hf := hr hs
  have hcost := (S.local_cts ha ht).continuousAt (Icc_mem_nhds hs.1 hs.2)
  unfold adjust
  fun_prop

end Travel

end TruthMines.Results.VacuumPastContinuation
