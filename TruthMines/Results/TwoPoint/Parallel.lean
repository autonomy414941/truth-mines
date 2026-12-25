module

public import TruthMines.Results.TwoPoint.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Fatou's lemma for the limiting parallel projection -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.TwoPoint

namespace Curve

variable {C : Curve} {S : Set Plane} {p : Plane} {r : ℝ}

theorem count_liminf (C : Curve) (t : ℝ) {a b : ℕ → Plane} {u : Plane}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 0)) :
    C.count u 0 t ≤ liminf (fun n => C.count (a n) (b n) t) atTop := by
  by_cases ht : t ∈ C.window u 0
  · have hA (p : Plane) : Tendsto (fun n => dot (a n) p) atTop (𝓝 (dot u p)) :=
      continuous_dot.continuousAt.tendsto.comp (ha.prodMk_nhds tendsto_const_nhds)
    have hB (p : Plane) : Tendsto (fun n => dot (b n) p) atTop (𝓝 (dot 0 p)) :=
      continuous_dot.continuousAt.tendsto.comp (hb.prodMk_nhds tendsto_const_nhds)
    have hd := (hB (C.point t)).add (tendsto_const_nhds (x := (1:ℝ)))
    have hv : Tendsto (fun n => C.view (a n) (b n) t) atTop (𝓝 (C.view u 0 t)) :=
      (hA _).div hd ht.1
    have hg : Tendsto (fun n => C.viewD (a n) (b n) t) atTop (𝓝 (C.viewD u 0 t)) :=
      (((hA _).mul hd).sub ((hA _).mul (hB _))).div (hd.pow 2) (pow_ne_zero _ ht.1)
    have hw : ∀ᶠ n in atTop, t ∈ C.window (a n) (b n) := (hd.eventually_ne ht.1).and
      (hv.eventually (isOpen_Ioo.mem_nhds ht.2))
    have hc : Tendsto (fun n => C.count (a n) (b n) t) atTop (𝓝 (C.count u 0 t)) := by
      unfold count weight
      rw [indicator_of_mem ht]
      apply (ENNReal.tendsto_ofReal hg.abs).congr'
      filter_upwards [hw] with n hn
      rw [indicator_of_mem hn]
    rw [hc.liminf_eq]
  · rw [count, weight, indicator_of_notMem ht]
    exact zero_le

theorem Embedded.parallel (h : C.Embedded S) (hs : IsTwoPoint S) :
    ∃ u : Plane, ‖u‖ = 1 ∧ (∫⁻ t in C.E, C.count u 0 t) ≤ 2 := by
  obtain ⟨a,b,u,hu,ha,hb,hc⟩ := hs.escape
  refine ⟨u,hu,?_⟩
  calc
    _ ≤ _ := lintegral_mono fun t => C.count_liminf t ha hb
    _ ≤ _ := lintegral_liminf_le (fun n => C.measurable_count (a n) (b n))
    _ ≤ _ := liminf_le_of_frequently_le
      (Eventually.of_forall fun n => h.one_sheet hs.1 (hc n)).frequently

end Curve

end TruthMines.Results.TwoPoint
