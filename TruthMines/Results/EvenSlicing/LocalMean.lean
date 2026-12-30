module

public import TruthMines.Results.EvenSlicing.Normalized

/-!
# Local averaging operators on arbitrary continuous functions
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.OrthogonalHaar

namespace Slice

variable {d j : ℕ} [NeZero d] (A : Slice d j)

def clip (r : ℝ) : Operator d where
  toFun f := ⟨fun z => min 1 (max 0 (r+1-‖z‖)) * f z, by fun_prop⟩
  map_add' f k := by ext x; exact mul_add _ _ _
  map_smul' c f := by ext x; exact mul_left_comm _ c _

omit [NeZero d] in
private lemma clip_small (r : ℝ) (f : Test d) : vanishes (clip r f) (r+1) := by
  intro x hx
  change min 1 (max (0:ℝ) (r+1-‖x‖)) * f x = 0
  rw [max_eq_left (by linarith), min_eq_right (by norm_num), zero_mul]

omit [NeZero d] in
private lemma clip_eq {r : ℝ} (f : Test d) {x : Space d} (h : ‖x‖ ≤ r) :
    clip r f x = f x := by
  change min 1 (max (0:ℝ) (r+1-‖x‖)) * f x = f x
  rw [min_eq_left (le_max_of_le_right (by linarith)), one_mul]

def center (r : ℝ) (hr : 0 < r) : Test d →ₗ[ℝ] ℝ where
  toFun f := fiber A.V (A.inverse r (clip r f)) 0
  map_add' f k := by
    rw [map_add, map_add]
    simp only [fiber, ContinuousMap.add_apply]
    exact integral_add (fiber_int _ (A.inverse_vanishes hr.le (clip_small r f)) 0)
      (fiber_int _ (A.inverse_vanishes hr.le (clip_small r k)) 0)
  map_smul' c f := by rw [map_smul, map_smul, fiber_smul]; rfl

private lemma center_mem {r : ℝ} (hr : 0 < r) {f : Test d} {a b : ℝ}
    (h : ∀ z, ‖z‖ ≤ r → f z ∈ Icc a b) :
    A.center r hr f ∈ Icc a b := by
  apply A.inverse_bounds hr (by linarith) (clip_small r f)
  intro z hz
  rw [zero_add, clip_eq f hz]
  exact h z hz

private lemma center_eq {r : ℝ} (hr : 0 < r) {f : Test d} {B : ℝ} (hf : vanishes f B) :
    A.center r hr f = fiber A.V (A.inverse r f) 0 := by
  have hc : vanishes (clip r f - f) (max (r+1) B) := by
    intro x hx
    rw [ContinuousMap.sub_apply, clip_small r f x ((le_max_left _ _).trans_lt hx),
      hf x ((le_max_right _ _).trans_lt hx), sub_zero]
  have h := A.inverse_bounds hr (le_max_of_le_left (by linarith)) hc
    (x := 0) (a := 0) (b := 0) fun z hz => by
      simp only [zero_add, ContinuousMap.sub_apply, clip_eq _ hz, sub_self, mem_Icc, le_refl,
        and_self]
  rw [map_sub, fiber_sub _ (A.inverse_vanishes hr.le (clip_small r f))
    (A.inverse_vanishes hr.le hf), Icc_self, mem_singleton_iff, sub_eq_zero] at h
  exact h

private lemma center_deviation {r : ℝ} (hr : 0 < r) {f k : Test d} {b : ℝ}
    (h : ∀ z, ‖z‖ ≤ r → |f z - k z| ≤ b) :
    |A.center r hr f - A.center r hr k| ≤ b := by
  rw [← map_sub, abs_le]
  exact A.center_mem hr fun z hz => abs_le.mp (h z hz)

lemma center_cont {r : ℝ} (hr : 0 < r) (f : Test d) :
    Continuous (fun x => A.center r hr (offset x f)) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall x (r+1)).uniformContinuousOn_of_continuous f.continuous.continuousOn)
    (ε/2) (by linarith)
  refine ⟨min δ 1, by positivity, fun y hy => ?_⟩
  have hy' := lt_min_iff.mp hy
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (A.center_deviation hr (b := ε/2) ?_) (by linarith)
  intro z hz
  have he (v : Space d) : dist (v+z) v = ‖z‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  rw [offset_apply, offset_apply, ← Real.dist_eq]
  exact (hu _ (mem_closedBall.mpr (by linarith [dist_triangle (y+z) y x,he y,hy'.2]))
    _ (mem_closedBall.mpr (by linarith [he x])) (by rw [dist_add_right]; exact hy'.1)).le

/-- The extra cut-off in the definition only makes intermediate integrals finite.
On compactly supported tests this is exactly the fiber average of the signed inverse. -/
def smooth (r : ℝ) : Operator d :=
  if hr : 0 < r then
    { toFun := fun f => ⟨fun x => A.center r hr (offset x f), A.center_cont hr f⟩
      map_add' := by
        intro f k
        ext x
        exact (A.center r hr).map_add (offset x f) (offset x k)
      map_smul' := by
        intro c f
        ext x
        exact (A.center r hr).map_smul c (offset x f) }
  else 0

private lemma smooth_eval {r : ℝ} (hr : 0 < r) (f : Test d) (x : Space d) :
    A.smooth r f x = A.center r hr (offset x f) := by rw [smooth, dite_eq_left hr]; rfl

theorem smooth_eq {r : ℝ} (hr : 0 < r) {f : Test d} {B : ℝ} (hf : vanishes f B)
    (x : Space d) : A.smooth r f x = fiber A.V (A.inverse r f) x := by
  have hs : vanishes (offset x f) (B+‖x‖) := by
    intro z hz
    refine hf _ ?_
    have h := norm_sub_le (x+z) x
    rw [add_sub_cancel_left] at h
    linarith
  rw [A.smooth_eval hr, A.center_eq hr hs]
  simp only [fiber, inverse_apply, stencil_apply, pulse_apply, offset_apply, zero_add, add_assoc]

theorem smooth_mem {r : ℝ} (hr : 0 < r) {f : Test d} {x : Space d} {a b : ℝ}
    (h : ∀ z, ‖z‖ ≤ r → f (x+z) ∈ Icc a b) :
    A.smooth r f x ∈ Icc a b := by
  rw [A.smooth_eval hr]
  exact A.center_mem hr h

lemma smooth_deviation {r : ℝ} (hr : 0 < r) {f k : Test d} {x y : Space d} {b : ℝ}
    (h : ∀ z, ‖z‖ ≤ r → |f (x+z) - k (y+z)| ≤ b) :
    |A.smooth r f x - A.smooth r k y| ≤ b := by
  rw [A.smooth_eval hr, A.smooth_eval hr]
  exact A.center_deviation hr h

end Slice

end TruthMines.EvenSlicing
