module

public import TruthMines.Results.EvenSlicing.LocalMean

/-!
# Commuting scales and the two telescoping identities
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

lemma smooth_one {r : ℝ} (hr : 0 < r) : A.smooth r 1 = 1 := by
  ext x
  have h := A.smooth_mem hr (f := 1) (x := x) (a := 1) (b := 1)
    fun _ _ => ⟨le_rfl, le_rfl⟩
  exact h.1.antisymm' h.2

lemma smooth_vanishes {r : ℝ} (hr : 0 < r) {f : Test d} {B : ℝ} (hf : vanishes f B) :
    vanishes (A.smooth r f) (B+r) := by
  intro x hx
  have h := A.smooth_mem hr (f := f) (x := x) (a := 0) (b := 0) fun z hz => by
    have e := norm_sub_le (x+z) z
    rw [add_sub_cancel_right] at e
    rw [hf _ (by linarith), Icc_self, mem_singleton_iff]
  exact h.2.antisymm h.1

lemma smooth_nonneg {r : ℝ} (hr : 0 < r) {f : Test d} {x : Space d}
    (h : ∀ z, ‖z‖ ≤ r → 0 ≤ f (x+z)) : 0 ≤ A.smooth r f x := by
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0 : Space d) r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) (offset x f).continuous.continuousOn
  exact (A.smooth_mem hr (b := f (x+y)) fun z hz =>
    ⟨h z hz, hy (mem_closedBall.mpr (by rwa [dist_zero_right]))⟩).1

lemma smooth_mono {r : ℝ} (hr : 0 < r) {f k : Test d} {x : Space d}
    (h : ∀ z, ‖z‖ ≤ r → f (x+z) ≤ k (x+z)) : A.smooth r f x ≤ A.smooth r k x := by
  have e := A.smooth_nonneg hr (f := k-f) (x := x) fun z hz => sub_nonneg.mpr (h z hz)
  rwa [map_sub, ContinuousMap.sub_apply, sub_nonneg] at e

theorem inverse_smooth {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {f : Test d} {B : ℝ}
    (hf : vanishes f B) :
    A.inverse r (A.smooth s f) = A.inverse s (A.smooth r f) := by
  ext x
  rw [A.inverse_fiber (A.inverse_vanishes hs.le hf) (A.smooth_eq hs hf) hr,
      A.inverse_fiber (A.inverse_vanishes hr.le hf) (A.smooth_eq hr hf) hs, inverse_comm]

theorem smooth_comm {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {f : Test d} {B : ℝ}
    (hf : vanishes f B) :
    A.smooth r (A.smooth s f) = A.smooth s (A.smooth r f) := by
  ext x
  rw [A.smooth_eq hr (A.smooth_vanishes hs hf), A.smooth_eq hs (A.smooth_vanishes hr hf),
    A.inverse_smooth hr hs hf]

lemma inverse_difference {r : ℝ} (hr : 0 < r) (f : Test d) (x y : Space d)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ z : Space d, ‖z‖ ≤ r →
      |f (x+z) - f (y+z)| ≤ r^(2*j) * K) :
    unitVolume A.V * |A.inverse r f x - A.inverse r f y| ≤ 64^(2*j+1) * K := by
  have e := A.inverse_bound hr (offset x f - offset y f) 0 hK (by simpa using h)
  rw [map_sub, ContinuousMap.sub_apply] at e
  simpa only [inverse_apply, stencil_apply, pulse_apply, offset_apply, zero_add] using e

end Slice

end TruthMines.EvenSlicing
