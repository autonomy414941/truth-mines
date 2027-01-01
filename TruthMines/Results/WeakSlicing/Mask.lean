module

public import TruthMines.Results.WeakSlicing.Smoothing

/-!
# The low-gap side of a transition
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_step)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual EvenSlicing.Slice

variable {d m : ℕ} {P : Gauge} (E : Envelope d m P)

def width (i : ℕ) := 256 * scale i

lemma width_pos (i : ℕ) : 0 < width i := mul_pos (by norm_num) (scale_pos i)

lemma width_succ (i : ℕ) : width (i+1) = scale i := scale_step i

def mask (N i : ℕ) : Test d := 1 - gate E N i

lemma mask_start (N : ℕ) : mask E N 0 = 1 := by rw [mask,gate_start,sub_zero]

lemma mask_stop (N : ℕ) : mask E N (N+1) = 0 := by rw [mask,gate_end,sub_self]

lemma mask_bound (N i : ℕ) (x : Space d) : |mask E N i x| ≤ 1 := by
  rw [mask,ContinuousMap.sub_apply,ContinuousMap.one_apply,gate]
  split
  · have h := E.cut_bounds (256*scale i) x
    rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
    exact sub_le_self _ h.1
  · simp

lemma mask_small {N i : ℕ} {x : Space d} (h : mask E N i x ≠ 0) :
    E.gap x ≤ P.cost (2 * width i) := by
  by_contra! h'
  apply h
  rw [mask,ContinuousMap.sub_apply,ContinuousMap.one_apply,gate]
  split
  · change 1 - E.cut (width i) x = 0
    rw [E.cut_one (width_pos _) h'.le, sub_self]
  · simp

lemma mask_change (N i : ℕ) (x y : Space d) :
    |mask E N i x - mask E N i y| * width i ≤ 272^P.p * dist x y := by
  rw [mask,ContinuousMap.sub_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
    ContinuousMap.one_apply,sub_sub_sub_cancel_left,abs_sub_comm,gate]
  split
  · exact E.cut_lip (width_pos _) x y
  · rw [ContinuousMap.one_apply,ContinuousMap.one_apply,sub_self,abs_zero,zero_mul]
    positivity

def slope (P : Gauge) (i : ℕ) := P.slope (16 * width i)

lemma slope_pos (P : Gauge) (i : ℕ) : 0 < slope P i :=
  P.slope_pos (mul_pos (by norm_num) (width_pos _))

lemma small_change {i : ℕ} {x y : Space d} (h : E.gap x ≤ P.cost (2 * (16 * width i)))
    (hxy : dist x y ≤ width i) :
    |E.mid x - E.mid y| ≤ slope P i * dist x y :=
  (E.drift (by linarith [width_pos i]) h (by linarith [width_pos i])).2

lemma mask_shift {N i : ℕ} {x z : Space d}
    (h : mask E N i (x+z) ≠ 0) (hz : ‖z‖ ≤ width i) :
    E.gap (x+z) ≤ P.cost (2*(16 * width i)) ∧ E.gap x ≤ P.cost (2*(16 * width i)) := by
  have hc := mask_small E h
  have hw := width_pos i
  refine ⟨hc.trans (P.mono (by positivity) (by linarith)), ?_⟩
  have he := E.gap_transfer hw.le hc (show dist (x+z) x ≤ width i by
    rw [dist_comm,add_dist]; exact hz)
  rwa [show 16*(width i+width i) = 2*(16*width i) by ring] at he

end TruthMines.WeakSlicing
