module

public import TruthMines.Results.WeakSlicing.Smoothing

/-!
# Translation-invariant families of local averages
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

/-- Averages that also commute with translation. -/
structure Convolver (d : ℕ) extends Averages d where
  translate : ∀ {r : ℝ}, 0 < r → ∀ (f : Test d) (x : Space d),
    smooth r f x = smooth r (offset x f) 0

variable {d n : ℕ}

def Slab.convolver [NeZero d] (A : Slab d n) : Convolver d where
  toAverages := A.averages
  translate := by
    intro r hr f x
    change A.smooth r _ x = A.smooth r _ 0
    simp [Slab.smooth_apply]

namespace Convolver

variable (A : Convolver d) {r : ℝ}

lemma at_zero (hr : 0 < r) {f : Test d} {C : ℝ} (h : ∀ z, ‖z‖ ≤ r → |f z| ≤ C) :
    |A.smooth r f 0| ≤ C := by
  refine abs_le.mpr <| A.smooth_mem hr fun z hz => ?_
  rw [zero_add]
  exact abs_le.mp (h z hz)

lemma difference (hr : 0 < r) {f g : Test d} {C : ℝ}
    (h : ∀ z, ‖z‖ ≤ r → |f z - g z| ≤ C) : |A.smooth r f 0 - A.smooth r g 0| ≤ C := by
  rw [← ContinuousMap.sub_apply,← map_sub]
  exact A.at_zero hr h

lemma contraction (hr : 0 < r) {f : Test d} {L : ℝ}
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) (x y : Space d) :
    |A.smooth r f x - A.smooth r f y| ≤ L * dist x y := by
  rw [A.translate hr f x,A.translate hr f y]
  apply A.difference hr
  intro z _
  simpa only [offset_apply,dist_add_right] using h (x+z) (y+z)

end Convolver

end TruthMines.WeakSlicing
