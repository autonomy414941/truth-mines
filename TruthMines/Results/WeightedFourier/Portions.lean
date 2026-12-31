module

public import TruthMines.Results.WeightedFourier.Assembly

/-!
# Distribute the moment budget over a finite prefix
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

namespace Profile

variable (W : Profile) {u : ℝ}

def portion (u : ℝ) (n i : ℕ) :=
  W.atLevel i ^ (-u) / (24 * W.partialSum u (n+1) * W.atLevel i)

lemma prefix_ge (u : ℝ) (n : ℕ) : 1 ≤ W.partialSum u (n+1) := by
  have he := single_le_sum (f := fun i => W.atLevel i ^ (-u))
    (fun i _ => (Real.rpow_pos_of_pos (W.level_pos i) _).le)
    (mem_range.mpr (by omega : 0 < n+1))
  simpa only [partialSum,level_zero,Real.one_rpow] using he

lemma portion_mem (hu : 0 < u) (n i : ℕ) : W.portion u n i ∈ Icc (0:ℝ) 1 := by
  have hi := W.level_pos i
  have he := W.prefix_pos u n
  refine ⟨div_nonneg (by positivity) (by positivity),(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact (Real.rpow_le_one_of_one_le_of_nonpos (W.level_ge i) (neg_nonpos.mpr hu.le)).trans
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (W.prefix_ge _ _)) (W.level_ge _))

lemma portion_identity (p u : ℝ) (n i : ℕ) :
    mass p i * W.portion u n i * (radius i ^ p * W.atLevel i) =
      share p / (24 * W.partialSum u (n+1)) * W.atLevel i ^ (-u) := by
  have hi := W.level_pos i
  have he := W.prefix_pos u n
  have hr := radius_pos' i
  rw [mass,residue,Real.rpow_neg hr.le,portion]
  field_simp

lemma portion_total (p u : ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), mass p i * W.portion u n i * (radius i ^ p * W.atLevel i) =
      share p / 24 := by
  simp_rw [W.portion_identity]
  rw [← mul_sum,← partialSum]
  have := W.prefix_pos u n
  field_simp

end Profile

end TruthMines.WeightedFourier
