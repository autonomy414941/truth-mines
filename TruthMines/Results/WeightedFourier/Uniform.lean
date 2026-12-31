module

public import TruthMines.Results.WeightedFourier.BaseError
public import TruthMines.Results.WeightedFourier.Pitch

/-!
# The pointwise Fourier budget holds simultaneously at every frequency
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
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

namespace Profile

variable {W : Profile} {p D s : ℝ} {d n : ℕ} [NeZero d] {U : ℕ → Pair d}

lemma uniform (h : Pattern U p (W.pitch p s) (n+1)) (hD : 0 < D) (hs : 0 < s)
    (hb : s^(1+loss d/p) ≤ D * W.partialSum (loss d/p) (n+1)) :
    Uniform (law (fun i => (U i).l) p (W.portion (loss d/p) n) (n+1))
      (law (fun i => (U i).r) p (W.portion (loss d/p) n) (n+1)) p D := by
  have hp := zero_lt_one.trans_le h.hp
  have hu := div_pos (half_pos d) hp
  have ht := W.portion_mem hu n
  let Z := W.partialSum (loss d/p) (n+1)
  have hz : 0 < Z := W.prefix_pos _ _
  let E := share p / (24*Z) * s^(1+loss d/p)
  have he := share_pos_of_pos hp
  have hE : 0 ≤ E := by unfold E; positivity
  have hc : 24 * E ≤ D := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ share p / (24*Z) by positivity)) (by norm_num : (0:ℝ) ≤ 24)).trans ?_
    change 24 * (share p / (24*Z) * (D * Z)) ≤ D
    refine (le_of_eq ?_).trans (mul_le_of_le_one_left hD.le
      (show share p ≤ 1 from sub_le_self _ (by positivity)))
    field_simp
  apply law_uniform hp
  refine ⟨hD.le,fun ξ => (base_error _ _ _ hp ht ξ).trans ?_⟩
  refine (sum_frequencies _ _ h.physical_pos h.grow hE ξ ?_).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  intro i hi
  exact h.at_frequency hi (mul_nonneg (mass_pos_of_pos hp i).le (ht i).1)
    (W.pitch_fourier hp hs (loss d) n i) ξ

end Profile

end TruthMines.WeightedFourier
