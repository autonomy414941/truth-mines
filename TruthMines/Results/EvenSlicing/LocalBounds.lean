module

public import TruthMines.Results.EvenSlicing.Overlap

/-!
# Two local estimates independent of the ambient dimension
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.OrthogonalHaar

namespace Slice

variable {d j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

private lemma gate_lip {N i : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hi : r ≤ scale i)
    (x y : Space d) :
    |A.smooth s (gate E N i) x - A.smooth s (gate E N i) y| * r ≤
      272^(2*j+1) * dist x y := by
  apply (le_div_iff₀ hr).mp
  apply A.smooth_deviation hs
  intro z _
  apply (le_div_iff₀ hr).mpr
  unfold gate
  split
  · have e := E.cut_lip (mul_pos (by norm_num : (0:ℝ) < 256) (scale_pos i)) (x+z) (y+z)
    rw [dist_add_right] at e
    exact (mul_le_mul_of_nonneg_left (by linarith : r ≤ 256 * scale i) (abs_nonneg _)).trans e
  · rw [ContinuousMap.one_apply, ContinuousMap.one_apply, sub_self, abs_zero, zero_mul]
    positivity

lemma weight_lip (N i : ℕ) (x y : Space d) :
    |A.weight E N i x - A.weight E N i y| * scale (i+1) ≤ 544^(2*j+1) * dist x y := by
  have a := A.gate_lip E (N := N) (scale_pos (i+1)) (scale_pos (i+2)) le_rfl x y
  have b := A.gate_lip E (N := N) (scale_pos (i+1)) (scale_pos i)
    (scale_anti (by omega : i ≤ i+1)) x y
  have t := mul_le_mul_of_nonneg_right (twice_pow 272 (by norm_num) (2*j))
    (dist_nonneg (x := x) (y := y))
  norm_num at t
  rw [weight, ContinuousMap.sub_apply, ContinuousMap.sub_apply, sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (scale_pos _).le).trans ?_
  rw [add_mul]
  linarith

def baseCost := 272 * factorLength

lemma baseCost_pos : 0 < baseCost := by
  unfold baseCost factorLength
  norm_num

lemma mid_local {N i : ℕ} (hi : i ≤ N) {x y : Space d} (a : A.Near E N i x)
    (hxy : dist x y ≤ 2 * scale (i+1)) :
    |E.mid x - E.mid y| ≤ baseCost^(2*j+1) * scale (i+1)^(2*j) * dist x y := by
  have hs := scale_pos (i+1)
  have he : 1 ≤ factorLength := by linarith [factorLength_ge]
  have hn := zero_le_one.trans he
  have e := E.drift (by positivity) (A.near_gap E hi a)
    (hxy.trans (mul_le_mul_of_nonneg_right factorLength_ge hs.le))
  refine e.2.trans ?_
  dsimp only [Core.Analysis.TransportDual.monomial]
  rw [baseCost, mul_pow, mul_pow, ← mul_assoc]
  gcongr
  omega

end Slice

end TruthMines.EvenSlicing
