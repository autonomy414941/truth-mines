module

public import TruthMines.Results.SphericalCoupling.StrongPieces

/-!
# Compactly supported recovery by one fiber transform
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.EvenSlicing.Slice TruthMines.WeakSlicing

namespace EvenCase

variable {d j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

def kernel (N : ℕ) :=
  ∑ i ∈ Finset.range (N+1),
    A.inverse (scale (i+1)) (E.mid * block A.averages E N i)

private lemma single_support (N i : ℕ) :
    vanishes (E.mid * block A.averages E N i) 3 := by
  intro x hx
  rw [ContinuousMap.mul_apply, E.mid_vanishes _ hx,zero_mul]

private lemma term_support (N i : ℕ) :
    vanishes (A.inverse (scale (i+1)) (E.mid * block A.averages E N i)) 4 :=
  fun x hx => A.inverse_vanishes (scale_pos _).le (single_support A E N i) x
    (by linarith [scale_unit (i+1)])

theorem support (N : ℕ) : vanishes (kernel A E N) 4 := by
  intro x hx
  rw [kernel,ContinuousMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => term_support A E N i _ hx

theorem recover (N : ℕ) (x : Space d) :
    recovery A.averages E N x = fiber A.V (kernel A E N) x := by
  rw [kernel, fiber_sum _ _ _ (fun i _ => term_support A E N i),recovery,ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => A.smooth_eq (scale_pos _) (single_support A E N i) x

def base (N : ℕ) :=
  A.inverse (scale 1) (A.smooth (scale 2) (veil A.averages N 1))

lemma centered_identity (N : ℕ) (x : Space d) :
    (∑ i ∈ Finset.range (N+1),
      A.inverse (scale (i+1)) (localized E (block A.averages E N i) x)) =
        kernel A E N - E.mid x • base A N := by
  have he : (∑ i ∈ Finset.range (N+1), A.inverse (scale (i+1)) (block A.averages E N i)) =
      base A N :=
    telescope A.averages E N (fun i => A.inverse (scale i)) fun _ _ hf =>
      A.inverse_smooth (scale_pos _) (scale_pos _) hf
  simp only [localized,map_sub,map_smul,Finset.sum_sub_distrib,
    ← Finset.smul_sum,he,kernel]

lemma base_lip (N : ℕ) (x y : Space d) :
    unitVolume A.V * |E.mid x * base A N x - E.mid x * base A N y| ≤
      localCost^(2*j+1) * dist x y := by
  have h : unitVolume A.V * |base A N x - base A N y| ≤
      64^(2*j+1) * (256^(2*j+1) * dist x y) := by
    apply A.inverse_difference (scale_pos _) _ _ _ (by positivity)
    intro z _
    apply A.smooth_deviation (scale_pos _)
    intro w _
    refine (veil_lip A.averages (stable A) N 1 _ _).trans ?_
    rw [dist_add_right,dist_add_right,pow_succ 256, ← mul_assoc, ← mul_assoc,
      ← mul_pow, show scale 1 * 256 = 1 by norm_num [scale],one_pow,one_mul]
    linarith [dist_nonneg (x := x) (y := y)]
  have he : |E.mid x| ≤ 12^(2*j+1) := mid_abs E x
  rw [← mul_sub, abs_mul, mul_left_comm]
  refine (mul_le_mul he h (mul_nonneg (unitVolume_pos _).le (abs_nonneg _))
    (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (by norm_num [localCost,pieceCost,baseCost,factorLength]) _) dist_nonneg

theorem kernel_lip (N : ℕ) (x y : Space d) :
    unitVolume A.V * |kernel A E N x - kernel A E N y| ≤
      (2*localCost)^(2*j+1) * dist x y := by
  apply A.extend_lip N
  intro u v huv
  have h := A.sum_difference E N (block A.averages E N)
    (fun _ hi => block_bounds A.averages E hi) (block_lip A E N) huv
  rw [centered_identity, ContinuousMap.sub_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,
    sub_sub_sub_comm] at h
  have ht := abs_sub_le (kernel A E N u - kernel A E N v)
    (E.mid u * base A N u - E.mid u * base A N v) 0
  rw [sub_zero,sub_zero] at ht
  refine (mul_le_mul_of_nonneg_left ht (unitVolume_pos _).le).trans ?_
  rw [mul_add]
  have he := mul_le_mul_of_nonneg_right (twice_pow _ localCost_pos.le (2*j))
    (dist_nonneg (x := u) (y := v))
  linarith only [h,base_lip A E N u v,he]

end EvenCase

end TruthMines.SphericalCoupling
