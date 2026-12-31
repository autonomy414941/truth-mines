module

public import TruthMines.Results.CriticalFourierDisk.Threshold

/-!
# Summing overlapping thresholds on two geometric grids
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.CramerWold
open TruthMines.FourierTransport
open TruthMines.MomentSlicing
open TruthMines.Core.Analysis.GeometricBand (band band_nn band_sum scale scale_pos size total total_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing
open Finset

lemma schur (A : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (N J : ℕ) {R C : ℝ} (hR : 0 ≤ R)
    (hn : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j ∈ range (N+1), A i j ≤ R)
    (hc : ∀ j, ∑ i ∈ range (J+1), A i j ≤ C) :
    (∑ i ∈ range (J+1), (∑ j ∈ range (N+1), a j * A i j)^2) ≤
      R * (C * ∑ j ∈ range (N+1), a j^2) := by
  have he (i : ℕ) :
      (∑ j ∈ range (N+1), a j * A i j)^2 ≤ R * ∑ j ∈ range (N+1), a j^2 * A i j := by
    have hu := sum_mul_sq_le_sq_mul_sq (range (N+1))
      (fun j => a j * √(A i j)) (fun j => √(A i j))
    simp only [mul_assoc,← sq, mul_pow,Real.sq_sqrt (hn i _)] at hu
    rw [mul_comm R]
    exact hu.trans (mul_le_mul_of_nonneg_left (hr i)
      (sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hn i j)))
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [← Finset.mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ hR
  rw [mul_comm C,Finset.sum_mul]
  exact sum_le_sum fun j _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hc j) (sq_nonneg _)

variable {p : ℝ} {t : ℕ → ℝ}

def decayGap (p : ℝ) := (2:ℝ) ^ margin p - 1

lemma decayGap_pos (hp : 1 < p) : 0 < decayGap p :=
  sub_pos.mpr (Real.one_lt_rpow (by norm_num) (margin_pos hp))

def amplification (p : ℝ) := √(total (decayGap p) * total (margin p))

lemma amplification_pos (hp : 1 < p) : 0 < amplification p :=
  Real.sqrt_pos.mpr (mul_pos (total_pos (decayGap_pos hp)) (total_pos (margin_pos hp)))

def overlap (p : ℝ) (t : ℕ → ℝ) (i j : ℕ) :=
  band (t j ^ margin p) (scale (i+1) ^ margin p)

lemma overlap_row (hp : 1 < p) (ht : ∀ j, 0 < t j) (hg : ∀ j, 2*t (j+1) ≤ t j)
    (N i : ℕ) : ∑ j ∈ range (N+1), overlap p t i j ≤ total (decayGap p) := by
  simp only [overlap,band,min_comm (t _ ^ margin p / _)]
  apply TruthMines.Core.Analysis.GeometricBand.geometric_total
    (Real.rpow_pos_of_pos (scale_pos _) _) (decayGap_pos hp)
    (fun j => t j ^ margin p) (fun j => Real.rpow_pos_of_pos (ht j) _)
  intro j
  rw [decayGap,add_sub_cancel,← Real.mul_rpow (by norm_num) (ht _).le]
  exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (ht _).le) (hg j) (margin_pos hp).le

lemma overlap_square (hp : 1 < p) (ht : ∀ j, 0 < t j) (hg : ∀ j, 2*t (j+1) ≤ t j)
    (a : ℕ → ℝ) (N J : ℕ) :
    (∑ i ∈ range (J+1), (∑ j ∈ range (N+1), a j * overlap p t i j)^2) ≤
      (amplification p * √(∑ j ∈ range (N+1), a j^2))^2 := by
  have h := total_pos (decayGap_pos hp)
  rw [amplification,mul_pow,Real.sq_sqrt (mul_pos h (total_pos (margin_pos hp))).le,
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_assoc]
  refine schur _ a N J h.le (fun i j => band_nn (Real.rpow_pos_of_pos (ht j) _).le
    (Real.rpow_pos_of_pos (scale_pos _) _)) (overlap_row hp ht hg N) (fun j => ?_)
  simpa only [overlap,size,one_mul] using band_sum (margin_pos hp)
    (Real.rpow_pos_of_pos (ht j) (margin p)).le zero_lt_one J

end TruthMines.CriticalFourierDisk
