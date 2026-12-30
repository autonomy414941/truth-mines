module

public import TruthMines.Results.WeightedFourier.Stopping

/-!
# Summing a geometric majorant over physical transport scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open Finset

def band (t x : ℝ) := min (t/x) (x/t)

def total (a : ℝ) := 2 * (1+a) / a

def size (L : ℝ) (i : ℕ) := L * scale (i+1)

variable {a t x L : ℝ}

lemma band_nn (ht : 0 ≤ t) (hx : 0 < x) : 0 ≤ band t x :=
  le_min (by positivity) (by positivity)

lemma band_unit (hx : 0 < x) : band t x ≤ 1 := by
  rcases le_total t x with h|h
  · exact (min_le_left ..).trans ((div_le_one hx).mpr h)
  exact (min_le_right ..).trans ((div_le_one (hx.trans_le h)).mpr h)

lemma low (hx : 0 < x) (h : x ≤ t) : t * band t x = x := by
  have ht := hx.trans_le h
  have he := ((div_le_one ht).mpr h).trans ((one_le_div hx).mpr h)
  rw [band,min_eq_right he,mul_div_cancel₀ _ ht.ne']

lemma high (ht : 0 < t) (h : t ≤ x) : band t x = t/x :=
  min_eq_left (((div_le_one (ht.trans_le h)).mpr h).trans ((one_le_div ht).mpr h))

lemma total_pos (ha : 0 < a) : 0 < total a := by unfold total; positivity

lemma size_pos (hL : 0 < L) (i : ℕ) : 0 < size L i := mul_pos hL (scale_pos _)

lemma size_le (hL : 0 < L) (i : ℕ) : size L i ≤ L :=
  mul_le_of_le_one_right hL.le (scale_unit _)

lemma band_sum (ha : 0 < a) (ht : 0 ≤ t) (hL : 0 < L) (N : ℕ) :
    (∑ i ∈ range (N+1), band t (size L i ^ a)) ≤ total a := by
  rcases ht.eq_or_lt with rfl|ht
  · simpa [band] using (total_pos ha).le
  apply WeakSlicing.Profile.geometric_total ht ha
    (fun i => size L i ^ a) (fun i => Real.rpow_pos_of_pos (size_pos hL _) _)
  intro i
  simp only [size,Real.mul_rpow hL.le (scale_pos _).le]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scale_decay ha (i+1)) (by positivity)

end TruthMines.WeightedFourier
