/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.EnvelopeConcavity
public import Mathlib.Analysis.Convex.Jensen

/-!
# Finite grid integration by parts for the envelope estimate

The discrete trapezoidal identities are exact. Concavity bounds their sums by true interval
integrals, so no differentiability of the slice boundaries is required.
-/

@[expose] public section

open Set Finset MeasureTheory intervalIntegral
open scoped BigOperators Interval

namespace TruthMines.Results.HuhProjectionAreaPentagon

/-- Uniform grid on the actual real unit interval. -/
noncomputable def gridPoint (n j : ℕ) : ℝ := (j : ℝ) / n

theorem gridPoint_zero (n : ℕ) : gridPoint n 0 = 0 := by simp [gridPoint]

theorem gridPoint_last {n : ℕ} (hn : 0 < n) : gridPoint n n = 1 := by
  unfold gridPoint
  exact div_self (by positivity)

theorem gridPoint_mono {n i j : ℕ} (h : i ≤ j) :
    gridPoint n i ≤ gridPoint n j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem gridPoint_mem {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    gridPoint n j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by unfold gridPoint; positivity, ?_⟩
  rw [← gridPoint_last hn]
  exact gridPoint_mono hj

theorem gridPoint_step (n j : ℕ) :
    gridPoint n (j + 1) - gridPoint n j = 1 / (n : ℝ) := by
  unfold gridPoint
  push_cast
  ring

theorem gridPoint_reflect {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    gridPoint n (n - j) = 1 - gridPoint n j := by
  unfold gridPoint
  rw [Nat.cast_sub hj]
  field_simp [show (n : ℝ) ≠ 0 by positivity]

noncomputable def gridAverage (n : ℕ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (f (gridPoint n j) + f (gridPoint n (j + 1))) / 2

noncomputable def gridDelta (n : ℕ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  f (gridPoint n (j + 1)) - f (gridPoint n j)

/-- Discrete integration of `-e df` using trapezoidal endpoint averages. -/
noncomputable def gridMixed (n : ℕ) (e f : ℝ → ℝ) : ℝ :=
  -(∑ j ∈ Finset.range n, gridAverage n e j * gridDelta n f j)

theorem grid_product_telescoping {n k : ℕ} (hkn : k ≤ n) (e f : ℝ → ℝ) :
    (∑ j ∈ Finset.Ico k n,
      (gridAverage n e j * gridDelta n f j + gridAverage n f j * gridDelta n e j)) =
      e (gridPoint n n) * f (gridPoint n n) - e (gridPoint n k) * f (gridPoint n k) := by
  calc
    _ = ∑ j ∈ Finset.Ico k n,
      (e (gridPoint n (j + 1)) * f (gridPoint n (j + 1)) -
        e (gridPoint n j) * f (gridPoint n j)) :=
      Finset.sum_congr rfl fun j _ => by unfold gridAverage gridDelta; ring
    _ = _ := sum_Ico_sub (fun j => e (gridPoint n j) * f (gridPoint n j)) hkn

/-- Trapezoidal sums under a concave continuous profile on any terminal grid interval
are bounded by its actual Lebesgue integral. -/
theorem grid_trapezoid_le_integral {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hc : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∑ j ∈ Finset.Ico k n, (gridPoint n (j + 1) - gridPoint n j) * gridAverage n f j) ≤
      ∫ x in gridPoint n k..1, f x := by
  have hint : ∀ j ∈ Set.Ico k n,
      IntervalIntegrable f volume (gridPoint n j) (gridPoint n (j + 1)) := by
    intro j hj
    have hj' := hj.2
    have h0 := (gridPoint_mem hn hj'.le).1
    have h1 := (gridPoint_mem hn (Nat.succ_le_of_lt hj')).2
    apply (hc.mono (Icc_subset_Icc h0 h1)).intervalIntegrable_of_Icc
    exact gridPoint_mono (Nat.le_succ j)
  calc
    _ ≤ ∑ j ∈ Finset.Ico k n, ∫ x in gridPoint n j..gridPoint n (j + 1), f x :=
      Finset.sum_le_sum fun j hj => by
        have hj' := (Finset.mem_Ico.mp hj).2
        exact chord_trapezoid_le_integral hf hc
          (gridPoint_mem hn hj'.le).1 (gridPoint_mem hn (Nat.succ_le_of_lt hj')).2
          (gridPoint_mono (Nat.le_succ j))
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals_Ico hk hint, gridPoint_last hn]

private theorem gridAverage_nonneg {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) {j : ℕ} (hj : j < n) :
    0 ≤ gridAverage n f j :=
  div_nonneg (add_nonneg (hf _ (gridPoint_mem hn hj.le))
    (hf _ (gridPoint_mem hn (Nat.succ_le_of_lt hj)))) (by norm_num)

private theorem gridMixed_ordered {n : ℕ} (hn : 0 < n) {e f : ℝ → ℝ}
    (he : ConcaveOn ℝ (Icc (0 : ℝ) 1) e) (hce : ContinuousOn e (Icc (0 : ℝ) 1))
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hcf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hne : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x) (hnf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hEe : ∀ x ∈ Icc (0 : ℝ) 1, e x ≤ 1 - x)
    (hFf : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ x)
    (hIJ : unitMass f ≤ unitMass e) :
    gridMixed n e f ≤ (3 / 10 : ℝ) * (unitMass e + unitMass f) := by
  let I := unitMass e
  let J := unitMass f
  have hI : 0 ≤ I := unitMass_nonneg hne
  have hJ : 0 ≤ J := unitMass_nonneg hnf
  obtain ⟨k, hkm, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun j => f (gridPoint n j)) ⟨0, by simp⟩
  have hk : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hkm)
  have hmax' (j : ℕ) (hj : j ≤ n) : f (gridPoint n j) ≤ f (gridPoint n k) :=
    hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hinc (j : ℕ) (hj : j < k) : 0 ≤ gridDelta n f j := by
    unfold gridDelta
    rw [sub_nonneg]
    have h := hf.min_le_of_mem_Icc (gridPoint_mem hn (hj.le.trans hk)) (gridPoint_mem hn hk)
      ⟨gridPoint_mono (Nat.le_succ j), gridPoint_mono (Nat.succ_le_of_lt hj)⟩
    simpa only [min_eq_left (hmax' j (hj.le.trans hk))] using h
  have hdec (j : ℕ) (hkj : k ≤ j) (hj : j < n) : gridDelta n f j ≤ 0 := by
    unfold gridDelta
    rw [sub_nonpos]
    have h := hf.min_le_of_mem_Icc (gridPoint_mem hn hk)
      (gridPoint_mem hn (Nat.succ_le_of_lt hj))
      ⟨gridPoint_mono hkj, gridPoint_mono (Nat.le_succ j)⟩
    simpa only [min_eq_right (hmax' (j + 1) (Nat.succ_le_of_lt hj))] using h
  have hfirst : 0 ≤ ∑ j ∈ Finset.Ico 0 k, gridAverage n e j * gridDelta n f j := by
    apply Finset.sum_nonneg
    intro j hj
    have hj' := (Finset.mem_Ico.mp hj).2
    exact mul_nonneg (gridAverage_nonneg hn hne (hj'.trans_le hk)) (hinc j hj')
  have hsplit := Finset.sum_Ico_consecutive (fun j => gridAverage n e j * gridDelta n f j)
    (Nat.zero_le k) hk
  simp only [Nat.Ico_zero_eq_range] at hsplit hfirst
  have hQ : gridMixed n e f ≤ -(∑ j ∈ Finset.Ico k n,
      gridAverage n e j * gridDelta n f j) := by
    unfold gridMixed
    linarith
  by_cases hkn : k = n
  · subst k
    simp at hQ
    exact hQ.trans (by positivity)
  have hk' : k < n := lt_of_le_of_ne hk hkn
  let m := gridPoint n k
  let M := f m
  let c := envelopeCap I
  let l : ℝ → ℝ := fun x => 1 - x
  have hm : m ∈ Icc (0 : ℝ) 1 := gridPoint_mem hn hk
  have hm' : m < 1 := by
    change (k : ℝ) / (n : ℝ) < 1
    exact (div_lt_one (by positivity : 0 < (n : ℝ))).2 (by exact_mod_cast hk')
  have hM : 0 ≤ M := hnf _ hm
  have hMm : M ≤ m := hFf _ hm
  have hMJ : M ≤ 2 * J := height_le_twice_mass hf hcf hnf hm
  have hec (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : e x ≤ c x :=
    le_min (height_le_twice_mass he hce hne hx) (hEe x hx)
  have hcavg (j : ℕ) (hj : j < n) : gridAverage n e j ≤ gridAverage n c j := by
    unfold gridAverage
    linarith [hec _ (gridPoint_mem hn hj.le), hec _ (gridPoint_mem hn (Nat.succ_le_of_lt hj))]
  have hQ' : gridMixed n e f ≤ -(∑ j ∈ Finset.Ico k n,
      gridAverage n c j * gridDelta n f j) := by
    refine hQ.trans (neg_le_neg (Finset.sum_le_sum fun j hj => ?_))
    obtain ⟨hkj,hj'⟩ := Finset.mem_Ico.mp hj
    exact mul_le_mul_of_nonpos_right (hcavg j hj') (hdec j hkj hj')
  let C := M / (1 - m)
  have hC : 0 ≤ C := div_nonneg hM (sub_nonneg.mpr hm.2)
  have hCM : C * (1 - m) = M := by dsimp [C]; field_simp [ne_of_gt (sub_pos.mpr hm')]
  have hcl (x : ℝ) (hx : x ∈ Icc m 1) : C * l x ≤ f x := by
    have hch := concave_chord_le hf hm.1 (b := 1) le_rfl hx.1 hx.2 hm'
    have h0 : 0 ≤ ((x - m) / (1 - m)) * f 1 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hm.2)) (hnf 1 ⟨zero_le_one,le_rfl⟩)
    have heq : C * l x = ((1 - x) / (1 - m)) * f m := by
      dsimp [C, l, M]
      ring
    rw [heq]
    linarith
  have hlf (j : ℕ) (hkj : k ≤ j) (hj : j < n) :
      C * gridAverage n l j ≤ gridAverage n f j := by
    unfold gridAverage
    have h0 := hcl (gridPoint n j) ⟨gridPoint_mono hkj,(gridPoint_mem hn hj.le).2⟩
    have h1 := hcl (gridPoint n (j + 1)) ⟨gridPoint_mono (hkj.trans (Nat.le_succ j)),
      (gridPoint_mem hn (Nat.succ_le_of_lt hj)).2⟩
    linarith
  have hdc (j : ℕ) : gridDelta n c j ≤ 0 := by
    unfold gridDelta c envelopeCap
    have h := gridPoint_mono (n := n) (Nat.le_succ j)
    exact sub_nonpos.mpr (min_le_min_left _ (by linarith))
  have hsum : (∑ j ∈ Finset.Ico k n, gridAverage n f j * gridDelta n c j) ≤
      C * (∑ j ∈ Finset.Ico k n, gridAverage n l j * gridDelta n c j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hkj,hj'⟩ := Finset.mem_Ico.mp hj
    have h := mul_le_mul_of_nonpos_right (hlf j hkj hj') (hdc j)
    simpa only [mul_assoc] using h
  have hc1 : c 1 = 0 := by
    unfold c envelopeCap
    rw [sub_self, min_eq_right (by linarith)]
  have hp1 := grid_product_telescoping hk c f
  rw [Finset.sum_add_distrib, gridPoint_last hn, hc1, zero_mul, zero_sub] at hp1
  have hp2 := grid_product_telescoping hk c l
  rw [Finset.sum_add_distrib, gridPoint_last hn, hc1, zero_mul, zero_sub] at hp2
  have ht : (∑ j ∈ Finset.Ico k n, (gridPoint n (j + 1) - gridPoint n j) *
      gridAverage n c j) ≤ (1 - m) * envelopePsi I m := by
    exact (grid_trapezoid_le_integral hn hk (envelopeCap_concave I)
      (envelopeCap_continuous I).continuousOn).trans_eq (envelopeCap_integral hI hm hm')
  have htl : (∑ j ∈ Finset.Ico k n, gridAverage n c j * gridDelta n l j) =
      -(∑ j ∈ Finset.Ico k n, (gridPoint n (j + 1) - gridPoint n j) *
        gridAverage n c j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold gridDelta l; ring
  rw [htl] at hp2
  have heq2 : C * (∑ j ∈ Finset.Ico k n, gridAverage n l j * gridDelta n c j) =
      -(c m * M) + C * (∑ j ∈ Finset.Ico k n, (gridPoint n (j + 1) - gridPoint n j) *
        gridAverage n c j) := by
    have he : (∑ j ∈ Finset.Ico k n, gridAverage n l j * gridDelta n c j) =
        -(c m * (1 - m)) + (∑ j ∈ Finset.Ico k n,
          (gridPoint n (j + 1) - gridPoint n j) * gridAverage n c j) := by
      change -_ + _ = -(c m * (1 - m)) at hp2
      linarith
    rw [he, mul_add, mul_neg, show C * (c m * (1 - m)) = c m * M by rw [← hCM]; ring]
  rw [heq2] at hsum
  have ht' := mul_le_mul_of_nonneg_left ht hC
  rw [← mul_assoc, hCM] at ht'
  have hfinal : gridMixed n e f ≤ M * envelopePsi I m := by
    change _ + _ = -(c m * M) at hp1
    linarith
  exact hfinal.trans (envelope_mixed_bound hI hJ hIJ hm' hM hMm hMJ)

theorem gridMixed_reflect {n : ℕ} (hn : 0 < n) (e f : ℝ → ℝ)
    (he1 : e 1 = 0) (hf0 : f 0 = 0) :
    gridMixed n (fun x => f (1 - x)) (fun x => e (1 - x)) = gridMixed n e f := by
  have hrev (j : ℕ) (hj : j < n) :
      gridAverage n (fun x => f (1 - x)) j * gridDelta n (fun x => e (1 - x)) j =
        -(gridAverage n f (n - 1 - j) * gridDelta n e (n - 1 - j)) := by
    simp only [gridAverage, gridDelta]
    have h0 := gridPoint_reflect hn hj.le
    have h1 := gridPoint_reflect hn (Nat.succ_le_of_lt hj)
    rw [← h0, ← h1, show n - j = n - 1 - j + 1 by omega,
      show n - (j + 1) = n - 1 - j by omega]
    ring
  unfold gridMixed
  have href := Finset.sum_range_reflect
    (fun j => -(gridAverage n f j * gridDelta n e j)) n
  rw [Finset.sum_congr rfl (fun j hj => hrev j (Finset.mem_range.mp hj)),
    href, Finset.sum_neg_distrib, neg_neg]
  have ht := grid_product_telescoping (Nat.zero_le n) e f
  rw [Finset.sum_add_distrib, Nat.Ico_zero_eq_range, gridPoint_last hn, gridPoint_zero,
    he1, hf0, zero_mul, mul_zero, sub_self] at ht
  linarith

/-- The exact mixed estimate on every nonempty uniform grid, under the actual
concave profile inequalities. -/
theorem gridMixed_bound {n : ℕ} (hn : 0 < n) {e f : ℝ → ℝ}
    (he : ConcaveOn ℝ (Icc (0 : ℝ) 1) e) (hce : ContinuousOn e (Icc (0 : ℝ) 1))
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hcf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hne : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x) (hnf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hEe : ∀ x ∈ Icc (0 : ℝ) 1, e x ≤ 1 - x)
    (hFf : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ x) (he1 : e 1 = 0) (hf0 : f 0 = 0) :
    gridMixed n e f ≤ (3 / 10 : ℝ) * (unitMass e + unitMass f) := by
  by_cases h : unitMass f ≤ unitMass e
  · exact gridMixed_ordered hn he hce hf hcf hne hnf hEe hFf h
  · have hmem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h' := gridMixed_ordered hn (reflect_concave hf) (reflect_continuous hcf)
      (reflect_concave he) (reflect_continuous hce)
      (fun x hx => hnf _ (hmem x hx)) (fun x hx => hne _ (hmem x hx))
      (fun x hx => hFf _ (hmem x hx)) (fun x hx => by
        simpa using hEe _ (hmem x hx))
      (by rw [reflect_mass, reflect_mass]; exact le_of_not_ge h)
    rw [gridMixed_reflect hn e f he1 hf0, reflect_mass, reflect_mass, add_comm] at h'
    exact h'

end TruthMines.Results.HuhProjectionAreaPentagon
