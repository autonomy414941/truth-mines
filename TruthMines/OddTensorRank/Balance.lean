module

public import TruthMines.OddTensorRank.Median

/-!
# Weighted medians with an imbalance constraint

Normalize the site weights to sum to one. The distance from one half to
the nearest subset sum is the imbalance. On each side of a median the
mass is at most one half minus that distance. Sites tied at the median
are available for both sides. Only twice the imbalance needs to pay
the separate central estimate.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.OddTensorRank

variable {S : Type} [Fintype S]

/-- Distance of the closest subset sum to one half, for normalized weights. -/
def imbalance (a : S → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun s : Finset S => |1/2 - ∑ i ∈ s, a i|)

lemma imbalance_nonneg (a : S → ℝ) : 0 ≤ imbalance a :=
  le_inf' _ _ (fun _ _ => abs_nonneg _)

lemma gap_le (a : S → ℝ) (s : Finset S) :
    imbalance a ≤ |1/2 - ∑ i ∈ s, a i| :=
  inf'_le (fun u : Finset S => |1/2 - ∑ i ∈ u, a i|) (mem_univ s)

lemma imbalance_le_half (a : S → ℝ) : imbalance a ≤ 1/2 := by
  simpa using gap_le a ∅

private lemma half_bound (a : S → ℝ) (s : Finset S) (h : ∑ i ∈ s, a i ≤ 1/2) :
    ∑ i ∈ s, a i ≤ 1/2 - imbalance a := by
  have b := gap_le a s
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at b
  linarith

private lemma median [Nonempty S] (a c : S → ℝ) (ha : ∑ i, a i = 1) :
    ∃ k, (∑ i with c i < c k, a i) ≤ 1/2 - imbalance a ∧
      (∑ i with c k < c i, a i) ≤ 1/2 - imbalance a := by
  let s := univ.filter (fun k => 1/2 ≤ ∑ i with c i ≤ c k, a i)
  have hn : s.Nonempty := by
    obtain ⟨j,hj,h⟩ := univ.exists_max_image c univ_nonempty
    refine ⟨j,mem_filter.mpr ⟨hj, ?_⟩⟩
    rw [filter_true_of_mem h,ha]
    norm_num
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image c hn
  refine ⟨k, half_bound _ _ ?_, half_bound _ _ ?_⟩
  · by_contra! h
    let l := univ.filter (fun i => c i < c k)
    have hl : l.Nonempty := by
      by_contra! e
      change 1/2 < ∑ i ∈ l, a i at h
      rw [e,sum_empty] at h
      norm_num at h
    obtain ⟨j,hj,hmax⟩ := l.exists_max_image c hl
    have lj := (mem_filter.mp hj).2
    have he : univ.filter (fun i => c i ≤ c j) = l := by
      apply filter_congr
      intro i hi
      exact ⟨fun u => u.trans_lt lj, fun u => hmax _ (mem_filter.mpr ⟨hi,u⟩)⟩
    apply (not_le.mpr lj) (hmin j (mem_filter.mpr ⟨mem_univ j,?_⟩))
    rw [he]
    exact h.le
  · have e := sum_filter_add_sum_filter_not univ (fun i => c i ≤ c k) a
    simp only [not_le,ha] at e
    linarith [(mem_filter.mp hk).2]

theorem weighted_split [Nonempty S] (a c : S → ℝ) (hn : ∀ i, 0 ≤ a i)
    (ha : ∑ i, a i = 1) :
    ∃ k, ∀ (f : S → ℝ) (L R C : ℝ), (∀ i, c i ≤ c k → f i ≤ L) →
      (∀ i, c k ≤ c i → f i ≤ R) → (∀ i, c i = c k → f i ≤ C) →
      ∑ i, a i * f i ≤ (1/2 - imbalance a) * (L+R) + 2 * imbalance a * C := by
  obtain ⟨k,hl,hr⟩ := median a c ha
  refine ⟨k, ?_⟩
  intro f L R C l r mid
  let z := min C (min L R)
  have zl : z ≤ L := (min_le_right _ _).trans (min_le_left _ _)
  have zr : z ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  have zc : z ≤ C := min_le_left _ _
  have pt (i : S) :
      a i * f i ≤ a i * z +
        (if c i < c k then a i * (L-z) else 0) +
        (if c k < c i then a i * (R-z) else 0) := by
    rcases lt_trichotomy (c i) (c k) with h|h|h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
      linarith only [mul_le_mul_of_nonneg_left (l i h.le) (hn i)]
    · have h' : f i ≤ z := le_min (mid i h) (le_min (l i h.le) (r i h.ge))
      simpa only [h,lt_self_iff_false,ite_false,add_zero] using
        mul_le_mul_of_nonneg_left h' (hn i)
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
      linarith only [mul_le_mul_of_nonneg_left (r i h.le) (hn i)]
  have hs := sum_le_sum (s := univ) (fun i _ => pt i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_mul,← sum_mul,← sum_mul,ha]
    at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr zl),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr zr),
    mul_le_mul_of_nonneg_left zc (imbalance_nonneg a)]

end TruthMines.OddTensorRank
