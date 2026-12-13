module

public import TruthMines.WeakSlicing.Profiles

/-!
# A continuous majorant at each distance threshold
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar

open Finset

namespace Profile

private def level (t r : ℝ) := min (r/t) 1 - min (t/r) 1

private lemma level_change {r s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : 2*s ≤ r) :
    min (t/r) (r/t) ≤ 2 * (level t r - level t s) := by
  have hr : 0 < r := by linarith
  have he : 2*(s/t) ≤ r/t := by rw [← mul_div_assoc]; gcongr
  have he' : 2*(t/r) ≤ t/s := by
    rw [← mul_div_assoc,div_le_div_iff₀ hr hs]
    linarith [mul_le_mul_of_nonneg_left h ht.le]
  rcases le_total r t with hrt|htr
  · have hst : s ≤ t := by linarith
    simp only [level, min_eq_left ((div_le_one ht).mpr hrt),
      min_eq_left ((div_le_one ht).mpr hst), min_eq_right ((one_le_div hr).mpr hrt),
      min_eq_right ((one_le_div hs).mpr hst)]
    linarith [min_le_right (t/r) (r/t)]
  rcases le_total t s with hts|hst
  · simp only [level, min_eq_right ((one_le_div ht).mpr htr),
      min_eq_right ((one_le_div ht).mpr hts), min_eq_left ((div_le_one hr).mpr htr),
      min_eq_left ((div_le_one hs).mpr hts)]
    linarith [min_le_left (t/r) (r/t),show 0 ≤ t/r by positivity]
  simp only [level, min_eq_right ((one_le_div ht).mpr htr),
    min_eq_left ((div_le_one ht).mpr hst), min_eq_left ((div_le_one hr).mpr htr),
    min_eq_right ((one_le_div hs).mpr hst)]
  have a : t/r ≤ 1 := (div_le_one hr).mpr htr
  have b : s/t ≤ 1 := (div_le_one ht).mpr hst
  have c : t/r + s/t ≤ 3/2 := by
    have e : (t/r)*(s/t) ≤ 1/2 := by
      field_simp
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  linarith [min_le_left (t/r) (r/t)]

private lemma total_level {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ i ∈ range (N+1), min (t/scale i) (scale i/t)) ≤ 4 := by
  refine (sum_le_sum (s := range (N+1)) (fun i _ =>
    level_change (scale_pos (i+1)) ht (by linarith [scale_pos (i+1),scale_step i] :
      2 * scale (i+1) ≤ scale i))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => level t (scale i))]
  have hi := scale_pos 0
  have hk := scale_pos (N+1)
  have he : level t (scale 0) ≤ 1 :=
    (sub_le_self _ (by have := hi; unfold scale; positivity)).trans (min_le_right ..)
  have hl : -1 ≤ level t (scale (N+1)) := by
    unfold level
    linarith [min_le_right (t / scale (N+1)) 1,
      le_min (by positivity : 0 ≤ scale (N+1) /t) (zero_le_one' ℝ)]
  linarith

def fare (m : ℕ) (t r : ℝ) := min (t * r^m) (r^(m+2) / t)

lemma fare_ratio (m : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    fare m t r / r^(m+1) = min (t/r) (r/t) := by
  rw [fare, ← min_div_div_right (by positivity : 0 ≤ r^(m+1))]
  congr 1 <;> field_simp <;> ring

lemma fare_above {r t : ℝ} (m : ℕ) (ht : 0 < t) (h : t ≤ r) : t^(m+1) ≤ fare m t r := by
  refine le_min ?_ ?_
  · rw [pow_succ, mul_comm]
    gcongr
  · rw [le_div_iff₀ ht,← pow_succ]
    gcongr

private lemma lower_pow {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    {k : ℕ} (hk : 0 < k) : r^k * s ≤ s^k * r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ,pow_succ,mul_assoc,mul_assoc,mul_comm s r]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrs _) (mul_nonneg hr (hr.trans hrs))

def threshold {m : ℕ} (hm : 0 < m) (t : ℝ) (ht : 0 < t) : Profile m where
  cost := fare m t
  continuous := by unfold fare; fun_prop
  zero := by simp [fare,hm.ne']
  budget := 4
  nonneg := by norm_num
  cost_nn := by intro r hr; unfold fare; positivity
  positive := by intro _ r hr; unfold fare; positivity
  lower := by
    intro r s hr hrs
    have hs := hr.trans hrs
    rw [fare,fare,min_mul_of_nonneg _ _ hs,min_mul_of_nonneg _ _ hr]
    refine min_le_min ?_ ?_
    · rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (lower_pow hr hrs hm) ht.le
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (lower_pow hr hrs (by omega)) ht.le
  upper := by
    intro r s hr hrs
    have hs := hr.trans hrs
    rw [fare,fare,min_mul_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (by positivity)]
    refine min_le_min ?_ ?_
    · rw [pow_add,pow_add]
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs 2)
        (by positivity : 0 ≤ t * r^m * s^m)]
    · exact le_of_eq (by ring)
  ceiling := by
    intro r hr
    rcases hr.eq_or_lt with he|hr
    · subst r
      simp [fare,hm.ne']
    rw [← div_le_iff₀ (by positivity),fare_ratio m ht hr]
    rcases le_total t r with h|h
    · exact (min_le_left _ _).trans (((div_le_one hr).mpr h).trans (by norm_num))
    · exact (min_le_right _ _).trans (((div_le_one ht).mpr h).trans (by norm_num))
  total := by
    intro _ N
    simp_rw [fare_ratio m ht (scale_pos _)]
    exact total_level ht N

end Profile

end TruthMines.WeakSlicing
