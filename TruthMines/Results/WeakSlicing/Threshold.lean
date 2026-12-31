module

public import TruthMines.Results.WeakSlicing.Profiles
public import TruthMines.Core.Analysis.GeometricBand

/-!
# A continuous majorant at each distance threshold
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_step)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar

open Finset

namespace Profile

private lemma total_level {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ i ∈ range (N+1), min (t/scale i) (scale i/t)) ≤ 4 := by
  refine (TruthMines.Core.Analysis.GeometricBand.geometric_total ht zero_lt_one scale scale_pos (fun i => ?_) N).trans (by norm_num)
  linarith [scale_pos (i+1),scale_step i]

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
    exact (TruthMines.Core.Analysis.GeometricBand.band_unit (t := t) hr).trans (by norm_num)
  total := by
    intro _ N
    simp_rw [fare_ratio m ht (scale_pos _)]
    exact total_level ht N

end Profile

end TruthMines.WeakSlicing
