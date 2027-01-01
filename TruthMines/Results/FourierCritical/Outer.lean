module

public import TruthMines.Results.FourierCritical.Loss

/-!
# Charge the physical cutoffs to one moment
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_decay scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport

open Finset

variable {d : ℕ} {a L q B : ℝ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]

def outside (μ : Measure (Space d)) (L a : ℝ) (i : ℕ) :=
  μ.real (outer d (L * scale (i+1)^a))

def debit (L a q : ℝ) (i : ℕ) (x : Space d) :=
  (outer d (L * scale (i+1)^a)).indicator (fun _ => L^q * scale (i+1)^(a*q)) x

lemma debit_int (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (L a q : ℝ) (i : ℕ) : Integrable (debit L a q i) μ :=
  (integrable_const _).indicator (outer_measurable ..)

lemma debit_eq (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (L a q : ℝ) (i : ℕ) :
    (∫ x, debit L a q i x ∂μ) = L^q * (outside μ L a i * scale (i+1)^(a*q)) := by
  unfold debit outside
  rw [integral_indicator_const _ (outer_measurable ..),smul_eq_mul]
  ring

lemma debit_le (hL : 0 < L) (hq : 0 < q) (hs : 1 < a*q) (x : Space d) (N : ℕ) :
    (∑ i ∈ range N, debit L a q i x) ≤ 2 * ‖x‖^q := by
  let R (i : ℕ) := L^q * scale i ^ (a*q)
  let F (i : ℕ) := min (R i) (2 * ‖x‖^q)
  have hn (i : ℕ) : 0 ≤ R i := mul_nonneg (by positivity) (Real.rpow_nonneg (scale_pos i).le _)
  have he (i : ℕ) : 2 * R (i+1) ≤ R i := by
    have hi := scale_pos (i+1)
    have h := (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 1+a*q)
      (by positivity : 0 ≤ scale (i+1)^(a*q))).trans (scale_decay (zero_lt_one.trans hs) i)
    unfold R
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hm (i : ℕ) : debit L a q i x ≤ F i - F (i+1) := by
    unfold debit
    by_cases h : x ∈ outer d (L * scale (i+1)^a)
    · rw [indicator_of_mem h]
      have hR : R (i+1) ≤ ‖x‖^q := by
        rw [show R (i+1) = (L*scale (i+1)^a)^q from (tail_scale _ _ (scale_pos _) hL).symm]
        exact Real.rpow_le_rpow (mul_nonneg hL.le (Real.rpow_nonneg (scale_pos _).le _)) h hq.le
      change R (i+1) ≤ _
      rw [le_sub_iff_add_le]
      have hb : F (i+1) ≤ R (i+1) := min_le_left ..
      exact le_min (by linarith [he i]) (by linarith)
    rw [indicator_of_notMem h]
    exact sub_nonneg.mpr (min_le_min (by linarith [he i,hn (i+1)]) le_rfl)
  refine (sum_le_sum (s := range N) fun i _ => hm i).trans ?_
  rw [Finset.sum_range_sub']
  exact (sub_le_self _ (le_min (hn _) (by positivity))).trans (min_le_right ..)

lemma moment_sum (hL : 0 < L) (hq : 0 < q) (hs : 1 < a*q)
    (hi : Integrable (fun x => ‖x‖^q) μ) (hm : ∫ x, ‖x‖^q ∂μ ≤ B) (N : ℕ) :
    (∑ i ∈ range N, outside μ L a i * scale (i+1)^(a*q)) ≤ 2 * (B/L^q) := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hL q)
  rw [Finset.mul_sum]
  simp_rw [← debit_eq]
  rw [← integral_finsetSum _ (fun i _ => debit_int μ L a q i)]
  refine (integral_mono (integrable_finsetSum _ fun i _ => debit_int μ L a q i)
    (hi.const_mul 2) (fun x => debit_le hL hq hs x N)).trans ?_
  rw [integral_const_mul,mul_left_comm (L^q),mul_div_cancel₀ _ (by positivity)]
  gcongr

end TruthMines.FourierCritical
