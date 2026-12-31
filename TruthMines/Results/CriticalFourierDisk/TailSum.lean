module

public import TruthMines.Results.CriticalFourierDisk.Mass
public import TruthMines.Results.SlicingSharpness.CostLower

/-!
# Summing tail lower bounds with bounded overlap
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

variable {d : ℕ} {p a : ℝ} {v : ℕ → ℝ} {γ : Measure (Space d × Space d)}
    [IsProbabilityMeasure γ]

lemma ticket_cap (hp : 1 ≤ p) (hv : ∀ i, 0 < v i) (hg : ∀ i, 2*v i ≤ v (i+1))
    (z : Space d × Space d) (N : ℕ) :
    (∑ i ∈ range N, ticket p (v i) z) ≤ min (2 * dist z.1 z.2 ^ p) (v N ^ p) := by
  have he (i : ℕ) : 2 * v i ^ p ≤ v (i+1) ^ p := by
    refine le_trans ?_ (Real.rpow_le_rpow
      (mul_nonneg (by norm_num) (hv i).le) (hg i) (zero_le_one.trans hp))
    rw [Real.mul_rpow (by norm_num) (hv i).le]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp)
      (Real.rpow_nonneg (hv i).le _)
  induction N with
  | zero =>
    rw [sum_range_zero]
    exact le_min (mul_nonneg (by norm_num) (Real.rpow_nonneg dist_nonneg _))
      (Real.rpow_nonneg (hv 0).le _)
  | succ N ih =>
    rw [sum_range_succ]
    have hn := Real.rpow_nonneg (hv N).le p
    have hu := (le_min_iff.mp ih).2
    have hl := (le_min_iff.mp ih).1
    by_cases h : v N ≤ dist z.1 z.2
    · have ha : ticket p (v N) z = v N ^ p :=
        indicator_of_mem (show z ∈ {z | v N ≤ dist z.1 z.2} from h) _
      rw [ha]
      exact le_min (by linarith [Real.rpow_le_rpow (hv N).le h (zero_le_one.trans hp)])
        (by linarith [he N])
    have ha : ticket p (v N) z = 0 :=
      indicator_of_notMem (show z ∉ {z | v N ≤ dist z.1 z.2} from h) _
    rw [ha,add_zero]
    exact le_min hl (by linarith [he N])

lemma tail_sum (hp : 1 ≤ p) (hv : ∀ i, 0 < v i) (hg : ∀ i, 2*v i ≤ v (i+1))
    {N : ℕ} (hi : Integrable (fun z => dist z.1 z.2 ^ p) γ)
    (ht : ∀ i < N, a ≤ tail γ p (v i)) :
    N * a ≤ 2 * ∫ z, dist z.1 z.2 ^ p ∂γ := by
  have hs := sum_le_sum (s := range N) fun i hi => ht i (mem_range.mp hi)
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  refine hs.trans ?_
  simp_rw [← ticket_eq,← integral_const_mul]
  have hj (i : ℕ) (_ : i ∈ range N) := ticket_int (η := γ) p (v i)
  rw [← integral_finsetSum _ hj]
  exact integral_mono (integrable_finsetSum _ hj) (hi.const_mul 2)
    (fun z => (ticket_cap hp hv hg z N).trans (min_le_left ..))

end Examples

end TruthMines.CriticalFourierDisk
