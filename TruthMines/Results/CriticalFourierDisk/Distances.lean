module

public import TruthMines.Results.CriticalFourierDisk.Tests

/-!
# Recovering the full moment from finite sums of tails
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

variable {d : ℕ} {p : ℝ} {γ : Measure (Disk d × Disk d)} [IsProbabilityMeasure γ]

def cutoff (j : ℕ) := exp (-(j:ℝ))

lemma cutoff_pos (j : ℕ) : 0 < cutoff j := Real.exp_pos _

lemma cutoff_step (j : ℕ) : exp 1 * cutoff (j+1) = cutoff j := by
  rw [cutoff,cutoff,← Real.exp_add]
  push_cast
  ring_nf

lemma cutoff_drop (j : ℕ) : 2 * cutoff (j+1) ≤ cutoff j :=
  (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (cutoff_pos _).le).trans_eq (cutoff_step j)

section
variable {X : Type*} [MetricSpace X]

def ticket (p r : ℝ) :=
  {z : X × X | r ≤ dist z.1 z.2}.indicator (fun _ => r^p)

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {η : Measure (X × X)}

lemma ticket_int [IsProbabilityMeasure η] (p r : ℝ) : Integrable (ticket p r) η :=
  (integrable_const _).indicator (by measurability)

lemma ticket_eq (p r : ℝ) : (∫ z, ticket p r z ∂η) = tail η p r := by
  rw [ticket,integral_indicator_const _ (by measurability),smul_eq_mul,mul_comm,tail]

end

lemma ticket_nn (p : ℝ) (j : ℕ) (z : Disk d × Disk d) : 0 ≤ ticket p (cutoff j) z :=
  Set.indicator_nonneg (fun _ _ => (Real.rpow_pos_of_pos (cutoff_pos j) _).le) z

lemma ticket_lower (p : ℝ) (N : ℕ) {z : Disk d × Disk d}
    (h : cutoff N ≤ dist z.1 z.2) : cutoff N ^ p ≤ ∑ j ∈ range (N+1), ticket p (cutoff j) z := by
  rw [sum_range_succ]
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => ticket_nn ..))
  rw [ticket,indicator_of_mem (show z ∈ {z | cutoff N ≤ dist z.1 z.2} from h)]

lemma detected (hp : 0 < p) (z : Disk d × Disk d) (N : ℕ) (h : cutoff N ≤ dist z.1 z.2) :
    dist z.1 z.2 ^ p ≤ exp 1 ^ p * ∑ j ∈ range (N+1), ticket p (cutoff j) z := by
  have nearest (n : ℕ) (hl : cutoff n ≤ dist z.1 z.2) (hu : dist z.1 z.2 ≤ exp 1 * cutoff n) :
      dist z.1 z.2 ^ p ≤ exp 1 ^ p * ∑ j ∈ range (n+1), ticket p (cutoff j) z := by
    have he := Real.rpow_le_rpow dist_nonneg hu hp.le
    rw [Real.mul_rpow (Real.exp_pos _).le (cutoff_pos n).le] at he
    exact he.trans (mul_le_mul_of_nonneg_left (ticket_lower p n hl) (by positivity))
  induction N with
  | zero =>
    apply nearest 0 h
    simpa [cutoff] using (disk_diam z.1 z.2).trans Real.exp_one_gt_two.le
  | succ N ih =>
    rcases le_total (dist z.1 z.2) (cutoff N) with hv|hv
    · exact nearest _ h ((cutoff_step N).symm ▸ hv)
    rw [sum_range_succ]
    exact (ih hv).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (ticket_nn ..)) (by positivity))

lemma moment_bound (hp : 0 < p) (N : ℕ) :
    (∫ z, dist z.1 z.2 ^ p ∂γ) ≤
      cutoff N ^ p + exp 1 ^ p * ∑ j ∈ range (N+1), tail γ p (cutoff j) := by
  have hc : Continuous (fun z : Disk d × Disk d => dist z.1 z.2 ^ p) := by fun_prop
  have hf := hc.integrable_of_hasCompactSupport (μ := γ) (HasCompactSupport.of_compactSpace _)
  have hi := (integrable_finsetSum (range (N+1))
    (fun j _ => ticket_int (η := γ) p (cutoff j))).const_mul (exp 1 ^ p)
  refine (integral_mono hf ((integrable_const (cutoff N ^ p)).add hi) (fun z => ?_)).trans_eq ?_
  · rcases le_total (cutoff N) (dist z.1 z.2) with h|h
    · exact (detected hp z N h).trans (le_add_of_nonneg_left (Real.rpow_nonneg (cutoff_pos _).le _))
    exact (Real.rpow_le_rpow dist_nonneg h hp.le).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => ticket_nn ..)))
  simp only [Pi.add_apply,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,integral_const_mul,
    integral_finsetSum _ (fun j _ => ticket_int p (cutoff j)),ticket_eq]

end TruthMines.CriticalFourierDisk
