module

public import TruthMines.Results.CriticalFourierDisk.Distances

/-!
# The square-root logarithmic price for the strong moment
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

open TruthMines.FourierCritical

variable {d : ℕ} {p D K : ℝ} {γ : Measure (Disk d × Disk d)} [IsProbabilityMeasure γ]

lemma short (hp : 1 < p) (hD : 0 < D) : cutoff ⌈depth D⌉₊ ^ p ≤ D := by
  have hc (j : ℕ) : cutoff j ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  refine (Real.rpow_le_self_of_le_one (cutoff_pos _).le (hc _) hp.le).trans ?_
  have h := Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil (depth D)))
  rw [depth,Real.log_div one_ne_zero hD.ne',Real.log_one,zero_sub,neg_neg,Real.exp_log hD] at h
  rw [cutoff,depth,Real.log_div one_ne_zero hD.ne',Real.log_one,zero_sub]
  exact h

omit [IsProbabilityMeasure γ] in
lemma TailSquare.sum (h : TailSquare γ p (K * D)) (hK : 0 < K) (hD : 0 < D)
    (hd : 1 ≤ depth D) :
    (∑ j ∈ range (⌈depth D⌉₊+1), tail γ p (cutoff j)) ≤ √3 * K * D * √(depth D) := by
  have hn := zero_lt_one.trans_le hd
  have hl : ((⌈depth D⌉₊+1:ℕ):ℝ) ≤ 3 * depth D := by
    push_cast
    linarith [Nat.ceil_lt_add_one hn.le]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_square _ _).trans ((mul_le_mul hl (h cutoff cutoff_pos cutoff_drop _)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

def strongFactor (p K : ℝ) := 1 + exp 1 ^ p * (√3 * K)

lemma TailSquare.moment (h : TailSquare γ p (K * D)) (hp : 1 < p) (hK : 0 < K)
    (hD : 0 < D) (hd : 1 ≤ depth D) :
    (∫ z, dist z.1 z.2 ^ p ∂γ) ≤ strongFactor p K * D * √(depth D) := by
  have hu : D ≤ D * √(depth D) := le_mul_of_one_le_right hD.le
    (by simpa using Real.sqrt_le_sqrt hd)
  refine (moment_bound (γ := γ) (zero_lt_one.trans hp) ⌈depth D⌉₊).trans ?_
  refine (add_le_add ((short hp hD).trans hu) (mul_le_mul_of_nonneg_left
    (h.sum hK hD hd) (by positivity : 0 ≤ exp 1 ^ p))).trans_eq ?_
  unfold strongFactor
  ring

end TruthMines.CriticalFourierDisk
