module

public import TruthMines.Results.AverageTrace.Score

/-!
# Eliminating a known distribution of bounded advances
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {L m R k : ℕ} (p : Parameter) (Q : Experiment ℕ)

def spread (Q : Experiment ℕ) (R : ℕ) := ∀ j, 0 < Q.mass j → j ≤ R

def advance (f : ℕ → ℝ) (k : ℕ) := Q.E fun j => f (k+j)

def residual : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | m+1, f => fun k => residual m f k - advance Q (residual m f) k

def probe (x : Bits) (f : Test) (k : ℕ) :=
  (trace p x).E fun y => f (y.drop k)

lemma residual_sub (m : ℕ) (f g : ℕ → ℝ) (k : ℕ) :
    residual Q m (fun j => f j - g j) k = residual Q m f k - residual Q m g k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [residual,advance,ih,Q.sub]; ring

/-- Each prefix can absorb one independent binomial smoothing, even after
the previous differences have been taken. -/
lemma commute (x y : Bits) (f : Test) (m k : ℕ) (hk : x.length ≤ k) :
    residual Q m (probe p (x ++ y) f) k =
      (bin p x.length).E (fun i => residual Q m (probe p y f) (k-i)) := by
  induction m generalizing k with
  | zero =>
    simp only [residual,probe,trace_append]
    rw [← trace_count]
    apply econgr
    intro a ha
    simp only [List.drop_append,List.drop_eq_nil_of_le ((trace_le ha).trans hk),List.nil_append]
  | succ m ih =>
    simp only [residual,advance,ih k hk,Experiment.sub]
    congr 1
    rw [switch]
    apply econgr
    intro j _
    rw [ih _ (by omega)]
    apply econgr
    intro i hi
    have := bin_le hi
    rw [show k+j-i = k-i+j by omega]

lemma smooth_many {a : ℝ} (ha : 0 ≤ a)
    (hv : 4 * (R:ℝ)^2 ≤ variance p L) (g : ℕ → ℝ)
    (hg : ∀ i, k-L ≤ i → |g i| ≤ a) (hk : L ≤ k) (j : ℕ) :
    2 * R * |(bin p L).E (fun i => g (k-i)) - (bin p L).E (fun i => g (k+j-i))| ≤
      j * a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := smooth_one p (R := R) (by positivity) ha hv (fun i => g (k+j+1-i))
      (fun i hi => hg _ (by omega))
    simp only [Nat.add_sub_add_right] at step
    rw [← Nat.add_assoc, Nat.cast_succ,add_mul,one_mul]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add ih step)

lemma smoothing (hR : 0 < R) (hv : 4 * (R:ℝ)^2 ≤ variance p L) (hQ : spread Q R)
    {x : Bits} {f : Test} (hf : bounded f) (hx : m*L ≤ x.length) (hk : m*L ≤ k) :
    |residual Q m (probe p x f) k| ≤ ((2:ℝ)^m)⁻¹ := by
  induction m generalizing k x with
  | zero =>
    simp only [residual, probe,pow_zero,inv_one]
    exact abs_mean _ fun a _ => hf _
  | succ m ih =>
    rw [Nat.succ_mul] at hk hx
    let u := x.take L
    let v := x.drop L
    have hu : u.length = L := by simp [u, Nat.min_eq_left (show L ≤ x.length by omega)]
    have hv' : m*L ≤ v.length := by simpa [v] using (show m*L ≤ x.length-L by omega)
    have hsplit : ∀ i ≥ k, residual Q m (probe p x f) i =
        (bin p L).E (fun b => residual Q m (probe p v f) (i-b)) := by
      intro i hi
      have hh := commute p Q u v f m i (by omega)
      rwa [hu,show u ++ v = x from List.take_append_drop _ _] at hh
    simp only [residual,advance,hsplit k le_rfl]
    rw [← Q.const ((bin p L).E _), ← Q.sub]
    apply abs_mean
    intro j hj
    rw [hsplit _ (by omega)]
    have hb := smooth_many p (k := k) (a := ((2:ℝ)^m)⁻¹) (by positivity) hv
      (residual Q m (probe p v f)) (fun i hi => ih hv' (by omega)) (by omega) j
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (R:ℝ) by positivity)
    refine hb.trans ?_
    have hj' : (j:ℝ) ≤ R := by exact_mod_cast hQ _ hj
    rw [pow_succ,mul_inv_rev]
    linarith only [mul_le_mul_of_nonneg_right hj' (show 0 ≤ ((2:ℝ)^m)⁻¹ by positivity)]

end

end TruthMines.Results.AverageTrace
