module

public import TruthMines.Results.OddCycleCapacity.Characteristic

/-! A recurrence lower bounds capacity by any strict test point for its
characteristic equation. We compare normalized independence numbers at a
minimum over a sufficiently long finite prefix. -/

@[expose] public noncomputable section

open Finset TruthMines.Core.Combinatorics
namespace TruthMines.Results.OddCycleCapacity

variable {k d : ℕ} {z : ℝ}

private def rate (k : ℕ) (z : ℝ) (n : ℕ) := (alpha k n : ℝ) * (1/z)^n

private theorem rate_pos (hz : 1 < z) (n : ℕ) : 0 < rate k z n := by
  have ha := alpha_pos k n
  have hz0 : 0 < z := by linarith
  unfold rate
  positivity

private theorem rate_upper (k : ℕ) (hz : 1 < z) (n : ℕ) (hn : 0 < n) :
    rate k z n ≤ (shannonCapacity (graph k) / z)^n := by
  have hz0 : 0 < z := by linarith
  have h : (alpha k n : ℝ) ^ (1 / (n : ℝ)) ≤ shannonCapacity (graph k) :=
    le_ciSup (bddAbove_shannonCapacity_range _) ⟨n,hn⟩
  rw [one_div] at h
  have hh := pow_le_pow_left₀ (by positivity) h n
  rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at hh
  rw [rate, div_pow, one_pow, ← mul_div_assoc, mul_one, div_pow]
  exact div_le_div_of_nonneg_right hh (by positivity)

private theorem rate_min (hz : 1 < z) (h : shannonCapacity (graph k) < z) (d : ℕ) :
    ∃ t, ∀ n ≤ d+t, rate k z (d+t) ≤ rate k z n := by
  have hz0 : 0 < z := by linarith
  have h₁ : 0 < 1/z := by positivity
  have h₂ : 1/z < 1 := (div_lt_one hz0).mpr hz
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (pow_pos h₁ d) ((div_lt_one hz0).mpr h)
  have hn : 0 < N := by
    by_contra! h'
    rw [show N = 0 by omega, pow_zero] at hN
    exact hN.not_ge (pow_le_one₀ h₁.le h₂.le)
  obtain ⟨m,hm,hmin⟩ := exists_min_image (range (N+1)) (rate k z) (by simp)
  have hm' : d ≤ m := by
    by_contra! h'
    have hlt : rate k z m < (1/z)^d :=
      (hmin N (by simp)).trans_lt ((rate_upper k hz N hn).trans_lt hN)
    have ha : (1 : ℝ) ≤ alpha k m := by exact_mod_cast alpha_pos k m
    exact hlt.not_ge ((pow_le_pow_of_le_one h₁.le h₂.le h'.le).trans
      (le_mul_of_one_le_left (pow_pos h₁ m).le ha))
  refine ⟨m-d, ?_⟩
  rw [Nat.add_sub_of_le hm']
  intro n hn'
  exact hmin n (mem_range.mpr (hn'.trans_lt (mem_range.mp hm)))

private theorem rate_step (hz : 1 < z) {n : ℕ}
    (hm : ∀ i ≤ n, rate k z n ≤ rate k z i)
    (f : ℕ) (hf : f ≤ n) : rate k z n * (1/z)^f ≤ (alpha k (n-f) : ℝ) * (1/z)^n := by
  have hz0 : 0 < z := by linarith
  have h := mul_le_mul_of_nonneg_right (hm (n-f) (Nat.sub_le _ _))
    (show 0 ≤ (1/z)^f by positivity)
  unfold rate at *
  rwa [mul_assoc (alpha k (n-f) : ℝ), ← pow_add, Nat.sub_add_cancel hf] at h

theorem capacity_of_characteristic (hk : 0 < k) (A : Block k 1 d) (hz : 1 < z)
    (h : 1 < (1/z)^d + ∑ i, (1/z)^(A.base.pat i).fixed) :
    z ≤ shannonCapacity (graph k) := by
  by_contra! h'
  obtain ⟨t,hm⟩ := rate_min hz h' d
  have hz0 : 0 < z := by linarith
  have h₁ := rate_step hz hm d (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at h₁
  have h₂ := sum_le_sum (s := univ) (fun (i : A.base.I) _ =>
    rate_step hz hm (A.base.pat i).fixed ((A.base.pat i).fixed_le.trans (Nat.le_add_right d t)))
  have h₃ : (alpha k t : ℝ) + ∑ i, (alpha k (d+t - (A.base.pat i).fixed) : ℝ) ≤
      alpha k (d+t) := by exact_mod_cast A.recurrence hk t
  have bad : rate k z (d+t) < rate k z (d+t) := by
    calc
      _ < rate k z (d+t) * ((1/z)^d + ∑ i, (1/z)^(A.base.pat i).fixed) :=
        lt_mul_of_one_lt_right (rate_pos hz _) h
      _ ≤ _ := by
        rw [mul_add, mul_sum]
        rw [← sum_mul] at h₂
        apply (add_le_add h₁ h₂).trans
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  exact lt_irrefl _ bad

end TruthMines.Results.OddCycleCapacity
