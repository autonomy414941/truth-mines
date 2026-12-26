module

public import TruthMines.Results.Green87LowerMeasure.Process

/-! Estimates for a single rounded Poisson location. -/
@[expose] public section

noncomputable section
namespace TruthMines.Results.Green87LowerMeasure
open Finset Real

lemma log2pos : 0 < log 2 := by linarith [log_two_gt_d9]

lemma atom_nonneg (i k : ℕ) : 0 ≤ atom i k := by
  apply sub_nonneg.mpr
  unfold cdf
  have he := log2pos
  gcongr
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

lemma atom_total (i : ℕ) : ∑ k ∈ range (2^(i+1)), atom i k = 1 := by
  unfold atom
  rw [sum_range_sub]
  have z : cdf i 0 = 0 := by simp [cdf]
  have hh : log ((2:ℝ)^(i+1)) ≤ (harmonic (2^(i+1)) : ℝ) := by
    refine le_trans ?_ (log_add_one_le_harmonic _)
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one, ← le_div_iff₀ log2pos] at hh
  rw [z, sub_zero, cdf, min_eq_left]
  exact le_max_of_le_right (by linarith)

lemma atom_bound (i k : ℕ) : atom i k ≤ 8 / (2:ℝ)^i := by
  by_cases h : (harmonic (k+1) : ℝ) / log 2 ≤ i
  · have hz : cdf i (k+1) = 0 := by
      unfold cdf
      rw [max_eq_left (sub_nonpos.mpr h)]
      norm_num
    have hz' : 0 ≤ cdf i k := le_min zero_le_one (le_max_left ..)
    rw [atom, hz]
    exact (sub_nonpos.mpr hz').trans (by positivity)
  have he : (2:ℝ)^i ≤ exp 1 * ↑(k+1) := by
    rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^i), Real.log_pow]
    have hh := harmonic_le_one_add_log (k+1)
    have ht := (lt_div_iff₀ log2pos).mp (lt_of_not_ge h)
    convert Real.exp_le_exp.mpr (ht.le.trans hh) using 1
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have hw : atom i k ≤ ((↑(k+1) : ℝ)⁻¹) / log 2 := by
    have hh : 0 ≤ (↑(k+1) : ℝ)⁻¹ / log 2 :=
      div_nonneg (by positivity) log2pos.le
    unfold atom cdf
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, add_div]
    rcases le_total ((harmonic k:ℝ) / log 2 - i) 0 with h'|h'
    · rw [max_eq_left h', min_eq_right zero_le_one, sub_zero]
      exact min_le_of_right_le (max_le hh (by linarith))
    rw [max_eq_right h']
    rcases le_total 1 ((harmonic k:ℝ) / log 2 - i) with h''|h''
    · rw [min_eq_left h'']
      exact (sub_nonpos.mpr (min_le_left ..)).trans hh
    rw [min_eq_right h'']
    exact sub_le_iff_le_add.mpr (min_le_of_right_le (max_le (by linarith) (by linarith)))
  refine hw.trans ?_
  rw [div_le_div_iff₀ log2pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact he.trans (by
    rw [mul_comm (exp 1)]
    gcongr
    linarith [exp_one_lt_three, log_two_gt_d9])

lemma mass_le (i : ℕ) (s : Finset ℤ) :
    (∑ k ∈ range (2^(i+1)), if (k:ℤ)+1 ∈ s then atom i k else 0)
      ≤ (s.card : ℝ) * (8 / (2:ℝ)^i) := by
  rw [← sum_filter]
  let t := (range (2^(i+1))).filter fun k : ℕ => (k:ℤ)+1 ∈ s
  have ht : t.card ≤ s.card := by
    apply card_le_card_of_injOn (fun k : ℕ => (k:ℤ)+1)
    · exact fun k hk => (mem_filter.mp hk).2
    · intro a _ b _ hab
      simpa using hab
  refine le_trans (sum_le_sum (fun k _ => atom_bound i k)) ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)

lemma draws_nonneg (i : ℕ) {f : List ℤ → ℝ} (hf : ∀ a, 0 ≤ f a)
    (j : ℕ) (a : List ℤ) : 0 ≤ draws i f j a := by
  induction j generalizing a with
  | zero => exact hf _
  | succ j ih =>
    rw [draws]
    exact sum_nonneg (fun k _ => mul_nonneg (atom_nonneg i k) (ih _))

lemma walk_nonneg {f : ℕ → List ℤ → ℝ} (hf : ∀ i a, 0 ≤ f i a)
    (l i : ℕ) (a : List ℤ) : 0 ≤ walk f l i a := by
  induction l generalizing i a with
  | zero => rw [walk_zero]; exact hf _ _
  | succ l ih =>
    rw [walk_succ]
    exact div_nonneg (sum_nonneg fun j _ =>
      div_nonneg (draws_nonneg _ (ih _) _ _) (by positivity)) (exp_pos _).le

end TruthMines.Results.Green87LowerMeasure
