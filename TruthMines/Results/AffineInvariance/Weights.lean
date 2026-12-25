module

public import Mathlib.NumberTheory.Chebyshev

/-! # Prime weights for both bounds

We use the largest power of each prime up to K. This gives linear total
logarithmic weight without a separate estimate for the prime counting function.
-/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset Real Chebyshev

variable {K n q : ℕ}

lemma le_lcm (hn : 1 ≤ n) (hK : n ≤ K) : n ≤ Nat.lcmUpto K :=
  Nat.le_of_dvd (Nat.lcmUpto_pos _) (Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hn, hK⟩))

lemma psi_bounds (hK : 2 ≤ K) :
    (K : ℝ) ≤ 6 * ψ K ∧ ψ K ≤ 7 * K := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hk : (0 : ℝ) < K := by linarith
  have hl : log K ≤ ψ K := by
    rw [psi_eq_log_lcmUpto]
    exact log_le_log hk (by exact_mod_cast le_lcm (by omega) le_rfl)
  have he : log ((K : ℝ) + 1) ≤ 2 * log K := by
    rw [show 2 * log (K : ℝ) = log ((K : ℝ) ^ 2) by rw [log_pow]; norm_num]
    exact log_le_log (by positivity) (by nlinarith)
  have hlog : (1 : ℝ) / 2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor
  · nlinarith [psi_ge K, mul_le_mul_of_nonneg_left hlog hk.le]
  · have h4 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    exact (psi_le_const_mul_self hk.le).trans (mul_le_mul_of_nonneg_right (by linarith) hk.le)

noncomputable def charge (n q : ℕ) : ℝ := n.factorization q * log q

lemma charge_nonneg (n q : ℕ) : 0 ≤ charge n q := by
  by_cases h : q = 0
  · simp [charge, h]
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))

lemma total_charge (hn : n ≠ 0) : ∑ q ∈ n.primeFactors, charge n q = log n := by
  have he : ∀ q ∈ n.primeFactors, (q : ℝ) ^ n.factorization q ≠ 0 :=
    fun q hq => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero)
  calc
    _ = log (∏ q ∈ n.primeFactors, (q : ℝ) ^ n.factorization q) := by
      rw [log_prod he]
      simp only [charge, log_pow]
    _ = _ := by
      simp only [← Nat.cast_pow, ← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hn]

lemma charge_le (hn : n ≠ 0) (s : Finset ℕ) : ∑ q ∈ s, charge n q ≤ log n := by
  rw [← total_charge hn]
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := n.primeFactors))
    (fun q _ _ => charge_nonneg n q)).trans_eq ?_
  symm
  apply sum_subset subset_union_right
  intro q _ hq
  have he : n.factorization q = 0 := by
    exact Finsupp.notMem_support_iff.mp (by simpa using hq)
  simp [charge, he]

lemma prime_power_range (hq : q ∈ Nat.primesLE K) :
    2 ≤ q ^ Nat.log q K ∧ q ^ Nat.log q K ≤ K := by
  obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hq
  have h := hp.two_le
  exact ⟨h.trans (Nat.le_self_pow (Nat.log_pos hp.one_lt hle).ne' _),
    Nat.pow_log_le_self _ (by omega)⟩

lemma prime_log_nonneg (hq : q ∈ Nat.primesLE K) : 0 ≤ log q :=
  log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le)

end TruthMines.Results.AffineInvariance
