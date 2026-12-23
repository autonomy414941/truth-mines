module

public import Mathlib.Analysis.Asymptotics.Defs
public import TruthMines.Core.NumberTheory.Analytic.BinaryGoldbach.SingularSeries
import TruthMines.Core.NumberTheory.Analytic.BinaryGoldbach.MeanSquare
import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.Vinogradov

/-!
# The exceptional set in Goldbach's problem

* `binary_vonMangoldt_mean_square`:
  `∑_{n ≤ N} (∑_{a + b = n} Λ(a) Λ(b) - 𝔖(n) n)² = O(N^{3 - 1/200})`.
* `binary_goldbach_mean_square`: the same for primes with logarithmic weights,
  `∑_{n ≤ N} (∑_{p + q = n} log p log q - 𝔖(n) n)² = O(N^{3 - 1/200})`.
* `goldbach_exceptional_set`: all but `O(N^{1 - 1/200})` of the even integers up to `N` are sums of
  two primes.

Here `𝔖(n)` is the singular series `binarySingularSeries`, which is at least `1` for even `n` and
`0` for odd `n`.

Chudakov, van der Corput and Estermann proved that the exceptional set is `O(N / (log N)^A)` for
every `A`, by means of the Siegel–Walfisz theorem. The bound `O(N^{1 - δ})` for some `δ > 0` is the
theorem of Montgomery and Vaughan. Their proof handles possible exceptional zeros of Dirichlet
`L`-functions. The proof here does not: it uses the square-root error term for primes in arithmetic
progressions (`abs_sum_residueClass_sub_le`), which rests on Core's critical-line theorem, and so
the major arcs can be taken up to a power of `N`. The estimate
`exists_sum_sq_binary_sub_le` behind it accepts any error term. The exponent `1 / 200` is not
optimized.

## References

* H. L. Montgomery, R. C. Vaughan, *The exceptional set in Goldbach's problem*, Acta Arith. 27
  (1975).
* R. C. Vaughan, *The Hardy–Littlewood Method*, §3.2.
-/

@[expose] public section

open Finset ArithmeticFunction Filter

namespace TruthMines.Core.NumberTheory.Analytic

/-- Powers of `1 + log N` are `O(N^ε)`. -/
private theorem exists_one_add_log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → (1 + Real.log N) ^ k ≤ K * (N : ℝ) ^ ε := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  refine ⟨(1 + (k + 1) / ε) ^ (k + 1), by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hℓ : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  have h1 := Real.log_le_rpow_div hN0 (by positivity : (0 : ℝ) < ε / (k + 1))
  have h2 : 1 ≤ (N : ℝ) ^ (ε / (k + 1)) := Real.one_le_rpow hN1 (by positivity)
  have h3 : 1 + Real.log N ≤ (1 + (k + 1) / ε) * (N : ℝ) ^ (ε / (k + 1)) := by
    rw [div_div_eq_mul_div, mul_div_assoc] at h1
    linarith
  calc (1 + Real.log N) ^ k ≤ (1 + Real.log N) ^ (k + 1) := pow_le_pow_right₀ hℓ (by omega)
    _ ≤ ((1 + (k + 1) / ε) * (N : ℝ) ^ (ε / (k + 1))) ^ (k + 1) :=
        pow_le_pow_left₀ (by linarith) h3 _
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (ε / (k + 1))), ← Real.rpow_mul hN0]
        congr 2
        push_cast
        field_simp

private theorem exists_eventually_sum_sq_vonMangoldt_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∑ n ∈ Ioc 0 N, (∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 - binarySingularSeries n * n) ^ 2 ≤
      C * (N : ℝ) ^ (3 - 1 / 200 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := exists_sum_sq_binary_sub_le
  obtain ⟨K, hK, hpow⟩ := exists_one_add_log_pow_le_rpow 9 (show (0 : ℝ) < 1 / 800 by norm_num)
  refine ⟨C * (K + 2080000 ^ 2 * K), by positivity, ?_⟩
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 < (N : ℝ) ^ (17 / 20 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 2
  filter_upwards [hlarge, eventually_gt_atTop 0] with N hN₁ hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hℓ : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  set P := (N : ℝ) ^ (1 / 20 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 (by norm_num)
  have hPpow : ∀ k : ℕ, P ^ k = (N : ℝ) ^ (k / 20 : ℝ) := fun k ↦ by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
    congr 1
    ring
  have hPN : 2 * P ^ 3 < N := by
    calc 2 * P ^ 3 < (N : ℝ) ^ (17 / 20 : ℝ) * P ^ 3 := by gcongr
      _ = N := by
          rw [hPpow, ← Real.rpow_add hNr]
          norm_num
  have hPN' : P ≤ N := by
    have := le_self_pow₀ hP1 (show 3 ≠ 0 by norm_num)
    have : 0 < P ^ 3 := by positivity
    linarith
  have hexp : ∀ a : ℝ, a ≤ 3 - 1 / 200 → (N : ℝ) ^ a ≤ (N : ℝ) ^ (3 - 1 / 200 : ℝ) :=
    fun a ha ↦ Real.rpow_le_rpow_of_exponent_le hN1 ha
  refine (hmain N P _ hP1 hPN fun q b hq hqP hb M hM ↦
    abs_sum_residueClass_sub_le_of_le hq (by exact_mod_cast hqP.trans hPN') hb hM).trans ?_
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have h1 : P ^ (1 / 8 : ℝ) = (N : ℝ) ^ (1 / 160 : ℝ) := by
      rw [hP, ← Real.rpow_mul hNr.le]
      norm_num
    calc (N : ℝ) ^ 3 * (1 + Real.log N) ^ 9 / P ^ (1 / 8 : ℝ)
        ≤ (N : ℝ) ^ 3 * (K * (N : ℝ) ^ (1 / 800 : ℝ)) / (N : ℝ) ^ (1 / 160 : ℝ) := by
          rw [h1]
          gcongr
          exact hpow N hN
      _ = K * (N : ℝ) ^ (3 - 1 / 200 : ℝ) := by
          rw [← Real.rpow_natCast (N : ℝ) 3, mul_left_comm, ← Real.rpow_add hNr, mul_div_assoc,
            ← Real.rpow_sub hNr]
          norm_num
  · have h2 : (1 + Real.log N) ^ 8 ≤ K * (N : ℝ) ^ (1 / 800 : ℝ) :=
      (pow_le_pow_right₀ hℓ (by norm_num)).trans (hpow N hN)
    calc (N : ℝ) * P ^ 10 * (2080000 * √N * (1 + Real.log N) ^ 4) ^ 2
        = 2080000 ^ 2 * (N * P ^ 10 * √N ^ 2) * (1 + Real.log N) ^ 8 := by ring
      _ ≤ 2080000 ^ 2 * (N * P ^ 10 * √N ^ 2) * (K * (N : ℝ) ^ (1 / 800 : ℝ)) := by gcongr
      _ = 2080000 ^ 2 * K * (N : ℝ) ^ (2 + 1 / 2 + 1 / 800 : ℝ) := by
          rw [Real.sq_sqrt hNr.le, hPpow, Real.rpow_add hNr, Real.rpow_add hNr, Real.rpow_two]
          norm_num
          ring
      _ ≤ _ := by
          gcongr
          exact hexp _ (by norm_num)

private theorem isBigO_of_eventually_le {f : ℕ → ℝ} {a : ℝ} (hf : ∀ N, 0 ≤ f N)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, f N ≤ C * (N : ℝ) ^ a) :
    f =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ a := by
  obtain ⟨C, -, hC⟩ := h
  refine Asymptotics.IsBigO.of_bound C (hC.mono fun N hN ↦ ?_)
  rwa [Real.norm_of_nonneg (hf N), Real.norm_of_nonneg (by positivity)]

/-- **The binary Goldbach problem in mean square, weighted by `Λ`**:
`∑_{n ≤ N} (∑_{a + b = n} Λ(a) Λ(b) - 𝔖(n) n)² = O(N^{3 - 1/200})`. -/
theorem binary_vonMangoldt_mean_square :
    (fun N : ℕ ↦ ∑ n ∈ Ioc 0 N,
      (∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 - binarySingularSeries n * n) ^ 2) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (3 - 1 / 200 : ℝ) :=
  isBigO_of_eventually_le (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    exists_eventually_sum_sq_vonMangoldt_le

/-! ### Removing the proper prime powers -/

/-- Replacing `Λ` by the logarithm on primes changes the count for `n ≤ N` by `O(√N (log N)²)`. -/
private theorem abs_binary_sub_primes_le {n N : ℕ} (hn0 : 0 < n) (hn : n ≤ N) :
    |∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 -
      ∑ x ∈ antidiagonal n with x.1.Prime ∧ x.2.Prime, Real.log x.1 * Real.log x.2| ≤
        4 * √N * Real.log N ^ 2 := by
  have hN : 0 < N := hn0.trans_le hn
  have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  set g : ℕ → ℝ := fun n ↦ if n.Prime then 0 else Λ n with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ by
    rw [hg]
    dsimp only
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg
  have hle : ∀ m ≤ n, Λ m ≤ Real.log N := fun m hm ↦ by
    refine vonMangoldt_le_log.trans ?_
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]
      simpa using hL
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hm.trans hn)
  have hprime : ∑ x ∈ antidiagonal n with x.1.Prime ∧ x.2.Prime, Real.log x.1 * Real.log x.2 =
      ∑ x ∈ antidiagonal n with x.1.Prime ∧ x.2.Prime, Λ x.1 * Λ x.2 := by
    refine sum_congr rfl fun x hx ↦ ?_
    have h := (mem_filter.1 hx).2
    rw [vonMangoldt_apply_prime h.1, vonMangoldt_apply_prime h.2]
  have hterm : ∀ x ∈ antidiagonal n, ¬ (x.1.Prime ∧ x.2.Prime) →
      Λ x.1 * Λ x.2 ≤ (g x.1 + g x.2) * Real.log N := by
    intro x hx hne
    rw [mem_antidiagonal] at hx
    have h1 := hle x.1 (by omega)
    have h2 := hle x.2 (by omega)
    have h3 : (0 : ℝ) ≤ Λ x.1 := vonMangoldt_nonneg
    have h4 : (0 : ℝ) ≤ Λ x.2 := vonMangoldt_nonneg
    by_cases hp : x.1.Prime
    · have h5 : Λ x.2 = g x.2 := by
        have : ¬ x.2.Prime := fun h ↦ hne ⟨hp, h⟩
        simp [hg, this]
      rw [← h5]
      nlinarith [hg0 x.1, mul_nonneg (hg0 x.1) hL]
    · have h5 : Λ x.1 = g x.1 := by simp [hg, hp]
      rw [← h5]
      nlinarith [hg0 x.2, mul_nonneg (hg0 x.2) hL]
  have hG : ∑ m ∈ range (n + 1), g m ≤ 2 * √N * Real.log N :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun m _ _ ↦ hg0 m).trans
      (sum_vonMangoldt_not_prime_le hN)
  have hcount : ∑ x ∈ antidiagonal n, (g x.1 + g x.2) ≤ 2 * (2 * √N * Real.log N) := by
    rw [sum_add_distrib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ ↦ g a) n,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ b ↦ g b) n]
    have h1 : ∑ k ∈ range n.succ, g (n - k) = ∑ k ∈ range (n + 1), g k := by
      rw [← sum_range_reflect g]
      refine sum_congr rfl fun b _ ↦ congrArg g ?_
      omega
    rw [h1]
    linarith
  rw [hprime, ← sum_filter_add_sum_filter_not (antidiagonal n)
    (fun x ↦ x.1.Prime ∧ x.2.Prime) fun x ↦ Λ x.1 * Λ x.2, add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg fun x _ ↦ mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)]
  calc _ ≤ ∑ x ∈ antidiagonal n with ¬ (x.1.Prime ∧ x.2.Prime), (g x.1 + g x.2) * Real.log N :=
        sum_le_sum fun x hx ↦ hterm x (mem_filter.1 hx).1 (mem_filter.1 hx).2
    _ ≤ ∑ x ∈ antidiagonal n, (g x.1 + g x.2) * Real.log N :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ ↦
          mul_nonneg (add_nonneg (hg0 _) (hg0 _)) hL
    _ ≤ 2 * (2 * √N * Real.log N) * Real.log N := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hcount hL
    _ = _ := by ring

private theorem exists_eventually_sum_sq_primes_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∑ n ∈ Ioc 0 N, (∑ x ∈ antidiagonal n with x.1.Prime ∧ x.2.Prime,
      Real.log x.1 * Real.log x.2 - binarySingularSeries n * n) ^ 2 ≤
        C * (N : ℝ) ^ (3 - 1 / 200 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := exists_eventually_sum_sq_vonMangoldt_le
  obtain ⟨K, hK, hpow⟩ := exists_one_add_log_pow_le_rpow 4 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨2 * C + 32 * K, by positivity, ?_⟩
  filter_upwards [hmain, eventually_gt_atTop 0] with N h1 hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h2 : (N : ℝ) * (4 * √N * Real.log N ^ 2) ^ 2 ≤ 16 * K * (N : ℝ) ^ (3 - 1 / 200 : ℝ) := by
    calc (N : ℝ) * (4 * √N * Real.log N ^ 2) ^ 2 = 16 * (N * √N ^ 2) * Real.log N ^ 4 := by ring
      _ ≤ 16 * (N * √N ^ 2) * (K * (N : ℝ) ^ (1 / 2 : ℝ)) := by
          gcongr
          exact (pow_le_pow_left₀ hL (by linarith) 4).trans (hpow N hN)
      _ = 16 * K * (N : ℝ) ^ (2 + 1 / 2 : ℝ) := by
          rw [Real.sq_sqrt hNr.le, Real.rpow_add hNr, Real.rpow_two]
          ring
      _ ≤ _ := by
          gcongr
          · exact hN1
          · norm_num
  calc _ ≤ ∑ n ∈ Ioc 0 N, (2 * (∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 -
          binarySingularSeries n * n) ^ 2 + 2 * (4 * √N * Real.log N ^ 2) ^ 2) := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [mem_Ioc] at hn
        have h3 := sq_le_sq' (abs_le.1 (abs_binary_sub_primes_le hn.1 hn.2)).1
          (abs_le.1 (abs_binary_sub_primes_le hn.1 hn.2)).2
        nlinarith [sq_nonneg ((∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 - binarySingularSeries n * n) +
          (∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 - ∑ x ∈ antidiagonal n with
            x.1.Prime ∧ x.2.Prime, Real.log x.1 * Real.log x.2))]
    _ = 2 * (∑ n ∈ Ioc 0 N, (∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 -
          binarySingularSeries n * n) ^ 2) + 2 * (N * (4 * √N * Real.log N ^ 2) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
        ring
    _ ≤ _ := by linarith

/-- **The binary Goldbach problem in mean square**:
`∑_{n ≤ N} (∑_{p + q = n} log p log q - 𝔖(n) n)² = O(N^{3 - 1/200})`, the inner sum being over
ordered pairs of primes. -/
theorem binary_goldbach_mean_square :
    (fun N : ℕ ↦ ∑ n ∈ Ioc 0 N, (∑ x ∈ antidiagonal n with x.1.Prime ∧ x.2.Prime,
      Real.log x.1 * Real.log x.2 - binarySingularSeries n * n) ^ 2) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (3 - 1 / 200 : ℝ) :=
  isBigO_of_eventually_le (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    exists_eventually_sum_sq_primes_le

/-! ### The exceptional set -/

/-- The even integers `0 < n ≤ N` that are not sums of two primes. -/
noncomputable def goldbachExceptions (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter fun n ↦ Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

theorem mem_goldbachExceptions {N n : ℕ} : n ∈ goldbachExceptions N ↔
    (0 < n ∧ n ≤ N) ∧ Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  classical
  simp [goldbachExceptions]

/-- Exceptions `n ≤ N` contribute at least `n²` each to the mean square. -/
private theorem card_exceptions_upper_half_le (N : ℕ) :
    (#(goldbachExceptions N \ goldbachExceptions (N / 2)) : ℝ) * (N / 2) ^ 2 ≤
      ∑ n ∈ Ioc 0 N, (∑ x ∈ antidiagonal n with x.1.Prime ∧ x.2.Prime,
        Real.log x.1 * Real.log x.2 - binarySingularSeries n * n) ^ 2 := by
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ fun n hn ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ sq_nonneg
      (∑ x ∈ antidiagonal n with x.1.Prime ∧ x.2.Prime,
        Real.log x.1 * Real.log x.2 - binarySingularSeries n * n))
  · rw [mem_sdiff, mem_goldbachExceptions, mem_goldbachExceptions] at hn
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hn
    have h5 : N < 2 * n := by
      by_contra h
      exact h4 ⟨⟨h1.1, by omega⟩, h2, h3⟩
    have h5r : (N : ℝ) / 2 ≤ n := by
      have : (N : ℝ) < 2 * n := by exact_mod_cast h5
      linarith
    have h6 : (antidiagonal n).filter (fun x ↦ x.1.Prime ∧ x.2.Prime) = ∅ := by
      refine filter_eq_empty_iff.2 fun x hx hp ↦ ?_
      exact h3 ⟨x.1, x.2, hp.1, hp.2, mem_antidiagonal.1 hx⟩
    have h7 := one_le_binarySingularSeries h1.1 h2
    have h8 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [h6, sum_empty, zero_sub, neg_sq]
    exact pow_le_pow_left₀ (by positivity) (h5r.trans (le_mul_of_one_le_left h8 h7)) 2
  · exact mem_Ioc.2 (mem_goldbachExceptions.1 (mem_sdiff.1 hn).1).1

/-- **The exceptional set in Goldbach's problem** (Montgomery–Vaughan 1975, here with the exponent
`1 - 1/200`): all but `O(N^{1 - 1/200})` of the even integers up to `N` are sums of two primes. -/
theorem goldbach_exceptional_set :
    (fun N : ℕ ↦ (#(goldbachExceptions N) : ℝ)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - 1 / 200 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := exists_eventually_sum_sq_primes_le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hmain
  have hcard : ∀ N, #(goldbachExceptions N) ≤ N := fun N ↦ by
    refine (card_le_card fun n hn ↦ mem_Ioc.2 (mem_goldbachExceptions.1 hn).1).trans ?_
    rw [Nat.card_Ioc, Nat.sub_zero]
  have hhalf : ((1 : ℝ) / 2) ^ (1 - 1 / 200 : ℝ) ≤ 3 / 4 := by
    calc ((1 : ℝ) / 2) ^ (1 - 1 / 200 : ℝ) ≤ (1 / 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = √(1 / 2) := (Real.sqrt_eq_rpow _).symm
      _ ≤ 3 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have key : ∀ N : ℕ, (#(goldbachExceptions N) : ℝ) ≤
      (N₀ + 16 * C) * (N : ℝ) ^ (1 - 1 / 200 : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have h1 := hcard 0
        rw [Nat.le_zero.1 h1, Nat.cast_zero]
        positivity
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hpow : 1 ≤ (N : ℝ) ^ (1 - 1 / 200 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
      rcases lt_or_ge N N₀ with h | h
      · have h1 : (#(goldbachExceptions N) : ℝ) ≤ N₀ := by exact_mod_cast (hcard N).trans h.le
        nlinarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ _)]
      have h1 : (#(goldbachExceptions N \ goldbachExceptions (N / 2)) : ℝ) ≤
          4 * C * (N : ℝ) ^ (1 - 1 / 200 : ℝ) := by
        have h2 := (card_exceptions_upper_half_le N).trans (hN₀ N h)
        have h3 : (N : ℝ) ^ (3 - 1 / 200 : ℝ) = (N : ℝ) ^ (1 - 1 / 200 : ℝ) * N ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_add hNr]
          norm_num
        rw [h3] at h2
        refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (N / 2) ^ 2)
        refine h2.trans (le_of_eq ?_)
        ring
      have h2 : (#(goldbachExceptions (N / 2)) : ℝ) ≤
          (N₀ + 16 * C) * (3 / 4 * (N : ℝ) ^ (1 - 1 / 200 : ℝ)) := by
        refine (ih (N / 2) (Nat.div_lt_self hN one_lt_two)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ((N / 2 : ℕ) : ℝ) ^ (1 - 1 / 200 : ℝ) ≤ (1 / 2 * N) ^ (1 - 1 / 200 : ℝ) := by
              refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
              have : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := by exact_mod_cast Nat.cast_div_le
              linarith
          _ = (1 / 2) ^ (1 - 1 / 200 : ℝ) * (N : ℝ) ^ (1 - 1 / 200 : ℝ) :=
              Real.mul_rpow (by norm_num) hNr.le
          _ ≤ _ := by gcongr
      have h3 : #(goldbachExceptions N) ≤ #(goldbachExceptions N \ goldbachExceptions (N / 2)) +
          #(goldbachExceptions (N / 2)) := by
        classical
        exact card_le_card_sdiff_add_card
      have h4 : (#(goldbachExceptions N) : ℝ) ≤
          #(goldbachExceptions N \ goldbachExceptions (N / 2)) +
            #(goldbachExceptions (N / 2)) := by exact_mod_cast h3
      have h5 : 0 ≤ (N₀ : ℝ) * (N : ℝ) ^ (1 - 1 / 200 : ℝ) := by positivity
      nlinarith
  exact isBigO_of_eventually_le (fun _ ↦ Nat.cast_nonneg _)
    ⟨N₀ + 16 * C, by positivity, Eventually.of_forall key⟩

end TruthMines.Core.NumberTheory.Analytic
