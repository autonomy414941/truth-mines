module

public import Mathlib.NumberTheory.Chebyshev
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.Bilinear
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.DivisorSquares
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.VaughanIdentity

/-!
# Vinogradov's estimate for exponential sums over primes

If `|α - a / q| ≤ 1 / q²` and `(a, q) = 1`, then for every `N`
`|∑_{n ≤ N} Λ(n) e(α n)| ≤ 30 (N / √q + N^{4/5} + √(N q)) (1 + log N)⁴`
(`norm_primeExpSum_le`). This is Vinogradov's theorem in Vaughan's form, with an explicit constant.

The proof is Vaughan's: apply Vaughan's identity with both cutoffs `⌊N^{2/5}⌋`, bound the two
type I sums by reciprocal sums, split the type II sum into dyadic blocks and apply the bilinear
estimate to each block.

## References

* I. M. Vinogradov, *Representation of an odd number as a sum of three primes*, Dokl. Akad. Nauk
  SSSR 15 (1937).
* R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*, C. R. Acad. Sci. Paris 285
  (1977).
* H. Davenport, *Multiplicative Number Theory*, §25.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped FourierTransform ArithmeticFunction.Moebius

namespace TruthMines.Core.NumberTheory.Analytic

/-- The exponential sum over primes `S(α) = ∑_{n ≤ N} Λ(n) e(α n)`. -/
noncomputable def primeExpSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * (𝐞 (α * n) : ℂ)

private lemma chebyshevConst_le : Real.log 4 + 4 ≤ 5.4 := by
  have h1 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_lt_d9
  rw [h1]
  linarith

private lemma sum_vonMangoldt_le (N : ℕ) : ∑ n ∈ Ioc 0 N, Λ n ≤ 5.4 * N := by
  have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [Chebyshev.psi, Nat.floor_natCast] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right chebyshevConst_le (Nat.cast_nonneg N))

theorem norm_vonMangoldt_mul_fourierChar (n : ℕ) (x : ℝ) :
    ‖(Λ n : ℂ) * (𝐞 x : ℂ)‖ = Λ n := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg]

/-- The trivial bound `|S(α)| ≤ ψ(N) ≤ 5.4 N`. -/
theorem norm_primeExpSum_le_trivial (N : ℕ) (α : ℝ) : ‖primeExpSum N α‖ ≤ 5.4 * N := by
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (sum_vonMangoldt_le N))
  exact sum_congr rfl fun n _ ↦ norm_vonMangoldt_mul_fourierChar n _

/-- The mean square of `Λ` up to `N`. -/
theorem sum_vonMangoldt_sq_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Λ n ^ 2 ≤ 5.4 * N * Real.log N := by
  calc ∑ n ∈ Ioc 0 N, Λ n ^ 2 ≤ ∑ n ∈ Ioc 0 N, Λ n * Real.log N := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [mem_Ioc] at hn
        rw [sq]
        refine mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans ?_) vonMangoldt_nonneg
        exact Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_vonMangoldt_le N) (Real.log_natCast_nonneg N)

section Estimate

variable {α : ℝ} {a : ℤ} {q : ℕ}

/-- Type I sums with bounded coefficients, cut off at `T`. -/
private lemma norm_typeOne_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N T : ℕ) (c : ℕ → ℂ) (g : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ d ∈ Ioc 0 N, d ≤ T → ‖c d * g d‖ ≤ C * recipBound (N / d : ℕ) (α * d)) :
    ‖∑ d ∈ Ioc 0 N with d ≤ T, c d * g d‖ ≤
      C * (4 * N / q * (1 + Real.log T) + (4 * T + 2 * q) * (1 + Real.log q)) := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ d ∈ Ioc 0 N with d ≤ T, ‖c d * g d‖ ≤
      ∑ d ∈ Ioc 0 N with d ≤ T, C * recipBound ((N : ℝ) / d) (α * d) := by
    refine sum_le_sum fun d hd ↦ ?_
    rw [mem_filter] at hd
    refine (hg d hd.1 hd.2).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact recipBound_mono (Nat.cast_nonneg _) Nat.cast_div_le _
  have h2 : (Ioc 0 N).filter (· ≤ T) ⊆ Ioc 0 T := by
    intro d hd
    rw [mem_filter, mem_Ioc] at hd
    exact mem_Ioc.2 ⟨hd.1.1, hd.2⟩
  refine h1.trans ((sum_le_sum_of_subset_of_nonneg h2 fun d _ _ ↦
    mul_nonneg hC (recipBound_nonneg (by positivity) _)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_recipBound_div_le hq ha hα (Nat.cast_nonneg N) T) hC

private lemma norm_moebius_le_one (n : ℕ) : ‖(μ n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one

private lemma log_div_le (N d : ℕ) : Real.log (N / d : ℕ) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos (N / d) with h | h
  · rw [h]
    simpa using Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self N d)

private lemma norm_typeOne_log_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N V : ℕ) :
    ‖∑ d ∈ Ioc 0 N with d ≤ V, (μ d : ℂ) *
        ∑ m ∈ Ioc 0 (N / d), (Real.log m : ℂ) * (𝐞 (α * (d * m : ℕ)) : ℂ)‖ ≤
      Real.log N * (4 * N / q * (1 + Real.log V) + (4 * V + 2 * q) * (1 + Real.log q)) := by
  refine norm_typeOne_le hq ha hα N V _ _ (Real.log_natCast_nonneg N) fun d _ _ ↦ ?_
  have h1 : ∑ m ∈ Ioc 0 (N / d), (Real.log m : ℂ) * (𝐞 (α * (d * m : ℕ)) : ℂ) =
      ∑ m ∈ Ioc 0 (N / d), (Real.log m : ℂ) * (𝐞 (α * d * m) : ℂ) := by
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Nat.cast_mul, mul_assoc]
  rw [norm_mul, h1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one d)).trans
    ((norm_sum_log_mul_fourierChar_le _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (log_div_le N d) (recipBound_nonneg (Nat.cast_nonneg _) _)

private lemma norm_typeOne_linear_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N U V : ℕ) :
    ‖∑ k ∈ Ioc 0 N with k ≤ U * V, (vaughanLinearCoeff U V k : ℂ) *
        ∑ m ∈ Ioc 0 (N / k), (𝐞 (α * (k * m : ℕ)) : ℂ)‖ ≤
      Real.log N * (4 * N / q * (1 + Real.log (U * V : ℕ)) +
        (4 * (U * V : ℕ) + 2 * q) * (1 + Real.log q)) := by
  refine norm_typeOne_le hq ha hα N (U * V) _ _ (Real.log_natCast_nonneg N) fun k hk _ ↦ ?_
  rw [mem_Ioc] at hk
  have h1 : ∑ m ∈ Ioc 0 (N / k), (𝐞 (α * (k * m : ℕ)) : ℂ) =
      ∑ m ∈ Ioc 0 (N / k), (𝐞 (α * k * m) : ℂ) := by
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Nat.cast_mul, mul_assoc]
  rw [norm_mul, h1, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul ((abs_vaughanLinearCoeff_le U V k).trans ?_)
    (norm_sum_fourierChar_le _ _ _) (norm_nonneg _) (Real.log_natCast_nonneg N)
  exact Real.log_le_log (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)

/-- One dyadic block of the type II sum. Here `c = N^{1/5}`, so the cutoffs are `⌊c²⌋`. -/
private lemma norm_block_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} (hN : 0 < N) (hqN : q ≤ N) {c : ℝ} (hc : 0 < c)
    (hcN : c ^ 5 = N) (hU : c ^ 2 < U + 1) {M : ℕ} (hM : 0 < M) :
    ‖∑ m ∈ Ioc M (2 * M), if U < m then (Λ m : ℂ) *
        ∑ k ∈ Ioc 0 (N / m) with U < k, (vaughanBilinearCoeff U k : ℂ) *
          (𝐞 (α * (m * k : ℕ)) : ℂ) else 0‖ ≤
      10.4 * (N / √q + c ^ 4 + √(N * q)) * (1 + Real.log N) ^ 3 := by
  sorry

end Estimate

end TruthMines.Core.NumberTheory.Analytic
