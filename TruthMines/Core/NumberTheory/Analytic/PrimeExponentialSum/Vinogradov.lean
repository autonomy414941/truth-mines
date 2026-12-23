module

public import Mathlib.NumberTheory.Chebyshev
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.Bilinear
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.DivisorSquares
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.VaughanIdentity

import Mathlib.Analysis.Complex.ExponentialBounds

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

private lemma log_four_add_four_le : Real.log 4 + 4 ≤ 5.4 := by
  have h1 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_lt_d9
  rw [h1]
  linarith

private lemma sum_vonMangoldt_le (N : ℕ) : ∑ n ∈ Ioc 0 N, Λ n ≤ 5.4 * N := by
  have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [Chebyshev.psi, Nat.floor_natCast] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right log_four_add_four_le (Nat.cast_nonneg N))

private lemma norm_vonMangoldt_mul_fourierChar (n : ℕ) (x : ℝ) :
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

/-- The numerical step for one dyadic block. -/
private lemma block_arith {n q M c A B L P Q W : ℝ} (hn : 0 < n) (hq : 0 < q) (hM : 0 < M)
    (hc : 0 < c) (hL : 1 ≤ L) (hcn : c ^ 5 = n) (hM1 : c ^ 2 ≤ 2 * M) (hM2 : M ≤ c ^ 3)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hA2 : A ^ 2 = n * (n / q)) (hB2 : B ^ 2 = n * q)
    (hP : P ≤ 10.8 * M * L) (hQ0 : 0 ≤ Q) (hQ : Q ≤ n / M * L ^ 3) (hW0 : 0 ≤ W)
    (hW : W ≤ (2 * (n / M) / q + 1) * (2 * M + 2 * q * L)) :
    P * Q * W ≤ (10.4 * (A + c ^ 4 + B) * L ^ 3) ^ 2 := by
  have h1 : n / M ≤ 2 * c ^ 3 := by
    rw [div_le_iff₀ hM, ← hcn]
    nlinarith [pow_pos hc 3]
  have h2 : (2 * (n / M) / q + 1) * (2 * M + 2 * q * L) ≤
      (4 * (n / q) + 10 * c ^ 3 + 2 * q) * L := by
    have h3 : (2 * (n / M) / q + 1) * (2 * M + 2 * q * L) =
        4 * (n / q) + 4 * (n / M) * L + 2 * M + 2 * q * L := by
      field_simp
      ring
    have h4 : 0 ≤ n / q := by positivity
    have h5 : 0 < c ^ 3 := by positivity
    rw [h3]
    nlinarith
  have h6 : P * Q ≤ 10.8 * n * L ^ 4 := by
    calc P * Q ≤ (10.8 * M * L) * (n / M * L ^ 3) := by gcongr
      _ = _ := by field_simp
  calc P * Q * W ≤ (10.8 * n * L ^ 4) * ((4 * (n / q) + 10 * c ^ 3 + 2 * q) * L) := by
        gcongr
        exact hW.trans h2
    _ = (43.2 * A ^ 2 + 108 * (n * c ^ 3) + 21.6 * B ^ 2) * L ^ 5 := by
        rw [hA2, hB2]
        ring
    _ = (43.2 * A ^ 2 + 108 * (c ^ 4) ^ 2 + 21.6 * B ^ 2) * L ^ 5 := by
        rw [← hcn]
        ring
    _ ≤ (108 * (A + c ^ 4 + B) ^ 2) * L ^ 6 := by
        have h7 : 0 ≤ c ^ 4 := by positivity
        have h8 : 43.2 * A ^ 2 + 108 * (c ^ 4) ^ 2 + 21.6 * B ^ 2 ≤
            108 * (A + c ^ 4 + B) ^ 2 := by
          nlinarith [mul_nonneg hA h7, mul_nonneg hA hB, mul_nonneg h7 hB, sq_nonneg A,
            sq_nonneg B]
        have h9 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
        gcongr
    _ ≤ _ := by
        have h10 : 0 ≤ (A + c ^ 4 + B) ^ 2 * L ^ 6 := by positivity
        have h11 : (10.4 * (A + c ^ 4 + B) * L ^ 3) ^ 2 =
            108.16 * ((A + c ^ 4 + B) ^ 2 * L ^ 6) := by ring
        rw [h11]
        linarith

/-- One dyadic block of the type II sum. Here `c = N^{1/5}`, so the cutoffs are `⌊c²⌋`. -/
private lemma norm_block_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} (hN : 0 < N) (hqN : q ≤ N) {c : ℝ} (hc : 0 < c)
    (hcN : c ^ 5 = N) (hU : c ^ 2 < U + 1) {M : ℕ} (hM : 0 < M) :
    ‖∑ m ∈ Ioc M (2 * M), if U < m then (Λ m : ℂ) *
        ∑ k ∈ Ioc 0 (N / m) with U < k, (vaughanBilinearCoeff U k : ℂ) *
          (𝐞 (α * (m * k : ℕ)) : ℂ) else 0‖ ≤
      10.4 * (N / √q + c ^ 4 + √(N * q)) * (1 + Real.log N) ^ 3 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hlogq : Real.log q ≤ Real.log N := Real.log_le_log hqr (by exact_mod_cast hqN)
  have hrhs : 0 ≤ 10.4 * (N / √q + c ^ 4 + √(N * q)) * (1 + Real.log N) ^ 3 := by positivity
  by_cases h1 : 2 * M ≤ U
  · rw [sum_eq_zero fun m hm ↦ ite_eq_right (by rw [mem_Ioc] at hm; omega), norm_zero]
    exact hrhs
  by_cases h2 : N ≤ M * (U + 1)
  · rw [sum_eq_zero, norm_zero]
    · exact hrhs
    · intro m hm
      rw [mem_Ioc] at hm
      have h3 : (Ioc 0 (N / m)).filter (U < ·) = ∅ := by
        refine filter_eq_empty_iff.2 fun k hk hUk ↦ ?_
        rw [mem_Ioc, Nat.le_div_iff_mul_le (by omega)] at hk
        have h4 : (U + 1) * (M + 1) ≤ k * m := Nat.mul_le_mul hUk hm.1
        nlinarith
      rw [h3, sum_empty, mul_zero, ite_self]
  push Not at h1 h2
  set D := N / M with hD
  set x : ℕ → ℂ := fun m ↦ if U < m ∧ m ≤ N then (Λ m : ℂ) else 0 with hx
  have h3 : ∑ m ∈ Ioc M (2 * M), (if U < m then (Λ m : ℂ) *
        ∑ k ∈ Ioc 0 (N / m) with U < k, (vaughanBilinearCoeff U k : ℂ) *
          (𝐞 (α * (m * k : ℕ)) : ℂ) else 0) =
      ∑ m ∈ Ioc M (2 * M), x m *
        ∑ k ∈ Ioc 0 D with m * k ≤ N, (vaughanBilinearCoeff U k : ℂ) *
          (𝐞 (α * (m * k : ℕ)) : ℂ) := by
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mem_Ioc] at hm
    simp only [hx]
    by_cases hUm : U < m
    · by_cases hmN : m ≤ N
      · rw [ite_eq_left hUm, ite_eq_left ⟨hUm, hmN⟩]
        congr 1
        refine sum_subset ?_ ?_
        · intro k hk
          simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le (by omega : 0 < m)] at hk
          simp only [mem_filter, mem_Ioc, hD, Nat.le_div_iff_mul_le hM]
          refine ⟨⟨hk.1.1, (Nat.mul_le_mul_left k hm.1.le).trans hk.1.2⟩, ?_⟩
          rw [mul_comm]
          exact hk.1.2
        · intro k hk hk'
          simp only [mem_filter, mem_Ioc] at hk
          simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le (by omega : 0 < m), not_and,
            not_lt] at hk'
          rw [vaughanBilinearCoeff_eq_zero (hk' ⟨hk.1.1, by rw [mul_comm]; exact hk.2⟩)]
          simp
      · rw [ite_eq_left hUm, ite_eq_right (by tauto), Nat.div_eq_of_lt (by omega)]
        simp
    · rw [ite_eq_right hUm, ite_eq_right (by tauto), zero_mul]
  rw [h3]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs two_ne_zero).1 ?_
  refine (norm_bilinear_sq_le hq ha hα M D N x _).trans ?_
  have hD' : (D : ℝ) ≤ N / M := Nat.cast_div_le
  have hDpos : 0 < D := by
    refine Nat.div_pos ?_ hM
    nlinarith
  refine block_arith hNr hqr hMr hc (by linarith) hcN ?_ ?_ (by positivity) (by positivity)
    ?_ ?_ ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    (by have := Real.log_natCast_nonneg q; positivity) ?_
  · have h4 : (U : ℝ) + 1 ≤ 2 * M := by exact_mod_cast h1
    linarith
  · have h4 : (M : ℝ) * (U + 1) < N := by exact_mod_cast h2
    have h5 : (M : ℝ) * c ^ 2 ≤ c ^ 3 * c ^ 2 := by
      calc (M : ℝ) * c ^ 2 ≤ M * (U + 1) := by gcongr
        _ ≤ N := h4.le
        _ = c ^ 3 * c ^ 2 := by rw [← hcN]; ring
    exact le_of_mul_le_mul_right h5 (by positivity)
  · rw [div_pow, Real.sq_sqrt hqr.le]
    ring
  · rw [Real.sq_sqrt (by positivity)]
  · have h4 : ∑ m ∈ Ioc M (2 * M), ‖x m‖ ^ 2 ≤ ∑ m ∈ Ioc 0 (2 * M), Λ m * Real.log N := by
      refine (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le M))
        fun _ _ _ ↦ sq_nonneg _).trans (sum_le_sum fun m hm ↦ ?_)
      rw [mem_Ioc] at hm
      simp only [hx]
      split_ifs with h5
      · rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, sq]
        refine mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans ?_) vonMangoldt_nonneg
        exact Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast h5.2)
      · rw [norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg vonMangoldt_nonneg hlog
    rw [← sum_mul] at h4
    have h5 := sum_vonMangoldt_le (2 * M)
    push_cast at h5
    calc _ ≤ _ := h4
      _ ≤ 5.4 * (2 * M) * Real.log N := by gcongr
      _ ≤ 10.8 * M * (1 + Real.log N) := by nlinarith
  · have h4 : ∑ k ∈ Ioc 0 D, ‖(vaughanBilinearCoeff U k : ℂ)‖ ^ 2 ≤
        ∑ k ∈ Ioc 0 D, (#k.divisors : ℝ) ^ 2 := by
      refine sum_le_sum fun k _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_vaughanBilinearCoeff_le U k) 2
    refine h4.trans ((sum_card_divisors_sq_le D).trans ?_)
    have h5 : Real.log D ≤ Real.log N := log_div_le N M
    have h6 : 0 ≤ Real.log D := Real.log_natCast_nonneg D
    gcongr
  · have := Real.log_natCast_nonneg q
    gcongr

private lemma sum_Ioc_two_pow (T : ℕ → ℂ) (I : ℕ) :
    ∑ m ∈ Ioc 0 (2 ^ I), T m = T 1 + ∑ i ∈ range I, ∑ m ∈ Ioc (2 ^ i) (2 * 2 ^ i), T m := by
  induction I with
  | zero => simp [show Ioc 0 1 = {1} from rfl]
  | succ I ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, pow_succ', sum_Ioc_consecutive T (Nat.zero_le _)
      (Nat.le_mul_of_pos_left _ two_pos)]

private lemma natLog_add_one_le {N : ℕ} (hN : 0 < N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 1.4428 * (1 + Real.log N) := by
  have h1 : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h4 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  push_cast
  nlinarith

private lemma norm_typeTwo_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} (hN : 0 < N) (hqN : q ≤ N) {c : ℝ} (hc : 0 < c)
    (hcN : c ^ 5 = N) (hU : c ^ 2 < U + 1) :
    ‖∑ m ∈ Ioc 0 N with U < m, (Λ m : ℂ) *
        ∑ k ∈ Ioc 0 (N / m) with U < k, (vaughanBilinearCoeff U k : ℂ) *
          (𝐞 (α * (m * k : ℕ)) : ℂ)‖ ≤
      15.1 * (N / √q + c ^ 4 + √(N * q)) * (1 + Real.log N) ^ 4 := by
  set T : ℕ → ℂ := fun m ↦ if U < m then (Λ m : ℂ) *
        ∑ k ∈ Ioc 0 (N / m) with U < k, (vaughanBilinearCoeff U k : ℂ) *
          (𝐞 (α * (m * k : ℕ)) : ℂ) else 0 with hT
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  set I := Nat.log 2 N + 1 with hI
  have h1 : N < 2 ^ I := Nat.lt_pow_succ_log_self one_lt_two N
  have h2 : ∑ m ∈ Ioc 0 N, T m = ∑ m ∈ Ioc 0 (2 ^ I), T m := by
    refine sum_subset (Ioc_subset_Ioc_right h1.le) fun m hm hm' ↦ ?_
    rw [mem_Ioc] at hm hm'
    simp only [hT]
    rw [Nat.div_eq_of_lt (by omega)]
    simp
  have h3 : T 1 = 0 := by simp [hT]
  rw [sum_filter, h2, sum_Ioc_two_pow, h3, zero_add]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦
    norm_block_le hq ha hα hN hqN hc hcN hU (Nat.two_pow_pos i)).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  have h4 := natLog_add_one_le hN
  have h5 : 0 ≤ (N / √q + c ^ 4 + √(N * q)) * (1 + Real.log N) ^ 3 := by positivity
  calc _ ≤ 1.4428 * (1 + Real.log N) *
        (10.4 * (N / √q + c ^ 4 + √(N * q)) * (1 + Real.log N) ^ 3) := by gcongr
    _ = 15.00512 * ((N / √q + c ^ 4 + √(N * q)) * (1 + Real.log N) ^ 4) := by ring
    _ ≤ 15.1 * ((N / √q + c ^ 4 + √(N * q)) * (1 + Real.log N) ^ 4) := by gcongr; norm_num
    _ = _ := by ring

/-- The numerical step that combines the four parts of Vaughan's identity. -/
private lemma final_arith {n q u A B Z L ℓ s₁ s₂ s₃ s₄ : ℝ} (hq : 0 < q)
    (hA : n / q ≤ A) (hB : q ≤ B) (hn : 0 ≤ n)
    (hu : 0 ≤ u) (huZ : u ≤ Z) (hu2 : u * u ≤ Z) (hℓ : 0 ≤ ℓ) (hL : L = 1 + ℓ)
    (h₁ : s₁ ≤ 5.4 * u) (h₂ : s₂ ≤ ℓ * (4 * n / q * L + (4 * u + 2 * q) * L))
    (h₃ : s₃ ≤ ℓ * (4 * n / q * L + (4 * (u * u) + 2 * q) * L))
    (h₄ : s₄ ≤ 15.1 * (A + Z + B) * L ^ 4) :
    s₁ + s₂ + s₃ + s₄ ≤ 30 * (A + Z + B) * L ^ 4 := by
  have hL1 : 1 ≤ L := by linarith
  have hnq : 0 ≤ n / q := by positivity
  have hZ : 0 ≤ Z := hu.trans huZ
  have h5 : s₂ + s₃ ≤ L ^ 2 * (8 * (A + Z + B)) := by
    calc s₂ + s₃ ≤ ℓ * L * (8 * (n / q) + 4 * u + 4 * (u * u) + 4 * q) := by
          refine (add_le_add h₂ h₃).trans (le_of_eq ?_)
          ring
      _ ≤ L * L * (8 * (A + Z + B)) := by
          have : ℓ ≤ L := by linarith
          gcongr
          linarith
      _ = _ := by ring
  have h6 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have h7 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hS : 0 ≤ A + Z + B := by linarith
  have h8 : L ^ 2 * (8 * (A + Z + B)) ≤ L ^ 4 * (8 * (A + Z + B)) := by gcongr
  have h9 : 5.4 * u ≤ 5.4 * (A + Z + B) * L ^ 4 := by
    calc 5.4 * u ≤ 5.4 * (A + Z + B) * 1 := by linarith
      _ ≤ _ := by gcongr
  have h10 : 0 ≤ (A + Z + B) * L ^ 4 := by positivity
  linarith

/-- **Vinogradov's estimate for exponential sums over primes**, in Vaughan's form with an explicit
constant (Davenport, §25). If `|α - a / q| ≤ 1 / q²` with `(a, q) = 1`, then for every `N`
`|∑_{n ≤ N} Λ(n) e(α n)| ≤ 30 (N / √q + N^{4/5} + √(N q)) (1 + log N)⁴`. -/
theorem norm_primeExpSum_le (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N : ℕ) :
    ‖primeExpSum N α‖ ≤
      30 * (N / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * (1 + Real.log N) ^ 4 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [primeExpSum, Ioc_self, sum_empty, norm_zero]
    positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases lt_or_ge N q with hqN | hqN
  · have h1 : (N : ℝ) ≤ √(N * q) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      gcongr
    have h2 : 1 ≤ (1 + Real.log N) ^ 4 := one_le_pow₀ (by linarith)
    calc ‖primeExpSum N α‖ ≤ 5.4 * N := norm_primeExpSum_le_trivial N α
      _ ≤ 30 * (N / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * 1 := by
          have h3 : 0 ≤ N / √q := by positivity
          have h4 : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by positivity
          linarith
      _ ≤ _ := by gcongr
  set c : ℝ := (N : ℝ) ^ (1 / 5 : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : 1 ≤ c := Real.one_le_rpow hN1 (by norm_num)
  have hc5 : c ^ 5 = N := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
    norm_num
  have hc4 : (N : ℝ) ^ (4 / 5 : ℝ) = c ^ 4 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
    norm_num
  set U := ⌊c ^ 2⌋₊ with hU
  have hU1 : (U : ℝ) ≤ c ^ 2 := Nat.floor_le (by positivity)
  have hU2 : c ^ 2 < U + 1 := Nat.lt_floor_add_one _
  have hc24 : c ^ 2 ≤ c ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
  have hc45 : c ^ 4 ≤ c ^ 5 := pow_le_pow_right₀ hc1 (by norm_num)
  have hUU : (U : ℝ) * U ≤ c ^ 4 := by
    calc (U : ℝ) * U ≤ c ^ 2 * c ^ 2 := by gcongr
      _ = c ^ 4 := by ring
  have hlogq : Real.log q ≤ Real.log N := Real.log_le_log hqr (by exact_mod_cast hqN)
  have hlogq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hlogle : ∀ t : ℕ, (t : ℝ) ≤ N → Real.log t ≤ Real.log N := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simpa using hlog
    · exact Real.log_le_log (by exact_mod_cast h) ht
  rw [hc4, primeExpSum, sum_vonMangoldt_mul_eq U U N fun n ↦ (𝐞 (α * n) : ℂ)]
  have hA : (N : ℝ) / q ≤ N / √q := by
    have : √(q : ℝ) ≤ q := by
      have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      exact Real.sqrt_le_iff.2 ⟨hqr.le, by nlinarith⟩
    gcongr
  have hB : (q : ℝ) ≤ √(N * q) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    gcongr
  refine le_trans ?_ (final_arith (u := U) (ℓ := Real.log N) hqr hA hB hNr.le (Nat.cast_nonneg U)
    (hU1.trans hc24) hUU hlog rfl (s₁ := ‖∑ n ∈ Ioc 0 N with n ≤ U, (Λ n : ℂ) * (𝐞 (α * n) : ℂ)‖)
    ?_ ((norm_typeOne_log_le hq ha hα N U).trans ?_)
    ((norm_typeOne_linear_le hq ha hα N U U).trans ?_)
    (norm_typeTwo_le hq ha hα hN hqN hc0 hc5 hU2))
  · refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  · refine (norm_sum_le _ _).trans (le_trans ?_ (sum_vonMangoldt_le U))
    have h2 : (Ioc 0 N).filter (· ≤ U) ⊆ Ioc 0 U := by
      intro d hd
      rw [mem_filter, mem_Ioc] at hd
      exact mem_Ioc.2 ⟨hd.1.1, hd.2⟩
    refine le_trans (le_of_eq (sum_congr rfl fun n _ ↦ norm_vonMangoldt_mul_fourierChar n _))
      (sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ ↦ vonMangoldt_nonneg)
  · have h1 := hlogle U (hU1.trans (hc24.trans (hc45.trans hc5.le)))
    gcongr
  · have h1 := hlogle (U * U) (by push_cast; exact hUU.trans (hc45.trans hc5.le))
    push_cast at h1 ⊢
    gcongr

end Estimate

end TruthMines.Core.NumberTheory.Analytic
