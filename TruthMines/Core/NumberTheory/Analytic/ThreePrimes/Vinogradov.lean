module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.SingularSeries
import Mathlib.NumberTheory.Chebyshev
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.CharacterSums
import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.MajorArcs

/-!
# Vinogradov's three primes theorem

* `ternary_vonMangoldt_asymptotic`: for every `A`,
  `∑_{n₁ + n₂ + n₃ = N} Λ(n₁) Λ(n₂) Λ(n₃) = 𝔖(N) N² / 2 + O(N² / (log N)^A)`.
* `ternary_goldbach_asymptotic`: the same for primes with logarithmic weights,
  `∑_{p₁ + p₂ + p₃ = N} log p₁ log p₂ log p₃ = 𝔖(N) N² / 2 + O(N² / (log N)^A)`.
* `vinogradov_three_primes`: every sufficiently large odd integer is a sum of three primes.

Here `𝔖(N)` is the singular series `ternarySingularSeries`, which is at least `1` for odd `N`.

The proof is the Hardy–Littlewood circle method with Vinogradov's bound on the minor arcs. For the
major arcs, the classical proof uses the Siegel–Walfisz theorem. Here the input is the square-root
error term for primes in arithmetic progressions (`abs_sum_residueClass_sub_le`), which rests on
Core's critical-line theorem. The estimates for the major arcs in
`norm_integral_majorArcs_sub_le` accept any error term.

## References

* I. M. Vinogradov, *Representation of an odd number as a sum of three primes*, Dokl. Akad. Nauk
  SSSR 15 (1937).
* H. Davenport, *Multiplicative Number Theory*, §26.
* R. C. Vaughan, *The Hardy–Littlewood Method*, §3.1.
-/

@[expose] public section

open Finset ArithmeticFunction MeasureTheory Filter
open scoped FourierTransform ArithmeticFunction.Moebius

namespace TruthMines.Core.NumberTheory.Analytic

/-- Powers of `1 + log N` are `O(√N)`. -/
private theorem exists_one_add_log_pow_le (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → (1 + Real.log N) ^ k ≤ K * √N := by
  refine ⟨(1 + 5 * (k + 1 : ℕ)) ^ (k + 1), by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hℓ : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  calc (1 + Real.log N) ^ k ≤ (1 + Real.log N) ^ (k + 1) := pow_le_pow_right₀ hℓ (by omega)
    _ ≤ (1 + 5 * (k + 1 : ℕ)) ^ (k + 1) * (N : ℝ) ^ (1 / 5 : ℝ) :=
        one_add_log_pow_le (k + 1) (by omega) hN1
    _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by positivity)

/-- `K √N < N` for large `N`. -/
private theorem eventually_mul_sqrt_lt (K : ℝ) : ∀ᶠ N : ℕ in atTop, K * √N < N := by
  filter_upwards [eventually_gt_atTop ⌈K ^ 2⌉₊, eventually_gt_atTop 0] with N hN hN0
  have h1 : K ^ 2 < N := (Nat.le_ceil _).trans_lt (by exact_mod_cast hN)
  have h2 : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast hN0)
  have h3 : K < √N := Real.lt_sqrt_of_sq_lt h1
  calc K * √N < √N * √N := by gcongr
    _ = N := Real.mul_self_sqrt (Nat.cast_nonneg N)

/-- The error term for primes in progressions, uniformly for `q ≤ N` and `M ≤ N`. -/
private theorem abs_sum_residueClass_sub_le' {N q b M : ℕ} (hq : 0 < q) (hqN : q ≤ N)
    (hb : b.Coprime q) (hM : M ≤ N) :
    |∑ n ∈ Ioc 0 M, vonMangoldt.residueClass (b : ZMod q) n - M / q.totient| ≤
      2080000 * √N * (1 + Real.log N) ^ 4 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hq.trans_le hqN
  have hℓ : 0 ≤ Real.log N := Real.log_nonneg hN1
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · simp only [Ioc_self, sum_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := abs_sum_residueClass_sub_le ((ZMod.isUnit_iff_coprime b q).2 hb) hM1
  rw [Nat.floor_natCast] at h1
  refine h1.trans ?_
  have h2 : 1 + Real.log (q * M) ≤ 2 * (1 + Real.log N) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have h3 : Real.log q ≤ Real.log N := Real.log_le_log (by positivity) (by exact_mod_cast hqN)
    have h4 : Real.log M ≤ Real.log N := Real.log_le_log (by positivity) (by exact_mod_cast hM)
    linarith
  have h0 : 0 ≤ 1 + Real.log (q * M) := by
    have := Real.log_nonneg (show 1 ≤ (q : ℝ) * M by nlinarith)
    linarith
  calc _ ≤ 130000 * √N * (2 * (1 + Real.log N)) ^ 4 := by gcongr
    _ = _ := by ring

private theorem exists_eventually_abs_ternary_sub_le (A : ℕ) : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    |∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, ∏ i, Λ (x i) -
      ternarySingularSeries N * N ^ 2 / 2| ≤ C * N ^ 2 / (1 + Real.log N) ^ A := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_ternary_sub_majorArcs_le A
  obtain ⟨C₂, hC₂, hser⟩ := exists_abs_ternarySingularSeries_sub_le
  obtain ⟨K₁, hK₁, hpow₁⟩ := exists_one_add_log_pow_le (3 * (2 * A + 10))
  obtain ⟨K₂, hK₂, hpow₂⟩ := exists_one_add_log_pow_le (11 * A + 54)
  refine ⟨C₁ + 1800 * 2080000 * K₂ + C₂ * (1 + 2 * K₂) + C₂, ?_⟩
  filter_upwards [eventually_mul_sqrt_lt (2 * K₁), eventually_gt_atTop 0] with N hN₁ hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set ℓ := 1 + Real.log N with hℓdef
  have hℓ : 1 ≤ ℓ := by linarith [Real.log_nonneg hN1]
  have hℓ0 : 0 < ℓ := by linarith
  set P := ℓ ^ (2 * A + 10) with hPdef
  have hP : 1 ≤ P := one_le_pow₀ hℓ
  have hP0 : 0 < P := by linarith
  have hPN : 2 * P ^ 3 < N := by
    have h1 := hpow₁ N hN
    rw [← hℓdef, mul_comm 3, pow_mul, ← hPdef] at h1
    linarith
  have hPP : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
  have hPN' : P ≤ N := by linarith
  have hδ : P / N ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNr two_pos]
    linarith
  have hsN : √N * √N = N := Real.mul_self_sqrt hNr.le
  have hsN1 : √N ≤ N := by
    have := Real.one_le_sqrt.2 hN1
    nlinarith
  have hℓA : 0 < ℓ ^ A := by positivity
  set R := ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, ∏ i, Λ (x i) with hR
  set I := ∫ α in Set.Ioc 0 1 ∩ majorArcs N P, primeExpSum N α ^ 3 * (𝐞 (-(α * N)) : ℂ) with hI
  set J := ∫ β in (-(P / N))..(P / N), linearExpSum N β ^ 3 * (𝐞 (-(β * N)) : ℂ) with hJ
  set Q := ⌊P⌋₊ with hQdef
  set S := ∑ q ∈ Ioc 0 Q, ternaryCoeff N q with hS
  have hQ : 0 < Q := Nat.floor_pos.2 hP
  obtain ⟨hser₁, hser₂⟩ := hser N Q hQ
  -- the four error terms
  have e1 : ‖(R : ℂ) - I‖ ≤ C₁ * N ^ 2 / ℓ ^ A := hC₁ N hN
  have e2 : ‖I - (S : ℂ) * J‖ ≤ 1800 * 2080000 * K₂ * N ^ 2 / ℓ ^ A := by
    have hcoef : (S : ℂ) =
        ∑ q ∈ Ioc 0 Q, (μ q : ℂ) ^ (2 + 1) * ramanujanSum q N / (q.totient : ℂ) ^ (2 + 1) := by
      rw [hS, Complex.ofReal_sum]
      refine sum_congr rfl fun q _ ↦ ?_
      have hμ : ((μ q : ℤ) : ℂ) ^ (2 + 1) = μ q := by
        rcases moebius_eq_or q with h | h | h <;> rw [h] <;> norm_num
      rw [ofReal_ternaryCoeff, hμ]
    rw [hcoef]
    refine (norm_integral_majorArcs_sub_le 2 N hN hP hPN fun q b hq hqP hb M hM ↦
      abs_sum_residueClass_sub_le' hq (by exact_mod_cast hqP.trans hPN') hb hM).trans ?_
    rw [← hℓdef]
    have h0 : 20 * (((2 : ℕ) : ℝ) + 1) * (5.4 * N) ^ 2 * P ^ 5 * (2080000 * √N * ℓ ^ 4) / N ≤
        1800 * P ^ 5 * N * (2080000 * √N * ℓ ^ 4) := by
      rw [div_le_iff₀ hNr]
      have : 0 ≤ P ^ 5 * (N : ℝ) ^ 2 * (2080000 * √N * ℓ ^ 4) := by positivity
      push_cast
      nlinarith
    refine h0.trans ?_
    rw [le_div_iff₀ hℓA]
    have h1 := hpow₂ N hN
    rw [← hℓdef] at h1
    calc 1800 * P ^ 5 * N * (2080000 * √N * ℓ ^ 4) * ℓ ^ A =
          1800 * 2080000 * N * √N * ℓ ^ (11 * A + 54) := by
          rw [hPdef]
          ring
      _ ≤ 1800 * 2080000 * N * √N * (K₂ * √N) := by gcongr
      _ = 1800 * 2080000 * K₂ * N * (√N * √N) := by ring
      _ = _ := by rw [hsN]; ring
  have e3 : ‖(S : ℂ) * J - S * ((N : ℂ) ^ 2 / 2)‖ ≤ C₂ * (1 + 2 * K₂) * N ^ 2 / ℓ ^ A := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 / (8 * (P / N) ^ 2) ≤ N ^ 2 / ℓ ^ A := by
      have h2 : ℓ ^ A ≤ P ^ 2 := by
        rw [hPdef, ← pow_mul]
        exact pow_le_pow_right₀ hℓ (by omega)
      have h3 : 1 / (8 * (P / N) ^ 2) = N ^ 2 / (8 * P ^ 2) := by
        field_simp
      rw [h3]
      gcongr
      nlinarith [sq_nonneg P]
    have h4 : 3 * (N : ℝ) / 2 ≤ 2 * K₂ * N ^ 2 / ℓ ^ A := by
      rw [le_div_iff₀ hℓA]
      have h5 : ℓ ^ A ≤ K₂ * N := by
        calc ℓ ^ A ≤ ℓ ^ (11 * A + 54) := pow_le_pow_right₀ hℓ (by omega)
          _ ≤ K₂ * √N := hpow₂ N hN
          _ ≤ K₂ * N := by gcongr
      calc 3 * (N : ℝ) / 2 * ℓ ^ A ≤ 2 * N * (K₂ * N) := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ C₂ * (1 / (8 * (P / N) ^ 2) + 3 * N / 2) :=
          mul_le_mul hser₂ (norm_integral_linearExpSum_cube_sub_le hN (by positivity) hδ)
            (norm_nonneg _) hC₂.le
      _ ≤ C₂ * (N ^ 2 / ℓ ^ A + 2 * K₂ * N ^ 2 / ℓ ^ A) := by gcongr
      _ = _ := by ring
  have e4 : ‖(S : ℂ) * ((N : ℂ) ^ 2 / 2) - ((ternarySingularSeries N * N ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      C₂ * N ^ 2 / ℓ ^ A := by
    have h1 : (S : ℂ) * ((N : ℂ) ^ 2 / 2) - ((ternarySingularSeries N * N ^ 2 / 2 : ℝ) : ℂ) =
        ((-(ternarySingularSeries N - S) * (N ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    have hQr : (0 : ℝ) < √Q := Real.sqrt_pos.2 (by exact_mod_cast hQ)
    have h2 : ℓ ^ A ≤ 2 * √Q := by
      have h3 : P ≤ 4 * Q := by
        have h4 : P < Q + 1 := Nat.lt_floor_add_one P
        have h5 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
        linarith
      have h6 : (ℓ ^ A) ^ 2 ≤ P := by
        rw [← pow_mul, hPdef]
        exact pow_le_pow_right₀ hℓ (by omega)
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Q)]
      linarith
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ N ^ 2 / 2)]
    calc _ ≤ C₂ / √Q * (N ^ 2 / 2) := by gcongr
      _ = C₂ * N ^ 2 / (2 * √Q) := by
          field_simp
      _ ≤ _ := by gcongr
  have h1 : |R - ternarySingularSeries N * N ^ 2 / 2| =
      ‖((R : ℂ) - I) + (I - (S : ℂ) * J) + ((S : ℂ) * J - S * ((N : ℂ) ^ 2 / 2)) +
        ((S : ℂ) * ((N : ℂ) ^ 2 / 2) - ((ternarySingularSeries N * N ^ 2 / 2 : ℝ) : ℂ))‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    push_cast
    ring
  rw [h1]
  calc _ ≤ C₁ * N ^ 2 / ℓ ^ A + 1800 * 2080000 * K₂ * N ^ 2 / ℓ ^ A +
        C₂ * (1 + 2 * K₂) * N ^ 2 / ℓ ^ A + C₂ * N ^ 2 / ℓ ^ A :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add e1 e2)) e3)) e4)
    _ = _ := by ring

private theorem isBigO_of_eventually {f : ℕ → ℝ} {A : ℕ}
    (h : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, |f N| ≤ C * N ^ 2 / (1 + Real.log N) ^ A) :
    f =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 / Real.log N ^ A := by
  obtain ⟨C, hC⟩ := h
  refine Asymptotics.IsBigO.of_bound |C| ?_
  filter_upwards [hC, eventually_ge_atTop 2] with N h1 h2
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast h2)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine h1.trans ?_
  rw [mul_div_assoc]
  gcongr
  · exact le_abs_self C
  · linarith

/-- **Vinogradov's asymptotic formula, weighted by `Λ`** (Davenport, §26): for every `A`,
`∑_{n₁ + n₂ + n₃ = N} Λ(n₁) Λ(n₂) Λ(n₃) = 𝔖(N) N² / 2 + O(N² / (log N)^A)`. -/
theorem ternary_vonMangoldt_asymptotic (A : ℕ) :
    (fun N : ℕ ↦ ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, ∏ i, Λ (x i) -
      ternarySingularSeries N * N ^ 2 / 2) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 / Real.log N ^ A :=
  isBigO_of_eventually (exists_eventually_abs_ternary_sub_le A)

/-! ### Removing the proper prime powers -/

/-- The sum of `Λ` over the proper prime powers up to `N`. -/
private theorem sum_vonMangoldt_not_prime_le {N : ℕ} (hN : 0 < N) :
    ∑ n ∈ range (N + 1), (if n.Prime then 0 else Λ n) ≤ 2 * √N * Real.log N := by
  have h1 := Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter] at h1
  refine le_trans (le_of_eq ?_) h1
  symm
  have h2 : ∀ n ∈ Ioc 0 N, (if ¬ n.Prime then Λ n else 0) = if n.Prime then 0 else Λ n :=
    fun n _ ↦ by split_ifs <;> rfl
  rw [sum_congr rfl h2]
  refine sum_subset (fun n hn ↦ ?_) fun n hn hn' ↦ ?_
  · rw [mem_Ioc] at hn
    rw [mem_range]
    omega
  · rw [mem_range] at hn
    rw [mem_Ioc] at hn'
    have h3 : n = 0 := by omega
    simp [h3]

/-- Replacing `Λ` by the logarithm on primes changes the count by `O(N^{3/2} (log N)³)`. -/
private theorem abs_ternary_sub_primes_le {N : ℕ} (hN : 0 < N) :
    |∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, ∏ i, Λ (x i) -
      ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N with ∀ i, (x i).Prime,
        ∏ i, Real.log (x i)| ≤ 6 * (N + 1) * √N * Real.log N ^ 3 := by
  have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  set g : ℕ → ℝ := fun n ↦ if n.Prime then 0 else Λ n with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ by
    rw [hg]
    dsimp only
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg
  set G := ∑ n ∈ range (N + 1), g n with hG
  have hG0 : 0 ≤ G := sum_nonneg fun n _ ↦ hg0 n
  have hprime : ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N with ∀ i, (x i).Prime,
      ∏ i, Real.log (x i) = ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N with
        ∀ i, (x i).Prime, ∏ i, Λ (x i) := by
    refine sum_congr rfl fun x hx ↦ prod_congr rfl fun i _ ↦ ?_
    rw [vonMangoldt_apply_prime ((mem_filter.1 hx).2 i)]
  have hterm : ∀ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, (¬ ∀ i, (x i).Prime) →
      ∏ i, Λ (x i) ≤ (g (x 0) + g (x 1) + g (x 2)) * Real.log N ^ 2 := by
    intro x hx hne
    rw [not_forall] at hne
    obtain ⟨i, hi⟩ := hne
    rw [mem_piAntidiag] at hx
    have hle : ∀ j, Λ (x j) ≤ Real.log N := by
      intro j
      have h1 : x j ≤ N := by
        rw [← hx.1]
        exact single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      refine vonMangoldt_le_log.trans ?_
      rcases Nat.eq_zero_or_pos (x j) with h0 | h0
      · rw [h0]
        simpa using hL
      · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h1)
    have h2 : Λ (x i) = g (x i) := by rw [hg]; simp [hi]
    calc ∏ j, Λ (x j) = Λ (x i) * ∏ j ∈ univ.erase i, Λ (x j) :=
          (mul_prod_erase univ (fun j ↦ Λ (x j)) (mem_univ i)).symm
      _ ≤ g (x i) * Real.log N ^ 2 := by
          rw [h2]
          refine mul_le_mul_of_nonneg_left ?_ (hg0 _)
          refine (prod_le_prod₀ (fun _ _ ↦ vonMangoldt_nonneg) fun j _ ↦ hle j).trans
            (le_of_eq ?_)
          rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      _ ≤ (g (x 0) + g (x 1) + g (x 2)) * Real.log N ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← Fin.sum_univ_three fun j ↦ g (x j)]
          exact single_le_sum (f := fun j ↦ g (x j)) (fun _ _ ↦ hg0 _) (mem_univ i)
  have hcount : ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N,
      (g (x 0) + g (x 1) + g (x 2)) ≤ 3 * (N + 1) * G := by
    rw [sum_piAntidiag_three N fun a b c ↦ g a + g b + g c]
    have h1 : ∀ a ∈ range (N + 1), ∑ b ∈ range (N + 1 - a), (g a + g b + g (N - a - b)) ≤
        (N + 1) * g a + G + G := by
      intro a _
      have h2 : ∑ b ∈ range (N + 1 - a), g b ≤ G :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun n _ _ ↦ hg0 n
      have h3 : ∑ b ∈ range (N + 1 - a), g (N - a - b) = ∑ b ∈ range (N + 1 - a), g b := by
        rw [← sum_range_reflect g]
        refine sum_congr rfl fun b _ ↦ congrArg g ?_
        omega
      rw [sum_add_distrib, sum_add_distrib, h3, sum_const, card_range, nsmul_eq_mul]
      have h4 : ((N + 1 - a : ℕ) : ℝ) ≤ N + 1 := by exact_mod_cast Nat.sub_le (N + 1) a
      have h5 := mul_le_mul_of_nonneg_right h4 (hg0 a)
      linarith
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hprime, ← sum_filter_add_sum_filter_not (Finset.piAntidiag (univ : Finset (Fin 3)) N)
    (fun x ↦ ∀ i, (x i).Prime) fun x ↦ ∏ i, Λ (x i), add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg fun x _ ↦ prod_nonneg fun _ _ ↦ vonMangoldt_nonneg)]
  calc _ ≤ ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N with ¬ ∀ i, (x i).Prime,
        (g (x 0) + g (x 1) + g (x 2)) * Real.log N ^ 2 :=
        sum_le_sum fun x hx ↦ hterm x (mem_filter.1 hx).1 (mem_filter.1 hx).2
    _ ≤ ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N,
        (g (x 0) + g (x 1) + g (x 2)) * Real.log N ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ ↦
          mul_nonneg (add_nonneg (add_nonneg (hg0 _) (hg0 _)) (hg0 _)) (sq_nonneg _)
    _ ≤ 3 * (N + 1) * (2 * √N * Real.log N) * Real.log N ^ 2 := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right (hcount.trans ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_prime_le hN) (by positivity)
    _ = _ := by ring

/-- **Vinogradov's asymptotic formula for the ternary Goldbach problem** (Vinogradov 1937;
Davenport, §26): for every `A`,
`∑_{p₁ + p₂ + p₃ = N} log p₁ log p₂ log p₃ = 𝔖(N) N² / 2 + O(N² / (log N)^A)`,
the sum being over ordered triples of primes. -/
theorem ternary_goldbach_asymptotic (A : ℕ) :
    (fun N : ℕ ↦ ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N with ∀ i, (x i).Prime,
        ∏ i, Real.log (x i) - ternarySingularSeries N * N ^ 2 / 2) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ 2 / Real.log N ^ A := by
  have h : (fun N : ℕ ↦ ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, ∏ i, Λ (x i) -
      ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N with ∀ i, (x i).Prime,
        ∏ i, Real.log (x i)) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 / Real.log N ^ A := by
    obtain ⟨K, hK, hpow⟩ := exists_one_add_log_pow_le (A + 3)
    refine isBigO_of_eventually ⟨12 * K, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hL : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hℓ : 0 < 1 + Real.log N := by linarith
    refine (abs_ternary_sub_primes_le hN).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc 6 * ((N : ℝ) + 1) * √N * Real.log N ^ 3 * (1 + Real.log N) ^ A ≤
          6 * (N + N) * √N * (1 + Real.log N) ^ 3 * (1 + Real.log N) ^ A := by
          gcongr
          linarith
      _ = 12 * N * √N * (1 + Real.log N) ^ (A + 3) := by ring
      _ ≤ 12 * N * √N * (K * √N) := by
          gcongr
          exact hpow N hN
      _ = 12 * K * N * (√N * √N) := by ring
      _ = _ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
          ring
  refine ((ternary_vonMangoldt_asymptotic A).sub h).congr_left fun N ↦ ?_
  ring

/-- **Vinogradov's three primes theorem** (1937): every sufficiently large odd integer is a sum of
three primes. -/
theorem vinogradov_three_primes : ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N := by
  obtain ⟨C, hC⟩ := (ternary_goldbach_asymptotic 1).bound
  have hlog : ∀ᶠ N : ℕ in atTop, 2 * |C| < Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hC.and (hlog.and (eventually_gt_atTop 0)))
  refine ⟨N₀, fun N hN hodd ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₀ N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast h3
  have hL : 0 < Real.log N := lt_of_le_of_lt (by positivity) h2
  have hS := one_le_ternarySingularSeries hodd
  rw [pow_one, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1
  have h4 : C * ((N : ℝ) ^ 2 / Real.log N) < N ^ 2 / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ hL two_pos]
    have h5 : 0 < (N : ℝ) ^ 2 := by positivity
    nlinarith [le_abs_self C]
  have h5 : (N : ℝ) ^ 2 / 2 ≤ ternarySingularSeries N * N ^ 2 / 2 := by
    have h6 : 0 < (N : ℝ) ^ 2 := by positivity
    nlinarith
  have h6 : 0 < ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N with ∀ i, (x i).Prime,
      ∏ i, Real.log (x i) := by
    have := (abs_le.1 h1).1
    linarith
  obtain ⟨x, hx, -⟩ := exists_ne_zero_of_sum_ne_zero h6.ne'
  rw [mem_filter, mem_piAntidiag, Fin.sum_univ_three] at hx
  exact ⟨x 0, x 1, x 2, hx.2 0, hx.2 1, hx.2 2, hx.1.1⟩

end TruthMines.Core.NumberTheory.Analytic
