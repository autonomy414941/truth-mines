module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Monotone

/-!
# Explicit Chebyshev Bounds on $\psi(x)$ and $\theta(x)$

Pure-Mathlib, completely explicit bounds on Chebyshev's functions $\psi(x)$ and $\theta(x)$
proved via Chebyshev's classical five-term factorial identity (Chebyshev 1852; Hardy & Wright
Ch. XXII; Apostol Ch. 4), together with a prime-interval $\theta$-difference identity.

## Main declarations

- `chebyshevConst`: Chebyshev's constant
  `A = (1 / 2) * log 2 + (1 / 3) * log 3 + (1 / 5) * log 5 - (1 / 30) * log 30`.
- `chebyshevConst_ge`: `921 / 1000 ≤ chebyshevConst`.
- `chebyshev_psi_ge`: `chebyshevConst * x - 5 * log (x + 1) - 1 ≤ Chebyshev.psi x` for `30 ≤ x`.
- `chebyshev_psi_le`: `Chebyshev.psi x ≤ (6 / 5) * chebyshevConst * x + (5 / 2) * (log (x + 1)) ^ 2`
  for `0 ≤ x`.
- `chebyshev_theta_error_bounds`: effective two-sided bounds on `Chebyshev.theta x` for `x ≤ Q`
  with `15500 ≤ Q`.
- `sum_primes_Ioc_eq_theta_sub`: sum of `log p` over primes in `(a, b]` equals
  `Chebyshev.theta b - Chebyshev.theta a`.

## Attribution

This is an independent MIT-licensed formalization following P. L. Chebyshev (1852),
Hardy & Wright Ch. XXII, and Apostol Ch. 4. It preserves the public theorem interface
originally introduced from `https://github.com/google-deepmind/formal-papers`
(`PaperLib/NumberTheory/PrimeCounting/ChebyshevEffective.lean`, commit `6fbdced1be`,
The PaperLib contributors).
-/

public section

open Finset ArithmeticFunction

namespace TruthMines.Core.NumberTheory.ExplicitPrimeBounds

/-- Chebyshev's classical constant
`A = (1 / 2) * log 2 + (1 / 3) * log 3 + (1 / 5) * log 5 - (1 / 30) * log 30`. -/
noncomputable def chebyshevConst : ℝ :=
  (1 / 2 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + (1 / 5 : ℝ) * Real.log 5 -
    (1 / 30 : ℝ) * Real.log 30

private theorem log_thirty_eq :
    Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  have h1 : (30 : ℝ) = (2 * 3) * 5 := by norm_num
  rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private theorem log_six_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  have h : (6 : ℝ) = 2 * 3 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num)]

private theorem chebyshevConst_eq :
    chebyshevConst =
      (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 := by
  unfold chebyshevConst
  rw [log_thirty_eq]
  ring

/-- Numerical lower bound `921 / 1000 ≤ chebyshevConst`. -/
theorem chebyshevConst_ge : (921 / 1000 : ℝ) ≤ chebyshevConst := by
  rw [chebyshevConst_eq]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private theorem chebyshevConst_le : chebyshevConst ≤ (9213 / 10000 : ℝ) := by
  rw [chebyshevConst_eq]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private theorem log_thirty_gt : (34 / 10 : ℝ) < Real.log 30 := by
  rw [log_thirty_eq]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private theorem log_six_lt : Real.log 6 < (18 / 10 : ℝ) := by
  rw [log_six_eq]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

private theorem log_five_gt : (16 / 10 : ℝ) < Real.log 5 := by
  linarith [Real.log_five_gt_d9]

/-! ### Chebyshev's five-term factorial identity -/

private theorem floor_div_nat (t : ℝ) (d : ℕ) : ⌊t / (d : ℝ)⌋₊ = ⌊t⌋₊ / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    by_cases ht : 0 ≤ t
    · refine le_antisymm ?_ ?_
      · rw [Nat.le_div_iff_mul_le hd_pos]
        rw [Nat.le_floor_iff ht]
        push_cast
        have hfl := Nat.floor_le (div_nonneg ht hd_rpos.le)
        exact (le_div_iff₀ hd_rpos).mp hfl
      · rw [Nat.le_floor_iff (div_nonneg ht hd_rpos.le)]
        rw [le_div_iff₀ hd_rpos]
        have hmul : (⌊t⌋₊ / d * d : ℕ) ≤ ⌊t⌋₊ := Nat.div_mul_le_self ⌊t⌋₊ d
        have hcast : ((⌊t⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hmul
        exact hcast.trans (Nat.floor_le ht)
    · push Not at ht
      have h1 : ⌊t / (d : ℝ)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr (by linarith [div_neg_of_neg_of_pos ht hd_rpos])
      have h2 : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      simp [h1, h2]

private noncomputable def chebT (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, Real.log (k : ℝ)

private theorem card_multiples_Icc (N n : ℕ) (hn : 1 ≤ n) :
    ((Icc 1 N).filter (fun k => n ∣ k)).card = N / n := by
  have hn0 : 0 < n := hn
  have hbij : (Icc 1 (N / n)).image (fun m => n * m) = (Icc 1 N).filter (fun k => n ∣ k) := by
    ext k
    simp only [mem_image, mem_Icc, mem_filter]
    constructor
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hn0 hm1, ?_⟩, dvd_mul_right n m⟩
      exact (Nat.le_div_iff_mul_le hn0).mp hm2 |> fun h => by rwa [mul_comm]
    · rintro ⟨⟨hk1, hk2⟩, m, rfl⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · by_contra hm
        push Not at hm
        have : m = 0 := by omega
        subst this
        simp at hk1
      · exact (Nat.le_div_iff_mul_le hn0).mpr (by rwa [mul_comm])
  rw [← hbij, card_image_of_injective _ (mul_right_injective₀ hn0.ne'), Nat.card_Icc]
  exact Nat.add_sub_cancel (N / n) 1

private theorem chebT_eq_sum_vonMangoldt (x : ℝ) :
    chebT x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (⌊x / (n : ℝ)⌋₊ : ℝ) := by
  unfold chebT
  have hlog : ∀ k ∈ Icc 1 ⌊x⌋₊,
      Real.log (k : ℝ) = ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n ∣ k), Λ n := by
    intro k hk
    rw [mem_Icc] at hk
    have hdiv : k.divisors = (Icc 1 ⌊x⌋₊).filter (fun n => n ∣ k) := by
      ext n
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hk.1, (Nat.le_of_dvd hk.1 hdvd).trans hk.2⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [← hdiv]
    exact (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
  calc
    ∑ k ∈ Icc 1 ⌊x⌋₊, Real.log (k : ℝ)
        = ∑ k ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n ∣ k), Λ n :=
          sum_congr rfl hlog
    _ = ∑ k ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ Icc 1 ⌊x⌋₊, if n ∣ k then Λ n else 0 := by
          refine sum_congr rfl fun k _ => ?_
          rw [sum_filter]
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ k ∈ Icc 1 ⌊x⌋₊, if n ∣ k then Λ n else 0 :=
          sum_comm
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (((Icc 1 ⌊x⌋₊).filter (fun k => n ∣ k)).card : ℝ) := by
          refine sum_congr rfl fun n _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (⌊x / (n : ℝ)⌋₊ : ℝ) := by
          refine sum_congr rfl fun n hn => ?_
          rw [mem_Icc] at hn
          rw [card_multiples_Icc ⌊x⌋₊ n hn.1, ← floor_div_nat]

private noncomputable def chebStep (t : ℝ) : ℤ :=
  (⌊t⌋₊ : ℤ) - ⌊t / 2⌋₊ - ⌊t / 3⌋₊ - ⌊t / 5⌋₊ + ⌊t / 30⌋₊

private theorem chebStep_eq_floor (t : ℝ) : chebStep t = chebStep (⌊t⌋₊ : ℝ) := by
  unfold chebStep
  have hdiv : ∀ d : ℕ, ⌊t / (d : ℝ)⌋₊ = ⌊(⌊t⌋₊ : ℝ) / (d : ℝ)⌋₊ := by
    intro d
    rw [floor_div_nat, floor_div_nat, Nat.floor_natCast]
  have h2 : ⌊t / 2⌋₊ = ⌊(⌊t⌋₊ : ℝ) / 2⌋₊ := by exact_mod_cast hdiv 2
  have h3 : ⌊t / 3⌋₊ = ⌊(⌊t⌋₊ : ℝ) / 3⌋₊ := by exact_mod_cast hdiv 3
  have h5 : ⌊t / 5⌋₊ = ⌊(⌊t⌋₊ : ℝ) / 5⌋₊ := by exact_mod_cast hdiv 5
  have h30 : ⌊t / 30⌋₊ = ⌊(⌊t⌋₊ : ℝ) / 30⌋₊ := by exact_mod_cast hdiv 30
  rw [h2, h3, h5, h30, Nat.floor_natCast]

private theorem chebStep_nat (n : ℕ) :
    chebStep (n : ℝ) = (n : ℤ) - (n / 2 : ℕ) - (n / 3 : ℕ) - (n / 5 : ℕ) + (n / 30 : ℕ) := by
  unfold chebStep
  have hdiv : ∀ d : ℕ, ⌊(n : ℝ) / (d : ℝ)⌋₊ = n / d := by
    intro d
    rw [floor_div_nat, Nat.floor_natCast]
  have h2 : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by exact_mod_cast hdiv 2
  have h3 : ⌊(n : ℝ) / 3⌋₊ = n / 3 := by exact_mod_cast hdiv 3
  have h5 : ⌊(n : ℝ) / 5⌋₊ = n / 5 := by exact_mod_cast hdiv 5
  have h30 : ⌊(n : ℝ) / 30⌋₊ = n / 30 := by exact_mod_cast hdiv 30
  rw [Nat.floor_natCast, h2, h3, h5, h30]

private theorem chebStep_nat_mod (n : ℕ) :
    chebStep (n : ℝ) = chebStep ((n % 30 : ℕ) : ℝ) := by
  rw [chebStep_nat, chebStep_nat]
  omega

private theorem chebStep_bounds {t : ℝ} (ht : 0 ≤ t) :
    (if 1 ≤ t then (1 : ℤ) else 0) - (if 6 ≤ t then (1 : ℤ) else 0) ≤ chebStep t ∧
      chebStep t ≤ (if 1 ≤ t then (1 : ℤ) else 0) := by
  rw [chebStep_eq_floor, chebStep_nat_mod, chebStep_nat]
  have h1 : 1 ≤ t ↔ 1 ≤ ⌊t⌋₊ := by
    rw [← Nat.cast_one (R := ℝ)]
    exact (Nat.le_floor_iff ht).symm
  have h6 : 6 ≤ t ↔ 6 ≤ ⌊t⌋₊ := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num]
    exact (Nat.le_floor_iff ht).symm
  simp only [h1, h6]
  set n := ⌊t⌋₊
  by_cases hn0 : n = 0
  · rw [hn0]; norm_num
  · have hval : ∀ r : ℕ, r < 30 →
        0 ≤ (r : ℤ) - (r / 2 : ℕ) - (r / 3 : ℕ) - (r / 5 : ℕ) + (r / 30 : ℕ) ∧
        (r : ℤ) - (r / 2 : ℕ) - (r / 3 : ℕ) - (r / 5 : ℕ) + (r / 30 : ℕ) ≤ 1 := by
      intro r hr; interval_cases r <;> norm_num
    have hval := hval (n % 30) (Nat.mod_lt n (by norm_num))
    have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [ite_eq_left h1n]
    by_cases h6n : 6 ≤ n
    · rw [ite_eq_left h6n]
      omega
    · rw [ite_eq_right h6n]
      have hmod : n % 30 = n := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      interval_cases n <;> norm_num

private noncomputable def chebU (x : ℝ) : ℝ :=
  chebT x - chebT (x / 2) - chebT (x / 3) - chebT (x / 5) + chebT (x / 30)

private theorem chebT_div_eq_sum_full {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    chebT (x / (d : ℝ)) = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (⌊x / (n : ℝ) / (d : ℝ)⌋₊ : ℝ) := by
  rw [chebT_eq_sum_vonMangoldt]
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsub : Icc 1 ⌊x / (d : ℝ)⌋₊ ⊆ Icc 1 ⌊x⌋₊ :=
    Icc_subset_Icc_right (Nat.floor_mono (div_le_self hx hd_real))
  have hzero : ∀ n ∈ Icc 1 ⌊x⌋₊, n ∉ Icc 1 ⌊x / (d : ℝ)⌋₊ →
      Λ n * (⌊x / (n : ℝ) / (d : ℝ)⌋₊ : ℝ) = 0 := by
    intro n hn hn'
    rw [mem_Icc] at hn hn'
    push Not at hn'
    have hgt : ⌊x / (d : ℝ)⌋₊ < n := hn' hn.1
    have hlt : x / (d : ℝ) < (n : ℝ) := (Nat.floor_lt (div_nonneg hx (by linarith))).mp hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
    have hlt1 : x / (n : ℝ) / (d : ℝ) < 1 := by
      rw [div_right_comm, div_lt_one hn_pos]
      exact hlt
    simp [Nat.floor_eq_zero.mpr hlt1]
  rw [← sum_subset hsub hzero]
  refine sum_congr rfl fun n _ => ?_
  rw [div_right_comm]

private theorem chebU_eq_sum {x : ℝ} (hx : 0 ≤ x) :
    chebU x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (chebStep (x / (n : ℝ)) : ℝ) := by
  unfold chebU
  rw [chebT_eq_sum_vonMangoldt x]
  rw [show x / 2 = x / ((2 : ℕ) : ℝ) by norm_num, chebT_div_eq_sum_full hx (by norm_num : 1 ≤ 2)]
  rw [show x / 3 = x / ((3 : ℕ) : ℝ) by norm_num, chebT_div_eq_sum_full hx (by norm_num : 1 ≤ 3)]
  rw [show x / 5 = x / ((5 : ℕ) : ℝ) by norm_num, chebT_div_eq_sum_full hx (by norm_num : 1 ≤ 5)]
  rw [show x / 30 = x / ((30 : ℕ) : ℝ) by norm_num, chebT_div_eq_sum_full hx (by norm_num : 1 ≤ 30)]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold chebStep
  push_cast
  ring

private theorem chebU_le_psi {x : ℝ} (hx : 0 ≤ x) : chebU x ≤ Chebyshev.psi x := by
  rw [chebU_eq_sum hx, Chebyshev.psi]
  have hset : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
    ext n; simp only [mem_Ioc, mem_Icc]; omega
  rw [hset]
  refine sum_le_sum fun n hn => ?_
  rw [mem_Icc] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
  have hle_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hn.2
  have h1 : 1 ≤ x / (n : ℝ) := (one_le_div hn_pos).mpr hle_x
  have hstep := (chebStep_bounds (div_nonneg hx hn_pos.le)).2
  rw [ite_eq_left h1] at hstep
  have hstep_real : (chebStep (x / (n : ℝ)) : ℝ) ≤ 1 := by exact_mod_cast hstep
  calc
    Λ n * (chebStep (x / (n : ℝ)) : ℝ) ≤ Λ n * 1 :=
      mul_le_mul_of_nonneg_left hstep_real vonMangoldt_nonneg
    _ = Λ n := mul_one _

private theorem psi_sub_psi_div_six_le_chebU {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebU x := by
  rw [chebU_eq_sum hx, Chebyshev.psi, Chebyshev.psi]
  have hset1 : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
    ext n; simp only [mem_Ioc, mem_Icc]; omega
  have hset2 : Ioc 0 ⌊x / 6⌋₊ = Icc 1 ⌊x / 6⌋₊ := by
    ext n; simp only [mem_Ioc, mem_Icc]; omega
  rw [hset1, hset2]
  have hsub : Icc 1 ⌊x / 6⌋₊ ⊆ Icc 1 ⌊x⌋₊ :=
    Icc_subset_Icc_right (Nat.floor_mono (by linarith))
  have hpsi6 : ∑ n ∈ Icc 1 ⌊x / 6⌋₊, Λ n =
      ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (if 6 ≤ x / (n : ℝ) then (1 : ℝ) else 0) := by
    calc
      ∑ n ∈ Icc 1 ⌊x / 6⌋₊, Λ n
          = ∑ n ∈ Icc 1 ⌊x⌋₊, if n ∈ Icc 1 ⌊x / 6⌋₊ then Λ n else 0 := by
            rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
      _ = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (if 6 ≤ x / (n : ℝ) then (1 : ℝ) else 0) := by
            refine sum_congr rfl fun n hn => ?_
            rw [mem_Icc] at hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
            have hiff : n ∈ Icc 1 ⌊x / 6⌋₊ ↔ 6 ≤ x / (n : ℝ) := by
              rw [mem_Icc, and_iff_right hn.1, Nat.le_floor_iff (by linarith),
                le_div_iff₀ hn_pos, le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
              constructor <;> intro h <;> linarith
            simp only [hiff]
            split_ifs <;> ring
  rw [hpsi6, ← sum_sub_distrib]
  refine sum_le_sum fun n hn => ?_
  rw [mem_Icc] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
  have hle_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hn.2
  have h1 : 1 ≤ x / (n : ℝ) := (one_le_div hn_pos).mpr hle_x
  have hstep := (chebStep_bounds (div_nonneg hx hn_pos.le)).1
  rw [ite_eq_left h1] at hstep
  have hstep_real : (1 : ℝ) - (if 6 ≤ x / (n : ℝ) then (1 : ℝ) else 0) ≤
      (chebStep (x / (n : ℝ)) : ℝ) := by
    by_cases h6 : 6 ≤ x / (n : ℝ)
    · rw [ite_eq_left h6] at hstep ⊢; exact_mod_cast hstep
    · rw [ite_eq_right h6] at hstep ⊢; exact_mod_cast hstep
  calc
    Λ n - Λ n * (if 6 ≤ x / (n : ℝ) then (1 : ℝ) else 0)
        = Λ n * (1 - if 6 ≤ x / (n : ℝ) then (1 : ℝ) else 0) := by ring
    _ ≤ Λ n * (chebStep (x / (n : ℝ)) : ℝ) :=
        mul_le_mul_of_nonneg_left hstep_real vonMangoldt_nonneg

/-! ### Elementary bounds on `chebT` and `chebU` -/

private theorem log_factorial_bounds : ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ∧
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    obtain ⟨ih_lo, ih_hi⟩ := log_factorial_bounds (n + 1) (by omega)
    have hsplit : ∑ k ∈ Icc 1 (n + 2), Real.log (k : ℝ) =
        (∑ k ∈ Icc 1 (n + 1), Real.log (k : ℝ)) + Real.log ((n + 2 : ℕ) : ℝ) := by
      rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    rw [hsplit]
    set a : ℝ := ((n + 1 : ℕ) : ℝ)
    set b : ℝ := ((n + 2 : ℕ) : ℝ)
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have hcast : b = a + 1 := by simp only [a, b]; push_cast; ring
    constructor
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
      have hrhs : a * (b / a - 1) = 1 := by field_simp; linarith
      rw [hrhs, mul_sub] at hmul
      have hb_log : b * Real.log b = a * Real.log b + Real.log b := by rw [hcast]; ring
      linarith
    · have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hb_pos.le
      have hrhs : b * (a / b - 1) = -1 := by field_simp; linarith
      rw [hrhs, mul_sub] at hmul
      have hb_log : b * Real.log a = a * Real.log a + Real.log a := by rw [hcast]; ring
      linarith

private theorem chebT_bounds {t : ℝ} (ht : 1 ≤ t) :
    t * Real.log t - t - Real.log t + 1 ≤ chebT t ∧
      chebT t ≤ t * Real.log t - t + Real.log t + 1 := by
  unfold chebT
  set n := ⌊t⌋₊
  have hn1 : 1 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast ht)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have ht_pos : 0 < t := by linarith
  have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hlog_t_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlog_le : Real.log (n : ℝ) ≤ Real.log t := Real.log_le_log hn_pos hn_le
  obtain ⟨hfac_lo, hfac_hi⟩ := log_factorial_bounds n hn1
  have hdiff_lo : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ t * Real.log t - t := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos ht_pos)
    rw [Real.log_div hn_pos.ne' ht_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
    have hrhs : t * ((n : ℝ) / t - 1) = (n : ℝ) - t := by field_simp
    rw [hrhs, mul_sub] at hmul
    have hnonneg : 0 ≤ (t - (n : ℝ)) * Real.log (n : ℝ) :=
      mul_nonneg (by linarith) hlog_n_nonneg
    linarith
  have hdiff_hi : t * Real.log t - t ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log t := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht_pos hn_pos)
    rw [Real.log_div ht_pos.ne' hn_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
    have hrhs : (n : ℝ) * (t / (n : ℝ) - 1) = t - (n : ℝ) := by field_simp
    rw [hrhs, mul_sub] at hmul
    have hle1 : (t - (n : ℝ)) * Real.log t ≤ 1 * Real.log t :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_t_nonneg
    linarith
  constructor <;> linarith

private theorem chebU_bounds {x : ℝ} (hx : 30 ≤ x) :
    chebyshevConst * x - 5 * Real.log (x + 1) - 1 ≤ chebU x ∧
      chebU x ≤ chebyshevConst * x + 5 * Real.log x - 7 := by
  have hx_pos : 0 < x := by linarith
  have ⟨h1l, h1u⟩ := chebT_bounds (t := x) (by linarith)
  have ⟨h2l, h2u⟩ := chebT_bounds (t := x / 2) (by linarith)
  have ⟨h3l, h3u⟩ := chebT_bounds (t := x / 3) (by linarith)
  have ⟨h5l, h5u⟩ := chebT_bounds (t := x / 5) (by linarith)
  have ⟨h30l, h30u⟩ := chebT_bounds (t := x / 30) (by linarith)
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 :=
    Real.log_div hx_pos.ne' (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 :=
    Real.log_div hx_pos.ne' (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 :=
    Real.log_div hx_pos.ne' (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - Real.log 30 :=
    Real.log_div hx_pos.ne' (by norm_num)
  rw [hl2] at h2l h2u
  rw [hl3] at h3l h3u
  rw [hl5] at h5l h5u
  rw [hl30] at h30l h30u
  have hlog30 : Real.log 2 + Real.log 3 + Real.log 5 = Real.log 30 := log_thirty_eq.symm
  have hlog30_gt : (34 / 10 : ℝ) < Real.log 30 := log_thirty_gt
  have hlog_mono : Real.log x ≤ Real.log (x + 1) := Real.log_le_log hx_pos (by linarith)
  unfold chebU chebyshevConst
  constructor <;> linarith

/-! ### Main explicit bounds on `ψ` -/

/-- Explicit lower bound on Chebyshev's `ψ(x)` for `x ≥ 30`. -/
theorem chebyshev_psi_ge {x : ℝ} (hx : 30 ≤ x) :
    chebyshevConst * x - 5 * Real.log (x + 1) - 1 ≤ Chebyshev.psi x :=
  (chebU_bounds hx).1.trans (chebU_le_psi (by linarith))

private theorem psi_le_log_two_pow_of_lcmUpto_dvd {n M k : ℕ}
    (hdiv : Nat.lcmUpto n ∣ M) (hM : 0 < M) (hle : M ≤ 2 ^ k) :
    Chebyshev.psi (n : ℝ) ≤ (k : ℝ) * Real.log 2 := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  have h1 : Nat.lcmUpto n ≤ 2 ^ k := (Nat.le_of_dvd hM hdiv).trans hle
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos n
  calc
    Real.log (Nat.lcmUpto n : ℝ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast h1)
    _ = Real.log ((2 : ℝ) ^ k) := by push_cast; rfl
    _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k

private theorem psi_le_log_two_pow_of_lt {x : ℝ} (hx : 0 ≤ x) {n M k : ℕ}
    (hlt : x < ((n + 1 : ℕ) : ℝ))
    (hdvd : ∀ j ∈ Icc 1 n, j ∣ M) (hM : 0 < M) (hle : M ≤ 2 ^ k) :
    Chebyshev.psi x ≤ (k : ℝ) * Real.log 2 := by
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  have hfl : ⌊x⌋₊ ≤ n := Nat.le_of_lt_succ ((Nat.floor_lt hx).mpr hlt)
  have hmono : Chebyshev.psi (⌊x⌋₊ : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
    Chebyshev.psi_mono (by exact_mod_cast hfl)
  exact hmono.trans (psi_le_log_two_pow_of_lcmUpto_dvd (Finset.lcm_dvd hdvd) hM hle)

private theorem chebyshev_psi_le_lt_30 {x : ℝ} (hx : 0 ≤ x) (h30 : x < 30) :
    Chebyshev.psi x ≤
      (6 / 5 : ℝ) * chebyshevConst * x + (5 / 2 : ℝ) * (Real.log (x + 1)) ^ 2 := by
  have hc := chebyshevConst_ge
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  by_cases h2 : x < 2
  · rw [Chebyshev.psi_eq_zero_of_lt_two h2]
    nlinarith [sq_nonneg (Real.log (x + 1))]
  · push Not at h2
    by_cases h4 : x < 4
    · have hpsi : Chebyshev.psi x ≤ 3 * Real.log 2 :=
        psi_le_log_two_pow_of_lt hx (n := 3) (M := 6) (k := 3) (by push_cast; linarith)
          (fun j hj => by rw [mem_Icc] at hj; rcases hj with ⟨hj1, hj2⟩; interval_cases j <;> norm_num)
          (by norm_num) (by norm_num)
      nlinarith [sq_nonneg (Real.log (x + 1))]
    · push Not at h4
      by_cases h8 : x < 8
      · have hpsi : Chebyshev.psi x ≤ 9 * Real.log 2 :=
          psi_le_log_two_pow_of_lt hx (n := 7) (M := 420) (k := 9) (by push_cast; linarith)
            (fun j hj => by rw [mem_Icc] at hj; rcases hj with ⟨hj1, hj2⟩; interval_cases j <;> norm_num)
            (by norm_num) (by norm_num)
        have hlg : 2 * Real.log 2 ≤ Real.log (x + 1) := by
          calc
            2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := (Real.log_pow 2 2).symm
            _ ≤ Real.log (x + 1) := Real.log_le_log (by norm_num) (by linarith)
        nlinarith [sq_nonneg (Real.log (x + 1) - 2 * Real.log 2)]
      · push Not at h8
        by_cases h16 : x < 16
        · have hpsi : Chebyshev.psi x ≤ 19 * Real.log 2 :=
            psi_le_log_two_pow_of_lt hx (n := 15) (M := 360360) (k := 19) (by push_cast; linarith)
              (fun j hj => by rw [mem_Icc] at hj; rcases hj with ⟨hj1, hj2⟩; interval_cases j <;> norm_num)
              (by norm_num) (by norm_num)
          have hlg : 3 * Real.log 2 ≤ Real.log (x + 1) := by
            calc
              3 * Real.log 2 = Real.log ((2 : ℝ) ^ 3) := (Real.log_pow 2 3).symm
              _ ≤ Real.log (x + 1) := Real.log_le_log (by norm_num) (by linarith)
          nlinarith [sq_nonneg (Real.log (x + 1) - 3 * Real.log 2)]
        · push Not at h16
          have hpsi : Chebyshev.psi x ≤ 42 * Real.log 2 :=
            psi_le_log_two_pow_of_lt hx (n := 29) (M := 2329089562800) (k := 42)
              (by push_cast; linarith)
              (fun j hj => by rw [mem_Icc] at hj; rcases hj with ⟨hj1, hj2⟩; interval_cases j <;> norm_num)
              (by norm_num) (by norm_num)
          have hlg : 4 * Real.log 2 ≤ Real.log (x + 1) := by
            calc
              4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := (Real.log_pow 2 4).symm
              _ ≤ Real.log (x + 1) := Real.log_le_log (by norm_num) (by linarith)
          nlinarith [sq_nonneg (Real.log (x + 1) - 4 * Real.log 2)]

/-- Explicit upper bound on Chebyshev's `ψ(x)` for all `x ≥ 0`. -/
theorem chebyshev_psi_le {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤
      (6 / 5 : ℝ) * chebyshevConst * x + (5 / 2 : ℝ) * (Real.log (x + 1)) ^ 2 := by
  suffices h : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → ⌊y⌋₊ = n →
      Chebyshev.psi y ≤
        (6 / 5 : ℝ) * chebyshevConst * y + (5 / 2 : ℝ) * (Real.log (y + 1)) ^ 2 by
    exact h ⌊x⌋₊ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hny
    by_cases h30 : y < 30
    · exact chebyshev_psi_le_lt_30 hy h30
    · push Not at h30
      have hlt : ⌊y / 6⌋₊ < n := by
        rw [← hny]
        exact (Nat.floor_lt (by linarith)).mpr (by
          have := Nat.lt_floor_add_one y
          linarith)
      have hih := ih ⌊y / 6⌋₊ hlt (y / 6) (by linarith) rfl
      have hstep := psi_sub_psi_div_six_le_chebU hy
      have hU := (chebU_bounds h30).2
      have hdiff_log : (16 / 10 : ℝ) < Real.log (y + 1) - Real.log (y / 6 + 1) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have hratio : (5 : ℝ) ≤ (y + 1) / (y / 6 + 1) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        exact lt_of_lt_of_le log_five_gt (Real.log_le_log (by norm_num) hratio)
      have hsum_log : 2 * Real.log (y + 1) - Real.log 6 ≤ Real.log (y + 1) + Real.log (y / 6 + 1) := by
        have hle : Real.log (y + 1) - Real.log 6 ≤ Real.log (y / 6 + 1) := by
          rw [← Real.log_div (by linarith) (by norm_num)]
          exact Real.log_le_log (by linarith) (by linarith)
        linarith
      have hlog_ge : (34 / 10 : ℝ) < Real.log (y + 1) :=
        lt_of_lt_of_le log_thirty_gt (Real.log_le_log (by norm_num) (by linarith))
      have hlog6 : Real.log 6 < (18 / 10 : ℝ) := log_six_lt
      have hlog_y : Real.log y ≤ Real.log (y + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hsq : 5 * Real.log y - 7 ≤
          (5 / 2 : ℝ) * ((Real.log (y + 1)) ^ 2 - (Real.log (y / 6 + 1)) ^ 2) := by
        have hfact : (Real.log (y + 1)) ^ 2 - (Real.log (y / 6 + 1)) ^ 2 =
            (Real.log (y + 1) - Real.log (y / 6 + 1)) *
              (Real.log (y + 1) + Real.log (y / 6 + 1)) := by ring
        rw [hfact]
        have hsum_nonneg : 0 ≤ Real.log (y + 1) + Real.log (y / 6 + 1) := by
          have := Real.log_nonneg (show 1 ≤ y / 6 + 1 by linarith)
          linarith
        have h1 : (16 / 10 : ℝ) * (2 * Real.log (y + 1) - Real.log 6) ≤
            (Real.log (y + 1) - Real.log (y / 6 + 1)) *
              (Real.log (y + 1) + Real.log (y / 6 + 1)) := by
          calc
            (16 / 10 : ℝ) * (2 * Real.log (y + 1) - Real.log 6)
                ≤ (16 / 10 : ℝ) * (Real.log (y + 1) + Real.log (y / 6 + 1)) := by linarith
            _ ≤ (Real.log (y + 1) - Real.log (y / 6 + 1)) *
                  (Real.log (y + 1) + Real.log (y / 6 + 1)) :=
                mul_le_mul_of_nonneg_right hdiff_log.le hsum_nonneg
        linarith
      linarith

/-! ### Effective error bounds on `θ` -/

private theorem log_15501_le : Real.log 15501 ≤ 14 * Real.log 2 := by
  calc
    Real.log 15501 ≤ Real.log ((2 : ℝ) ^ 14) :=
      Real.log_le_log (by norm_num) (by norm_num)
    _ = 14 * Real.log 2 := Real.log_pow 2 14

private theorem log_15500_le : Real.log 15500 ≤ 14 * Real.log 2 := by
  calc
    Real.log 15500 ≤ Real.log 15501 := Real.log_le_log (by norm_num) (by norm_num)
    _ ≤ 14 * Real.log 2 := log_15501_le

private theorem log_15500_ge : 13 * Real.log 2 ≤ Real.log 15500 := by
  calc
    13 * Real.log 2 = Real.log ((2 : ℝ) ^ 13) := (Real.log_pow 2 13).symm
    _ ≤ Real.log 15500 := Real.log_le_log (by norm_num) (by norm_num)

private theorem hasDerivAt_log_add_one {q : ℝ} (hq : q + 1 ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (t + 1)) (1 / (q + 1)) q := by
  have h1 := (Real.hasDerivAt_log hq).comp q ((hasDerivAt_id q).add_const (1 : ℝ))
  simpa [Function.comp_def, one_div] using h1

private theorem antitoneOn_log_div : AntitoneOn (fun u : ℝ => Real.log u / u) (Set.Ici 15501) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 15501)
  · refine (Real.continuousOn_log.mono ?_).div continuousOn_id ?_
    · intro u hu; exact ne_of_gt (lt_of_lt_of_le (by norm_num) hu)
    · intro u hu; exact ne_of_gt (lt_of_lt_of_le (by norm_num) hu)
  · intro u hu
    have hu' : 15501 < u := by simpa [interior_Ici] using hu
    have hu0 : u ≠ 0 := by linarith
    exact ((Real.hasDerivAt_log hu0).div (hasDerivAt_id u) hu0).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : 15501 < u := by simpa [interior_Ici] using hu
    have hu0 : u ≠ 0 := by linarith
    have hdu : HasDerivAt (fun t : ℝ => Real.log t / t) ((1 - Real.log u) / u ^ 2) u := by
      have h : HasDerivAt (fun t : ℝ => Real.log t / t)
          ((u⁻¹ * u - Real.log u * 1) / u ^ 2) u :=
        (Real.hasDerivAt_log hu0).div (hasDerivAt_id u) hu0
      convert h using 1
      field_simp [hu0]
    rw [hdu.deriv]
    have hlog1 : 1 ≤ Real.log u := by
      calc
        (1 : ℝ) ≤ 13 * Real.log 2 := by linarith [Real.log_two_gt_d9]
        _ ≤ Real.log 15500 := log_15500_ge
        _ ≤ Real.log u := Real.log_le_log (by norm_num) (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u)

private theorem upper_error_le {Q : ℝ} (hQ : 15500 ≤ Q) :
    (5 / 2 : ℝ) * (Real.log (Q + 1)) ^ 2 ≤ (16 / 1000 : ℝ) * Q := by
  let g : ℝ → ℝ := fun q => (16 / 1000 : ℝ) * q - (5 / 2 : ℝ) * (Real.log (q + 1)) ^ 2
  have hg_mono : MonotoneOn g (Set.Ici 15500) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 15500)
    · refine ContinuousOn.sub (continuous_const.mul continuous_id).continuousOn ?_
      refine continuous_const.continuousOn.mul (ContinuousOn.pow ?_ 2)
      refine Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn ?_
      intro q hq; have : 15500 ≤ q := hq; exact ne_of_gt (by linarith : (0 : ℝ) < q + 1)
    · intro q hq
      have hq' : 15500 < q := by simpa [interior_Ici] using hq
      have hd1 : HasDerivAt (fun t : ℝ => (16 / 1000 : ℝ) * t) (16 / 1000 : ℝ) q := by
        simpa using (hasDerivAt_id q).const_mul (16 / 1000 : ℝ)
      have hd2 := ((hasDerivAt_log_add_one (by linarith)).pow 2).const_mul (5 / 2 : ℝ)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro q hq
      have hq' : 15500 < q := by simpa [interior_Ici] using hq
      have hd1 : HasDerivAt (fun t : ℝ => (16 / 1000 : ℝ) * t) (16 / 1000 : ℝ) q := by
        simpa using (hasDerivAt_id q).const_mul (16 / 1000 : ℝ)
      have hd2 := ((hasDerivAt_log_add_one (by linarith)).pow 2).const_mul (5 / 2 : ℝ)
      have hd : HasDerivAt g ((16 / 1000 : ℝ) - 5 * (Real.log (q + 1) / (q + 1))) q := by
        convert hd1.sub hd2 using 1
        ring
      rw [hd.deriv]
      have hlog_div : Real.log (q + 1) / (q + 1) ≤ Real.log 15501 / 15501 :=
        antitoneOn_log_div (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
      have hbd : Real.log 15501 / 15501 ≤ (14 * 0.6932 : ℝ) / 15501 :=
        div_le_div_of_nonneg_right (by linarith [log_15501_le, Real.log_two_lt_d9]) (by norm_num)
      linarith
  have hg0 : 0 ≤ g 15500 := by
    dsimp only [g]
    have hlog_nonneg : 0 ≤ Real.log (15500 + 1 : ℝ) := Real.log_nonneg (by norm_num)
    have hlog_ub : Real.log (15500 + 1 : ℝ) ≤ (14 * 0.6932 : ℝ) := by
      have : (15500 + 1 : ℝ) = 15501 := by norm_num
      rw [this]
      linarith [log_15501_le, Real.log_two_lt_d9]
    have hsq : (Real.log (15500 + 1 : ℝ)) ^ 2 ≤ (14 * 0.6932 : ℝ) ^ 2 := pow_le_pow_left₀ hlog_nonneg hlog_ub 2
    norm_num at hsq ⊢
    linarith
  have := hg0.trans (hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hQ) hQ)
  dsimp only [g] at this
  linarith

private theorem antitoneOn_log_add_one_div :
    AntitoneOn (fun q : ℝ => (5 * Real.log (q + 1) + 1) / q) (Set.Ici 15500) := by
  let h : ℝ → ℝ := fun q => (5 * Real.log (q + 1) + 1) / q
  apply antitoneOn_of_deriv_nonpos (convex_Ici 15500)
  · refine ((continuous_const.continuousOn.mul
        (Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
          (fun q hq => by have : 15500 ≤ q := hq; exact ne_of_gt (by linarith : (0 : ℝ) < q + 1)))).add
      continuousOn_const).div continuousOn_id
        (fun q hq => by have : 15500 ≤ q := hq; exact ne_of_gt (by linarith : (0 : ℝ) < q))
  · intro q hq
    have hq' : 15500 < q := by simpa [interior_Ici] using hq
    have hq0 : q ≠ 0 := by linarith
    have hnum : HasDerivAt (fun t : ℝ => 5 * Real.log (t + 1) + 1) (5 / (q + 1)) q := by
      convert ((hasDerivAt_log_add_one (by linarith)).const_mul 5).add_const 1 using 1
      ring
    exact (hnum.div (hasDerivAt_id q) hq0).differentiableAt.differentiableWithinAt
  · intro q hq
    have hq' : 15500 < q := by simpa [interior_Ici] using hq
    have hnum : HasDerivAt (fun t : ℝ => 5 * Real.log (t + 1) + 1) (5 / (q + 1)) q := by
      convert ((hasDerivAt_log_add_one (by linarith)).const_mul 5).add_const 1 using 1
      ring
    have hd : HasDerivAt h
        (((5 / (q + 1)) * q - (5 * Real.log (q + 1) + 1) * 1) / q ^ 2) q :=
      hnum.div (hasDerivAt_id q) (by linarith)
    rw [hd.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg q)
    have hfrac : (5 / (q + 1)) * q ≤ 5 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
    have hlog1 : 1 ≤ Real.log (q + 1) := by
      calc
        (1 : ℝ) ≤ 13 * Real.log 2 := by linarith [Real.log_two_gt_d9]
        _ ≤ Real.log 15500 := log_15500_ge
        _ ≤ Real.log (q + 1) := Real.log_le_log (by norm_num) (by linarith)
    linarith

private theorem antitoneOn_log2_sub_five_mul_rpow :
    AntitoneOn (fun q : ℝ => (Real.log q / Real.log 2 - 5) * q ^ (-(5 / 6 : ℝ))) (Set.Ici 15500) := by
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply antitoneOn_of_deriv_nonpos (convex_Ici 15500)
  · refine ((Real.continuousOn_log.mono
        (fun q hq => by have : 15500 ≤ q := hq; exact ne_of_gt (by linarith : (0 : ℝ) < q))).div_const _
      |>.sub continuousOn_const).mul ?_
    exact continuousOn_id.rpow_const
      (fun q hq => Or.inl (by have : 15500 ≤ q := hq; exact ne_of_gt (by linarith : (0 : ℝ) < q)))
  · intro q hq
    have hq' : 15500 < q := by simpa [interior_Ici] using hq
    have h1 : HasDerivAt (fun t : ℝ => Real.log t / Real.log 2 - 5) (q⁻¹ / Real.log 2) q :=
      ((Real.hasDerivAt_log (by linarith)).div_const (Real.log 2)).sub_const 5
    have h2 : HasDerivAt (fun t : ℝ => t ^ (-(5 / 6 : ℝ)))
        (-(5 / 6 : ℝ) * q ^ (-(5 / 6 : ℝ) - 1)) q :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith))
    exact (h1.mul h2).differentiableAt.differentiableWithinAt
  · intro q hq
    have hq' : 15500 < q := by simpa [interior_Ici] using hq
    have hq_pos : 0 < q := by linarith
    have h1 : HasDerivAt (fun t : ℝ => Real.log t / Real.log 2 - 5) (q⁻¹ / Real.log 2) q :=
      ((Real.hasDerivAt_log hq_pos.ne').div_const (Real.log 2)).sub_const 5
    have h2 : HasDerivAt (fun t : ℝ => t ^ (-(5 / 6 : ℝ)))
        (-(5 / 6 : ℝ) * q ^ (-(5 / 6 : ℝ) - 1)) q :=
      Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
    have hprod : HasDerivAt (fun q : ℝ => (Real.log q / Real.log 2 - 5) * q ^ (-(5 / 6 : ℝ))) _ q := h1.mul h2
    rw [hprod.deriv]
    have hpow : q ^ (-(5 / 6 : ℝ)) = q * q ^ (-(5 / 6 : ℝ) - 1) := by
      conv_rhs => rw [← Real.rpow_one_add' hq_pos.le (by norm_num : (1 : ℝ) + (-(5 / 6 : ℝ) - 1) ≠ 0)]
      norm_num
    have hrew : q⁻¹ / Real.log 2 * q ^ (-(5 / 6 : ℝ)) +
        (Real.log q / Real.log 2 - 5) * (-(5 / 6 : ℝ) * q ^ (-(5 / 6 : ℝ) - 1)) =
        (1 / Real.log 2 - (5 / 6 : ℝ) * (Real.log q / Real.log 2 - 5)) *
          q ^ (-(5 / 6 : ℝ) - 1) := by
      rw [hpow]
      field_simp
      ring
    rw [hrew]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_nonneg hq_pos.le _)
    have hlog2_ge : (13 : ℝ) ≤ Real.log q / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      exact log_15500_ge.trans (Real.log_le_log (by norm_num) (by linarith))
    have hinv : 1 / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ hlog2_pos]
      linarith [Real.log_two_gt_d9]
    linarith

private theorem rpow_neg_le_inv_nat {Q : ℝ} (hQ : 0 < Q) {a b m : ℕ}
    (hb : 0 < b) (hm : 0 < m) (hpow : (m : ℝ) ^ b ≤ Q ^ a) :
    Q ^ (-((a : ℝ) / (b : ℝ))) ≤ (1 : ℝ) / (m : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : (m : ℝ) ≤ Q ^ ((a : ℝ) / (b : ℝ)) := by
    have := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
    rw [← Real.rpow_natCast (m : ℝ) b, ← Real.rpow_natCast Q a,
      ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hQ.le] at this
    have hb_mul : (b : ℝ) * (1 / (b : ℝ)) = 1 := by field_simp
    have ha_mul : (a : ℝ) * (1 / (b : ℝ)) = (a : ℝ) / (b : ℝ) := by ring
    rw [hb_mul, Real.rpow_one, ha_mul] at this
    exact this
  rw [Real.rpow_neg hQ.le, ← one_div]
  exact one_div_le_one_div_of_le hm_pos h1

private theorem lower_error_le {Q : ℝ} (hQ : 15500 ≤ Q) :
    (5 * Real.log (Q + 1) + 1) + (Chebyshev.psi Q - Chebyshev.theta Q) ≤
      (25 / 1000 : ℝ) * Q := by
  have hQ_pos : 0 < Q := by linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hK_ge : 13 ≤ ⌊Real.log Q / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)]
    rw [le_div_iff₀ hlog2_pos]
    exact log_15500_ge.trans (Real.log_le_log (by norm_num) hQ)
  have htail : Chebyshev.psi Q - Chebyshev.theta Q ≤
      Real.log 4 * (Q ^ ((1 : ℝ) / 2) + Q ^ ((1 : ℝ) / 3) + Q ^ ((1 : ℝ) / 4) +
        Q ^ ((1 : ℝ) / 5) + (Real.log Q / Real.log 2 - 5) * Q ^ ((1 : ℝ) / 6)) := by
    have hsum := Chebyshev.psi_eq_theta_add_sum_theta (x := Q) (by linarith)
    set K := ⌊Real.log Q / Real.log 2⌋₊
    rw [show Chebyshev.psi Q - Chebyshev.theta Q =
        ∑ k ∈ Icc 2 K, Chebyshev.theta (Q ^ ((1 : ℝ) / (k : ℝ))) by linarith]
    calc
      ∑ k ∈ Icc 2 K, Chebyshev.theta (Q ^ ((1 : ℝ) / (k : ℝ)))
          ≤ ∑ k ∈ Icc 2 K, Real.log 4 * Q ^ ((1 : ℝ) / (k : ℝ)) :=
            sum_le_sum fun k _ => Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hQ_pos.le _)
      _ = Real.log 4 * ∑ k ∈ Icc 2 K, Q ^ ((1 : ℝ) / (k : ℝ)) := by rw [mul_sum]
      _ ≤ Real.log 4 * (Q ^ ((1 : ℝ) / 2) + Q ^ ((1 : ℝ) / 3) + Q ^ ((1 : ℝ) / 4) +
            Q ^ ((1 : ℝ) / 5) + (Real.log Q / Real.log 2 - 5) * Q ^ ((1 : ℝ) / 6)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
            have hpart : Icc 2 K = ({2, 3, 4, 5} : Finset ℕ) ∪ Icc 6 K := by
              ext k; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
            have hdisj : Disjoint ({2, 3, 4, 5} : Finset ℕ) (Icc 6 K) := by
              simp only [disjoint_left, mem_insert, mem_singleton, mem_Icc]; omega
            rw [hpart, sum_union hdisj]
            have hhead : ∑ k ∈ ({2, 3, 4, 5} : Finset ℕ), Q ^ ((1 : ℝ) / (k : ℝ)) =
                Q ^ ((1 : ℝ) / 2) + Q ^ ((1 : ℝ) / 3) + Q ^ ((1 : ℝ) / 4) +
                  Q ^ ((1 : ℝ) / 5) := by
              simp [add_assoc]
            rw [hhead]
            refine add_le_add_right ?_ _
            calc
              ∑ k ∈ Icc 6 K, Q ^ ((1 : ℝ) / (k : ℝ))
                  ≤ ∑ _k ∈ Icc 6 K, Q ^ ((1 : ℝ) / 6) := by
                    refine sum_le_sum fun k hk => ?_
                    rw [mem_Icc] at hk
                    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
                    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk.1)
              _ = ((Icc 6 K).card : ℝ) * Q ^ ((1 : ℝ) / 6) := by
                    rw [sum_const, nsmul_eq_mul]
              _ ≤ (Real.log Q / Real.log 2 - 5) * Q ^ ((1 : ℝ) / 6) := by
                    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hQ_pos.le _)
                    rw [Nat.card_Icc]
                    have hsub : K + 1 - 6 = K - 5 := by omega
                    rw [hsub, Nat.cast_sub (by omega : 5 ≤ K)]
                    have hfl : (K : ℝ) ≤ Real.log Q / Real.log 2 :=
                      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
                    linarith
  let f : ℝ → ℝ := fun q =>
    (5 * Real.log (q + 1) + 1) / q +
    Real.log 4 * (q ^ (-(1 / 2 : ℝ)) + q ^ (-(2 / 3 : ℝ)) + q ^ (-(3 / 4 : ℝ)) +
      q ^ (-(4 / 5 : ℝ)) + (Real.log q / Real.log 2 - 5) * q ^ (-(5 / 6 : ℝ)))
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hdiv_rpow : ∀ (e : ℝ), Q ^ e / Q = Q ^ (e - 1) := by
    intro e
    rw [div_eq_mul_inv, ← Real.rpow_neg_one Q, ← Real.rpow_add hQ_pos]
    congr 1
  have hf_eq : ((5 * Real.log (Q + 1) + 1) +
      Real.log 4 * (Q ^ ((1 : ℝ) / 2) + Q ^ ((1 : ℝ) / 3) + Q ^ ((1 : ℝ) / 4) +
        Q ^ ((1 : ℝ) / 5) + (Real.log Q / Real.log 2 - 5) * Q ^ ((1 : ℝ) / 6))) / Q = f Q := by
    have h2 : Q ^ ((1 : ℝ) / 2) / Q = Q ^ (-(1 / 2 : ℝ)) := by rw [hdiv_rpow]; congr 1; norm_num
    have h3 : Q ^ ((1 : ℝ) / 3) / Q = Q ^ (-(2 / 3 : ℝ)) := by rw [hdiv_rpow]; congr 1; norm_num
    have h4 : Q ^ ((1 : ℝ) / 4) / Q = Q ^ (-(3 / 4 : ℝ)) := by rw [hdiv_rpow]; congr 1; norm_num
    have h5 : Q ^ ((1 : ℝ) / 5) / Q = Q ^ (-(4 / 5 : ℝ)) := by rw [hdiv_rpow]; congr 1; norm_num
    have h6 : Q ^ ((1 : ℝ) / 6) / Q = Q ^ (-(5 / 6 : ℝ)) := by rw [hdiv_rpow]; congr 1; norm_num
    dsimp only [f]
    have hdistrib : ∀ u v w y z c : ℝ,
        (u + v + w + y + c * z) / Q = u / Q + v / Q + w / Q + y / Q + c * (z / Q) := by
      intro u v w y z c; ring
    rw [add_div, mul_div_assoc, hdistrib, h2, h3, h4, h5, h6]
  have hf_anti : f Q ≤ f 15500 := by
    have ha1 := antitoneOn_log_add_one_div (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hQ) hQ
    have ha2 : Q ^ (-(1 / 2 : ℝ)) ≤ (15500 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hQ (by norm_num)
    have ha3 : Q ^ (-(2 / 3 : ℝ)) ≤ (15500 : ℝ) ^ (-(2 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hQ (by norm_num)
    have ha4 : Q ^ (-(3 / 4 : ℝ)) ≤ (15500 : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hQ (by norm_num)
    have ha5 : Q ^ (-(4 / 5 : ℝ)) ≤ (15500 : ℝ) ^ (-(4 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hQ (by norm_num)
    have ha6 := antitoneOn_log2_sub_five_mul_rpow (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hQ) hQ
    dsimp only [f]
    nlinarith
  have hf_15500 : f 15500 ≤ (25 / 1000 : ℝ) := by
    dsimp only [f]
    have hlog4_ub : Real.log 4 ≤ (13864 / 10000 : ℝ) := by
      rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
    have hlog15501 : Real.log 15501 ≤ (14 * 6932 / 10000 : ℝ) := by
      linarith [log_15501_le, Real.log_two_lt_d9]
    have hlog2_ratio : Real.log 15500 / Real.log 2 - 5 ≤ 9 := by
      have : Real.log 15500 / Real.log 2 ≤ 14 := by
        rw [div_le_iff₀ hlog2_pos]; exact log_15500_le
      linarith
    have hr2 : (15500 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 124 := by
      simpa using rpow_neg_le_inv_nat (Q := 15500) (by norm_num) (a := 1) (b := 2) (m := 124)
        (by norm_num) (by norm_num) (by norm_num)
    have hr3 : (15500 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 / 621 := by
      simpa using rpow_neg_le_inv_nat (Q := 15500) (by norm_num) (a := 2) (b := 3) (m := 621)
        (by norm_num) (by norm_num) (by norm_num)
    have hr4 : (15500 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 1388 := by
      simpa using rpow_neg_le_inv_nat (Q := 15500) (by norm_num) (a := 3) (b := 4) (m := 1388)
        (by norm_num) (by norm_num) (by norm_num)
    have hr5 : (15500 : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 1 / 2248 := by
      simpa using rpow_neg_le_inv_nat (Q := 15500) (by norm_num) (a := 4) (b := 5) (m := 2248)
        (by norm_num) (by norm_num) (by norm_num)
    have hr6 : (15500 : ℝ) ^ (-(5 / 6 : ℝ)) ≤ 1 / 3100 := by
      simpa using rpow_neg_le_inv_nat (Q := 15500) (by norm_num) (a := 5) (b := 6) (m := 3100)
        (by norm_num) (by norm_num) (by norm_num)
    have hr6_nonneg : 0 ≤ (15500 : ℝ) ^ (-(5 / 6 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hterm6 : (Real.log 15500 / Real.log 2 - 5) * (15500 : ℝ) ^ (-(5 / 6 : ℝ)) ≤
        9 * (1 / 3100 : ℝ) := by
      calc
        (Real.log 15500 / Real.log 2 - 5) * (15500 : ℝ) ^ (-(5 / 6 : ℝ))
            ≤ 9 * (15500 : ℝ) ^ (-(5 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_right hlog2_ratio hr6_nonneg
        _ ≤ 9 * (1 / 3100 : ℝ) := by linarith
    have hsum_ub :
        (15500 : ℝ) ^ (-(1 / 2 : ℝ)) + (15500 : ℝ) ^ (-(2 / 3 : ℝ)) +
          (15500 : ℝ) ^ (-(3 / 4 : ℝ)) + (15500 : ℝ) ^ (-(4 / 5 : ℝ)) +
          (Real.log 15500 / Real.log 2 - 5) * (15500 : ℝ) ^ (-(5 / 6 : ℝ)) ≤
        1 / 124 + 1 / 621 + 1 / 1388 + 1 / 2248 + 9 * (1 / 3100) := by linarith
    have hprod_ub :
        Real.log 4 * ((15500 : ℝ) ^ (-(1 / 2 : ℝ)) + (15500 : ℝ) ^ (-(2 / 3 : ℝ)) +
          (15500 : ℝ) ^ (-(3 / 4 : ℝ)) + (15500 : ℝ) ^ (-(4 / 5 : ℝ)) +
          (Real.log 15500 / Real.log 2 - 5) * (15500 : ℝ) ^ (-(5 / 6 : ℝ))) ≤
        (13864 / 10000 : ℝ) * (1 / 124 + 1 / 621 + 1 / 1388 + 1 / 2248 + 9 * (1 / 3100)) := by
      calc
        Real.log 4 * _ ≤ Real.log 4 * (1 / 124 + 1 / 621 + 1 / 1388 + 1 / 2248 + 9 * (1 / 3100)) :=
          mul_le_mul_of_nonneg_left hsum_ub hlog4_nonneg
        _ ≤ (13864 / 10000 : ℝ) * (1 / 124 + 1 / 621 + 1 / 1388 + 1 / 2248 + 9 * (1 / 3100)) :=
          mul_le_mul_of_nonneg_right hlog4_ub (by norm_num)
    have hfirst_ub : (5 * Real.log (15500 + 1 : ℝ) + 1) / 15500 ≤
        (5 * (14 * 6932 / 10000 : ℝ) + 1) / 15500 := by
      have : (15500 + 1 : ℝ) = 15501 := by norm_num
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    norm_num at hfirst_ub hprod_ub ⊢
    linarith
  have hcomb : ((5 * Real.log (Q + 1) + 1) + (Chebyshev.psi Q - Chebyshev.theta Q)) / Q ≤
      (25 / 1000 : ℝ) := by
    calc
      ((5 * Real.log (Q + 1) + 1) + (Chebyshev.psi Q - Chebyshev.theta Q)) / Q
          ≤ ((5 * Real.log (Q + 1) + 1) +
              Real.log 4 * (Q ^ ((1 : ℝ) / 2) + Q ^ ((1 : ℝ) / 3) + Q ^ ((1 : ℝ) / 4) +
                Q ^ ((1 : ℝ) / 5) + (Real.log Q / Real.log 2 - 5) * Q ^ ((1 : ℝ) / 6))) / Q :=
            div_le_div_of_nonneg_right (by linarith) hQ_pos.le
      _ = f Q := hf_eq
      _ ≤ f 15500 := hf_anti
      _ ≤ 25 / 1000 := hf_15500
  exact (div_le_iff₀ hQ_pos).mp hcomb

/-- Explicit effective two-sided bounds on Chebyshev's `θ(x)` for `Q ≥ 15500`. -/
theorem chebyshev_theta_error_bounds {Q : ℝ} (hQ : 15500 ≤ Q) :
    (∀ x : ℝ, 30 ≤ x → x ≤ Q → chebyshevConst * x - (25 / 1000 : ℝ) * Q ≤ Chebyshev.theta x) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ Q → Chebyshev.theta x ≤ (1106 / 1000 : ℝ) * x + (16 / 1000 : ℝ) * Q) := by
  constructor
  · intro x hx hxQ
    have hpsi := chebyshev_psi_ge hx
    have hlog : Real.log (x + 1) ≤ Real.log (Q + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hdiff_mono : Chebyshev.psi x - Chebyshev.theta x ≤
        Chebyshev.psi Q - Chebyshev.theta Q := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime x, Chebyshev.psi_sub_theta_eq_sum_not_prime Q]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro n hn
      simp only [mem_filter, mem_Ioc] at hn ⊢
      exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_mono hxQ)⟩, hn.2⟩
    have herr := lower_error_le hQ
    linarith
  · intro x hx hxQ
    have hth_le := (Chebyshev.theta_le_psi x).trans (chebyshev_psi_le hx)
    have hconst : (6 / 5 : ℝ) * chebyshevConst ≤ (1106 / 1000 : ℝ) := by
      linarith [chebyshevConst_le]
    have hlin : (6 / 5 : ℝ) * chebyshevConst * x ≤ (1106 / 1000 : ℝ) * x :=
      mul_le_mul_of_nonneg_right hconst hx
    have hlog_sq : (Real.log (x + 1)) ^ 2 ≤ (Real.log (Q + 1)) ^ 2 := by
      have h0 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
      have h1 : Real.log (x + 1) ≤ Real.log (Q + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      nlinarith
    have herr := upper_error_le hQ
    linarith

/-! ### Prime-interval logarithmic sum identity -/

/-- The sum of `log p` over primes `p ∈ (a, b]` equals `Chebyshev.theta b - Chebyshev.theta a`. -/
theorem sum_primes_Ioc_eq_theta_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Icc (1 : ℕ) ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), Real.log (p : ℝ) =
      Chebyshev.theta b - Chebyshev.theta a := by
  have htheta : ∀ t : ℝ, Chebyshev.theta t =
      ∑ p ∈ (Icc (1 : ℕ) ⌊t⌋₊).filter (fun p : ℕ => p.Prime), Real.log (p : ℝ) := by
    intro t
    rw [Chebyshev.theta]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_Ioc, mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨h1, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨h1, h2⟩, hp⟩⟩
  rw [htheta b, htheta a]
  set Sb := (Icc (1 : ℕ) ⌊b⌋₊).filter (fun p : ℕ => p.Prime)
  set Sa := (Icc (1 : ℕ) ⌊a⌋₊).filter (fun p : ℕ => p.Prime)
  have hsub : Sa ⊆ Sb := by
    intro p hp
    simp only [Sa, Sb, mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hab)⟩, hp.2⟩
  have hdiff : Sb \ Sa =
      (Icc (1 : ℕ) ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)) := by
    ext p
    simp only [Sa, Sb, mem_sdiff, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hb, hp⟩, hna⟩
      refine ⟨hb, hp, ?_⟩
      by_contra hle
      push Not at hle
      exact hna ⟨⟨hb.1, (Nat.le_floor_iff ha).mpr hle⟩, hp⟩
    · rintro ⟨hb, hp, hgt⟩
      refine ⟨⟨hb, hp⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      have : (p : ℝ) ≤ a := (Nat.le_floor_iff ha).mp hle
      linarith
  have hs := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
  rw [← hdiff]
  linarith

end TruthMines.Core.NumberTheory.ExplicitPrimeBounds
