/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Chebyshev

/-!
# Foundations for the Binary Strong Goldbach Conjecture

Foundational definitions, arithmetic reductions, Chebyshev prime-power contamination thresholds,
and real discrete circle-method spectral identities for Christian Goldbach's 1742 binary strong
conjecture (`GoldbachStatement`): every even integer $n > 2$ is the sum of two primes.

Main results:
1. **Composite Coprime Equidistant-Offset Equivalence**
   (`goldbachStatement_iff_composite_coprime_offset`): `GoldbachStatement` is equivalent to the
   assertion that every composite integer $m \ge 4$ admits an offset $1 \le k < m$ coprime to $m$
   such that both $m - k$ and $m + k$ are prime (both automatically odd primes).
2. **Exact Chebyshev $(\psi - \theta)$ Prime-Power Contamination Threshold**
   (`sum_not_prime_vonMangoldt_eq_psi_sub_theta`, `vonMangoldtGoldbachConv_sub_primeLogSum_le`,
   `goldbachPartition_of_vonMangoldtGoldbachConv_gt`): bounds the proper-prime-power contribution
   to $\sum_{a=1}^{N-1} \Lambda(a)\Lambda(N - a)$ unconditionally by
   $2(\psi(N - 1) - \theta(N - 1))\log(N - 1)$ for every $N \ge 2$, certifying a genuine prime
   pair $N = p + q$ whenever the von Mangoldt convolution exceeds this threshold.
3. **Exact Real Midpoint Circle-Method & Parseval Spectral Identities on $\mathbb{Z}/(2m)\mathbb{Z}$**
   (`two_mul_vonMangoldtGoldbachConv_eq_sum_cos_sq_sub_sin_sq`,
   `two_mul_sum_vonMangoldt_sq_eq_sum_cos_sq_add_sin_sq`,
   `midpointCosSum_zero`, `midpointSinSum_zero`, `midpointSinSum_self`): expresses
   $2m \sum_{a=1}^{2m-1} \Lambda(a)\Lambda(2m - a)$ purely over $\mathbb{R}$ as the difference
   $\sum_{r=0}^{2m-1} (C_m(r)^2 - S_m(r)^2)$ between midpoint-centered cosine and sine energies,
   paired with the Parseval total energy $\sum_{r=0}^{2m-1} (C_m(r)^2 + S_m(r)^2)$ and explicit
   $(q = 1, q = 2)$ major-arc evaluations at $r = 0$ and $r = m$.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt

/-! ## 1. Canonical Statement and Composite Coprime Offset Equivalence -/

/-- `GoldbachPartition n` holds when `n` is the sum of two prime numbers. -/
def GoldbachPartition (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

/-- **Binary Strong Goldbach Conjecture (1742)**: every even integer `n > 2` is the sum of two
prime numbers. -/
def GoldbachStatement : Prop :=
  ∀ n : ℕ, 2 < n → Even n → GoldbachPartition n

theorem goldbachPartition_two_mul_of_prime {m : ℕ} (hm : Nat.Prime m) :
    GoldbachPartition (2 * m) :=
  ⟨m, m, hm, hm, by ring⟩

/-- Any binary Goldbach partition `2 * m = p + q` of a composite midpoint `m ≥ 4` uses two odd
primes strictly straddling `m` whose offset `k = m - p` (or `m - q`) is coprime to `m`. -/
theorem exists_coprime_offset_of_goldbachPartition {m : ℕ} (hm4 : 4 ≤ m) (hcomp : ¬ Nat.Prime m)
    (hgb : GoldbachPartition (2 * m)) :
    ∃ k : ℕ, 1 ≤ k ∧ k < m ∧ Nat.Coprime m k ∧ Nat.Prime (m - k) ∧ Nat.Prime (m + k) := by
  rcases hgb with ⟨p, q, hp, hq, heq⟩
  wlog hpq : p ≤ q generalizing p q
  · exact this q p hq hp (by omega) (by omega)
  have hpm : p < m := by
    by_contra hge
    have hpeq : p = m := by omega
    exact hcomp (hpeq ▸ hp)
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    have hq_eq : q = 2 * (m - 1) := by omega
    have hdvd : 2 ∣ q := ⟨m - 1, hq_eq⟩
    rcases (Nat.dvd_prime hq).mp hdvd with h21 | h2q
    · norm_num at h21
    · omega
  have hp1 : 1 ≤ p := hp.one_le
  refine ⟨m - p, by omega, by omega, ?_, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hd1 := Nat.gcd_dvd_left m (m - p)
    have hd2 := Nat.gcd_dvd_right m (m - p)
    have hdp : Nat.gcd m (m - p) ∣ p := by
      have hsub : m - (m - p) = p := by omega
      have hd_sub : Nat.gcd m (m - p) ∣ m - (m - p) := Nat.dvd_sub hd1 hd2
      rwa [hsub] at hd_sub
    rcases (Nat.dvd_prime hp).mp hdp with h1 | heqp
    · exact hne h1
    · have hq_sub : 2 * m - p = q := by omega
      have hpm_dvd : p ∣ m := heqp ▸ hd1
      have hp_dvd_q : p ∣ q := by
        have hd_sub : p ∣ 2 * m - p := Nat.dvd_sub (dvd_mul_of_dvd_right hpm_dvd 2) dvd_rfl
        rwa [hq_sub] at hd_sub
      rcases (Nat.dvd_prime hq).mp hp_dvd_q with h1 | hpq_eq
      · exact hp.ne_one h1
      · omega
  · have hmp : m - (m - p) = p := by omega
    rwa [hmp]
  · have hmq : m + (m - p) = q := by omega
    rwa [hmq]

/-- **Composite Coprime Equidistant-Offset Equivalence**: `GoldbachStatement` holds if and only if
every composite integer `m ≥ 4` admits an offset `1 ≤ k < m` coprime to `m` such that `m - k` and
`m + k` are both prime. -/
theorem goldbachStatement_iff_composite_coprime_offset :
    GoldbachStatement ↔
      ∀ m : ℕ, 4 ≤ m → ¬ Nat.Prime m →
        ∃ k : ℕ, 1 ≤ k ∧ k < m ∧ Nat.Coprime m k ∧ Nat.Prime (m - k) ∧ Nat.Prime (m + k) := by
  constructor
  · intro hgb m hm4 hcomp
    exact exists_coprime_offset_of_goldbachPartition hm4 hcomp
      (hgb (2 * m) (by omega) ⟨m, by ring⟩)
  · intro hcomp n hn2 heven
    rcases heven with ⟨m, rfl⟩
    have hm2 : 2 ≤ m := by omega
    by_cases hpm : Nat.Prime m
    · exact ⟨m, m, hpm, hpm, by ring⟩
    · have hm4 : 4 ≤ m := by
        by_contra hlt
        interval_cases m
        · exact hpm Nat.prime_two
        · exact hpm Nat.prime_three
      rcases hcomp m hm4 hpm with ⟨k, _, hkm, _, hp1, hp2⟩
      exact ⟨m - k, m + k, hp1, hp2, by omega⟩

/-! ## 2. Exact Chebyshev $(\psi - \theta)$ Prime-Power Contamination Bound -/

/-- The log-weighted prime-pair Goldbach correlation
`∑_{1 ≤ a ≤ N - 1, a prime, N - a prime} (log a)(log (N - a))`. -/
def goldbachPrimeLogSum (N : ℕ) : ℝ :=
  ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => Nat.Prime a ∧ Nat.Prime (N - a)),
    Real.log (a : ℝ) * Real.log ((N - a : ℕ) : ℝ)

/-- The binary von Mangoldt Goldbach convolution `∑_{a = 1}^{N - 1} Λ(a) Λ(N - a)`. -/
def vonMangoldtGoldbachConv (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (N - 1), Λ a * Λ (N - a)

/-- Exact identity `∑_{1 ≤ a ≤ M, ¬ Prime a} Λ(a) = ψ(M) - θ(M)` isolating proper prime powers. -/
theorem sum_not_prime_vonMangoldt_eq_psi_sub_theta (M : ℕ) :
    ∑ a ∈ (Icc 1 M).filter (fun a => ¬ Nat.Prime a), Λ a =
      Chebyshev.psi (M : ℝ) - Chebyshev.theta (M : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  have hpsi : ∑ n ∈ Icc 0 M, Λ n = ∑ n ∈ Icc 1 M, Λ n := by
    have hsplit : Icc 0 M = insert 0 (Icc 1 M) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have htheta : ∑ p ∈ (Icc 0 M).filter Nat.Prime, Real.log (p : ℝ) =
      ∑ p ∈ (Icc 1 M).filter Nat.Prime, Λ p := by
    refine sum_bij (fun p _ => p) ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpI, hpr⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, (mem_Icc.mp hpI).2⟩, hpr⟩
    · intro _ _ _ _ h; exact h
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpI, hpr⟩
      exact ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hpI).2⟩, hpr⟩, rfl⟩
    · intro p hp
      exact (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  rw [hpsi, htheta, ← sum_filter_add_sum_filter_not (Icc 1 M) Nat.Prime (fun a => Λ a)]
  ring

/-- Pointwise explicit upper bound on the proper-prime-power contamination in the binary
von Mangoldt Goldbach convolution:
`vonMangoldtGoldbachConv N - goldbachPrimeLogSum N ≤ 2 * (ψ(N - 1) - θ(N - 1)) * log(N - 1)`. -/
theorem vonMangoldtGoldbachConv_sub_primeLogSum_le (N : ℕ) :
    vonMangoldtGoldbachConv N - goldbachPrimeLogSum N ≤
      2 * (Chebyshev.psi ((N - 1 : ℕ) : ℝ) - Chebyshev.theta ((N - 1 : ℕ) : ℝ)) *
        Real.log ((N - 1 : ℕ) : ℝ) := by
  let P2 : ℕ → Prop := fun a => Nat.Prime a ∧ Nat.Prime (N - a)
  classical
  have hprime_eq : ∑ a ∈ (Icc 1 (N - 1)).filter P2, Λ a * Λ (N - a) = goldbachPrimeLogSum N := by
    unfold goldbachPrimeLogSum
    refine sum_congr rfl fun a ha => ?_
    rcases (mem_filter.mp ha).2 with ⟨hpa, hpNa⟩
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpa,
      ArithmeticFunction.vonMangoldt_apply_prime hpNa]
  have hdecomp : vonMangoldtGoldbachConv N - goldbachPrimeLogSum N =
      ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => ¬ P2 a), Λ a * Λ (N - a) := by
    unfold vonMangoldtGoldbachConv
    rw [← hprime_eq, ← sum_filter_add_sum_filter_not (Icc 1 (N - 1)) P2 (fun a => Λ a * Λ (N - a))]
    ring
  rw [hdecomp]
  let S1 := (Icc 1 (N - 1)).filter (fun a => ¬ Nat.Prime a)
  let S2 := (Icc 1 (N - 1)).filter (fun a => ¬ Nat.Prime (N - a))
  have hcov : (Icc 1 (N - 1)).filter (fun a => ¬ P2 a) ⊆ S1 ∪ S2 := by
    intro a ha
    rcases mem_filter.mp ha with ⟨haI, hnot⟩
    rw [mem_union]
    by_cases hpa : Nat.Prime a
    · exact Or.inr (mem_filter.mpr ⟨haI, fun hpNa => hnot ⟨hpa, hpNa⟩⟩)
    · exact Or.inl (mem_filter.mpr ⟨haI, hpa⟩)
  have hterm_nn : ∀ a : ℕ, 0 ≤ Λ a * Λ (N - a) := fun a =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hle_union :
      ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => ¬ P2 a), Λ a * Λ (N - a) ≤
        (∑ a ∈ S1, Λ a * Λ (N - a)) + ∑ a ∈ S2, Λ a * Λ (N - a) := by
    calc
      ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => ¬ P2 a), Λ a * Λ (N - a)
          ≤ ∑ a ∈ S1 ∪ S2, Λ a * Λ (N - a) :=
            sum_le_sum_of_subset_of_nonneg hcov (fun a _ _ => hterm_nn a)
      _ ≤ (∑ a ∈ S1, Λ a * Λ (N - a)) + ∑ a ∈ S2, Λ a * Λ (N - a) := by
            have hui := sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun a => Λ a * Λ (N - a))
            have hnn : 0 ≤ ∑ a ∈ S1 ∩ S2, Λ a * Λ (N - a) :=
              sum_nonneg fun a _ => hterm_nn a
            linarith
  have hΛ_bound : ∀ b ∈ Icc 1 (N - 1), Λ b ≤ Real.log ((N - 1 : ℕ) : ℝ) := by
    intro b hb
    rcases mem_Icc.mp hb with ⟨hb1, hbN⟩
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    exact Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast hbN)
  have hS1_eq_S2 : ∑ a ∈ S2, Λ a * Λ (N - a) = ∑ b ∈ S1, Λ b * Λ (N - b) := by
    refine sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
    · intro a ha
      rcases mem_filter.mp ha with ⟨haI, hnp⟩
      rcases mem_Icc.mp haI with ⟨ha1, haN⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hnp⟩
    · intro a1 ha1 a2 ha2 heq
      have h1 := (mem_Icc.mp (mem_filter.mp ha1).1).2
      have h2 := (mem_Icc.mp (mem_filter.mp ha2).1).2
      omega
    · intro b hb
      rcases mem_filter.mp hb with ⟨hbI, hnp⟩
      rcases mem_Icc.mp hbI with ⟨hb1, hbN⟩
      refine ⟨N - b, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have hsub : N - (N - b) = b := by omega
      rwa [hsub]
    · intro a ha
      have haN := (mem_Icc.mp (mem_filter.mp ha).1).2
      have hsub : N - (N - a) = a := by omega
      rw [hsub, mul_comm]
  have hS1_le : ∑ a ∈ S1, Λ a * Λ (N - a) ≤
      (Chebyshev.psi ((N - 1 : ℕ) : ℝ) - Chebyshev.theta ((N - 1 : ℕ) : ℝ)) *
        Real.log ((N - 1 : ℕ) : ℝ) := by
    rw [← sum_not_prime_vonMangoldt_eq_psi_sub_theta (N - 1), sum_mul]
    refine sum_le_sum fun a ha => ?_
    rcases mem_Icc.mp (mem_filter.mp ha).1 with ⟨ha1, haN⟩
    exact mul_le_mul_of_nonneg_left (hΛ_bound (N - a) (mem_Icc.mpr ⟨by omega, by omega⟩))
      ArithmeticFunction.vonMangoldt_nonneg
  rw [hS1_eq_S2] at hle_union
  linarith

/-- **Pointwise Von Mangoldt Goldbach Criterion**: if the binary von Mangoldt convolution at `N`
strictly exceeds the explicit proper-prime-power threshold
`2 * (ψ(N - 1) - θ(N - 1)) * log(N - 1)`, then `N` is a sum of two genuine primes. -/
theorem goldbachPartition_of_vonMangoldtGoldbachConv_gt {N : ℕ}
    (hgt : 2 * (Chebyshev.psi ((N - 1 : ℕ) : ℝ) - Chebyshev.theta ((N - 1 : ℕ) : ℝ)) *
        Real.log ((N - 1 : ℕ) : ℝ) < vonMangoldtGoldbachConv N) :
    GoldbachPartition N := by
  have hpos : 0 < goldbachPrimeLogSum N := by
    linarith [vonMangoldtGoldbachConv_sub_primeLogSum_le N]
  have hne : ((Icc 1 (N - 1)).filter (fun a => Nat.Prime a ∧ Nat.Prime (N - a))).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    unfold goldbachPrimeLogSum at hpos
    rw [hemp, sum_empty] at hpos
    exact lt_irrefl 0 hpos
  rcases hne with ⟨a, ha⟩
  rcases mem_filter.mp ha with ⟨haI, hpa, hpNa⟩
  have haN := (mem_Icc.mp haI).2
  exact ⟨a, N - a, hpa, hpNa, by omega⟩

/-! ## 3. Real Midpoint Circle-Method & Parseval Spectral Identities on $\mathbb{Z}/(2m)\mathbb{Z}$ -/

/-- Midpoint-centered discrete cosine transform of `Λ` on `[1, 2m - 1]`:
`C_m(r) = ∑_{a = 1}^{2m - 1} Λ(a) cos(π r (a - m) / m)`. -/
def midpointCosSum (m r : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (2 * m - 1),
    Λ a * Real.cos (Real.pi * (r : ℝ) * ((a : ℝ) - (m : ℝ)) / (m : ℝ))

/-- Midpoint-centered discrete sine transform of `Λ` on `[1, 2m - 1]`:
`S_m(r) = ∑_{a = 1}^{2m - 1} Λ(a) sin(π r (a - m) / m)`. -/
def midpointSinSum (m r : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (2 * m - 1),
    Λ a * Real.sin (Real.pi * (r : ℝ) * ((a : ℝ) - (m : ℝ)) / (m : ℝ))

/-- Principal major-arc value `C_m(0) = ψ(2m - 1)`. -/
theorem midpointCosSum_zero (m : ℕ) :
    midpointCosSum m 0 = Chebyshev.psi ((2 * m - 1 : ℕ) : ℝ) := by
  unfold midpointCosSum
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hsplit : Icc 0 (2 * m - 1) = insert 0 (Icc 1 (2 * m - 1)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  refine sum_congr rfl fun a _ => ?_
  simp

/-- Principal sine sum vanishes identically: `S_m(0) = 0`. -/
theorem midpointSinSum_zero (m : ℕ) : midpointSinSum m 0 = 0 := by
  unfold midpointSinSum
  simp

/-- Parity major-arc sine sum vanishes identically: `S_m(m) = 0` for `m ≥ 1`. -/
theorem midpointSinSum_self {m : ℕ} (hm : 0 < m) : midpointSinSum m m = 0 := by
  unfold midpointSinSum
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine sum_eq_zero fun a _ => ?_
  have hang : Real.pi * (m : ℝ) * ((a : ℝ) - (m : ℝ)) / (m : ℝ) =
      (((a : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi := by
    push_cast
    field_simp [hmR]
  rw [hang, Real.sin_int_mul_pi, mul_zero]

/-- Real discrete cosine orthogonality on `Finset.range N` for `|k| < N`:
`∑_{r = 0}^{N - 1} cos(2π r k / N) = N` if `k = 0`, and `0` if `0 < |k| < N`. -/
theorem sum_range_cos_two_pi_mul_div {N : ℕ} (hN : 0 < N) {k : ℤ} (hk : |k| < (N : ℤ)) :
    ∑ r ∈ range N, Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (N : ℝ)) =
      if k = 0 then (N : ℝ) else 0 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · simp only [hk0, ↓reduceIte]
    set θ : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
    have harg : ∀ r : ℕ, 2 * Real.pi * (r : ℝ) * (k : ℝ) / (N : ℝ) = (r : ℝ) * θ := by
      intro r; dsimp [θ]; ring
    have htele : (2 * Real.sin (θ / 2)) * (∑ r ∈ range N, Real.cos ((r : ℝ) * θ)) =
        ∑ r ∈ range N,
          (Real.sin (((r + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((r : ℝ) * θ - θ / 2)) := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      have h1 : ((r + 1 : ℕ) : ℝ) * θ - θ / 2 = (r : ℝ) * θ + θ / 2 := by push_cast; ring
      rw [h1, Real.sin_add, Real.sin_sub]
      ring
    rw [sum_range_sub (fun r : ℕ => Real.sin ((r : ℝ) * θ - θ / 2)) N] at htele
    have hNθ : (N : ℝ) * θ - θ / 2 = -(θ / 2) + (k : ℝ) * (2 * Real.pi) := by
      dsimp [θ]
      field_simp [hNR]
      ring
    have hrhs0 : Real.sin ((N : ℝ) * θ - θ / 2) - Real.sin (((0 : ℕ) : ℝ) * θ - θ / 2) = 0 := by
      rw [hNθ, Real.sin_add_int_mul_two_pi]
      simp
    rw [hrhs0] at htele
    have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
      have hhalf : θ / 2 = (k : ℝ) * Real.pi / (N : ℝ) := by dsimp [θ]; ring
      rw [hhalf]
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · have hkn : 0 < (-k : ℤ) ∧ (-k : ℤ) < (N : ℤ) := by
          rw [abs_of_neg hneg] at hk
          exact ⟨by omega, hk⟩
        have hpos_arg : 0 < ((-k : ℤ) : ℝ) * Real.pi / (N : ℝ) := by
          have hkR : (0 : ℝ) < ((-k : ℤ) : ℝ) := by exact_mod_cast hkn.1
          positivity
        have hlt_pi : ((-k : ℤ) : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
          rw [div_lt_iff₀ (by positivity)]
          have hklt : ((-k : ℤ) : ℝ) < (N : ℝ) := by exact_mod_cast hkn.2
          nlinarith [Real.pi_pos]
        have hneg_arg : (k : ℝ) * Real.pi / (N : ℝ) = -(((-k : ℤ) : ℝ) * Real.pi / (N : ℝ)) := by
          push_cast; ring
        rw [hneg_arg, Real.sin_neg]
        exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi).ne'
      · have hkp : (k : ℤ) < (N : ℤ) := by rwa [abs_of_pos hpos] at hk
        have hpos_arg : 0 < (k : ℝ) * Real.pi / (N : ℝ) := by
          have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hpos
          positivity
        have hlt_pi : (k : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
          rw [div_lt_iff₀ (by positivity)]
          have hklt : (k : ℝ) < (N : ℝ) := by exact_mod_cast hkp
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi).ne'
    have hsum : ∑ r ∈ range N, Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (N : ℝ)) =
        ∑ r ∈ range N, Real.cos ((r : ℝ) * θ) :=
      sum_congr rfl fun r _ => by rw [harg]
    rw [hsum]
    exact (mul_eq_zero.mp htele).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

/-- **Exact Real Discrete Circle-Method Identity**: for every `m ≥ 1`,
`2m · ∑_{a = 1}^{2m - 1} Λ(a) Λ(2m - a) = ∑_{r = 0}^{2m - 1} (C_m(r)^2 - S_m(r)^2)`. -/
theorem two_mul_vonMangoldtGoldbachConv_eq_sum_cos_sq_sub_sin_sq {m : ℕ} (hm : 0 < m) :
    ((2 * m : ℕ) : ℝ) * vonMangoldtGoldbachConv (2 * m) =
      ∑ r ∈ range (2 * m), (midpointCosSum m r ^ 2 - midpointSinSum m r ^ 2) := by
  have hm2 : 0 < 2 * m := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ r : ℕ, midpointCosSum m r ^ 2 - midpointSinSum m r ^ 2 =
      ∑ a ∈ Icc 1 (2 * m - 1), ∑ b ∈ Icc 1 (2 * m - 1),
        Λ a * Λ b *
          Real.cos (2 * Real.pi * (r : ℝ) * (((a : ℤ) + (b : ℤ) - (2 * m : ℤ) : ℤ) : ℝ) /
            ((2 * m : ℕ) : ℝ)) := by
    intro r
    unfold midpointCosSum midpointSinSum
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    set α := Real.pi * (r : ℝ) * ((a : ℝ) - (m : ℝ)) / (m : ℝ)
    set β := Real.pi * (r : ℝ) * ((b : ℝ) - (m : ℝ)) / (m : ℝ)
    have hadd : α + β =
        2 * Real.pi * (r : ℝ) * (((a : ℤ) + (b : ℤ) - (2 * m : ℤ) : ℤ) : ℝ) /
          ((2 * m : ℕ) : ℝ) := by
      dsimp [α, β]
      push_cast
      field_simp [hmR]
      ring
    have hcs : (Λ a * Real.cos α) * (Λ b * Real.cos β) -
        (Λ a * Real.sin α) * (Λ b * Real.sin β) =
        Λ a * Λ b * Real.cos (α + β) := by
      rw [Real.cos_add]
      ring
    rw [hcs, hadd]
  simp_rw [hterm]
  rw [sum_comm]
  calc
    ((2 * m : ℕ) : ℝ) * vonMangoldtGoldbachConv (2 * m)
        = ∑ a ∈ Icc 1 (2 * m - 1), ((2 * m : ℕ) : ℝ) * (Λ a * Λ (2 * m - a)) := by
            unfold vonMangoldtGoldbachConv; rw [mul_sum]
    _ = ∑ a ∈ Icc 1 (2 * m - 1), ∑ b ∈ Icc 1 (2 * m - 1),
          ∑ r ∈ range (2 * m),
            Λ a * Λ b *
              Real.cos (2 * Real.pi * (r : ℝ) * (((a : ℤ) + (b : ℤ) - (2 * m : ℤ) : ℤ) : ℝ) /
                ((2 * m : ℕ) : ℝ)) := by
          refine sum_congr rfl fun a ha => ?_
          rcases mem_Icc.mp ha with ⟨ha1, haM⟩
          have hinner :
              ∑ b ∈ Icc 1 (2 * m - 1),
                ∑ r ∈ range (2 * m),
                  Λ a * Λ b *
                    Real.cos (2 * Real.pi * (r : ℝ) *
                      (((a : ℤ) + (b : ℤ) - (2 * m : ℤ) : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
              ∑ b ∈ Icc 1 (2 * m - 1),
                if b = 2 * m - a then ((2 * m : ℕ) : ℝ) * (Λ a * Λ b) else 0 := by
            refine sum_congr rfl fun b hb => ?_
            rcases mem_Icc.mp hb with ⟨hb1, hbM⟩
            rw [← mul_sum]
            set k : ℤ := (a : ℤ) + (b : ℤ) - (2 * m : ℤ)
            have hk_abs : |k| < ((2 * m : ℕ) : ℤ) := by
              rw [abs_lt]
              dsimp [k]
              omega
            rw [sum_range_cos_two_pi_mul_div hm2 hk_abs]
            have hk_iff : k = 0 ↔ b = 2 * m - a := by dsimp [k]; omega
            by_cases hba : b = 2 * m - a
            · have hk0 : k = 0 := hk_iff.mpr hba
              simp only [hk0, hba, ↓reduceIte]; ring
            · have hk0 : k ≠ 0 := mt hk_iff.mp hba
              simp only [hk0, hba, ↓reduceIte, mul_zero]
          have hmem : 2 * m - a ∈ Icc 1 (2 * m - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
          rw [hinner, sum_ite_eq' (Icc 1 (2 * m - 1)) (2 * m - a)]
          simp only [hmem, ↓reduceIte]
    _ = ∑ a ∈ Icc 1 (2 * m - 1), ∑ r ∈ range (2 * m), ∑ b ∈ Icc 1 (2 * m - 1),
          Λ a * Λ b *
            Real.cos (2 * Real.pi * (r : ℝ) * (((a : ℤ) + (b : ℤ) - (2 * m : ℤ) : ℤ) : ℝ) /
              ((2 * m : ℕ) : ℝ)) :=
          sum_congr rfl fun _ _ => sum_comm

/-- **Exact Real Parseval Spectral Identity**: for every `m ≥ 1`,
`2m · ∑_{a = 1}^{2m - 1} Λ(a)^2 = ∑_{r = 0}^{2m - 1} (C_m(r)^2 + S_m(r)^2)`. -/
theorem two_mul_sum_vonMangoldt_sq_eq_sum_cos_sq_add_sin_sq {m : ℕ} (hm : 0 < m) :
    ((2 * m : ℕ) : ℝ) * (∑ a ∈ Icc 1 (2 * m - 1), Λ a ^ 2) =
      ∑ r ∈ range (2 * m), (midpointCosSum m r ^ 2 + midpointSinSum m r ^ 2) := by
  have hm2 : 0 < 2 * m := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ r : ℕ, midpointCosSum m r ^ 2 + midpointSinSum m r ^ 2 =
      ∑ a ∈ Icc 1 (2 * m - 1), ∑ b ∈ Icc 1 (2 * m - 1),
        Λ a * Λ b *
          Real.cos (2 * Real.pi * (r : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) /
            ((2 * m : ℕ) : ℝ)) := by
    intro r
    unfold midpointCosSum midpointSinSum
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    set α := Real.pi * (r : ℝ) * ((a : ℝ) - (m : ℝ)) / (m : ℝ)
    set β := Real.pi * (r : ℝ) * ((b : ℝ) - (m : ℝ)) / (m : ℝ)
    have hsub : α - β =
        2 * Real.pi * (r : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) /
          ((2 * m : ℕ) : ℝ) := by
      dsimp [α, β]
      push_cast
      field_simp [hmR]
      ring
    have hcs : (Λ a * Real.cos α) * (Λ b * Real.cos β) +
        (Λ a * Real.sin α) * (Λ b * Real.sin β) =
        Λ a * Λ b * Real.cos (α - β) := by
      rw [Real.cos_sub]
      ring
    rw [hcs, hsub]
  simp_rw [hterm]
  rw [sum_comm]
  calc
    ((2 * m : ℕ) : ℝ) * (∑ a ∈ Icc 1 (2 * m - 1), Λ a ^ 2)
        = ∑ a ∈ Icc 1 (2 * m - 1), ((2 * m : ℕ) : ℝ) * (Λ a * Λ a) := by
            rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
    _ = ∑ a ∈ Icc 1 (2 * m - 1), ∑ b ∈ Icc 1 (2 * m - 1),
          ∑ r ∈ range (2 * m),
            Λ a * Λ b *
              Real.cos (2 * Real.pi * (r : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) /
                ((2 * m : ℕ) : ℝ)) := by
          refine sum_congr rfl fun a ha => ?_
          rcases mem_Icc.mp ha with ⟨ha1, haM⟩
          have hinner :
              ∑ b ∈ Icc 1 (2 * m - 1),
                ∑ r ∈ range (2 * m),
                  Λ a * Λ b *
                    Real.cos (2 * Real.pi * (r : ℝ) *
                      (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
              ∑ b ∈ Icc 1 (2 * m - 1),
                if b = a then ((2 * m : ℕ) : ℝ) * (Λ a * Λ b) else 0 := by
            refine sum_congr rfl fun b hb => ?_
            rcases mem_Icc.mp hb with ⟨hb1, hbM⟩
            rw [← mul_sum]
            set k : ℤ := (a : ℤ) - (b : ℤ)
            have hk_abs : |k| < ((2 * m : ℕ) : ℤ) := by
              rw [abs_lt]
              dsimp [k]
              omega
            rw [sum_range_cos_two_pi_mul_div hm2 hk_abs]
            have hk_iff : k = 0 ↔ b = a := by dsimp [k]; omega
            by_cases hba : b = a
            · have hk0 : k = 0 := hk_iff.mpr hba
              simp only [hk0, hba, ↓reduceIte]; ring
            · have hk0 : k ≠ 0 := mt hk_iff.mp hba
              simp only [hk0, hba, ↓reduceIte, mul_zero]
          rw [hinner, sum_ite_eq' (Icc 1 (2 * m - 1)) a]
          simp only [ha, ↓reduceIte]
    _ = ∑ a ∈ Icc 1 (2 * m - 1), ∑ r ∈ range (2 * m), ∑ b ∈ Icc 1 (2 * m - 1),
          Λ a * Λ b *
            Real.cos (2 * Real.pi * (r : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) /
              ((2 * m : ℕ) : ℝ)) :=
          sum_congr rfl fun _ _ => sum_comm

end TruthMines.GoldbachConjecture
