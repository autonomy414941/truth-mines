import TruthMines.FiroozbakhtAndricaPrimeGaps.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false

/-!
# Chebyshev's Unconditional Thirty-Adic Prime-Counting Lower Bound

Proves Chebyshev's 1852 `30`-adic lower bound on `π(x)` in pure `ℕ` arithmetic without
Stirling's asymptotic formula, real integrals, or `ψ(x) - θ(x)` error estimates:

1. **Exact `30`-Adic Valuation Bound (`chebyshevTerm_le_primePowerEnvelope`)**:
   For `C(m) = (30m)! m! / ((15m)! (10m)! (6m)!)`, every Legendre summand
   `g(x) = x + x/30 - (x/2 + x/3 + x/5)` lies in `{0, 1}` (`thirty_adic_step_bounds`),
   so `(15m)! (10m)! (6m)! ∣ (30m)! m!` and `C(m)` divides
   `∏_{p ≤ 30m} p^{⌊log_p(30m)⌋} ≤ (30m)^{π(30m)}`.
2. **Degree-Eight Rational Telescoping Lower Bound (`chebyshevBase_pow_le_mul_chebyshevTerm`)**:
   With `M = 2^{14} · 3^9 · 5^5 = 1,007,769,600,000` (`log M / 30 ≈ 0.92129202 > e^γ / 2`),
   `(m + 1)^8 C(m + 1) ≥ M · m^8 C(m)` for every `m`, yielding
   `M^{m - 1} ≤ m^8 C(m) ≤ m^8 (30m)^{π(30m)}` for all `m ≥ 1`.
3. **Nth-Prime Exponential Bound (`chebyshevBase_pow_le_nthPrime_pow`)**:
   Since `π(30 ⌊p_n / 30⌋) ≤ π(p_n) = n`, every prime `p_n ≥ 30` satisfies
   `(2^{14} · 3^9 · 5^5)^{⌊p_n / 30⌋ - 1} ≤ p_n^{n + 8}`.
-/

namespace TruthMines.FiroozbakhtAndricaPrimeGaps

/-- Chebyshev's `30`-adic base constant `M = 2^14 * 3^9 * 5^5 = 1,007,769,600,000`,
satisfying `(log M) / 30 ≈ 0.9212920229 > e^γ / 2 ≈ 0.890536`. -/
def chebyshevBase : ℕ :=
  2 ^ 14 * 3 ^ 9 * 5 ^ 5

/-- Numerator `(30m)! * m!` of Chebyshev's `30`-adic ratio at `30m`. -/
def chebyshevNumer (m : ℕ) : ℕ :=
  (30 * m).factorial * m.factorial

/-- Denominator `(15m)! * (10m)! * (6m)!` of Chebyshev's `30`-adic ratio at `30m`. -/
def chebyshevDenom (m : ℕ) : ℕ :=
  (15 * m).factorial * (10 * m).factorial * (6 * m).factorial

/-- Exact integer quotient `C(m) = (30m)! m! / ((15m)! (10m)! (6m)!)`. -/
def chebyshevTerm (m : ℕ) : ℕ :=
  chebyshevNumer m / chebyshevDenom m

/-- Prime-power envelope `∏_{p ≤ N, p prime} p^{⌊log_p N⌋}`. -/
def primePowerEnvelope (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ Nat.log p N

/-- Prime-counting function `π(N) = #{p ∈ [1, N] | p prime}`. -/
def primeCountingUpTo (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter Nat.Prime).card

/-- Chebyshev's `30`-adic floor step `x + x/30 - (x/2 + x/3 + x/5)` always lies in `{0, 1}`. -/
theorem thirty_adic_step_bounds (x : ℕ) :
    x / 2 + x / 3 + x / 5 ≤ x + x / 30 ∧
    x + x / 30 ≤ x / 2 + x / 3 + x / 5 + 1 := by
  omega

private theorem chebyshevNumer_pos (m : ℕ) : 0 < chebyshevNumer m :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

private theorem chebyshevDenom_pos (m : ℕ) : 0 < chebyshevDenom m :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

private theorem div_thirty_adic_two (m q : ℕ) :
    (15 * m) / q = (30 * m) / q / 2 := by
  rw [Nat.div_div_eq_div_mul, show 30 * m = 2 * (15 * m) by ring,
    show q * 2 = 2 * q by ring, Nat.mul_div_mul_left _ _ (by omega)]

private theorem div_thirty_adic_three (m q : ℕ) :
    (10 * m) / q = (30 * m) / q / 3 := by
  rw [Nat.div_div_eq_div_mul, show 30 * m = 3 * (10 * m) by ring,
    show q * 3 = 3 * q by ring, Nat.mul_div_mul_left _ _ (by omega)]

private theorem div_thirty_adic_five (m q : ℕ) :
    (6 * m) / q = (30 * m) / q / 5 := by
  rw [Nat.div_div_eq_div_mul, show 30 * m = 5 * (6 * m) by ring,
    show q * 5 = 5 * q by ring, Nat.mul_div_mul_left _ _ (by omega)]

private theorem div_thirty_adic_thirty (m q : ℕ) :
    m / q = (30 * m) / q / 30 := by
  rw [Nat.div_div_eq_div_mul, show q * 30 = 30 * q by ring,
    Nat.mul_div_mul_left _ _ (by omega)]

private theorem factorization_numer_denom_bounds (m p : ℕ) (hp : Nat.Prime p) :
    (chebyshevDenom m).factorization p ≤ (chebyshevNumer m).factorization p ∧
    (chebyshevNumer m).factorization p ≤
      (chebyshevDenom m).factorization p + Nat.log p (30 * m) := by
  have : Fact p.Prime := ⟨hp⟩
  let B := Nat.log p (30 * m) + 1
  have hlog30 : Nat.log p (30 * m) < B := Nat.lt_succ_self _
  have hlog1 : Nat.log p m < B :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : m ≤ 30 * m)) hlog30
  have hlog15 : Nat.log p (15 * m) < B :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : 15 * m ≤ 30 * m)) hlog30
  have hlog10 : Nat.log p (10 * m) < B :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : 10 * m ≤ 30 * m)) hlog30
  have hlog6 : Nat.log p (6 * m) < B :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : 6 * m ≤ 30 * m)) hlog30
  have hnum_eq :
      (chebyshevNumer m).factorization p =
        ∑ i ∈ Finset.Ico 1 B, ((30 * m) / p ^ i + (30 * m) / p ^ i / 30) := by
    unfold chebyshevNumer
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      padicValNat_factorial hlog30, padicValNat_factorial hlog1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_thirty_adic_thirty m (p ^ i)]
  have hden_eq :
      (chebyshevDenom m).factorization p =
        ∑ i ∈ Finset.Ico 1 B,
          ((30 * m) / p ^ i / 2 + (30 * m) / p ^ i / 3 + (30 * m) / p ^ i / 5) := by
    unfold chebyshevDenom
    rw [Nat.factorization_mul
        (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      padicValNat_factorial hlog15, padicValNat_factorial hlog10, padicValNat_factorial hlog6,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_thirty_adic_two, div_thirty_adic_three, div_thirty_adic_five]
  rw [hnum_eq, hden_eq]
  constructor
  · exact Finset.sum_le_sum fun i _ => (thirty_adic_step_bounds ((30 * m) / p ^ i)).1
  · have hsum_one : (∑ _i ∈ Finset.Ico 1 B, (1 : ℕ)) = Nat.log p (30 * m) := by
      simp [B]
    rw [← hsum_one, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (thirty_adic_step_bounds ((30 * m) / p ^ i)).2

/-- `(15m)! (10m)! (6m)!` divides `(30m)! m!` for every `m : ℕ`. -/
theorem chebyshevDenom_dvd_chebyshevNumer (m : ℕ) :
    chebyshevDenom m ∣ chebyshevNumer m := by
  rw [← Nat.factorization_le_iff_dvd
    (ne_of_gt (chebyshevDenom_pos m)) (ne_of_gt (chebyshevNumer_pos m)), Finsupp.le_def]
  intro p
  by_cases hp : Nat.Prime p
  · exact (factorization_numer_denom_bounds m p hp).1
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem chebyshevTerm_mul_denom (m : ℕ) :
    chebyshevTerm m * chebyshevDenom m = chebyshevNumer m :=
  Nat.div_mul_cancel (chebyshevDenom_dvd_chebyshevNumer m)

theorem chebyshevTerm_pos (m : ℕ) : 0 < chebyshevTerm m := by
  have hpos := chebyshevNumer_pos m
  rw [← chebyshevTerm_mul_denom m] at hpos
  exact Nat.pos_of_mul_pos_right hpos

private theorem primePowerEnvelope_pos (N : ℕ) : 0 < primePowerEnvelope N := by
  unfold primePowerEnvelope
  apply Finset.prod_pos
  intro p hp
  rw [Finset.mem_filter] at hp
  exact pow_pos hp.2.pos _

private theorem factorization_primePowerEnvelope {N p : ℕ} (_hN : 1 ≤ N) (hp : Nat.Prime p) :
    (primePowerEnvelope N).factorization p = Nat.log p N := by
  unfold primePowerEnvelope
  rw [Nat.factorization_prod_apply fun q hq => by
    rw [Finset.mem_filter] at hq
    exact ne_of_gt (pow_pos hq.2.pos _)]
  by_cases hmem : p ∈ (Finset.Icc 1 N).filter Nat.Prime
  · rw [Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self hp
    · intro q hq hqp
      rw [Finset.mem_filter] at hq
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.Prime.factorization hq.2, Finsupp.single_apply]
      simp [hqp]
    · intro hnot
      exact absurd hmem hnot
  · have hgt : N < p := by
      by_contra hle
      have hp1 : 1 ≤ p := le_trans (by omega) hp.two_le
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, not_lt.mp hle⟩, hp⟩)
    have hsum0 :
        ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, (q ^ Nat.log q N).factorization p = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := by
        intro heq
        subst heq
        exact hmem hq
      rw [Finset.mem_filter] at hq
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.Prime.factorization hq.2, Finsupp.single_apply]
      simp [hqp]
    rw [hsum0, eq_comm, Nat.log_eq_zero_iff]
    exact Or.inl hgt

/-- `chebyshevTerm m` divides `primePowerEnvelope (30 * m)` for every `m ≥ 1`. -/
theorem chebyshevTerm_dvd_primePowerEnvelope {m : ℕ} (hm : 1 ≤ m) :
    chebyshevTerm m ∣ primePowerEnvelope (30 * m) := by
  rw [← Nat.factorization_le_iff_dvd
    (ne_of_gt (chebyshevTerm_pos m))
    (ne_of_gt (primePowerEnvelope_pos (30 * m))), Finsupp.le_def]
  intro p
  by_cases hp : Nat.Prime p
  · unfold chebyshevTerm
    rw [Nat.factorization_div (chebyshevDenom_dvd_chebyshevNumer m),
      Finsupp.tsub_apply,
      factorization_primePowerEnvelope (by omega : 1 ≤ 30 * m) hp]
    have hb := (factorization_numer_denom_bounds m p hp).2
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- For every `N ≥ 1`, `primePowerEnvelope N ≤ N ^ primeCountingUpTo N`. -/
theorem primePowerEnvelope_le_pow (N : ℕ) (hN : 1 ≤ N) :
    primePowerEnvelope N ≤ N ^ primeCountingUpTo N := by
  unfold primePowerEnvelope primeCountingUpTo
  calc ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ Nat.log p N
      ≤ ∏ _p ∈ (Finset.Icc 1 N).filter Nat.Prime, N :=
        Finset.prod_le_prod (fun p _ => Nat.pow_log_le_self p (by omega))
    _ = N ^ ((Finset.Icc 1 N).filter Nat.Prime).card := by
        rw [Finset.prod_const]

/-- For every `m ≥ 1`, `chebyshevTerm m ≤ (30 * m) ^ primeCountingUpTo (30 * m)`. -/
theorem chebyshevTerm_le_pow_primeCounting {m : ℕ} (hm : 1 ≤ m) :
    chebyshevTerm m ≤ (30 * m) ^ primeCountingUpTo (30 * m) :=
  le_trans
    (Nat.le_of_dvd (primePowerEnvelope_pos (30 * m)) (chebyshevTerm_dvd_primePowerEnvelope hm))
    (primePowerEnvelope_le_pow (30 * m) (by omega))

/-! ## Degree-Eight Rational Telescoping Lower Bound -/

/-- Rising factorial product `(a + 1) (a + 2) ⋯ (a + k)`. -/
def risingProd (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => risingProd a k * (a + k + 1)

private theorem factorial_add_eq_mul_risingProd (a : ℕ) :
    ∀ k : ℕ, (a + k).factorial = a.factorial * risingProd a k
  | 0 => by simp [risingProd]
  | k + 1 => by
      rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ,
        factorial_add_eq_mul_risingProd a k, risingProd]
      ring

/-- Degree-`8` numerator polynomial `∏_{r ∈ (ℤ/30ℤ)^×} (30m + r)`. -/
def stepNumPoly (m : ℕ) : ℕ :=
  (30 * m + 1) * (30 * m + 7) * (30 * m + 11) * (30 * m + 13) *
  (30 * m + 17) * (30 * m + 19) * (30 * m + 23) * (30 * m + 29)

/-- Degree-`8` denominator polynomial `(5m + 1)⋯(5m + 5)(6m + 2)(6m + 3)(6m + 4)`. -/
def stepDenPoly (m : ℕ) : ℕ :=
  (5 * m + 1) * (5 * m + 2) * (5 * m + 3) * (5 * m + 4) * (5 * m + 5) *
  (6 * m + 2) * (6 * m + 3) * (6 * m + 4)

private theorem risingProd_thirty_split (m : ℕ) :
    risingProd (30 * m) 30 * (m + 1) * stepDenPoly m =
      risingProd (15 * m) 15 * risingProd (10 * m) 10 * risingProd (6 * m) 6 *
        1036800 * stepNumPoly m := by
  have hevenA :
      (30 * m + 2) * (30 * m + 4) * (30 * m + 6) * (30 * m + 8) * (30 * m + 10) =
        32 * ((15 * m + 1) * (15 * m + 2) * (15 * m + 3) * (15 * m + 4) * (15 * m + 5)) := by
    ring
  have hevenB :
      (30 * m + 12) * (30 * m + 14) * (30 * m + 16) * (30 * m + 18) * (30 * m + 20) =
        32 * ((15 * m + 6) * (15 * m + 7) * (15 * m + 8) * (15 * m + 9) * (15 * m + 10)) := by
    ring
  have hevenC :
      (30 * m + 22) * (30 * m + 24) * (30 * m + 26) * (30 * m + 28) * (30 * m + 30) =
        32 * ((15 * m + 11) * (15 * m + 12) * (15 * m + 13) * (15 * m + 14) * (15 * m + 15)) := by
    ring
  have hthree :
      (30 * m + 3) * (30 * m + 9) * (30 * m + 15) * (30 * m + 21) * (30 * m + 27) =
        243 * ((10 * m + 1) * (10 * m + 3) * (10 * m + 5) * (10 * m + 7) * (10 * m + 9)) := by
    ring
  have hten_even :
      (10 * m + 2) * (10 * m + 4) * (10 * m + 6) * (10 * m + 8) * (10 * m + 10) =
        32 * ((5 * m + 1) * (5 * m + 2) * (5 * m + 3) * (5 * m + 4) * (5 * m + 5)) := by
    ring
  have hfive :
      6 * ((30 * m + 5) * (30 * m + 25) * (m + 1)) =
        25 * ((6 * m + 1) * (6 * m + 5) * (6 * m + 6)) := by
    ring
  dsimp [risingProd, stepDenPoly, stepNumPoly]
  -- Multiply by 6 and cancel via Nat.mul_left_cancel
  apply Nat.mul_left_cancel (by omega : 0 < 6)
  calc 6 * ((1 * (30 * m + 1) * (30 * m + 2) * (30 * m + 3) * (30 * m + 4) * (30 * m + 5) *
        (30 * m + 6) * (30 * m + 7) * (30 * m + 8) * (30 * m + 9) * (30 * m + 10) *
        (30 * m + 11) * (30 * m + 12) * (30 * m + 13) * (30 * m + 14) * (30 * m + 15) *
        (30 * m + 16) * (30 * m + 17) * (30 * m + 18) * (30 * m + 19) * (30 * m + 20) *
        (30 * m + 21) * (30 * m + 22) * (30 * m + 23) * (30 * m + 24) * (30 * m + 25) *
        (30 * m + 26) * (30 * m + 27) * (30 * m + 28) * (30 * m + 29) * (30 * m + 30)) *
        (m + 1) *
        ((5 * m + 1) * (5 * m + 2) * (5 * m + 3) * (5 * m + 4) * (5 * m + 5) *
        (6 * m + 2) * (6 * m + 3) * (6 * m + 4)))
      = ((30 * m + 2) * (30 * m + 4) * (30 * m + 6) * (30 * m + 8) * (30 * m + 10)) *
        ((30 * m + 12) * (30 * m + 14) * (30 * m + 16) * (30 * m + 18) * (30 * m + 20)) *
        ((30 * m + 22) * (30 * m + 24) * (30 * m + 26) * (30 * m + 28) * (30 * m + 30)) *
        ((30 * m + 3) * (30 * m + 9) * (30 * m + 15) * (30 * m + 21) * (30 * m + 27)) *
        (6 * ((30 * m + 5) * (30 * m + 25) * (m + 1))) *
        ((5 * m + 1) * (5 * m + 2) * (5 * m + 3) * (5 * m + 4) * (5 * m + 5)) *
        ((6 * m + 2) * (6 * m + 3) * (6 * m + 4)) *
        ((30 * m + 1) * (30 * m + 7) * (30 * m + 11) * (30 * m + 13) *
         (30 * m + 17) * (30 * m + 19) * (30 * m + 23) * (30 * m + 29)) := by
          ac_rfl
    _ = 32 * ((15 * m + 1) * (15 * m + 2) * (15 * m + 3) * (15 * m + 4) * (15 * m + 5)) *
        (32 * ((15 * m + 6) * (15 * m + 7) * (15 * m + 8) * (15 * m + 9) * (15 * m + 10))) *
        (32 * ((15 * m + 11) * (15 * m + 12) * (15 * m + 13) * (15 * m + 14) * (15 * m + 15))) *
        (243 * ((10 * m + 1) * (10 * m + 3) * (10 * m + 5) * (10 * m + 7) * (10 * m + 9))) *
        (25 * ((6 * m + 1) * (6 * m + 5) * (6 * m + 6))) *
        ((5 * m + 1) * (5 * m + 2) * (5 * m + 3) * (5 * m + 4) * (5 * m + 5)) *
        ((6 * m + 2) * (6 * m + 3) * (6 * m + 4)) *
        ((30 * m + 1) * (30 * m + 7) * (30 * m + 11) * (30 * m + 13) *
         (30 * m + 17) * (30 * m + 19) * (30 * m + 23) * (30 * m + 29)) := by
          rw [hevenA, hevenB, hevenC, hthree, hfive]
    _ = (32 * 32 * 243 * 25) *
        (32 * ((5 * m + 1) * (5 * m + 2) * (5 * m + 3) * (5 * m + 4) * (5 * m + 5))) *
        ((15 * m + 1) * (15 * m + 2) * (15 * m + 3) * (15 * m + 4) * (15 * m + 5) *
         (15 * m + 6) * (15 * m + 7) * (15 * m + 8) * (15 * m + 9) * (15 * m + 10) *
         (15 * m + 11) * (15 * m + 12) * (15 * m + 13) * (15 * m + 14) * (15 * m + 15)) *
        ((10 * m + 1) * (10 * m + 3) * (10 * m + 5) * (10 * m + 7) * (10 * m + 9)) *
        ((6 * m + 1) * (6 * m + 2) * (6 * m + 3) * (6 * m + 4) * (6 * m + 5) * (6 * m + 6)) *
        ((30 * m + 1) * (30 * m + 7) * (30 * m + 11) * (30 * m + 13) *
         (30 * m + 17) * (30 * m + 19) * (30 * m + 23) * (30 * m + 29)) := by
          ac_rfl
    _ = 6 * (1 * (15 * m + 1) * (15 * m + 2) * (15 * m + 3) * (15 * m + 4) * (15 * m + 5) *
        (15 * m + 6) * (15 * m + 7) * (15 * m + 8) * (15 * m + 9) * (15 * m + 10) *
        (15 * m + 11) * (15 * m + 12) * (15 * m + 13) * (15 * m + 14) * (15 * m + 15) *
        (1 * (10 * m + 1) * (10 * m + 2) * (10 * m + 3) * (10 * m + 4) * (10 * m + 5) *
         (10 * m + 6) * (10 * m + 7) * (10 * m + 8) * (10 * m + 9) * (10 * m + 10)) *
        (1 * (6 * m + 1) * (6 * m + 2) * (6 * m + 3) * (6 * m + 4) * (6 * m + 5) * (6 * m + 6)) *
        1036800 *
        ((30 * m + 1) * (30 * m + 7) * (30 * m + 11) * (30 * m + 13) *
         (30 * m + 17) * (30 * m + 19) * (30 * m + 23) * (30 * m + 29))) := by
          rw [← hten_even, show 32 * 32 * 243 * 25 = 6 * 1036800 by norm_num]
          simp only [one_mul]
          ac_rfl

/-- Exact polynomial recurrence relating `chebyshevTerm (m + 1)` and `chebyshevTerm m`. -/
theorem chebyshevTerm_step_eq (m : ℕ) :
    chebyshevTerm (m + 1) * stepDenPoly m =
      chebyshevTerm m * 1036800 * stepNumPoly m := by
  have hnum_succ :
      chebyshevNumer (m + 1) = chebyshevNumer m * (risingProd (30 * m) 30 * (m + 1)) := by
    unfold chebyshevNumer
    rw [show 30 * (m + 1) = 30 * m + 30 by ring,
      factorial_add_eq_mul_risingProd (30 * m) 30, Nat.factorial_succ]
    ring
  have hden_succ :
      chebyshevDenom (m + 1) =
        chebyshevDenom m *
          (risingProd (15 * m) 15 * risingProd (10 * m) 10 * risingProd (6 * m) 6) := by
    unfold chebyshevDenom
    rw [show 15 * (m + 1) = 15 * m + 15 by ring,
      show 10 * (m + 1) = 10 * m + 10 by ring,
      show 6 * (m + 1) = 6 * m + 6 by ring,
      factorial_add_eq_mul_risingProd (15 * m) 15,
      factorial_add_eq_mul_risingProd (10 * m) 10,
      factorial_add_eq_mul_risingProd (6 * m) 6]
    ring
  apply Nat.mul_right_cancel (chebyshevDenom_pos (m + 1))
  have hL :
      chebyshevTerm (m + 1) * stepDenPoly m * chebyshevDenom (m + 1) =
        chebyshevNumer m * (risingProd (30 * m) 30 * (m + 1) * stepDenPoly m) := by
    calc chebyshevTerm (m + 1) * stepDenPoly m * chebyshevDenom (m + 1)
        = (chebyshevTerm (m + 1) * chebyshevDenom (m + 1)) * stepDenPoly m := by ring
      _ = chebyshevNumer (m + 1) * stepDenPoly m := by rw [chebyshevTerm_mul_denom]
      _ = chebyshevNumer m * (risingProd (30 * m) 30 * (m + 1) * stepDenPoly m) := by
          rw [hnum_succ]; ring
  rw [hL, risingProd_thirty_split, hden_succ, ← chebyshevTerm_mul_denom m]
  ring

private theorem stepDenPoly_le_stepNumPoly (m : ℕ) :
    m ^ 8 * (6 ^ 5 * 5 ^ 3) * stepDenPoly m ≤ (m + 1) ^ 8 * stepNumPoly m := by
  have h1 : m * 6 * (5 * m + 1) ≤ (m + 1) * (30 * m + 1) := by nlinarith
  have h2 : m * 6 * (5 * m + 2) ≤ (m + 1) * (30 * m + 7) := by nlinarith
  have h3 : m * 6 * (5 * m + 3) ≤ (m + 1) * (30 * m + 11) := by nlinarith
  have h4 : m * 6 * (5 * m + 4) ≤ (m + 1) * (30 * m + 13) := by nlinarith
  have h5 : m * 6 * (5 * m + 5) ≤ (m + 1) * (30 * m + 17) := by nlinarith
  have h6 : m * 5 * (6 * m + 2) ≤ (m + 1) * (30 * m + 19) := by nlinarith
  have h7 : m * 5 * (6 * m + 3) ≤ (m + 1) * (30 * m + 23) := by nlinarith
  have h8 : m * 5 * (6 * m + 4) ≤ (m + 1) * (30 * m + 29) := by nlinarith
  have hprod :=
    Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4))
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h6) (Nat.mul_le_mul h7 h8))
  have hL :
      m * 6 * (5 * m + 1) * (m * 6 * (5 * m + 2)) *
        (m * 6 * (5 * m + 3) * (m * 6 * (5 * m + 4))) *
        (m * 6 * (5 * m + 5) * (m * 5 * (6 * m + 2)) *
          (m * 5 * (6 * m + 3) * (m * 5 * (6 * m + 4)))) =
      m ^ 8 * (6 ^ 5 * 5 ^ 3) * stepDenPoly m := by
    unfold stepDenPoly; ring
  have hR :
      (m + 1) * (30 * m + 1) * ((m + 1) * (30 * m + 7)) *
        ((m + 1) * (30 * m + 11) * ((m + 1) * (30 * m + 13))) *
        ((m + 1) * (30 * m + 17) * ((m + 1) * (30 * m + 19)) *
          ((m + 1) * (30 * m + 23) * ((m + 1) * (30 * m + 29)))) =
      (m + 1) ^ 8 * stepNumPoly m := by
    unfold stepNumPoly; ring
  rw [← hL, ← hR]
  exact hprod

private theorem stepDenPoly_pos (m : ℕ) : 0 < stepDenPoly m := by
  unfold stepDenPoly
  positivity

theorem chebyshevTerm_step_lower (m : ℕ) :
    chebyshevBase * (m ^ 8 * chebyshevTerm m) ≤
      (m + 1) ^ 8 * chebyshevTerm (m + 1) := by
  apply Nat.le_of_mul_le_mul_right _ (stepDenPoly_pos m)
  have hstep := congrArg ((m + 1) ^ 8 * ·) (chebyshevTerm_step_eq m)
  have hR :
      (m + 1) ^ 8 * (chebyshevTerm (m + 1) * stepDenPoly m) =
        ((m + 1) ^ 8 * chebyshevTerm (m + 1)) * stepDenPoly m := by
    ring
  rw [← hR, hstep]
  calc chebyshevBase * (m ^ 8 * chebyshevTerm m) * stepDenPoly m
      = chebyshevTerm m * 1036800 * (m ^ 8 * (6 ^ 5 * 5 ^ 3) * stepDenPoly m) := by
          unfold chebyshevBase; ring
    _ ≤ chebyshevTerm m * 1036800 * ((m + 1) ^ 8 * stepNumPoly m) :=
          Nat.mul_le_mul_left _ (stepDenPoly_le_stepNumPoly m)
    _ = (m + 1) ^ 8 * (chebyshevTerm m * 1036800 * stepNumPoly m) := by
          ring

/-- For every `m ≥ 1`, `(2^14 * 3^9 * 5^5)^{m - 1} ≤ m^8 * chebyshevTerm m`. -/
theorem chebyshevBase_pow_le_mul_chebyshevTerm :
    ∀ {m : ℕ}, 1 ≤ m → chebyshevBase ^ (m - 1) ≤ m ^ 8 * chebyshevTerm m := by
  intro m hm
  rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
  induction k with
  | zero =>
      have hpos := chebyshevTerm_pos 1
      simp only [Nat.add_zero, Nat.sub_self, pow_zero, one_pow, one_mul]
      omega
  | succ k ih =>
      have hk1 : 1 ≤ 1 + k := by omega
      have hih := ih hk1
      rw [show 1 + (k + 1) - 1 = (1 + k - 1) + 1 by omega, pow_succ',
        show 1 + (k + 1) = (1 + k) + 1 by omega]
      exact le_trans (Nat.mul_le_mul_left chebyshevBase hih) (chebyshevTerm_step_lower (1 + k))

/-- Fundamental `30`-adic Chebyshev exponential bound: for all `m ≥ 1`,
`(2^14 * 3^9 * 5^5)^{m - 1} ≤ m^8 * (30 * m) ^ primeCountingUpTo (30 * m)`. -/
theorem chebyshevBase_pow_le_primeCounting_pow {m : ℕ} (hm : 1 ≤ m) :
    chebyshevBase ^ (m - 1) ≤ m ^ 8 * (30 * m) ^ primeCountingUpTo (30 * m) :=
  le_trans
    (chebyshevBase_pow_le_mul_chebyshevTerm hm)
    (Nat.mul_le_mul_left (m ^ 8) (chebyshevTerm_le_pow_primeCounting hm))

/-! ## Application to `nthPrime n` -/

theorem primeCountingUpTo_eq_count (N : ℕ) :
    primeCountingUpTo N = Nat.count Nat.Prime (N + 1) := by
  unfold primeCountingUpTo
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hxN⟩, hpx⟩
    exact ⟨by omega, hpx⟩
  · rintro ⟨hxN, hpx⟩
    exact ⟨⟨le_trans (by omega) hpx.two_le, by omega⟩, hpx⟩

theorem primeCountingUpTo_mono {u v : ℕ} (huv : u ≤ v) :
    primeCountingUpTo u ≤ primeCountingUpTo v := by
  rw [primeCountingUpTo_eq_count, primeCountingUpTo_eq_count]
  exact Nat.count_monotone Nat.Prime (Nat.add_le_add_right huv 1)

theorem primeCountingUpTo_nthPrime {n : ℕ} (hn : 1 ≤ n) :
    primeCountingUpTo (nthPrime n) = n := by
  rw [primeCountingUpTo_eq_count, Nat.count_succ]
  simp only [prime_nthPrime hn, ↓reduceIte]
  have hcnt : Nat.count Nat.Prime (nthPrime n) = n - 1 := by
    unfold nthPrime
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  omega

/-- Every prime `p_n ≥ 30` (`n ≥ 1`) unconditionally satisfies
`(2^14 * 3^9 * 5^5)^{⌊p_n / 30⌋ - 1} ≤ p_n^{n + 8}`. -/
theorem chebyshevBase_pow_le_nthPrime_pow {n : ℕ} (hn : 1 ≤ n)
    (hp30 : 30 ≤ nthPrime n) :
    chebyshevBase ^ (nthPrime n / 30 - 1) ≤ nthPrime n ^ (n + 8) := by
  let p := nthPrime n
  let m := p / 30
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h30m_le : 30 * m ≤ p := Nat.mul_div_le p 30
  have hm_le : m ≤ p := by dsimp [m]; omega
  have hpi_le : primeCountingUpTo (30 * m) ≤ n := by
    calc primeCountingUpTo (30 * m)
        ≤ primeCountingUpTo p := primeCountingUpTo_mono h30m_le
      _ = n := primeCountingUpTo_nthPrime hn
  have hp_pos : 1 ≤ p := le_trans (by omega) hp30
  calc chebyshevBase ^ (m - 1)
      ≤ m ^ 8 * (30 * m) ^ primeCountingUpTo (30 * m) :=
        chebyshevBase_pow_le_primeCounting_pow hm
    _ ≤ p ^ 8 * p ^ primeCountingUpTo (30 * m) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hm_le 8) (Nat.pow_le_pow_left h30m_le _)
    _ ≤ p ^ 8 * p ^ n :=
        Nat.mul_le_mul_left (p ^ 8) (Nat.pow_le_pow_right hp_pos hpi_le)
    _ = p ^ (n + 8) := by
        rw [← pow_add, add_comm]

end TruthMines.FiroozbakhtAndricaPrimeGaps
