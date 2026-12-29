module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.Coprime.Basic
public import TruthMines.Results.LittlewoodConjecture.OddFibonacciMinimaxAndGoldenRatioBound

/-!
# Exact Finite-Scale Fibonacci Torus Product Law, Rotated Square Fibonacci Lattice, and Coprime Shift

This module establishes the discrete arithmetic foundation for determining continuum interval
containment in the multiplicative Dirichlet spectrum
`𝕊_UL = { L(x, y) : (x, y) ∈ ℝ² }` (Schleischitz, `arXiv:2603.12611v1`, Section 10.1, Problem 4):

1. **1-Step Fibonacci Linear-Form & Torus Product Law**:
   For every `n ≥ 2`, `1 ≤ k < F_{n + 1}`, and `m ∈ ℤ`, Cassini decomposition and d'Ocagne's
   identity yield `k · |k F_n - m F_{n + 1}| ≥ F_{n - 1}` and the symmetric modular bound
   `min(k, F_{n + 1} - k) · |k F_n - m F_{n + 1}| ≥ F_{n - 1}`. Consequently, for every `r ≥ 1`
   and every integer pair `(a, b) ∈ ℤ²` with `gcd(a, F_{2r + 1}) = 1` and
   `F_{2r} · a ≡ b (mod F_{2r + 1})`,
   `min_{1 ≤ q ≤ F_{2r + 1} - 1} ‖q (a / F_{2r + 1})‖ · ‖q (b / F_{2r + 1})‖ = F_{2r - 1} / F_{2r + 1}²`.
2. **Inclusion-Exclusion Sublinear Coprime Shift**:
   For every `M ≥ 2` and `a₀ ∈ ℤ`, `d ∈ ℕ` with `gcd(d, M) = 1`, inclusion-exclusion over the
   prime factors of `M` combined with the fourth-power prime product inequality
   `16^{|S|} R³ ≤ 27⁴ Φ⁴` produces `0 ≤ j < 27 (⌊⌊M^{1/2}⌋^{1/2}⌋ + 1)` such that
   `gcd(a₀ + j d, M) = 1`.
3. **Dense Rotated Square Fibonacci Lattice Points**:
   Using `F_{2r + 1} = F_r² + F_{r + 1}²` and the orthogonal basis
   `e₁ = (F_r, (-1)^{r + 1} F_{r + 1})`, `e₂ = (F_{r + 1}, (-1)^r F_r)` of the congruence lattice
   `{(a, b) ∈ ℤ² : F_{2r} a ≡ b (mod F_{2r + 1})}`, every non-empty open rectangle
   `(u₁, u₂) × (v₁, v₂) ⊆ ℝ²` contains coprime Fibonacci lattice rationals
   `(a / F_{2r + 1}, b / F_{2r + 1})` for all sufficiently large `r`.
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Cassini, d'Ocagne, and the 1-Step Fibonacci Linear-Form Bound -/

/-- Cassini's identity for all `j ≥ 1`:
`F_{j - 1} · F_{j + 1} - F_j² = (-1)^j`. -/
theorem fib_cassini_int {j : ℕ} (hj : 1 ≤ j) :
    (Nat.fib (j - 1) : ℤ) * (Nat.fib (j + 1) : ℤ) - (Nat.fib j : ℤ) ^ 2 = (-1 : ℤ) ^ j := by
  rcases Nat.exists_eq_add_of_le' hj with ⟨m, rfl⟩
  clear hj
  induction m with
  | zero => decide
  | succ k ih =>
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub1] at ih
      rw [hsub2]
      have hf1 : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
        exact_mod_cast Nat.fib_add_two (n := k)
      have hf2 : (Nat.fib (k + 1 + 1 + 1) : ℤ) =
          (Nat.fib (k + 1) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
        exact_mod_cast Nat.fib_add_two (n := k + 1)
      have hpow : (-1 : ℤ) ^ (k + 1 + 1) = -((-1 : ℤ) ^ (k + 1)) := by
        rw [pow_succ]; ring
      rw [show k + 1 + 1 = k + 2 by omega] at ih hf2 ⊢
      nlinarith [ih, hf1, hf2, hpow]

/-- d'Ocagne's identity for all `j ≥ 1` and `d ≥ 0`:
`F_j · F_{j + d} - F_{j - 1} · F_{j + d + 1} = (-1)^{j + 1} · F_{d + 1}`. -/
theorem fib_ocagne_int {j : ℕ} (hj : 1 ≤ j) (d : ℕ) :
    (Nat.fib j : ℤ) * (Nat.fib (j + d) : ℤ) -
      (Nat.fib (j - 1) : ℤ) * (Nat.fib (j + d + 1) : ℤ) =
      (-1 : ℤ) ^ (j + 1) * (Nat.fib (d + 1) : ℤ) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 =>
        have hc := fib_cassini_int hj
        have hf1 : Nat.fib 1 = 1 := by decide
        rw [Nat.add_zero, zero_add, hf1, Nat.cast_one, mul_one, pow_succ]
        nlinarith [hc]
    | 1 =>
        have hc := fib_cassini_int hj
        have hf2 : Nat.fib 2 = 1 := by decide
        have hstep : (Nat.fib (j + 2) : ℤ) = (Nat.fib j : ℤ) + (Nat.fib (j + 1) : ℤ) := by
          exact_mod_cast Nat.fib_add_two (n := j)
        rw [show j + 1 + 1 = j + 2 by omega, hstep, hf2, Nat.cast_one, mul_one, pow_succ]
        have hj_step : (Nat.fib (j + 1) : ℤ) =
            (Nat.fib (j - 1) : ℤ) + (Nat.fib j : ℤ) := by
          rcases Nat.exists_eq_add_of_le' hj with ⟨m, rfl⟩
          simpa [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega] using
            (show (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) from by
              exact_mod_cast Nat.fib_add_two (n := m))
        nlinarith [hc, hj_step]
    | d + 2 =>
        have ih0 := ih d (by omega)
        have ih1 := ih (d + 1) (by omega)
        have ha : (Nat.fib (j + (d + 2)) : ℤ) =
            (Nat.fib (j + d) : ℤ) + (Nat.fib (j + (d + 1)) : ℤ) := by
          simpa [show j + (d + 2) = (j + d) + 2 by omega,
            show j + (d + 1) = (j + d) + 1 by omega] using
            (show (Nat.fib ((j + d) + 2) : ℤ) =
              (Nat.fib (j + d) : ℤ) + (Nat.fib ((j + d) + 1) : ℤ) from by
              exact_mod_cast Nat.fib_add_two (n := j + d))
        have hb : (Nat.fib (j + (d + 2) + 1) : ℤ) =
            (Nat.fib (j + d + 1) : ℤ) + (Nat.fib (j + (d + 1) + 1) : ℤ) := by
          simpa [show j + (d + 2) + 1 = (j + d + 1) + 2 by omega,
            show j + (d + 1) + 1 = (j + d + 1) + 1 by omega] using
            (show (Nat.fib ((j + d + 1) + 2) : ℤ) =
              (Nat.fib (j + d + 1) : ℤ) + (Nat.fib ((j + d + 1) + 1) : ℤ) from by
              exact_mod_cast Nat.fib_add_two (n := j + d + 1))
        have hc : (Nat.fib (d + 2 + 1) : ℤ) =
            (Nat.fib (d + 1) : ℤ) + (Nat.fib (d + 1 + 1) : ℤ) := by
          simpa [show d + 2 + 1 = (d + 1) + 2 by omega] using
            (show (Nat.fib ((d + 1) + 2) : ℤ) =
              (Nat.fib (d + 1) : ℤ) + (Nat.fib ((d + 1) + 1) : ℤ) from by
              exact_mod_cast Nat.fib_add_two (n := d + 1))
        rw [ha, hb, hc]
        linear_combination ih0 + ih1

/-- Two applications of `Nat.fib_add` show `F_{n - 1} ≤ F_j · F_{n - j + 1}` for all `2 ≤ j ≤ n`. -/
theorem fib_mul_ge_pred {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    Nat.fib (n - 1) ≤ Nat.fib j * Nat.fib (n - j + 1) := by
  have hn2 : 2 ≤ n := hj2.trans hjn
  have hadd1 : Nat.fib n = Nat.fib (j - 1) * Nat.fib (n - j) + Nat.fib j * Nat.fib (n - j + 1) := by
    have h := Nat.fib_add (j - 1) (n - j)
    simpa [show j - 1 + (n - j) + 1 = n by omega,
      show j - 1 + 1 = j by omega] using h
  have hstep : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
    simpa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] using
      Nat.fib_add_two (n := n - 2)
  have hsmall : Nat.fib (j - 1) * Nat.fib (n - j) ≤ Nat.fib (n - 2) := by
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · simp
    · have hadd2 := Nat.fib_add (j - 2) (n - j - 1)
      have hrew : Nat.fib (n - 2) =
          Nat.fib (j - 2) * Nat.fib (n - j - 1) + Nat.fib (j - 1) * Nat.fib (n - j) := by
        simpa [show j - 2 + (n - j - 1) + 1 = n - 2 by omega,
          show j - 2 + 1 = j - 1 by omega,
          show n - j - 1 + 1 = n - j by omega] using hadd2
      omega
  omega

/-- Every integer `1 ≤ k < F_{n + 1}` (`n ≥ 2`) lies in a unique Fibonacci interval
`F_j ≤ k < F_{j + 1}` with `2 ≤ j ≤ n`. -/
theorem exists_fib_bracket {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < Nat.fib (n + 1)) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ Nat.fib j ≤ k ∧ k < Nat.fib (j + 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  clear hn
  induction m with
  | zero =>
      refine ⟨2, le_rfl, le_rfl, ?_, hkn⟩
      have hf2 : Nat.fib 2 = 1 := by decide
      omega
  | succ t ih =>
      by_cases hlt : k < Nat.fib (t + 2 + 1)
      · rcases ih hlt with ⟨j, hj2, hjn, hlo, hhi⟩
        exact ⟨j, hj2, by omega, hlo, hhi⟩
      · exact ⟨t + 3, by omega, le_rfl, not_lt.mp hlt, hkn⟩

/-- **1-Step Fibonacci Linear-Form Product Bound**:
For every `n ≥ 2`, `1 ≤ k < F_{n + 1}`, and `m ∈ ℤ`,
`F_{n - 1} ≤ k · |k · F_n - m · F_{n + 1}|`. -/
theorem fib_linear_form_mul_ge {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k < Nat.fib (n + 1)) (m : ℤ) :
    (Nat.fib (n - 1) : ℤ) ≤
      (k : ℤ) * |(k : ℤ) * (Nat.fib n : ℤ) - m * (Nat.fib (n + 1) : ℤ)| := by
  rcases exists_fib_bracket hn hk1 hkn with ⟨j, hj2, hjn, hfj_le, hk_lt⟩
  set u : ℤ := (-1 : ℤ) ^ j * (m * (Nat.fib (j + 1) : ℤ) - (k : ℤ) * (Nat.fib j : ℤ))
  set v : ℤ := (-1 : ℤ) ^ j * ((k : ℤ) * (Nat.fib (j - 1) : ℤ) - m * (Nat.fib j : ℤ))
  have hsq_sign : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
    rw [← pow_add, show j + j = 2 * j by ring, pow_mul]
    norm_num
  have hcass := fib_cassini_int (j := j) (by omega)
  have hm_eq : m = u * (Nat.fib (j - 1) : ℤ) + v * (Nat.fib j : ℤ) := by
    calc
      m = m * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) := by rw [hsq_sign, mul_one]
      _ = m * ((-1 : ℤ) ^ j *
            ((Nat.fib (j - 1) : ℤ) * (Nat.fib (j + 1) : ℤ) - (Nat.fib j : ℤ) ^ 2)) := by
              rw [hcass]
      _ = u * (Nat.fib (j - 1) : ℤ) + v * (Nat.fib j : ℤ) := by dsimp [u, v]; ring
  have hk_eq : (k : ℤ) = u * (Nat.fib j : ℤ) + v * (Nat.fib (j + 1) : ℤ) := by
    calc
      (k : ℤ) = (k : ℤ) * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) := by rw [hsq_sign, mul_one]
      _ = (k : ℤ) * ((-1 : ℤ) ^ j *
            ((Nat.fib (j - 1) : ℤ) * (Nat.fib (j + 1) : ℤ) - (Nat.fib j : ℤ) ^ 2)) := by
              rw [hcass]
      _ = u * (Nat.fib j : ℤ) + v * (Nat.fib (j + 1) : ℤ) := by dsimp [u, v]; ring
  clear_value u v
  have hoc1 : (Nat.fib j : ℤ) * (Nat.fib n : ℤ) -
      (Nat.fib (j - 1) : ℤ) * (Nat.fib (n + 1) : ℤ) =
      (-1 : ℤ) ^ (j + 1) * (Nat.fib (n - j + 1) : ℤ) := by
    simpa [show j + (n - j) = n by omega] using fib_ocagne_int (j := j) (by omega) (n - j)
  have hoc2 : (Nat.fib (j + 1) : ℤ) * (Nat.fib n : ℤ) -
      (Nat.fib j : ℤ) * (Nat.fib (n + 1) : ℤ) =
      -((-1 : ℤ) ^ (j + 1)) * (Nat.fib (n - j) : ℤ) := by
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · simp [mul_comm]
    · have h := fib_ocagne_int (j := j + 1) (by omega) (n - j - 1)
      have hpow : (-1 : ℤ) ^ (j + 1 + 1) = -((-1 : ℤ) ^ (j + 1)) := by
        rw [pow_succ]; ring
      simpa [show j + 1 - 1 = j by omega,
        show j + 1 + (n - j - 1) = n by omega,
        show n - j - 1 + 1 = n - j by omega, hpow] using h
  have hs_eq : (k : ℤ) * (Nat.fib n : ℤ) - m * (Nat.fib (n + 1) : ℤ) =
      (-1 : ℤ) ^ (j + 1) * (u * (Nat.fib (n - j + 1) : ℤ) - v * (Nat.fib (n - j) : ℤ)) := by
    calc
      (k : ℤ) * (Nat.fib n : ℤ) - m * (Nat.fib (n + 1) : ℤ)
          = (u * (Nat.fib j : ℤ) + v * (Nat.fib (j + 1) : ℤ)) * (Nat.fib n : ℤ) -
              (u * (Nat.fib (j - 1) : ℤ) + v * (Nat.fib j : ℤ)) * (Nat.fib (n + 1) : ℤ) := by
                rw [hk_eq, hm_eq]
      _ = u * ((Nat.fib j : ℤ) * (Nat.fib n : ℤ) -
              (Nat.fib (j - 1) : ℤ) * (Nat.fib (n + 1) : ℤ)) +
            v * ((Nat.fib (j + 1) : ℤ) * (Nat.fib n : ℤ) -
              (Nat.fib j : ℤ) * (Nat.fib (n + 1) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (j + 1) *
            (u * (Nat.fib (n - j + 1) : ℤ) - v * (Nat.fib (n - j) : ℤ)) := by
              rw [hoc1, hoc2]; ring
  have habs_sign : |(-1 : ℤ) ^ (j + 1)| = 1 := by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have habs_s : |(k : ℤ) * (Nat.fib n : ℤ) - m * (Nat.fib (n + 1) : ℤ)| =
      |u * (Nat.fib (n - j + 1) : ℤ) - v * (Nat.fib (n - j) : ℤ)| := by
    rw [hs_eq, abs_mul, habs_sign, one_mul]
  have hfj_pos : (1 : ℤ) ≤ (Nat.fib j : ℤ) := by
    have : 1 ≤ Nat.fib j := by
      have hm := Nat.fib_mono hj2
      have hf2 : Nat.fib 2 = 1 := by decide
      omega
    exact_mod_cast this
  have hfj1_pos : (2 : ℤ) ≤ (Nat.fib (j + 1) : ℤ) := by
    have : 2 ≤ Nat.fib (j + 1) := by
      have hm := Nat.fib_mono (show 3 ≤ j + 1 by omega)
      have hf3 : Nat.fib 3 = 2 := by decide
      omega
    exact_mod_cast this
  have hkj_lo : (Nat.fib j : ℤ) ≤ u * (Nat.fib j : ℤ) + v * (Nat.fib (j + 1) : ℤ) := by
    rw [← hk_eq]; exact_mod_cast hfj_le
  have hkj_hi : u * (Nat.fib j : ℤ) + v * (Nat.fib (j + 1) : ℤ) < (Nat.fib (j + 1) : ℤ) := by
    rw [← hk_eq]; exact_mod_cast hk_lt
  have hfnj1_nonneg : (0 : ℤ) ≤ (Nat.fib (n - j + 1) : ℤ) := Nat.cast_nonneg _
  have hfnj_nonneg : (0 : ℤ) ≤ (Nat.fib (n - j) : ℤ) := Nat.cast_nonneg _
  have habs_ge : (Nat.fib (n - j + 1) : ℤ) ≤
      |u * (Nat.fib (n - j + 1) : ℤ) - v * (Nat.fib (n - j) : ℤ)| := by
    by_cases hu : 1 ≤ u
    · have hv : v ≤ 0 := by
        by_contra hnot
        have hv1 : 1 ≤ v := by omega
        have h1 : (Nat.fib j : ℤ) ≤ u * (Nat.fib j : ℤ) :=
          le_mul_of_one_le_left (by omega) hu
        have h2 : (Nat.fib (j + 1) : ℤ) ≤ v * (Nat.fib (j + 1) : ℤ) :=
          le_mul_of_one_le_left (by omega) hv1
        linarith
      have hterm1 : (Nat.fib (n - j + 1) : ℤ) ≤ u * (Nat.fib (n - j + 1) : ℤ) :=
        le_mul_of_one_le_left hfnj1_nonneg hu
      have hterm2 : 0 ≤ -v * (Nat.fib (n - j) : ℤ) :=
        mul_nonneg (by omega) hfnj_nonneg
      have hnonneg : 0 ≤ u * (Nat.fib (n - j + 1) : ℤ) - v * (Nat.fib (n - j) : ℤ) := by
        linarith
      rw [abs_of_nonneg hnonneg]
      linarith
    · have hu_le : u ≤ 0 := by omega
      have hv_ge : 1 ≤ v := by
        by_contra hnot
        have hv0 : v ≤ 0 := by omega
        have h1 : u * (Nat.fib j : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu_le (by omega)
        have h2 : v * (Nat.fib (j + 1) : ℤ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hv0 (by omega)
        linarith
      have hu_neg : u ≤ -1 := by
        by_contra hnot
        have hu0 : u = 0 := by omega
        subst hu0
        have h2 : (Nat.fib (j + 1) : ℤ) ≤ v * (Nat.fib (j + 1) : ℤ) :=
          le_mul_of_one_le_left (by omega) hv_ge
        linarith
      have hterm1 : (Nat.fib (n - j + 1) : ℤ) ≤ (-u) * (Nat.fib (n - j + 1) : ℤ) :=
        le_mul_of_one_le_left hfnj1_nonneg (by omega)
      have hterm2 : 0 ≤ v * (Nat.fib (n - j) : ℤ) :=
        mul_nonneg (by omega) hfnj_nonneg
      have hnonpos : u * (Nat.fib (n - j + 1) : ℤ) - v * (Nat.fib (n - j) : ℤ) ≤ 0 := by
        linarith
      rw [abs_of_nonpos hnonpos]
      linarith
  rw [habs_s]
  calc
    (Nat.fib (n - 1) : ℤ)
        ≤ (Nat.fib j : ℤ) * (Nat.fib (n - j + 1) : ℤ) := by
          exact_mod_cast fib_mul_ge_pred hj2 hjn
    _ ≤ (k : ℤ) * |u * (Nat.fib (n - j + 1) : ℤ) - v * (Nat.fib (n - j) : ℤ)| := by
          exact mul_le_mul (by exact_mod_cast hfj_le) habs_ge hfnj1_nonneg (Nat.cast_nonneg k)

/-- **Symmetric Modular Fibonacci Product Bound**:
For every `n ≥ 2`, `1 ≤ k < F_{n + 1}`, and `m ∈ ℤ`,
`F_{n - 1} ≤ min(k, F_{n + 1} - k) · |k · F_n - m · F_{n + 1}|`. -/
theorem fib_symm_mul_ge {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k < Nat.fib (n + 1)) (m : ℤ) :
    (Nat.fib (n - 1) : ℤ) ≤
      (min k (Nat.fib (n + 1) - k) : ℕ) *
        |(k : ℤ) * (Nat.fib n : ℤ) - m * (Nat.fib (n + 1) : ℤ)| := by
  by_cases hle : k ≤ Nat.fib (n + 1) - k
  · rw [Nat.min_eq_left hle]
    exact fib_linear_form_mul_ge hn hk1 hkn m
  · rw [Nat.min_eq_right (le_of_not_ge hle)]
    set k' : ℕ := Nat.fib (n + 1) - k
    have hk'1 : 1 ≤ k' := by omega
    have hk'n : k' < Nat.fib (n + 1) := by omega
    have h := fib_linear_form_mul_ge hn hk'1 hk'n ((Nat.fib n : ℤ) - m)
    have hcast : (k' : ℤ) = (Nat.fib (n + 1) : ℤ) - (k : ℤ) := by
      dsimp [k']; omega
    have heq : |(k' : ℤ) * (Nat.fib n : ℤ) -
        ((Nat.fib n : ℤ) - m) * (Nat.fib (n + 1) : ℤ)| =
        |(k : ℤ) * (Nat.fib n : ℤ) - m * (Nat.fib (n + 1) : ℤ)| := by
      rw [hcast, ← abs_neg]
      congr 1
      ring
    simpa [heq] using h

/-- Exact nearest-integer distance of a reduced fraction `k / F` (`0 ≤ k ≤ F`, `1 ≤ F`):
`‖k / F‖ = min(k, F - k) / F`. -/
theorem nearestIntDist_nat_div_eq_min {k F : ℕ} (hF : 1 ≤ F) (hk : k ≤ F) :
    nearestIntDist ((k : ℝ) / (F : ℝ)) = (min k (F - k) : ℕ) / (F : ℝ) := by
  have hF_pos : (0 : ℝ) < (F : ℝ) := by positivity
  by_cases h2 : 2 * k ≤ F
  · have hmin : min k (F - k) = k := Nat.min_eq_left (by omega)
    rw [hmin]
    have hle_half : |(k : ℝ) / (F : ℝ) - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity),
        div_le_div_iff₀ hF_pos (by norm_num)]
      have h2r : (2 : ℝ) * (k : ℝ) ≤ (F : ℝ) := by exact_mod_cast h2
      linarith
    rw [nearestIntDist_eq_abs_sub_int_of_le_half hle_half, Int.cast_zero, sub_zero,
      abs_of_nonneg (by positivity)]
  · have hmin : min k (F - k) = F - k := Nat.min_eq_right (by omega)
    rw [hmin]
    have hsub_cast : ((F - k : ℕ) : ℝ) = (F : ℝ) - (k : ℝ) := Nat.cast_sub hk
    rw [hsub_cast]
    have hdiff : (k : ℝ) / (F : ℝ) - ((1 : ℤ) : ℝ) = -(((F : ℝ) - (k : ℝ)) / (F : ℝ)) := by
      rw [Int.cast_one]
      field_simp
      ring
    have hnonneg : 0 ≤ ((F : ℝ) - (k : ℝ)) / (F : ℝ) := by
      refine div_nonneg ?_ (le_of_lt hF_pos)
      have hkr : (k : ℝ) ≤ (F : ℝ) := by exact_mod_cast hk
      linarith
    have hle_half : |(k : ℝ) / (F : ℝ) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [hdiff, abs_neg, abs_of_nonneg hnonneg, div_le_div_iff₀ hF_pos (by norm_num)]
      have h2r : (F : ℝ) < (2 : ℝ) * (k : ℝ) := by
        have : F < 2 * k := by omega
        exact_mod_cast this
      linarith
    rw [nearestIntDist_eq_abs_sub_int_of_le_half hle_half, hdiff, abs_neg, abs_of_nonneg hnonneg]

/-- `nearestIntDist` respects integer congruences modulo `F`: if `u ≡ v [ZMOD F]` (`1 ≤ F`),
then `‖u / F‖ = ‖v / F‖`. -/
theorem nearestIntDist_int_div_congr {u v : ℤ} {F : ℕ} (hF : 1 ≤ F)
    (hmod : u ≡ v [ZMOD (F : ℤ)]) :
    nearestIntDist ((u : ℝ) / (F : ℝ)) = nearestIntDist ((v : ℝ) / (F : ℝ)) := by
  have hF_ne : (F : ℝ) ≠ 0 := by positivity
  rw [Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨t, ht⟩
  have hu : (u : ℝ) / (F : ℝ) = (v : ℝ) / (F : ℝ) - (t : ℝ) := by
    have htz : (v : ℝ) - (u : ℝ) = (F : ℝ) * (t : ℝ) := by exact_mod_cast ht
    field_simp
    linarith
  rw [hu, nearestIntDist_sub_int]

/-- **Exact Rational Fibonacci Torus Product Lower Bound**:
For every `r ≥ 1`, every integer pair `(a, b) ∈ ℤ²` satisfying `IsCoprime a (F_{2r + 1} : ℤ)` and
`F_{2r} · a ≡ b [ZMOD F_{2r + 1}]`, and every denominator `1 ≤ q < F_{2r + 1}`,
`F_{2r - 1} / F_{2r + 1}² ≤ ‖q · (a / F_{2r + 1})‖ · ‖q · (b / F_{2r + 1})‖`. -/
theorem fib_rational_torus_product_ge {r : ℕ} (hr : 1 ≤ r) {a b : ℤ}
    (hcop : IsCoprime a (Nat.fib (2 * r + 1) : ℤ))
    (hcong : (Nat.fib (2 * r) : ℤ) * a ≡ b [ZMOD (Nat.fib (2 * r + 1) : ℤ)])
    {q : ℕ} (hq1 : 1 ≤ q) (hqF : q < Nat.fib (2 * r + 1)) :
    (Nat.fib (2 * r - 1) : ℝ) / ((Nat.fib (2 * r + 1) : ℝ) ^ 2) ≤
      nearestIntDist ((q : ℝ) * ((a : ℝ) / (Nat.fib (2 * r + 1) : ℝ))) *
        nearestIntDist ((q : ℝ) * ((b : ℝ) / (Nat.fib (2 * r + 1) : ℝ))) := by
  set F : ℕ := Nat.fib (2 * r + 1)
  have hF2 : 2 ≤ F := by
    dsimp [F]
    have hm := Nat.fib_mono (show 3 ≤ 2 * r + 1 by omega)
    have hf3 : Nat.fib 3 = 2 := by decide
    omega
  have hF_pos : (0 : ℝ) < (F : ℝ) := by positivity
  have hFz_pos : (0 : ℤ) < (F : ℤ) := by omega
  set kz : ℤ := ((q : ℤ) * a) % (F : ℤ)
  have hkz_nonneg : 0 ≤ kz := Int.emod_nonneg _ (ne_of_gt hFz_pos)
  have hkz_lt : kz < (F : ℤ) := Int.emod_lt_of_pos _ hFz_pos
  set k : ℕ := kz.toNat
  have hk_cast : (k : ℤ) = kz := Int.toNat_of_nonneg hkz_nonneg
  have hk_lt_F : k < F := by omega
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    have hkz0 : kz = 0 := by omega
    have hdvd_qa : (F : ℤ) ∣ (q : ℤ) * a := Int.dvd_of_emod_eq_zero hkz0
    have hdvd_q : (F : ℤ) ∣ (q : ℤ) := by
      rw [mul_comm] at hdvd_qa
      exact hcop.symm.dvd_of_dvd_mul_left hdvd_qa
    have hdvd_qn : F ∣ q := Int.natCast_dvd_natCast.mp hdvd_q
    have hle_Fq : F ≤ q := Nat.le_of_dvd (by omega) hdvd_qn
    omega
  have hqa_mod : (q : ℤ) * a ≡ (k : ℤ) [ZMOD (F : ℤ)] := by
    rw [hk_cast]
    exact (Int.mod_modEq ((q : ℤ) * a) (F : ℤ)).symm
  have hqb_mod : (q : ℤ) * b ≡ (k : ℤ) * (Nat.fib (2 * r) : ℤ) [ZMOD (F : ℤ)] := by
    calc
      (q : ℤ) * b ≡ (q : ℤ) * ((Nat.fib (2 * r) : ℤ) * a) [ZMOD (F : ℤ)] :=
        hcong.symm.mul_left (q : ℤ)
      _ = ((q : ℤ) * a) * (Nat.fib (2 * r) : ℤ) := by ring
      _ ≡ (k : ℤ) * (Nat.fib (2 * r) : ℤ) [ZMOD (F : ℤ)] :=
        hqa_mod.mul_right (Nat.fib (2 * r) : ℤ)
  have hdist_a : nearestIntDist ((q : ℝ) * ((a : ℝ) / (F : ℝ))) =
      (min k (F - k) : ℕ) / (F : ℝ) := by
    rw [← mul_div_assoc]
    have h1 := nearestIntDist_int_div_congr (u := (q : ℤ) * a) (v := (k : ℤ))
      (F := F) (by omega) hqa_mod
    push_cast at h1
    rw [h1]
    exact nearestIntDist_nat_div_eq_min (by omega) (le_of_lt hk_lt_F)
  have hdist_b : nearestIntDist ((q : ℝ) * ((b : ℝ) / (F : ℝ))) =
      nearestIntDist ((((k : ℤ) * (Nat.fib (2 * r) : ℤ) : ℤ) : ℝ) / (F : ℝ)) := by
    rw [← mul_div_assoc]
    have h2 := nearestIntDist_int_div_congr (u := (q : ℤ) * b)
      (v := (k : ℤ) * (Nat.fib (2 * r) : ℤ)) (F := F) (by omega) hqb_mod
    simpa [Int.cast_mul, Int.cast_natCast] using h2
  set y : ℝ := (((k : ℤ) * (Nat.fib (2 * r) : ℤ) : ℤ) : ℝ) / (F : ℝ)
  set m : ℤ := round y
  have hy_dist : nearestIntDist y =
      |((k : ℤ) * (Nat.fib (2 * r) : ℤ) - m * (F : ℤ) : ℤ)| / (F : ℝ) := by
    unfold nearestIntDist
    change |y - (m : ℝ)| = _
    have hid : y - (m : ℝ) =
        (((k : ℤ) * (Nat.fib (2 * r) : ℤ) - m * (F : ℤ) : ℤ) : ℝ) / (F : ℝ) := by
      dsimp [y]
      push_cast
      field_simp
    rw [hid, abs_div, abs_of_pos hF_pos]
    push_cast
    rfl
  rw [hdist_a, hdist_b]
  change (Nat.fib (2 * r - 1) : ℝ) / ((F : ℝ) ^ 2) ≤
    ((min k (F - k) : ℕ) / (F : ℝ)) * nearestIntDist y
  rw [hy_dist, div_mul_div_comm, ← sq, div_le_div_iff_of_pos_right (sq_pos_of_pos hF_pos)]
  have hmain := fib_symm_mul_ge (n := 2 * r) (k := k) (by omega) hk_pos
    (by simpa [F] using hk_lt_F) m
  have hmain_r : (Nat.fib (2 * r - 1) : ℝ) ≤
      (min k (F - k) : ℕ) *
        |(((k : ℤ) * (Nat.fib (2 * r) : ℤ) - m * (F : ℤ) : ℤ) : ℝ)| := by
    simpa [F, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
      (show ((Nat.fib (2 * r - 1) : ℤ) : ℝ) ≤
        (((min k (Nat.fib (2 * r + 1) - k) : ℕ) *
          |(k : ℤ) * (Nat.fib (2 * r) : ℤ) - m * (Nat.fib (2 * r + 1) : ℤ)| : ℤ) : ℝ) from by
        exact_mod_cast hmain)
  simpa [Int.cast_abs] using hmain_r

/-- **Exact Attainment of the Finite-Scale Rational Fibonacci Torus Product**:
For every `r ≥ 1` and every `(a, b) ∈ ℤ²` with `IsCoprime a (F_{2r + 1} : ℤ)` and
`F_{2r} · a ≡ b [ZMOD F_{2r + 1}]`,
`uniformLittlewoodMinNat (F_{2r + 1} - 1) (a / F_{2r + 1}) (b / F_{2r + 1}) = F_{2r - 1} / F_{2r + 1}²`. -/
theorem uniformLittlewoodMinNat_fib_rational_eq {r : ℕ} (hr : 1 ≤ r) {a b : ℤ}
    (hcop : IsCoprime a (Nat.fib (2 * r + 1) : ℤ))
    (hcong : (Nat.fib (2 * r) : ℤ) * a ≡ b [ZMOD (Nat.fib (2 * r + 1) : ℤ)]) :
    uniformLittlewoodMinNat (Nat.fib (2 * r + 1) - 1)
      ((a : ℝ) / (Nat.fib (2 * r + 1) : ℝ))
      ((b : ℝ) / (Nat.fib (2 * r + 1) : ℝ)) =
      (Nat.fib (2 * r - 1) : ℝ) / ((Nat.fib (2 * r + 1) : ℝ) ^ 2) := by
  set F : ℕ := Nat.fib (2 * r + 1)
  have hF2 : 2 ≤ F := by
    dsimp [F]
    have hm := Nat.fib_mono (show 3 ≤ 2 * r + 1 by omega)
    have hf3 : Nat.fib 3 = 2 := by decide
    omega
  have hN1 : 1 ≤ F - 1 := by omega
  apply le_antisymm
  · rcases hcop with ⟨u, v, huv⟩
    have hFz_pos : (0 : ℤ) < (F : ℤ) := by omega
    set qz : ℤ := u % (F : ℤ)
    have hqz_nonneg : 0 ≤ qz := Int.emod_nonneg u (ne_of_gt hFz_pos)
    have hqz_lt : qz < (F : ℤ) := Int.emod_lt_of_pos u hFz_pos
    set q : ℕ := qz.toNat
    have hq_cast : (q : ℤ) = qz := Int.toNat_of_nonneg hqz_nonneg
    have hqa_mod : (q : ℤ) * a ≡ 1 [ZMOD (F : ℤ)] := by
      have hu_mod : (q : ℤ) ≡ u [ZMOD (F : ℤ)] := by
        rw [hq_cast]; exact Int.mod_modEq u (F : ℤ)
      calc
        (q : ℤ) * a ≡ u * a [ZMOD (F : ℤ)] := hu_mod.mul_right a
        _ ≡ 1 [ZMOD (F : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨v, ?_⟩
          linarith [huv]
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have hq_eq0 : q = 0 := by omega
      rw [hq_eq0, Nat.cast_zero, zero_mul, Int.modEq_iff_dvd] at hqa_mod
      rcases hqa_mod with ⟨t, ht⟩
      have hFt : (F : ℤ) ∣ 1 := ⟨t, by linarith⟩
      have : F ≤ 1 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hFt)
      omega
    have hq_le : q ≤ F - 1 := by omega
    have hle := uniformLittlewoodMinNat_le_of_mem hq1 hq_le
      ((a : ℝ) / (F : ℝ)) ((b : ℝ) / (F : ℝ))
    have hqb_mod : (q : ℤ) * b ≡ (Nat.fib (2 * r) : ℤ) [ZMOD (F : ℤ)] := by
      calc
        (q : ℤ) * b ≡ (q : ℤ) * ((Nat.fib (2 * r) : ℤ) * a) [ZMOD (F : ℤ)] :=
          hcong.symm.mul_left (q : ℤ)
        _ = ((q : ℤ) * a) * (Nat.fib (2 * r) : ℤ) := by ring
        _ ≡ 1 * (Nat.fib (2 * r) : ℤ) [ZMOD (F : ℤ)] :=
          hqa_mod.mul_right (Nat.fib (2 * r) : ℤ)
        _ = (Nat.fib (2 * r) : ℤ) := one_mul _
    have hda : nearestIntDist ((q : ℝ) * ((a : ℝ) / (F : ℝ))) = 1 / (F : ℝ) := by
      rw [← mul_div_assoc]
      have h1 := nearestIntDist_int_div_congr (u := (q : ℤ) * a) (v := 1)
        (F := F) (by omega) hqa_mod
      push_cast at h1
      rw [h1]
      have hmin1 : min 1 (F - 1) = 1 := Nat.min_eq_left (by omega)
      simpa [hmin1] using nearestIntDist_nat_div_eq_min (k := 1) (F := F) (by omega) (by omega)
    have hdb : nearestIntDist ((q : ℝ) * ((b : ℝ) / (F : ℝ))) =
        (Nat.fib (2 * r - 1) : ℝ) / (F : ℝ) := by
      rw [← mul_div_assoc]
      have h2 := nearestIntDist_int_div_congr (u := (q : ℤ) * b)
        (v := (Nat.fib (2 * r) : ℤ)) (F := F) (by omega) hqb_mod
      push_cast at h2
      rw [h2]
      have hF_split : F = Nat.fib (2 * r - 1) + Nat.fib (2 * r) := by
        dsimp [F]
        simpa [show 2 * r - 1 + 2 = 2 * r + 1 by omega,
          show 2 * r - 1 + 1 = 2 * r by omega] using Nat.fib_add_two (n := 2 * r - 1)
      have hle_fib : Nat.fib (2 * r - 1) ≤ Nat.fib (2 * r) :=
        Nat.fib_mono (by omega)
      have hmin_fib : min (Nat.fib (2 * r)) (F - Nat.fib (2 * r)) = Nat.fib (2 * r - 1) := by
        rw [show F - Nat.fib (2 * r) = Nat.fib (2 * r - 1) by omega]
        exact Nat.min_eq_right hle_fib
      simpa [hmin_fib] using nearestIntDist_nat_div_eq_min
        (k := Nat.fib (2 * r)) (F := F) (by omega) (by omega)
    refine hle.trans_eq ?_
    rw [hda, hdb, div_mul_div_comm, one_mul, ← sq]
  · simp only [uniformLittlewoodMinNat, hN1, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_Icc]
    intro q ⟨hq1, hq_le⟩
    exact fib_rational_torus_product_ge hr hcop hcong hq1 (by omega)

/-! ## Section 2: Inclusion-Exclusion Sublinear Coprime Shift -/

/-- In any interval `[L, U)` of length `U - L ≤ m` (`m ≥ 1`), an arithmetic progression
`a₀ + j · d` with `gcd(d, m) = 1` contains at most one multiple of `m`. -/
private theorem card_filter_dvd_ap_Ico_le_one {m a0 d L U : ℕ}
    (hcop : Nat.Coprime d m) (hlen : U ≤ L + m) :
    ((Finset.Ico L U).filter (fun j => m ∣ a0 + j * d)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro j1 hj1 j2 hj2
  rw [Finset.mem_filter, Finset.mem_Ico] at hj1 hj2
  rcases le_total j1 j2 with hle | hle
  · have hsub : (a0 + j2 * d) - (a0 + j1 * d) = (j2 - j1) * d := by
      have hmul : j1 * d ≤ j2 * d := Nat.mul_le_mul_right d hle
      have hdiff : j2 * d - j1 * d = (j2 - j1) * d := (Nat.sub_mul j2 j1 d).symm
      omega
    have hdvd : m ∣ (j2 - j1) * d := by
      rw [← hsub]
      exact Nat.dvd_sub hj2.2 hj1.2
    have hdvd_diff : m ∣ j2 - j1 := hcop.symm.dvd_of_dvd_mul_right hdvd
    by_contra hne
    have hpos : 0 < j2 - j1 := by omega
    have hm_le : m ≤ j2 - j1 := Nat.le_of_dvd hpos hdvd_diff
    omega
  · have hsub : (a0 + j1 * d) - (a0 + j2 * d) = (j1 - j2) * d := by
      have hmul : j2 * d ≤ j1 * d := Nat.mul_le_mul_right d hle
      have hdiff : j1 * d - j2 * d = (j1 - j2) * d := (Nat.sub_mul j1 j2 d).symm
      omega
    have hdvd : m ∣ (j1 - j2) * d := by
      rw [← hsub]
      exact Nat.dvd_sub hj1.2 hj2.2
    have hdvd_diff : m ∣ j1 - j2 := hcop.symm.dvd_of_dvd_mul_right hdvd
    by_contra hne
    have hpos : 0 < j1 - j2 := by omega
    have hm_le : m ≤ j1 - j2 := Nat.le_of_dvd hpos hdvd_diff
    omega

/-- In every full block `[k m, (k + 1) m)` (`m ≥ 1`, `gcd(d, m) = 1`), `a₀ + j · d` contains
exactly one multiple of `m`. -/
private theorem card_filter_dvd_ap_block_eq_one {m a0 d k : ℕ}
    (hm : 1 ≤ m) (hcop : Nat.Coprime d m) :
    ((Finset.Ico (k * m) ((k + 1) * m)).filter (fun j => m ∣ a0 + j * d)).card = 1 := by
  apply le_antisymm
  · exact card_filter_dvd_ap_Ico_le_one hcop (by rw [add_mul, one_mul])
  · rw [Finset.one_le_card]
    let g : Fin m → Fin m := fun i =>
      ⟨(a0 + (k * m + i.1) * d) % m, Nat.mod_lt _ (by omega)⟩
    have hinj : Function.Injective g := by
      intro i1 i2 hgi
      have hmod : (a0 + (k * m + i1.1) * d) % m = (a0 + (k * m + i2.1) * d) % m :=
        congrArg Fin.val hgi
      ext
      rcases le_total i1.1 i2.1 with hle | hle
      · have hle_val : a0 + (k * m + i1.1) * d ≤ a0 + (k * m + i2.1) * d := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a0
        have hdvd : m ∣ (a0 + (k * m + i2.1) * d) - (a0 + (k * m + i1.1) * d) :=
          (Nat.modEq_iff_dvd' hle_val).mp hmod
        have hsub : (a0 + (k * m + i2.1) * d) - (a0 + (k * m + i1.1) * d) =
            (i2.1 - i1.1) * d := by
          have h1 : (k * m + i2.1) * d - (k * m + i1.1) * d = (i2.1 - i1.1) * d := by
            rw [← Nat.sub_mul]
            congr 1
            omega
          omega
        rw [hsub] at hdvd
        have hdvd_diff : m ∣ i2.1 - i1.1 := hcop.symm.dvd_of_dvd_mul_right hdvd
        by_contra hne
        have hm_le : m ≤ i2.1 - i1.1 := Nat.le_of_dvd (by omega) hdvd_diff
        omega
      · have hle_val : a0 + (k * m + i2.1) * d ≤ a0 + (k * m + i1.1) * d := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a0
        have hdvd : m ∣ (a0 + (k * m + i1.1) * d) - (a0 + (k * m + i2.1) * d) :=
          (Nat.modEq_iff_dvd' hle_val).mp hmod.symm
        have hsub : (a0 + (k * m + i1.1) * d) - (a0 + (k * m + i2.1) * d) =
            (i1.1 - i2.1) * d := by
          have h1 : (k * m + i1.1) * d - (k * m + i2.1) * d = (i1.1 - i2.1) * d := by
            rw [← Nat.sub_mul]
            congr 1
            omega
          omega
        rw [hsub] at hdvd
        have hdvd_diff : m ∣ i1.1 - i2.1 := hcop.symm.dvd_of_dvd_mul_right hdvd
        by_contra hne
        have hm_le : m ≤ i1.1 - i2.1 := Nat.le_of_dvd (by omega) hdvd_diff
        omega
    have hsurj : Function.Surjective g := Finite.surjective_of_injective hinj
    rcases hsurj ⟨0, by omega⟩ with ⟨i, hi⟩
    refine ⟨k * m + i.1, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by rw [add_mul, one_mul]; omega⟩, ?_⟩
    exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val hi)

private theorem card_filter_dvd_ap_mul {m a0 d : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime d m)
    (q : ℕ) :
    ((Finset.range (q * m)).filter (fun j => m ∣ a0 + j * d)).card = q := by
  induction q with
  | zero => simp
  | succ k ih =>
      have hunion : Finset.range ((k + 1) * m) =
          Finset.range (k * m) ∪ Finset.Ico (k * m) ((k + 1) * m) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have hkm : k * m ≤ (k + 1) * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hdisj : Disjoint (Finset.range (k * m)) (Finset.Ico (k * m) ((k + 1) * m)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rw [Finset.mem_Ico] at hj2
        omega
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih, card_filter_dvd_ap_block_eq_one hm hcop]

/-- Over `[0, X)`, the number of `j < X` with `m ∣ a₀ + j d` (`m ≥ 1`, `gcd(d, m) = 1`) lies in
`[X / m, X / m + 1]`. -/
private theorem card_filter_dvd_ap_bounds {m a0 d : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime d m)
    (X : ℕ) :
    X / m ≤ ((Finset.range X).filter (fun j => m ∣ a0 + j * d)).card ∧
      ((Finset.range X).filter (fun j => m ∣ a0 + j * d)).card ≤ X / m + 1 := by
  set q : ℕ := X / m
  have hle_qm : q * m ≤ X := Nat.div_mul_le_self X m
  have hunion : Finset.range X = Finset.range (q * m) ∪ Finset.Ico (q * m) X := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (q * m)) (Finset.Ico (q * m) X) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ico] at hj2
    omega
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    card_filter_dvd_ap_mul hm hcop q]
  have hrem_lt : X < q * m + m := by
    have hdiv := Nat.div_add_mod X m
    have hlt := Nat.mod_lt X (by omega : 0 < m)
    have hcomm : m * (X / m) = q * m := mul_comm m (X / m)
    omega
  have hrem_card : ((Finset.Ico (q * m) X).filter (fun j => m ∣ a0 + j * d)).card ≤ 1 :=
    card_filter_dvd_ap_Ico_le_one hcop (le_of_lt hrem_lt)
  omega

private theorem coprime_prod_right {α : Type*} (s : Finset α) (f : α → ℕ) (d : ℕ)
    (h : ∀ x ∈ s, Nat.Coprime d (f x)) :
    Nat.Coprime d (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul_right
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- A product of distinct primes divides `z` if and only if each prime in the set divides `z`. -/
private theorem prod_primes_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) (z : ℕ) :
    (∏ p ∈ T, p) ∣ z ↔ ∀ p ∈ T, p ∣ z := by
  induction T using Finset.induction with
  | empty => simp
  | insert p0 T hp0 ih =>
      have hp0_prime : Nat.Prime p0 := hT p0 (Finset.mem_insert_self p0 T)
      have hT' : ∀ q ∈ T, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp0]
      have hcop : Nat.Coprime p0 (∏ q ∈ T, q) := by
        refine coprime_prod_right T (fun q => q) p0 fun q hq => ?_
        rw [hp0_prime.coprime_iff_not_dvd]
        intro hdvd
        have hq_prime : Nat.Prime q := hT' q hq
        have heq : q = p0 := (hq_prime.dvd_iff_eq hp0_prime.ne_one).mp hdvd
        exact hp0 (heq ▸ hq)
      constructor
      · intro hdvd q hq
        rcases Finset.mem_insert.mp hq with hqp | hqT
        · rw [hqp]; exact (dvd_mul_right p0 _).trans hdvd
        · exact (ih hT').mp ((dvd_mul_left _ p0).trans hdvd) q hqT
      · intro hall
        exact hcop.mul_dvd_of_dvd_of_dvd (hall p0 (Finset.mem_insert_self p0 T))
          ((ih hT').mpr fun q hq => hall q (Finset.mem_insert_of_mem hq))

/-- Algebraic expansion of `∏_{x ∈ S} (1 - f x)` over `S.powerset`. -/
private theorem sum_powerset_neg_one_mul_prod {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℤ) :
    (∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * (∏ x ∈ T, f x)) = ∏ x ∈ S, (1 - f x) := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.powerset_insert, Finset.prod_insert ha]
      have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_powerset] at hT1
        rw [Finset.mem_image] at hT2
        rcases hT2 with ⟨U, _, rfl⟩
        exact ha (hT1 (Finset.mem_insert_self a U))
      rw [Finset.sum_union hdisj]
      have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset α)) := by
        intro U1 hU1 U2 hU2 heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hU1 hU2
        have ha1 : a ∉ U1 := fun h => ha (hU1 h)
        have ha2 : a ∉ U2 := fun h => ha (hU2 h)
        have h1 : (insert a U1).erase a = U1 := Finset.erase_insert ha1
        have h2 : (insert a U2).erase a = U2 := Finset.erase_insert ha2
        rw [← h1, ← h2, heq]
      rw [Finset.sum_image hinj]
      have himg : (∑ U ∈ S.powerset,
          (-1 : ℤ) ^ (insert a U).card * (∏ x ∈ insert a U, f x)) =
          (-f a) * (∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card * (∏ x ∈ U, f x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        rw [Finset.card_insert_of_notMem haU, Finset.prod_insert haU, pow_succ]
        ring
      rw [himg, ih]
      ring

/-- Algebraic expansion of `∏_{p ∈ S} (p - 1)` over complementary subset products. -/
private theorem sum_powerset_neg_one_mul_compl_prod (S : Finset ℕ) :
    (∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * (∏ p ∈ S \ T, (p : ℤ))) =
      ∏ p ∈ S, ((p : ℤ) - 1) := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.powerset_insert, Finset.prod_insert ha]
      have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_powerset] at hT1
        rw [Finset.mem_image] at hT2
        rcases hT2 with ⟨U, _, rfl⟩
        exact ha (hT1 (Finset.mem_insert_self a U))
      rw [Finset.sum_union hdisj]
      have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset ℕ)) := by
        intro U1 hU1 U2 hU2 heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hU1 hU2
        have ha1 : a ∉ U1 := fun h => ha (hU1 h)
        have ha2 : a ∉ U2 := fun h => ha (hU2 h)
        rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, heq]
      rw [Finset.sum_image hinj]
      have hleft : (∑ T ∈ S.powerset,
          (-1 : ℤ) ^ T.card * (∏ p ∈ insert a S \ T, (p : ℤ))) =
          (a : ℤ) * (∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * (∏ p ∈ S \ T, (p : ℤ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        have hsdiff : insert a S \ T = insert a (S \ T) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hxT⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hxT⟩
          · rintro (rfl | ⟨hxS, hxT⟩)
            · exact ⟨Or.inl rfl, haT⟩
            · exact ⟨Or.inr hxS, hxT⟩
        have haST : a ∉ S \ T := fun h => ha (Finset.mem_sdiff.mp h).1
        rw [hsdiff, Finset.prod_insert haST]
        ring
      have hright : (∑ U ∈ S.powerset,
          (-1 : ℤ) ^ (insert a U).card * (∏ p ∈ insert a S \ insert a U, (p : ℤ))) =
          -(∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card * (∏ p ∈ S \ U, (p : ℤ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun U hU => ?_
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        have hsdiff : insert a S \ insert a U = S \ U := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hxU⟩
            · exact False.elim (hxU (Or.inl rfl))
            · exact ⟨hxS, fun h => hxU (Or.inr h)⟩
          · rintro ⟨hxS, hxU⟩
            refine ⟨Or.inr hxS, ?_⟩
            rintro (rfl | h)
            · exact ha hxS
            · exact hxU h
        rw [Finset.card_insert_of_notMem haU, hsdiff, pow_succ]
        ring
      rw [hleft, hright, ih]
      ring

/-- Inclusion-exclusion lower bound on `{j < X | ∀ p ∈ S, ¬ p ∣ a₀ + j d}`:
`X · ∏_{p ∈ S} (p - 1) - 2^{|S|} · ∏_{p ∈ S} p ≤ (∏_{p ∈ S} p) · card`. -/
private theorem sieve_coprime_count_lower_bound {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) {a0 d : ℕ} (hd : ∀ p ∈ S, ¬ p ∣ d) (X : ℕ) :
    (X : ℤ) * (∏ p ∈ S, ((p : ℤ) - 1)) - (2 : ℤ) ^ S.card * (∏ p ∈ S, (p : ℤ)) ≤
      (∏ p ∈ S, (p : ℤ)) *
        (((Finset.range X).filter (fun j => ∀ p ∈ S, ¬ p ∣ a0 + j * d)).card : ℤ) := by
  set R : ℤ := ∏ p ∈ S, (p : ℤ)
  have hpoint : ∀ z : ℕ,
      (if ∀ p ∈ S, ¬ p ∣ z then (1 : ℤ) else 0) =
        ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * (if (∏ p ∈ T, p) ∣ z then (1 : ℤ) else 0) := by
    intro z
    classical
    have h1 := sum_powerset_neg_one_mul_prod S (fun p => if p ∣ z then (1 : ℤ) else 0)
    have hprod_rhs : (∏ p ∈ S, (1 - if p ∣ z then (1 : ℤ) else 0)) =
        if ∀ p ∈ S, ¬ p ∣ z then (1 : ℤ) else 0 := by
      split_ifs with hall
      · refine Finset.prod_eq_one fun p hp => ?_
        have hnot : ¬ p ∣ z := hall p hp
        simp [hnot]
      · have hex : ∃ p ∈ S, p ∣ z := by
          by_contra hno
          exact hall fun p hp hpz => hno ⟨p, hp, hpz⟩
        rcases hex with ⟨p, hpS, hpz⟩
        refine Finset.prod_eq_zero hpS ?_
        simp [hpz]
    rw [← hprod_rhs, ← h1]
    refine Finset.sum_congr rfl fun T hT => ?_
    congr 1
    have hT_prime : ∀ p ∈ T, Nat.Prime p := fun p hp => hS p (Finset.mem_powerset.mp hT hp)
    have hiff := prod_primes_dvd_iff hT_prime z
    by_cases hall : ∀ p ∈ T, p ∣ z
    · have hdvd : (∏ p ∈ T, p) ∣ z := hiff.mpr hall
      have hprod1 : (∏ x ∈ T, (if x ∣ z then (1 : ℤ) else 0)) = 1 :=
        Finset.prod_eq_one fun p hp => by simp [hall p hp]
      simp [hdvd, hprod1]
    · have hndvd : ¬ (∏ p ∈ T, p) ∣ z := fun h => hall (hiff.mp h)
      have hex : ∃ p ∈ T, ¬ p ∣ z := by
        by_contra hno
        exact hall fun p hp => by_contra fun hpz => hno ⟨p, hp, hpz⟩
      rcases hex with ⟨p, hpT, hpz⟩
      have hprod0 : (∏ x ∈ T, (if x ∣ z then (1 : ℤ) else 0)) = 0 :=
        Finset.prod_eq_zero hpT (by simp [hpz])
      simp [hndvd, hprod0]
  have hcard_eq :
      (((Finset.range X).filter (fun j => ∀ p ∈ S, ¬ p ∣ a0 + j * d)).card : ℤ) =
        ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card *
          (((Finset.range X).filter (fun j => (∏ p ∈ T, p) ∣ a0 + j * d)).card : ℤ) := by
    have hc1 : (((Finset.range X).filter (fun j => ∀ p ∈ S, ¬ p ∣ a0 + j * d)).card : ℤ) =
        ∑ j ∈ Finset.range X, (if ∀ p ∈ S, ¬ p ∣ a0 + j * d then (1 : ℤ) else 0) := by
      simp [Finset.sum_boole]
    rw [hc1]
    calc
      (∑ j ∈ Finset.range X, (if ∀ p ∈ S, ¬ p ∣ a0 + j * d then (1 : ℤ) else 0))
          = ∑ j ∈ Finset.range X, ∑ T ∈ S.powerset,
              (-1 : ℤ) ^ T.card * (if (∏ p ∈ T, p) ∣ a0 + j * d then (1 : ℤ) else 0) := by
                refine Finset.sum_congr rfl fun j _ => hpoint (a0 + j * d)
      _ = ∑ T ∈ S.powerset, ∑ j ∈ Finset.range X,
            (-1 : ℤ) ^ T.card * (if (∏ p ∈ T, p) ∣ a0 + j * d then (1 : ℤ) else 0) :=
              Finset.sum_comm
      _ = ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card *
            (((Finset.range X).filter (fun j => (∏ p ∈ T, p) ∣ a0 + j * d)).card : ℤ) := by
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [← Finset.mul_sum]
              simp [Finset.sum_boole]
  rw [hcard_eq, Finset.mul_sum, ← sum_powerset_neg_one_mul_compl_prod S, Finset.mul_sum]
  have hpow_card : (2 : ℤ) ^ S.card * R = ∑ _T ∈ S.powerset, R := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_two]
  rw [hpow_card, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun T hT => ?_
  have hT_sub : T ⊆ S := Finset.mem_powerset.mp hT
  set mT : ℕ := ∏ p ∈ T, p
  set qT : ℕ := ∏ p ∈ S \ T, p
  have hR_split : R = (mT : ℤ) * (qT : ℤ) := by
    have hnat : (∏ p ∈ S \ T, p) * (∏ p ∈ T, p) = ∏ p ∈ S, p := Finset.prod_sdiff hT_sub
    have hz : ((∏ p ∈ S \ T, p : ℕ) : ℤ) * ((∏ p ∈ T, p : ℕ) : ℤ) =
        ((∏ p ∈ S, p : ℕ) : ℤ) := by exact_mod_cast hnat
    dsimp [R, mT, qT]
    push_cast at hz ⊢
    linarith [hz]
  have hmT_pos : 1 ≤ mT := by
    dsimp [mT]
    exact Finset.one_le_prod fun p hp => (hS p (hT_sub hp)).one_lt.le
  have hqT_nonneg : (0 : ℤ) ≤ (qT : ℤ) := Nat.cast_nonneg qT
  have hcop_dm : Nat.Coprime d mT := by
    dsimp [mT]
    refine coprime_prod_right T (fun p => p) d fun p hp => ?_
    rw [Nat.coprime_comm, (hS p (hT_sub hp)).coprime_iff_not_dvd]
    exact hd p (hT_sub hp)
  set cT : ℕ := ((Finset.range X).filter (fun j => mT ∣ a0 + j * d)).card
  have hb := card_filter_dvd_ap_bounds (a0 := a0) hmT_pos hcop_dm X
  have hcT_lo : (X : ℤ) - (mT : ℤ) ≤ (mT : ℤ) * (cT : ℤ) := by
    have hdiv_mod := Nat.div_add_mod X mT
    have hmod_lt := Nat.mod_lt X (by omega : 0 < mT)
    have hmul_le : mT * (X / mT) ≤ mT * cT := Nat.mul_le_mul_left mT hb.1
    omega
  have hcT_hi : (mT : ℤ) * (cT : ℤ) ≤ (X : ℤ) + (mT : ℤ) := by
    have h1 : mT * cT ≤ mT * (X / mT + 1) := Nat.mul_le_mul_left mT hb.2
    have h2 : mT * (X / mT) ≤ X := Nat.mul_div_le X mT
    have h3 : mT * (X / mT + 1) = mT * (X / mT) + mT := by ring
    omega
  have hR_nonneg : 0 ≤ R := by
    rw [hR_split]; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprod_qT : (∏ p ∈ S \ T, (p : ℤ)) = (qT : ℤ) := by
    dsimp [qT]; push_cast; rfl
  rw [hprod_qT]
  change (X : ℤ) * ((-1 : ℤ) ^ T.card * (qT : ℤ)) - R ≤
    R * ((-1 : ℤ) ^ T.card * (cT : ℤ))
  rcases Nat.even_or_odd' T.card with ⟨k, hk | hk⟩
  · have hsign : (-1 : ℤ) ^ T.card = 1 := by
      rw [hk, pow_mul]; norm_num
    rw [hsign, one_mul, one_mul, hR_split]
    have hmul : ((X : ℤ) - (mT : ℤ)) * (qT : ℤ) ≤ ((mT : ℤ) * (cT : ℤ)) * (qT : ℤ) :=
      mul_le_mul_of_nonneg_right hcT_lo hqT_nonneg
    linarith
  · have hsign : (-1 : ℤ) ^ T.card = -1 := by
      rw [hk, pow_add, pow_mul]; norm_num
    rw [hsign, hR_split]
    have hmul : ((mT : ℤ) * (cT : ℤ)) * (qT : ℤ) ≤ ((X : ℤ) + (mT : ℤ)) * (qT : ℤ) :=
      mul_le_mul_of_nonneg_right hcT_hi hqT_nonneg
    linarith

/-- Fourth-power prime product sieve inequality:
for every finite set of primes `S`, `16^{|S|} · (∏_{p ∈ S} p)³ ≤ 27⁴ · (∏_{p ∈ S} (p - 1))⁴`. -/
private theorem prime_fourth_pow_sieve_bound {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    16 ^ S.card * (∏ p ∈ S, p) ^ 3 ≤ 27 ^ 4 * (∏ p ∈ S, (p - 1)) ^ 4 := by
  set B : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}
  have hlarge : ∀ p : ℕ, Nat.Prime p → p ∉ B → 16 * p ^ 3 ≤ (p - 1) ^ 4 := by
    intro p hp hpB
    have hp23 : 23 ≤ p := by
      by_contra hlt
      have hmem : p ∈ Finset.Icc 2 22 := Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩
      have hcheck : ∀ q ∈ Finset.Icc 2 22, Nat.Prime q → q ∈ B := by
        dsimp [B]; decide
      exact hpB (hcheck p hmem hp)
    rcases Nat.exists_eq_add_of_le' hp23 with ⟨k, rfl⟩
    have hsub : k + 23 - 1 = k + 22 := by omega
    rw [hsub]
    have hid : (k + 22) ^ 4 =
        16 * (k + 23) ^ 3 + (k ^ 4 + 72 * k ^ 3 + 1800 * k ^ 2 + 17200 * k + 39584) := by ring
    omega
  have hsmall_ge : ∀ p ∈ B, (p - 1) ^ 4 ≤ 16 * p ^ 3 := by decide
  have hsmall_pos : ∀ p ∈ B, 1 ≤ (p - 1) ^ 4 := by decide
  have hB_const : (∏ p ∈ B, (16 * p ^ 3)) ≤ 27 ^ 4 * (∏ p ∈ B, ((p - 1) ^ 4)) := by decide
  have hSB : (∏ p ∈ S ∩ B, (16 * p ^ 3)) ≤ 27 ^ 4 * (∏ p ∈ S ∩ B, ((p - 1) ^ 4)) := by
    have hsub : S ∩ B ⊆ B := Finset.inter_subset_right
    have hcompl_pos : 0 < ∏ q ∈ B \ (S ∩ B), ((q - 1) ^ 4) := by
      refine Finset.prod_pos fun q hq => ?_
      have hqB : q ∈ B := (Finset.mem_sdiff.mp hq).1
      have h1 := hsmall_pos q hqB
      omega
    have hcompl_le : (∏ q ∈ B \ (S ∩ B), ((q - 1) ^ 4)) ≤
        ∏ q ∈ B \ (S ∩ B), (16 * q ^ 3) :=
      Finset.prod_le_prod fun q hq =>
        hsmall_ge q (Finset.mem_sdiff.mp hq).1
    have hmul :
        (∏ p ∈ S ∩ B, (16 * p ^ 3)) * (∏ q ∈ B \ (S ∩ B), ((q - 1) ^ 4)) ≤
          (27 ^ 4 * (∏ p ∈ S ∩ B, ((p - 1) ^ 4))) *
            (∏ q ∈ B \ (S ∩ B), ((q - 1) ^ 4)) := by
      calc
        (∏ p ∈ S ∩ B, (16 * p ^ 3)) * (∏ q ∈ B \ (S ∩ B), ((q - 1) ^ 4))
            ≤ (∏ p ∈ S ∩ B, (16 * p ^ 3)) * (∏ q ∈ B \ (S ∩ B), (16 * q ^ 3)) :=
              Nat.mul_le_mul_left _ hcompl_le
        _ = ∏ p ∈ B, (16 * p ^ 3) := by
              rw [mul_comm]
              exact Finset.prod_sdiff hsub
        _ ≤ 27 ^ 4 * (∏ p ∈ B, ((p - 1) ^ 4)) := hB_const
        _ = (27 ^ 4 * (∏ p ∈ S ∩ B, ((p - 1) ^ 4))) *
              (∏ q ∈ B \ (S ∩ B), ((q - 1) ^ 4)) := by
              rw [← Finset.prod_sdiff hsub, mul_comm (∏ q ∈ B \ (S ∩ B), ((q - 1) ^ 4))]
              ring
    exact Nat.le_of_mul_le_mul_right hmul hcompl_pos
  have hSdiff : (∏ p ∈ S \ B, (16 * p ^ 3)) ≤ ∏ p ∈ S \ B, ((p - 1) ^ 4) := by
    refine Finset.prod_le_prod fun p hp => ?_
    rw [Finset.mem_sdiff] at hp
    exact hlarge p (hS p hp.1) hp.2
  have hsplit_lhs :
      16 ^ S.card * (∏ p ∈ S, p) ^ 3 =
        (∏ p ∈ S ∩ B, (16 * p ^ 3)) * (∏ p ∈ S \ B, (16 * p ^ 3)) := by
    have h1 : 16 ^ S.card * (∏ p ∈ S, p) ^ 3 = ∏ p ∈ S, (16 * p ^ 3) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
    rw [h1, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := B)),
      Finset.sdiff_inter_self_left, mul_comm]
  have hsplit_rhs :
      27 ^ 4 * (∏ p ∈ S, (p - 1)) ^ 4 =
        (27 ^ 4 * (∏ p ∈ S ∩ B, ((p - 1) ^ 4))) * (∏ p ∈ S \ B, ((p - 1) ^ 4)) := by
    have h1 : (∏ p ∈ S, (p - 1)) ^ 4 = ∏ p ∈ S, ((p - 1) ^ 4) := (Finset.prod_pow _ _ _).symm
    rw [h1, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := B)),
      Finset.sdiff_inter_self_left]
    ring
  rw [hsplit_lhs, hsplit_rhs]
  exact Nat.mul_le_mul hSB hSdiff

/-- **Sublinear Coprime Shift Lemma (`ℕ` form)**:
For every `M ≥ 2` and `a₀, d ∈ ℕ` with `gcd(d, M) = 1`, there exists
`0 ≤ j < 27 · (⌊⌊M^{1/2}⌋^{1/2}⌋ + 1)` such that `gcd(a₀ + j d, M) = 1`. -/
theorem exists_coprime_shift_nat {M : ℕ} (hM : 2 ≤ M) (a0 d : ℕ) (hcop : Nat.Coprime d M) :
    ∃ j : ℕ, j < 27 * (Nat.sqrt (Nat.sqrt M) + 1) ∧ Nat.Coprime (a0 + j * d) M := by
  set S : Finset ℕ := M.primeFactors
  have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hS_dvd : ∀ p ∈ S, p ∣ M := fun p hp => (Nat.mem_primeFactors.mp hp).2.1
  have hd_not_dvd : ∀ p ∈ S, ¬ p ∣ d := by
    intro p hp hpd
    have hp_dvd_gcd : p ∣ Nat.gcd d M := Nat.dvd_gcd hpd (hS_dvd p hp)
    rw [hcop.gcd_eq_one] at hp_dvd_gcd
    exact (hS_prime p hp).not_dvd_one hp_dvd_gcd
  set R : ℕ := ∏ p ∈ S, p
  set Phi : ℕ := ∏ p ∈ S, (p - 1)
  have hR_dvd_M : R ∣ M := (prod_primes_dvd_iff hS_prime M).mpr hS_dvd
  have hR_le_M : R ≤ M := Nat.le_of_dvd (by omega) hR_dvd_M
  have hPhi_pos : 1 ≤ Phi := by
    dsimp [Phi]
    refine Finset.one_le_prod fun p hp => ?_
    have hp2 := (hS_prime p hp).two_le
    omega
  set H : ℕ := 27 * (Nat.sqrt (Nat.sqrt M) + 1)
  have hM_lt_pow4 : M < (Nat.sqrt (Nat.sqrt M) + 1) ^ 4 := by
    set u : ℕ := Nat.sqrt M
    set v : ℕ := Nat.sqrt u
    have hMu : M < (u + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt M
    have huv : u < (v + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt u
    have hu1 : u + 1 ≤ (v + 1) ^ 2 := huv
    have hpow : (u + 1) ^ 2 ≤ ((v + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hu1 2
    calc
      M < (u + 1) ^ 2 := hMu
      _ ≤ ((v + 1) ^ 2) ^ 2 := hpow
      _ = (v + 1) ^ 4 := by ring
  have hpow4_lt : (2 ^ S.card * R) ^ 4 < (H * Phi) ^ 4 := by
    have h4 := prime_fourth_pow_sieve_bound hS_prime
    have hPhi4_pos : 0 < Phi ^ 4 := Nat.pow_pos (by omega)
    calc
      (2 ^ S.card * R) ^ 4
          = (16 ^ S.card * R ^ 3) * R := by
            have h2_4 : (2 ^ S.card) ^ 4 = 16 ^ S.card := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [mul_pow, h2_4]; ring
      _ ≤ (27 ^ 4 * Phi ^ 4) * M := Nat.mul_le_mul h4 hR_le_M
      _ = 27 ^ 4 * M * Phi ^ 4 := by ring
      _ < 27 ^ 4 * (Nat.sqrt (Nat.sqrt M) + 1) ^ 4 * Phi ^ 4 := by
          refine Nat.mul_lt_mul_of_pos_right ?_ hPhi4_pos
          exact Nat.mul_lt_mul_of_pos_left hM_lt_pow4 (by decide)
      _ = (H * Phi) ^ 4 := by dsimp [H]; ring
  have hlt_sieve : 2 ^ S.card * R < H * Phi := by
    by_contra hnot
    have hge : H * Phi ≤ 2 ^ S.card * R := not_lt.mp hnot
    have hge4 : (H * Phi) ^ 4 ≤ (2 ^ S.card * R) ^ 4 := Nat.pow_le_pow_left hge 4
    omega
  have hsieve := sieve_coprime_count_lower_bound hS_prime hd_not_dvd H (a0 := a0)
  have hPhi_cast : (∏ p ∈ S, ((p : ℤ) - 1)) = (Phi : ℤ) := by
    dsimp [Phi]
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hS_prime p hp).one_lt.le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hR_cast : (∏ p ∈ S, (p : ℤ)) = (R : ℤ) := by
    dsimp [R]; push_cast; rfl
  rw [hPhi_cast, hR_cast] at hsieve
  have hpos_rhs : (0 : ℤ) <
      (R : ℤ) * (((Finset.range H).filter (fun j => ∀ p ∈ S, ¬ p ∣ a0 + j * d)).card : ℤ) := by
    have hlt_z : (2 : ℤ) ^ S.card * (R : ℤ) < (H : ℤ) * (Phi : ℤ) := by exact_mod_cast hlt_sieve
    linarith
  have hcard_pos :
      0 < ((Finset.range H).filter (fun j => ∀ p ∈ S, ¬ p ∣ a0 + j * d)).card := by
    by_contra h0
    have heq0 : ((Finset.range H).filter (fun j => ∀ p ∈ S, ¬ p ∣ a0 + j * d)).card = 0 := by
      omega
    rw [heq0, Nat.cast_zero, mul_zero] at hpos_rhs
    omega
  rcases Finset.card_pos.mp hcard_pos with ⟨j, hj⟩
  rw [Finset.mem_filter, Finset.mem_range] at hj
  refine ⟨j, hj.1, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  set g : ℕ := Nat.gcd (a0 + j * d) M
  have hp_ex := Nat.exists_prime_and_dvd hne1
  rcases hp_ex with ⟨p, hp_prime, hp_dvd_g⟩
  have hp_dvd_M : p ∣ M := hp_dvd_g.trans (Nat.gcd_dvd_right _ M)
  have hp_dvd_ap : p ∣ a0 + j * d := hp_dvd_g.trans (Nat.gcd_dvd_left _ M)
  have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_M, by omega⟩
  exact hj.2 p hpS hp_dvd_ap

/-- **Sublinear Coprime Shift Lemma (`ℤ` form)**:
For every `M ≥ 2`, `a₀ ∈ ℤ`, and `d ∈ ℕ` with `gcd(d, M) = 1`, there exists
`0 ≤ j < 27 · (⌊⌊M^{1/2}⌋^{1/2}⌋ + 1)` such that `IsCoprime (a₀ + j · d) (M : ℤ)`. -/
theorem exists_coprime_shift_int {M : ℕ} (hM : 2 ≤ M) (a0 : ℤ) {d : ℕ}
    (hcop : Nat.Coprime d M) :
    ∃ j : ℕ, j < 27 * (Nat.sqrt (Nat.sqrt M) + 1) ∧
      IsCoprime (a0 + (j : ℤ) * (d : ℤ)) (M : ℤ) := by
  have hMz_pos : (0 : ℤ) < (M : ℤ) := by omega
  set a0_mod : ℕ := (a0 % (M : ℤ)).toNat
  have ha0_cast : (a0_mod : ℤ) = a0 % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a0 (ne_of_gt hMz_pos))
  rcases exists_coprime_shift_nat hM a0_mod d hcop with ⟨j, hj_lt, hj_cop⟩
  refine ⟨j, hj_lt, ?_⟩
  set N : ℕ := a0_mod + j * d
  have hbez := Nat.gcd_eq_gcd_ab N M
  rw [hj_cop.gcd_eq_one, Nat.cast_one] at hbez
  have hdiv_mod : (M : ℤ) * (a0 / (M : ℤ)) + (a0_mod : ℤ) = a0 := by
    rw [ha0_cast]
    exact Int.mul_ediv_add_emod a0 (M : ℤ)
  refine ⟨Nat.gcdA N M, Nat.gcdB N M - Nat.gcdA N M * (a0 / (M : ℤ)), ?_⟩
  have hbez' : (N : ℤ) * Nat.gcdA N M + (M : ℤ) * Nat.gcdB N M = 1 := hbez.symm
  have hN_cast : (N : ℤ) = (a0_mod : ℤ) + (j : ℤ) * (d : ℤ) := by
    exact_mod_cast (rfl : N = a0_mod + j * d)
  linear_combination hbez' - Nat.gcdA N M * hN_cast - Nat.gcdA N M * hdiv_mod

/-! ## Section 3: Rotated Square Fibonacci Lattice in Arbitrary Open Rectangles -/

/-- Sum-of-squares identity `F_{2r + 1} = F_r² + F_{r + 1}²` for all `r : ℕ`. -/
theorem fib_odd_eq_sq_add_sq (r : ℕ) :
    Nat.fib (2 * r + 1) = Nat.fib r ^ 2 + Nat.fib (r + 1) ^ 2 := by
  simpa [two_mul, sq] using Nat.fib_add r r

/-- Consecutive Fibonacci numbers are coprime (`gcd(F_r, F_{r + 1}) = 1`). -/
theorem fib_coprime_succ (r : ℕ) : Nat.Coprime (Nat.fib r) (Nat.fib (r + 1)) := by
  induction r with
  | zero => simp
  | succ k ih =>
      rw [Nat.fib_add_two]
      exact Nat.coprime_add_self_right.mpr ih.symm

/-- `gcd(F_r, F_{2r + 1}) = 1` for all `r : ℕ` (via `F_{2r + 1} = F_r² + F_{r + 1}²`). -/
theorem fib_coprime_odd_double (r : ℕ) :
    Nat.Coprime (Nat.fib r) (Nat.fib (2 * r + 1)) := by
  rw [fib_odd_eq_sq_add_sq, sq, add_comm]
  have h1 : Nat.Coprime (Nat.fib r) (Nat.fib (r + 1) ^ 2) :=
    (fib_coprime_succ r).pow_right 2
  simpa [Nat.coprime_add_mul_right_right] using h1

/-- First rotated Fibonacci lattice basis congruence (`r ≥ 1`):
`F_{2r} · F_r ≡ (-1)^{r + 1} · F_{r + 1} [ZMOD F_{2r + 1}]`. -/
theorem fib_lattice_basis1_modEq {r : ℕ} (hr : 1 ≤ r) :
    (Nat.fib (2 * r) : ℤ) * (Nat.fib r : ℤ) ≡
      (-1 : ℤ) ^ (r + 1) * (Nat.fib (r + 1) : ℤ) [ZMOD (Nat.fib (2 * r + 1) : ℤ)] := by
  have hoc := fib_ocagne_int hr r
  rw [show r + r = 2 * r by omega] at hoc
  rw [Int.modEq_iff_dvd]
  refine ⟨-(Nat.fib (r - 1) : ℤ), ?_⟩
  linarith [hoc]

/-- Second rotated Fibonacci lattice basis congruence (`r ≥ 1`):
`F_{2r} · F_{r + 1} ≡ (-1)^r · F_r [ZMOD F_{2r + 1}]`. -/
theorem fib_lattice_basis2_modEq {r : ℕ} (hr : 1 ≤ r) :
    (Nat.fib (2 * r) : ℤ) * (Nat.fib (r + 1) : ℤ) ≡
      (-1 : ℤ) ^ r * (Nat.fib r : ℤ) [ZMOD (Nat.fib (2 * r + 1) : ℤ)] := by
  have hoc := fib_ocagne_int (j := r + 1) (by omega) (r - 1)
  have hpow : (-1 : ℤ) ^ (r + 1 + 1) = (-1 : ℤ) ^ r := by
    rw [show r + 1 + 1 = r + 2 by omega, pow_add]
    norm_num
  rw [show r + 1 - 1 = r by omega,
    show r + 1 + (r - 1) = 2 * r by omega,
    show r - 1 + 1 = r by omega, hpow] at hoc
  rw [Int.modEq_iff_dvd]
  refine ⟨-(Nat.fib r : ℤ), ?_⟩
  linarith [hoc]

/-- Elementary Fibonacci growth bound `r ≤ F_{r + 1}` for all `r : ℕ`. -/
private theorem le_fib_succ (r : ℕ) : r ≤ Nat.fib (r + 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
      rcases k with _ | m
      · decide
      · have hstep : Nat.fib (m + 1 + 1 + 1) =
            Nat.fib (m + 1) + Nat.fib (m + 1 + 1) := by
          simpa [show m + 1 + 1 + 1 = (m + 1) + 2 by omega] using
            Nat.fib_add_two (n := m + 1)
        have hpos : 1 ≤ Nat.fib (m + 1) := by
          have hm := Nat.fib_mono (show 1 ≤ m + 1 by omega)
          have hf1 : Nat.fib 1 = 1 := by decide
          omega
        omega

/-- **Dense Coprime Fibonacci Lattice Points in Arbitrary Open Rectangles**:
For every non-empty open rectangle `(u₁, u₂) × (v₁, v₂) ⊆ ℝ²` and every index threshold `R₀ : ℕ`,
there exist `r ≥ max(R₀, 2)` and integers `a, b ∈ ℤ` such that:
* `IsCoprime a (F_{2r + 1} : ℤ)`,
* `F_{2r} · a ≡ b [ZMOD F_{2r + 1}]`,
* `a / F_{2r + 1} ∈ (u₁, u₂)` and `b / F_{2r + 1} ∈ (v₁, v₂)`. -/
theorem exists_coprime_fib_lattice_in_box {u1 u2 v1 v2 : ℝ}
    (hu : u1 < u2) (hv : v1 < v2) (R0 : ℕ) :
    ∃ (r : ℕ) (a b : ℤ),
      R0 ≤ r ∧ 2 ≤ r ∧
      IsCoprime a (Nat.fib (2 * r + 1) : ℤ) ∧
      (Nat.fib (2 * r) : ℤ) * a ≡ b [ZMOD (Nat.fib (2 * r + 1) : ℤ)] ∧
      u1 < (a : ℝ) / (Nat.fib (2 * r + 1) : ℝ) ∧
      (a : ℝ) / (Nat.fib (2 * r + 1) : ℝ) < u2 ∧
      v1 < (b : ℝ) / (Nat.fib (2 * r + 1) : ℝ) ∧
      (b : ℝ) / (Nat.fib (2 * r + 1) : ℝ) < v2 := by
  set δ : ℝ := min ((u2 - u1) / 2) ((v2 - v1) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  set K : ℕ := ⌈83 / δ⌉₊ + 1
  have hK_gt : 83 / δ < (K : ℝ) := by
    dsimp [K]
    push_cast
    linarith [Nat.le_ceil (83 / δ)]
  set r : ℕ := max (max R0 2) (K ^ 2)
  have hr_R0 : R0 ≤ r := (le_max_left R0 2).trans (le_max_left _ _)
  have hr2 : 2 ≤ r := (le_max_right R0 2).trans (le_max_left _ _)
  have hr_K2 : K ^ 2 ≤ r := le_max_right _ _
  set F : ℕ := Nat.fib (2 * r + 1)
  have hF2 : 2 ≤ F := by
    dsimp [F]
    have hm := Nat.fib_mono (show 3 ≤ 2 * r + 1 by omega)
    have hf3 : Nat.fib 3 = 2 := by decide
    omega
  have hF_pos : (0 : ℝ) < (F : ℝ) := by positivity
  set s : ℕ := Nat.sqrt (Nat.fib (r + 1))
  have hs_ge_K : K ≤ s := by
    have hK2_fib : K ^ 2 ≤ Nat.fib (r + 1) := hr_K2.trans (le_fib_succ r)
    simpa [s, sq] using Nat.le_sqrt.mpr (by simpa [sq] using hK2_fib)
  have hs_pos : 1 ≤ s := by
    have hK1 : 1 ≤ K := by dsimp [K]; omega
    exact hK1.trans hs_ge_K
  have hq4_le : Nat.sqrt (Nat.sqrt F) ≤ 2 * s := by
    have hF_le : F < (2 * Nat.fib (r + 1)) * (2 * Nat.fib (r + 1)) := by
      have hsq := fib_odd_eq_sq_add_sq r
      have hmono : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
      have hpos1 : 1 ≤ Nat.fib (r + 1) := (by omega : 1 ≤ r).trans (le_fib_succ r)
      dsimp [F]
      rw [hsq]
      nlinarith
    have hsqrt1 : Nat.sqrt F ≤ 2 * Nat.fib (r + 1) :=
      le_of_lt (Nat.sqrt_lt.mpr hF_le)
    have h2fib_lt : 2 * Nat.fib (r + 1) < (2 * s + 1) * (2 * s + 1) := by
      have hlt_s : Nat.fib (r + 1) < (s + 1) ^ 2 := by
        simpa [s, sq] using Nat.lt_succ_sqrt (Nat.fib (r + 1))
      nlinarith
    have hlt_2s1 : Nat.sqrt (Nat.sqrt F) < 2 * s + 1 :=
      Nat.sqrt_lt.mpr (hsqrt1.trans_lt h2fib_lt)
    omega
  set um : ℝ := (u1 + u2) / 2
  set vm : ℝ := (v1 + v2) / 2
  set s1 : ℤ := (-1 : ℤ) ^ (r + 1)
  set s2 : ℤ := (-1 : ℤ) ^ r
  have hs12_neg : s2 = -s1 := by
    dsimp [s1, s2]; rw [pow_succ]; ring
  have hs1_sq : (s1 : ℝ) ^ 2 = 1 := by
    dsimp [s1]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  set α : ℝ := um * (Nat.fib r : ℝ) + (s1 : ℝ) * vm * (Nat.fib (r + 1) : ℝ)
  set β : ℝ := um * (Nat.fib (r + 1) : ℝ) + (s2 : ℝ) * vm * (Nat.fib r : ℝ)
  set x0 : ℤ := round α
  set y0 : ℤ := round β
  rcases exists_coprime_shift_int hF2
      (x0 * (Nat.fib r : ℤ) + y0 * (Nat.fib (r + 1) : ℤ))
      (fib_coprime_odd_double r) with ⟨j, hj_lt, hj_cop⟩
  set x : ℤ := x0 + (j : ℤ)
  set a : ℤ := x * (Nat.fib r : ℤ) + y0 * (Nat.fib (r + 1) : ℤ)
  set b : ℤ := s1 * x * (Nat.fib (r + 1) : ℤ) + s2 * y0 * (Nat.fib r : ℤ)
  have ha_eq : a = (x0 * (Nat.fib r : ℤ) + y0 * (Nat.fib (r + 1) : ℤ)) +
      (j : ℤ) * (Nat.fib r : ℤ) := by dsimp [a, x]; ring
  have hcop_a : IsCoprime a (F : ℤ) := by
    rw [ha_eq]; exact hj_cop
  have hcong_ab : (Nat.fib (2 * r) : ℤ) * a ≡ b [ZMOD (F : ℤ)] := by
    have hb1 := (fib_lattice_basis1_modEq (r := r) (by omega)).mul_left x
    have hb2 := (fib_lattice_basis2_modEq (r := r) (by omega)).mul_left y0
    have hsum := hb1.add hb2
    refine (Int.ModEq.refl _).trans ?_
    convert hsum using 1
    · dsimp [a]; ring
    · dsimp [b, s1, s2]; ring
  have hF_orth_u :
      α * (Nat.fib r : ℝ) + β * (Nat.fib (r + 1) : ℝ) = um * (F : ℝ) := by
    have hsq : (F : ℝ) = (Nat.fib r : ℝ) ^ 2 + (Nat.fib (r + 1) : ℝ) ^ 2 := by
      dsimp [F]; exact_mod_cast fib_odd_eq_sq_add_sq r
    have hs2r : (s2 : ℝ) = -(s1 : ℝ) := by exact_mod_cast hs12_neg
    dsimp [α, β]
    rw [hsq, hs2r]
    ring
  have hF_orth_v :
      (s1 : ℝ) * α * (Nat.fib (r + 1) : ℝ) + (s2 : ℝ) * β * (Nat.fib r : ℝ) =
        vm * (F : ℝ) := by
    have hsq : (F : ℝ) = (Nat.fib r : ℝ) ^ 2 + (Nat.fib (r + 1) : ℝ) ^ 2 := by
      dsimp [F]; exact_mod_cast fib_odd_eq_sq_add_sq r
    have hs2r : (s2 : ℝ) = -(s1 : ℝ) := by exact_mod_cast hs12_neg
    dsimp [α, β]
    rw [hsq, hs2r]
    linear_combination vm * ((Nat.fib (r + 1) : ℝ) ^ 2 + (Nat.fib r : ℝ) ^ 2) * hs1_sq
  have herr_bound :
      ((Nat.fib (r + 2) : ℝ) + (j : ℝ) * (Nat.fib (r + 1) : ℝ)) < δ * (F : ℝ) := by
    have hj_le : j ≤ 27 * (2 * s + 1) := by
      have : j < 27 * (2 * s + 1) :=
        hj_lt.trans_le (Nat.mul_le_mul_left 27 (Nat.add_le_add_right hq4_le 1))
      omega
    have hfr2 : Nat.fib (r + 2) ≤ 2 * Nat.fib (r + 1) := by
      have h1 := Nat.fib_add_two (n := r)
      have hm : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
      omega
    have hnum_nat : Nat.fib (r + 2) + j * Nat.fib (r + 1) ≤
        83 * s * Nat.fib (r + 1) := by
      nlinarith [hj_le, hfr2, hs_pos]
    have hden_nat : s ^ 2 * Nat.fib (r + 1) ≤ F := by
      have hs2_le : s ^ 2 ≤ Nat.fib (r + 1) := by
        simpa [s, sq] using Nat.sqrt_le (Nat.fib (r + 1))
      have hsq := fib_odd_eq_sq_add_sq r
      calc
        s ^ 2 * Nat.fib (r + 1) ≤ Nat.fib (r + 1) * Nat.fib (r + 1) :=
          Nat.mul_le_mul_right _ hs2_le
        _ ≤ F := by dsimp [F]; rw [hsq]; nlinarith
    have hmul_s :
        (Nat.fib (r + 2) + j * Nat.fib (r + 1)) * s ≤ 83 * F := by
      calc
        (Nat.fib (r + 2) + j * Nat.fib (r + 1)) * s
            ≤ (83 * s * Nat.fib (r + 1)) * s := Nat.mul_le_mul_right s hnum_nat
        _ = 83 * (s ^ 2 * Nat.fib (r + 1)) := by ring
        _ ≤ 83 * F := Nat.mul_le_mul_left 83 hden_nat
    have hmul_s_r :
        ((Nat.fib (r + 2) : ℝ) + (j : ℝ) * (Nat.fib (r + 1) : ℝ)) * (s : ℝ) ≤
          83 * (F : ℝ) := by exact_mod_cast hmul_s
    have hs_gt : 83 / δ < (s : ℝ) :=
      hK_gt.trans_le (by exact_mod_cast hs_ge_K)
    have h83_lt : (83 : ℝ) < δ * (s : ℝ) := by
      have h := (div_lt_iff₀ hδ_pos).mp hs_gt
      linarith
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by positivity
    have hprod_lt :
        ((Nat.fib (r + 2) : ℝ) + (j : ℝ) * (Nat.fib (r + 1) : ℝ)) * (s : ℝ) <
          (δ * (F : ℝ)) * (s : ℝ) := by
      calc
        ((Nat.fib (r + 2) : ℝ) + (j : ℝ) * (Nat.fib (r + 1) : ℝ)) * (s : ℝ)
            ≤ 83 * (F : ℝ) := hmul_s_r
        _ < (δ * (s : ℝ)) * (F : ℝ) := mul_lt_mul_of_pos_right h83_lt hF_pos
        _ = (δ * (F : ℝ)) * (s : ℝ) := by ring
    exact lt_of_mul_lt_mul_right hprod_lt (le_of_lt hs_pos_r)
  have hround_x : |(x0 : ℝ) - α| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round α
  have hround_y : |(y0 : ℝ) - β| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round β
  have hfr2_eq : (Nat.fib r : ℝ) + (Nat.fib (r + 1) : ℝ) = (Nat.fib (r + 2) : ℝ) := by
    exact_mod_cast (Nat.fib_add_two (n := r)).symm
  have habs_fr : |(Nat.fib r : ℝ)| = (Nat.fib r : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  have habs_fr1 : |(Nat.fib (r + 1) : ℝ)| = (Nat.fib (r + 1) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  have habs_j : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  have ha_dist : |(a : ℝ) - um * (F : ℝ)| < δ * (F : ℝ) := by
    have hid : (a : ℝ) - um * (F : ℝ) =
        ((x0 : ℝ) - α) * (Nat.fib r : ℝ) + ((y0 : ℝ) - β) * (Nat.fib (r + 1) : ℝ) +
          (j : ℝ) * (Nat.fib r : ℝ) := by
      dsimp [a, x]; push_cast; linarith [hF_orth_u]
    rw [hid]
    have h1 : |((x0 : ℝ) - α) * (Nat.fib r : ℝ) +
        ((y0 : ℝ) - β) * (Nat.fib (r + 1) : ℝ) + (j : ℝ) * (Nat.fib r : ℝ)| ≤
        |((x0 : ℝ) - α) * (Nat.fib r : ℝ) + ((y0 : ℝ) - β) * (Nat.fib (r + 1) : ℝ)| +
          |(j : ℝ) * (Nat.fib r : ℝ)| := abs_add_le _ _
    have h2 : |((x0 : ℝ) - α) * (Nat.fib r : ℝ) + ((y0 : ℝ) - β) * (Nat.fib (r + 1) : ℝ)| ≤
        |((x0 : ℝ) - α) * (Nat.fib r : ℝ)| + |((y0 : ℝ) - β) * (Nat.fib (r + 1) : ℝ)| :=
      abs_add_le _ _
    simp only [abs_mul, habs_fr, habs_fr1, habs_j] at h1 h2
    have hfr_le : (Nat.fib r : ℝ) ≤ (Nat.fib (r + 1) : ℝ) := by
      exact_mod_cast Nat.fib_mono (show r ≤ r + 1 by omega)
    have hfr_nonneg : (0 : ℝ) ≤ (Nat.fib r : ℝ) := Nat.cast_nonneg _
    have hfr1_nonneg : (0 : ℝ) ≤ (Nat.fib (r + 1) : ℝ) := Nat.cast_nonneg _
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hfr2_pos : (0 : ℝ) < (Nat.fib (r + 2) : ℝ) := by
      have : 1 ≤ Nat.fib (r + 2) := (by omega : 1 ≤ r + 1).trans (le_fib_succ (r + 1))
      positivity
    have hmul_x : |(x0 : ℝ) - α| * (Nat.fib r : ℝ) ≤ (1 / 2) * (Nat.fib r : ℝ) :=
      mul_le_mul_of_nonneg_right hround_x hfr_nonneg
    have hmul_y : |(y0 : ℝ) - β| * (Nat.fib (r + 1) : ℝ) ≤ (1 / 2) * (Nat.fib (r + 1) : ℝ) :=
      mul_le_mul_of_nonneg_right hround_y hfr1_nonneg
    have hmul_j : (j : ℝ) * (Nat.fib r : ℝ) ≤ (j : ℝ) * (Nat.fib (r + 1) : ℝ) :=
      mul_le_mul_of_nonneg_left hfr_le hj_nonneg
    linarith
  have hb_dist : |(b : ℝ) - vm * (F : ℝ)| < δ * (F : ℝ) := by
    have hid : (b : ℝ) - vm * (F : ℝ) =
        (s1 : ℝ) * ((x0 : ℝ) - α) * (Nat.fib (r + 1) : ℝ) +
          (s2 : ℝ) * ((y0 : ℝ) - β) * (Nat.fib r : ℝ) +
          (s1 : ℝ) * (j : ℝ) * (Nat.fib (r + 1) : ℝ) := by
      dsimp [b, x]; push_cast; linarith [hF_orth_v]
    rw [hid]
    have habs_s1 : |(s1 : ℝ)| = 1 := by
      dsimp [s1]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    have habs_s2 : |(s2 : ℝ)| = 1 := by
      dsimp [s2]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    have h1 : |(s1 : ℝ) * ((x0 : ℝ) - α) * (Nat.fib (r + 1) : ℝ) +
        (s2 : ℝ) * ((y0 : ℝ) - β) * (Nat.fib r : ℝ) +
        (s1 : ℝ) * (j : ℝ) * (Nat.fib (r + 1) : ℝ)| ≤
        |(s1 : ℝ) * ((x0 : ℝ) - α) * (Nat.fib (r + 1) : ℝ) +
          (s2 : ℝ) * ((y0 : ℝ) - β) * (Nat.fib r : ℝ)| +
          |(s1 : ℝ) * (j : ℝ) * (Nat.fib (r + 1) : ℝ)| := abs_add_le _ _
    have h2 : |(s1 : ℝ) * ((x0 : ℝ) - α) * (Nat.fib (r + 1) : ℝ) +
        (s2 : ℝ) * ((y0 : ℝ) - β) * (Nat.fib r : ℝ)| ≤
        |(s1 : ℝ) * ((x0 : ℝ) - α) * (Nat.fib (r + 1) : ℝ)| +
          |(s2 : ℝ) * ((y0 : ℝ) - β) * (Nat.fib r : ℝ)| := abs_add_le _ _
    simp only [abs_mul, habs_s1, habs_s2, one_mul, habs_fr, habs_fr1, habs_j] at h1 h2
    have hfr_nonneg : (0 : ℝ) ≤ (Nat.fib r : ℝ) := Nat.cast_nonneg _
    have hfr1_nonneg : (0 : ℝ) ≤ (Nat.fib (r + 1) : ℝ) := Nat.cast_nonneg _
    have hfr2_pos : (0 : ℝ) < (Nat.fib (r + 2) : ℝ) := by
      have : 1 ≤ Nat.fib (r + 2) := (by omega : 1 ≤ r + 1).trans (le_fib_succ (r + 1))
      positivity
    have hmul_x : |(x0 : ℝ) - α| * (Nat.fib (r + 1) : ℝ) ≤
        (1 / 2) * (Nat.fib (r + 1) : ℝ) :=
      mul_le_mul_of_nonneg_right hround_x hfr1_nonneg
    have hmul_y : |(y0 : ℝ) - β| * (Nat.fib r : ℝ) ≤ (1 / 2) * (Nat.fib r : ℝ) :=
      mul_le_mul_of_nonneg_right hround_y hfr_nonneg
    linarith
  have hδ_u : δ ≤ (u2 - u1) / 2 := min_le_left _ _
  have hδ_v : δ ≤ (v2 - v1) / 2 := min_le_right _ _
  rw [abs_lt] at ha_dist hb_dist
  refine ⟨r, a, b, hr_R0, hr2, hcop_a, hcong_ab, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hF_pos]
    have : u1 * (F : ℝ) ≤ (um - δ) * (F : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [um]; linarith) (le_of_lt hF_pos)
    linarith
  · rw [div_lt_iff₀ hF_pos]
    have : (um + δ) * (F : ℝ) ≤ u2 * (F : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [um]; linarith) (le_of_lt hF_pos)
    linarith
  · rw [lt_div_iff₀ hF_pos]
    have : v1 * (F : ℝ) ≤ (vm - δ) * (F : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [vm]; linarith) (le_of_lt hF_pos)
    linarith
  · rw [div_lt_iff₀ hF_pos]
    have : (vm + δ) * (F : ℝ) ≤ v2 * (F : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [vm]; linarith) (le_of_lt hF_pos)
    linarith

end TruthMines.LittlewoodConjecture
