import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Characteristic-Free Whitney Four-Term Exact Sequence and Self-Duality for Ulrich Chern Numbers

For an Ulrich vector bundle `E` of rank `r ≥ 1` on a projective hypersurface
`X ⊂ ℙ^{m+1}_k` of dimension `m ≥ 2` and degree `D ≥ 2`, Dhillon, Ramanathan, and Visscher
(`arXiv:2612.10140v1`, Lemma 5.4, December 7, 2026) derived the Chern-class recurrence
for smooth complex (`char k = 0`) hypersurfaces of odd dimension `m = 2a + 1` via singular
Weak Lefschetz and Hirzebruch–Riemann–Roch.

In this module we prove that the **same universal rational Chern numbers** `C_j(r, D)` for all
`0 ≤ j ≤ m - 1` follow unconditionally from the scalar numerical Chern-data axioms
`UlrichHypersurfaceChernData m D r` (intended to model any algebraically closed field `k` of
arbitrary characteristic `char(k) ≥ 0` and any dimension `m ≥ 2`, both even and odd).

**Geometric step (outside the formal proof):**
On a smooth (or projective) hypersurface `X ⊂ ℙ^{m+1}_k` of dimension `m ≥ 2` and degree `D ≥ 2`,
an Ulrich vector bundle `E` of rank `r` admits an Eisenbud–Schreyer linear resolution
`0 → O_{ℙ^{m+1}}(-1)^{⊕ r D} → O_{ℙ^{m+1}}^{⊕ r D} → i_* E → 0`, whose restriction to `X` yields
the four-term exact sequence of vector bundles
`0 → E(-D) → O_X(-1)^{⊕ r D} → O_X^{⊕ r D} → E → 0`.
By multiplicativity of the total Chern polynomial `c_t` in the Chow ring `A^*(X)` and the
line-bundle twist formula `c_k(E(-D)) = ∑_{j=0}^k choose(r - j, k - j) (-D)^{k-j} h^{k-j} c_j(E)`
(where `h = c_1(O_X(1))`), equating coefficients in `c_t(E(-D)) = (1 - h t)^{r D} c_t(E)`,
intersecting with the hyperplane powers `h^{m-k}` (`1 ≤ k ≤ m`), taking degrees `deg_X`, and
normalizing by `γ_j := (1 / D) deg_X(c_j(E) · h^{m-j})` (since `deg_X(h^m) = D`) produces the
scalar relation `whitney_four_term`. Global generation of `E` gives `gamma_nonneg` (`0 ≤ γ_j`)
via Fulton–Lazarsfeld positivity, and `rk(E) = r` gives `gamma_eq_zero_of_gt_rank`. Constructing
an instance of `UlrichHypersurfaceChernData m D r` from the Chern classes of an arbitrary Ulrich
bundle on `X` is **not** formalized in Lean; all theorems in this package are proved for the
abstract numerical Chern data `UlrichHypersurfaceChernData` (and its extensions/weakenings).

Main results established in this file:
* `ulrichPowerSum_eq_bernoulli_diff`: exact closed-form Bernoulli-polynomial identity
  `p̃_j(D) = (D^{j+1} / (j + 1)) * (B_{j+1}(1) - B_{j+1}(1 - 1/D))` for all `D ≠ 0` and `j ≥ 0`.
* `whitney_powerSeries_identity` and `whitney_coeff_relation`: formal power series functional
  equation `(1 - X)^{r D} C(X) = (1 - D X)^r C(X / (1 - D X))` and its exact triangular
  coefficient recurrence matching the four-term exact sequence on `X`.
* `UlrichHypersurfaceChernData.gamma_eq_ulrichChern`: characteristic-free uniqueness proving
  `γ_j = C_j(r, D)` and `0 ≤ C_j(r, D)` for all `0 ≤ j < m` (and `j ≤ m` whenever top-degree
  Hirzebruch–Riemann–Roch / Weak Lefschetz holds).
* `UlrichHypersurfaceChernData.linear_degree_rank_bound`: characteristic-free polynomial-degree
  obstruction proving `m ≤ (D + 1) * r` from rank vanishing alone.
* `ulrich_self_duality_powerSeries`, `ulrichChern_even_rank_succ_eq_zero`, and
  `ulrichChern_odd_rank_succ_succ`: the Ulrich self-duality functional equation
  `(1 + (D - 1) X)^r C(-X / (1 + (D - 1) X)) = C(X)`, proving `C_{2s+1}(2s, D) = 0` and
  `C_{2s+2}(2s+1, D) = -((D - 1)/2) * C_{2s+1}(2s+1, D)` identically.
-/

set_option autoImplicit false

namespace TruthMines.UlrichBundleRankBounds

open Finset Polynomial PowerSeries

/-! ## Rational falling-factorial binomial coefficients -/

/-- Rational binomial coefficient `binom(x, n) = x (x - 1) ⋯ (x - n + 1) / n!`. -/
def qBinom (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => qBinom x n * (x - (n : ℚ)) / ((n + 1 : ℕ) : ℚ)

@[simp]
theorem qBinom_zero (x : ℚ) : qBinom x 0 = 1 := rfl

theorem qBinom_succ (x : ℚ) (n : ℕ) :
    qBinom x (n + 1) = qBinom x n * (x - (n : ℚ)) / ((n + 1 : ℕ) : ℚ) := rfl

/-- On natural numbers `m : ℕ`, `qBinom (m : ℚ) n` agrees with `Nat.choose m n`. -/
theorem qBinom_natCast (m : ℕ) : ∀ n : ℕ, qBinom (m : ℚ) n = (Nat.choose m n : ℚ)
  | 0 => by simp
  | n + 1 => by
    rw [qBinom_succ, qBinom_natCast m n]
    by_cases h : n ≤ m
    · have hmul : (Nat.choose m (n + 1) * (n + 1) : ℕ) = Nat.choose m n * (m - n) := by
        have h1 := Nat.choose_succ_right_eq m n
        linarith
      have hq : ((Nat.choose m (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ)) =
          (Nat.choose m n : ℚ) * ((m : ℚ) - (n : ℚ)) := by
        have hcast : ((Nat.choose m (n + 1) * (n + 1) : ℕ) : ℚ) =
            ((Nat.choose m n * (m - n) : ℕ) : ℚ) := by exact_mod_cast hmul
        push_cast [Nat.cast_sub h] at hcast ⊢
        linarith
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (div_eq_iff hn1).2 hq.symm
    · have hgt : m < n + 1 := by omega
      have hch1 : Nat.choose m (n + 1) = 0 := Nat.choose_eq_zero_of_lt hgt
      by_cases hmn : m = n
      · subst hmn; simp
      · have hlt : m < n := by omega
        have hch0 : Nat.choose m n = 0 := Nat.choose_eq_zero_of_lt hlt
        simp [hch0, hch1]

/-- Upper negation for `qBinom`: `qBinom (-(m : ℚ)) i = (-1)^i * choose(m + i - 1, i)` for `m ≥ 1`. -/
theorem qBinom_neg_nat_succ (m : ℕ) :
    ∀ i : ℕ, qBinom (-((m + 1 : ℕ) : ℚ)) i = (-1 : ℚ) ^ i * (Nat.choose (m + i) i : ℚ)
  | 0 => by simp
  | i + 1 => by
    rw [qBinom_succ, qBinom_neg_nat_succ m i]
    have hmul : Nat.choose (m + (i + 1)) (i + 1) * (i + 1) =
        Nat.choose (m + i) i * (m + i + 1) := by
      have h1 : (m + i + 1) * Nat.choose (m + i) i =
          Nat.choose (m + i + 1) (i + 1) * (i + 1) :=
        Nat.add_one_mul_choose_eq (m + i) i
      rw [show m + (i + 1) = m + i + 1 by omega]
      linarith
    have hq : (Nat.choose (m + (i + 1)) (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) =
        (Nat.choose (m + i) i : ℚ) * (((m + 1 : ℕ) : ℚ) + (i : ℚ)) := by
      have hcast : ((Nat.choose (m + (i + 1)) (i + 1) * (i + 1) : ℕ) : ℚ) =
          ((Nat.choose (m + i) i * (m + i + 1) : ℕ) : ℚ) := by exact_mod_cast hmul
      push_cast at hcast ⊢
      linarith
    have hi1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_eq_iff hi1]
    calc (-1 : ℚ) ^ i * (Nat.choose (m + i) i : ℚ) * (-((m + 1 : ℕ) : ℚ) - (i : ℚ))
        = (-1 : ℚ) ^ (i + 1) * ((Nat.choose (m + i) i : ℚ) * (((m + 1 : ℕ) : ℚ) + (i : ℚ))) := by
          rw [pow_succ]; ring
      _ = (-1 : ℚ) ^ (i + 1) * (Nat.choose (m + (i + 1)) (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) := by
          rw [← hq]; ring

/-! ## Normalized Ulrich Newton power sums and Bernoulli polynomial closed form -/

/-- Normalized Ulrich Newton power sums `p̃_j(D) = p_j(r, D) / r`, defined by
`p̃_0(D) = 1` and `(j + 1) p̃_j(D) = (-1)^j - ∑_{i=0}^{j-1} choose(j + 1, i) (-D)^{j - i} p̃_i(D)`
(`arXiv:2612.10140v1`, Lemma 5.4). -/
def ulrichPowerSum (D : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    ((-1 : ℚ) ^ (n + 1) -
      ∑ i ∈ (Finset.range (n + 1)).attach,
        (Nat.choose (n + 2) i.1 : ℚ) * (-D) ^ (n + 1 - i.1) *
          ulrichPowerSum D i.1) / ((n + 2 : ℕ) : ℚ)
termination_by j => j
decreasing_by
  exact Finset.mem_range.1 i.2

@[simp]
theorem ulrichPowerSum_zero (D : ℚ) : ulrichPowerSum D 0 = 1 := by
  rw [ulrichPowerSum]

theorem ulrichPowerSum_of_ne_zero (D : ℚ) {j : ℕ} (hj : j ≠ 0) :
    ulrichPowerSum D j =
      ((-1 : ℚ) ^ j -
        ∑ i ∈ Finset.range j,
          (Nat.choose (j + 1) i : ℚ) * (-D) ^ (j - i) * ulrichPowerSum D i) /
        ((j + 1 : ℕ) : ℚ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  conv_lhs => rw [ulrichPowerSum]
  congr 2
  exact Finset.sum_attach (Finset.range (n + 1)) fun i =>
    (Nat.choose (n + 2) i : ℚ) * (-D) ^ (n + 1 - i) * ulrichPowerSum D i

theorem ulrichPowerSum_mul_succ (D : ℚ) {j : ℕ} (hj : j ≠ 0) :
    ((j + 1 : ℕ) : ℚ) * ulrichPowerSum D j =
      (-1 : ℚ) ^ j -
        ∑ i ∈ Finset.range j,
          (Nat.choose (j + 1) i : ℚ) * (-D) ^ (j - i) * ulrichPowerSum D i := by
  rw [ulrichPowerSum_of_ne_zero D hj]
  have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  exact mul_div_cancel₀ _ hj1

/-- Full sum form of the Ulrich power-sum recurrence for every `j ≥ 0`:
`∑_{i=0}^j choose(j + 1, i) (-D)^{j - i} p̃_i(D) = (-1)^j`. -/
theorem ulrichPowerSum_full_sum (D : ℚ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1),
      (Nat.choose (j + 1) i : ℚ) * (-D) ^ (j - i) * ulrichPowerSum D i = (-1 : ℚ) ^ j := by
  by_cases hj : j = 0
  · subst hj; simp
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_succ_self_right]
    have hrec := ulrichPowerSum_mul_succ D hj
    linarith

/-- Evaluation of `Polynomial.sum_bernoulli`:
`∑_{k=0}^n choose(n + 1, k) * B_k(x) = (n + 1) * x^n`. -/
theorem sum_bernoulli_eval (n : ℕ) (x : ℚ) :
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose (n + 1) k : ℚ) * (Polynomial.bernoulli k).eval x =
      ((n + 1 : ℕ) : ℚ) * x ^ n := by
  have h := congr_arg (Polynomial.eval x) (Polynomial.sum_bernoulli n)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_monomial] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_smul, smul_eq_mul]
  · push_cast; ring

/-- **Exact Bernoulli-Polynomial Closed Form for Ulrich Power Sums**:
For every `D ≠ 0` and every `j ≥ 0`,
`p̃_j(D) = (D^{j+1} / (j + 1)) * (B_{j+1}(1) - B_{j+1}(1 - 1/D))`. -/
theorem ulrichPowerSum_eq_bernoulli_diff {D : ℚ} (hD : D ≠ 0) (j : ℕ) :
    ulrichPowerSum D j =
      D ^ (j + 1) / ((j + 1 : ℕ) : ℚ) *
        ((Polynomial.bernoulli (j + 1)).eval 1 -
          (Polynomial.bernoulli (j + 1)).eval (1 - D⁻¹)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · subst hj
      simp only [ulrichPowerSum_zero, zero_add, pow_one, Nat.cast_one, div_one,
        Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hD]
      ring
    · -- Evaluate `sum_bernoulli_eval (j + 1)` at `0` and at `D⁻¹`.
      have h0 : ∑ k ∈ Finset.range (j + 2),
          (Nat.choose (j + 2) k : ℚ) * (Polynomial.bernoulli k).eval 0 = 0 := by
        rw [sum_bernoulli_eval (j + 1) 0, zero_pow (Nat.succ_ne_zero _), mul_zero]
      have hx : ∑ k ∈ Finset.range (j + 2),
          (Nat.choose (j + 2) k : ℚ) * (Polynomial.bernoulli k).eval D⁻¹ =
          ((j + 2 : ℕ) : ℚ) * (D⁻¹) ^ (j + 1) :=
        sum_bernoulli_eval (j + 1) D⁻¹
      -- Subtract and peel off `k = 0` (where `B_0 = 1` cancels!).
      have hdiff : ∑ k ∈ Finset.range (j + 1),
          (Nat.choose (j + 2) (k + 1) : ℚ) *
            ((Polynomial.bernoulli (k + 1)).eval 0 -
              (Polynomial.bernoulli (k + 1)).eval D⁻¹) =
          -((j + 2 : ℕ) : ℚ) * (D⁻¹) ^ (j + 1) := by
        have hsub : (∑ k ∈ Finset.range (j + 2),
            (Nat.choose (j + 2) k : ℚ) * (Polynomial.bernoulli k).eval 0) -
            (∑ k ∈ Finset.range (j + 2),
              (Nat.choose (j + 2) k : ℚ) * (Polynomial.bernoulli k).eval D⁻¹) =
            -((j + 2 : ℕ) : ℚ) * (D⁻¹) ^ (j + 1) := by linarith
        rw [Finset.sum_range_succ' _ (j + 1), Finset.sum_range_succ' _ (j + 1)] at hsub
        simp only [Nat.choose_zero_right, Nat.cast_one, Polynomial.bernoulli_zero,
          Polynomial.eval_one, mul_one] at hsub
        have hcomb : (∑ k ∈ Finset.range (j + 1),
            (Nat.choose (j + 2) (k + 1) : ℚ) * (Polynomial.bernoulli (k + 1)).eval 0) -
            (∑ k ∈ Finset.range (j + 1),
              (Nat.choose (j + 2) (k + 1) : ℚ) * (Polynomial.bernoulli (k + 1)).eval D⁻¹) =
            ∑ k ∈ Finset.range (j + 1),
              (Nat.choose (j + 2) (k + 1) : ℚ) *
                ((Polynomial.bernoulli (k + 1)).eval 0 -
                  (Polynomial.bernoulli (k + 1)).eval D⁻¹) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        linarith
      -- Rewrite `B_{k+1}(0)` and `B_{k+1}(D⁻¹)` via `bernoulli_eval_one_sub`.
      have hsym : ∀ k : ℕ,
          (Polynomial.bernoulli (k + 1)).eval 0 -
            (Polynomial.bernoulli (k + 1)).eval D⁻¹ =
          (-1 : ℚ) ^ (k + 1) *
            ((Polynomial.bernoulli (k + 1)).eval 1 -
              (Polynomial.bernoulli (k + 1)).eval (1 - D⁻¹)) := by
        intro k
        have h1 := Polynomial.bernoulli_eval_one_sub (k + 1) 1
        have h2 := Polynomial.bernoulli_eval_one_sub (k + 1) D⁻¹
        rw [sub_self] at h1
        have hpm : ((-1 : ℚ) ^ (k + 1)) * ((-1 : ℚ) ^ (k + 1)) = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        calc (Polynomial.bernoulli (k + 1)).eval 0 -
              (Polynomial.bernoulli (k + 1)).eval D⁻¹
            = (-1 : ℚ) ^ (k + 1) * (Polynomial.bernoulli (k + 1)).eval 1 -
                ((-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1)) *
                  (Polynomial.bernoulli (k + 1)).eval D⁻¹ := by
              rw [h1, hpm, one_mul]
          _ = (-1 : ℚ) ^ (k + 1) *
                ((Polynomial.bernoulli (k + 1)).eval 1 -
                  (Polynomial.bernoulli (k + 1)).eval (1 - D⁻¹)) := by
              rw [mul_assoc, ← h2]; ring
      -- Turn `hdiff` into the full Ulrich binomial sum with the candidate closed form.
      let cand : ℕ → ℚ := fun i =>
        D ^ (i + 1) / ((i + 1 : ℕ) : ℚ) *
          ((Polynomial.bernoulli (i + 1)).eval 1 -
            (Polynomial.bernoulli (i + 1)).eval (1 - D⁻¹))
      have hcand_sum : ∑ i ∈ Finset.range (j + 1),
          (Nat.choose (j + 1) i : ℚ) * (-D) ^ (j - i) * cand i = (-1 : ℚ) ^ j := by
        have hterm : ∀ i ∈ Finset.range (j + 1),
            (Nat.choose (j + 1) i : ℚ) * (-D) ^ (j - i) * cand i =
              (-1 : ℚ) ^ (j + 1) * D ^ (j + 1) / ((j + 2 : ℕ) : ℚ) *
                ((Nat.choose (j + 2) (i + 1) : ℚ) *
                  ((Polynomial.bernoulli (i + 1)).eval 0 -
                    (Polynomial.bernoulli (i + 1)).eval D⁻¹)) := by
          intro i hi
          have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
          have hch_nat : (j + 2) * Nat.choose (j + 1) i =
              Nat.choose (j + 2) (i + 1) * (i + 1) :=
            Nat.add_one_mul_choose_eq (j + 1) i
          have hch_q : ((j + 2 : ℕ) : ℚ) * (Nat.choose (j + 1) i : ℚ) =
              (Nat.choose (j + 2) (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) := by
            exact_mod_cast hch_nat
          have hi1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hj2 : ((j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
          have hpow2 : (-D) ^ (j - i) * D ^ (i + 1) =
              (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (i + 1) * D ^ (j + 1) := by
            rw [show (-D : ℚ) = (-1 : ℚ) * D by ring, mul_pow, mul_assoc, ← pow_add,
              show j - i + (i + 1) = j + 1 by omega]
            have hsign : (-1 : ℚ) ^ (j - i) = (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (i + 1) := by
              have h1 : (-1 : ℚ) ^ (j - i) * (-1 : ℚ) ^ (i + 1) * (-1 : ℚ) ^ (i + 1) =
                  (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (i + 1) := by
                rw [← pow_add, show j - i + (i + 1) = j + 1 by omega]
              have h2 : (-1 : ℚ) ^ (i + 1) * (-1 : ℚ) ^ (i + 1) = 1 := by
                rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
              calc (-1 : ℚ) ^ (j - i)
                  = (-1 : ℚ) ^ (j - i) * ((-1 : ℚ) ^ (i + 1) * (-1 : ℚ) ^ (i + 1)) := by
                    rw [h2, mul_one]
                _ = (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (i + 1) := by
                    rw [← mul_assoc, h1]
            rw [hsign]
          dsimp only [cand]
          rw [hsym i]
          set Δ := (Polynomial.bernoulli (i + 1)).eval 1 -
            (Polynomial.bernoulli (i + 1)).eval (1 - D⁻¹)
          rw [show (Nat.choose (j + 1) i : ℚ) * (-D) ^ (j - i) *
              (D ^ (i + 1) / ((i + 1 : ℕ) : ℚ) * Δ) =
              ((Nat.choose (j + 1) i : ℚ) * ((-D) ^ (j - i) * D ^ (i + 1)) * Δ) /
                ((i + 1 : ℕ) : ℚ) by ring]
          rw [show (-1 : ℚ) ^ (j + 1) * D ^ (j + 1) / ((j + 2 : ℕ) : ℚ) *
              ((Nat.choose (j + 2) (i + 1) : ℚ) * ((-1 : ℚ) ^ (i + 1) * Δ)) =
              ((-1 : ℚ) ^ (j + 1) * D ^ (j + 1) *
                (Nat.choose (j + 2) (i + 1) : ℚ) * (-1 : ℚ) ^ (i + 1) * Δ) /
                ((j + 2 : ℕ) : ℚ) by ring]
          rw [div_eq_div_iff hi1 hj2]
          calc (Nat.choose (j + 1) i : ℚ) * ((-D) ^ (j - i) * D ^ (i + 1)) * Δ *
                ((j + 2 : ℕ) : ℚ)
              = (((j + 2 : ℕ) : ℚ) * (Nat.choose (j + 1) i : ℚ)) *
                  ((-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (i + 1) * D ^ (j + 1)) * Δ := by
                rw [hpow2]; ring
            _ = (-1 : ℚ) ^ (j + 1) * D ^ (j + 1) *
                  (Nat.choose (j + 2) (i + 1) : ℚ) * (-1 : ℚ) ^ (i + 1) * Δ *
                  ((i + 1 : ℕ) : ℚ) := by
                rw [hch_q]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hdiff]
        have hj2 : ((j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have hDpow : D ^ (j + 1) * (D⁻¹) ^ (j + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
        calc (-1 : ℚ) ^ (j + 1) * D ^ (j + 1) / ((j + 2 : ℕ) : ℚ) *
              (-((j + 2 : ℕ) : ℚ) * (D⁻¹) ^ (j + 1))
            = -((-1 : ℚ) ^ (j + 1)) * (D ^ (j + 1) * (D⁻¹) ^ (j + 1)) *
                (((j + 2 : ℕ) : ℚ) / ((j + 2 : ℕ) : ℚ)) := by ring
          _ = (-1 : ℚ) ^ j := by
              rw [hDpow, div_self hj2, pow_succ]
              ring
      -- Compare `ulrichPowerSum_full_sum` and `hcand_sum` using the induction hypothesis on `i < j`.
      have hfull := ulrichPowerSum_full_sum D j
      rw [Finset.sum_range_succ] at hfull hcand_sum
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_succ_self_right] at hfull hcand_sum
      have hprev : ∑ i ∈ Finset.range j,
          (Nat.choose (j + 1) i : ℚ) * (-D) ^ (j - i) * ulrichPowerSum D i =
          ∑ i ∈ Finset.range j,
            (Nat.choose (j + 1) i : ℚ) * (-D) ^ (j - i) * cand i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ih i (Finset.mem_range.1 hi)]
      have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hj1
      linarith

theorem ulrichPowerSum_one (D : ℚ) : ulrichPowerSum D 1 = (D - 1) / 2 := by
  rw [ulrichPowerSum_of_ne_zero D one_ne_zero]
  simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_one,
    ulrichPowerSum_zero, one_mul, mul_one]
  norm_num
  ring

theorem ulrichPowerSum_two (D : ℚ) : ulrichPowerSum D 2 = (D - 1) * (D - 2) / 6 := by
  rw [ulrichPowerSum_of_ne_zero D (by decide)]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [ulrichPowerSum_zero, ulrichPowerSum_one]
  simp only [Nat.choose]
  norm_num
  ring

theorem ulrichPowerSum_three (D : ℚ) : ulrichPowerSum D 3 = -(D - 1) ^ 2 / 4 := by
  rw [ulrichPowerSum_of_ne_zero D (by decide)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [ulrichPowerSum_zero, ulrichPowerSum_one, ulrichPowerSum_two]
  simp only [Nat.choose]
  norm_num
  ring

/-! ## Universal Ulrich Chern polynomials via Newton's recurrence -/

/-- Universal rational Ulrich Chern coefficients `C_j(r, D)` defined by `C_0(r, D) = 1` and
`j * C_j(r, D) = r * ∑_{i=1}^j (-1)^{i-1} p̃_i(D) C_{j-i}(r, D)`
(`arXiv:2612.10140v1`, Lemma 5.4). -/
def ulrichChern (r D : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (r * ∑ i ∈ (Finset.Icc 1 (n + 1)).attach,
      (-1 : ℚ) ^ (i.1 - 1) * ulrichPowerSum D i.1 *
        ulrichChern r D (n + 1 - i.1)) / ((n + 1 : ℕ) : ℚ)
termination_by j => j
decreasing_by
  have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.1 i.2).1
  omega

@[simp]
theorem ulrichChern_zero (r D : ℚ) : ulrichChern r D 0 = 1 := by
  rw [ulrichChern]

theorem ulrichChern_of_ne_zero (r D : ℚ) {j : ℕ} (hj : j ≠ 0) :
    ulrichChern r D j =
      (r * ∑ i ∈ Finset.Icc 1 j,
        (-1 : ℚ) ^ (i - 1) * ulrichPowerSum D i * ulrichChern r D (j - i)) / (j : ℚ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  conv_lhs => rw [ulrichChern]
  rw [Finset.sum_attach (Finset.Icc 1 (n + 1)) fun i =>
    (-1 : ℚ) ^ (i - 1) * ulrichPowerSum D i * ulrichChern r D (n + 1 - i)]

theorem ulrichChern_mul_index (r D : ℚ) {j : ℕ} (hj : j ≠ 0) :
    (j : ℚ) * ulrichChern r D j =
      r * ∑ i ∈ Finset.Icc 1 j,
        (-1 : ℚ) ^ (i - 1) * ulrichPowerSum D i * ulrichChern r D (j - i) := by
  rw [ulrichChern_of_ne_zero r D hj]
  have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hj
  exact mul_div_cancel₀ _ hjq

theorem ulrichChern_one (r D : ℚ) : ulrichChern r D 1 = r * (D - 1) / 2 := by
  rw [ulrichChern_of_ne_zero r D one_ne_zero]
  simp [ulrichPowerSum_one]
  ring

/-! ## Formal power series Helpers: binomial powers, negative binomial powers, and Möbius substitution -/

/-- Coefficient of `(1 - c X)^m` in `ℚ⟦X⟧`. -/
theorem coeff_one_sub_C_mul_X_pow (c : ℚ) :
    ∀ (m i : ℕ),
      PowerSeries.coeff i ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ m) =
        (Nat.choose m i : ℚ) * (-c) ^ i
  | 0, 0 => by simp
  | 0, i + 1 => by simp
  | m + 1, 0 => by simp
  | m + 1, i + 1 => by
    rw [pow_succ, show (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) =
        1 + PowerSeries.C (-c) * PowerSeries.X by simp [sub_eq_add_neg]]
    rw [mul_add, mul_one, map_add]
    rw [show ((1 + PowerSeries.C (-c) * PowerSeries.X : ℚ⟦X⟧) ^ m *
        (PowerSeries.C (-c) * PowerSeries.X)) =
        PowerSeries.C (-c) * (PowerSeries.X *
          (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ m) by
      simp [sub_eq_add_neg]; ring]
    rw [show (1 + PowerSeries.C (-c) * PowerSeries.X : ℚ⟦X⟧) =
        1 - PowerSeries.C c * PowerSeries.X by simp [sub_eq_add_neg]]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_one_sub_C_mul_X_pow c m (i + 1), coeff_one_sub_C_mul_X_pow c m i]
    rw [Nat.choose_succ_succ m i, Nat.cast_add, pow_succ]
    ring

/-- Explicit negative binomial series `∑_{s ≥ 0} choose(m + s, s) c^s X^s = ((1 - c X)^{m+1})⁻¹`. -/
def negBinomSeries (c : ℚ) (m : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun s => (Nat.choose (m + s) s : ℚ) * c ^ s

theorem one_sub_C_mul_X_mul_negBinomSeries_zero (c : ℚ) :
    (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) * negBinomSeries c 0 = 1 := by
  ext s
  cases s with
  | zero => simp [negBinomSeries]
  | succ s =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    simp [negBinomSeries, pow_succ]
    ring

theorem one_sub_C_mul_X_mul_negBinomSeries_succ (c : ℚ) (m : ℕ) :
    (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) * negBinomSeries c (m + 1) =
      negBinomSeries c m := by
  ext s
  cases s with
  | zero => simp [negBinomSeries]
  | succ s =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    simp only [negBinomSeries, PowerSeries.coeff_mk]
    have hch : Nat.choose (m + 1 + (s + 1)) (s + 1) =
        Nat.choose (m + 1 + s) s + Nat.choose (m + (s + 1)) (s + 1) := by
      rw [show m + 1 + (s + 1) = (m + 1 + s) + 1 by omega,
        Nat.choose_succ_succ (m + 1 + s) s,
        show m + 1 + s = m + (s + 1) by omega]
    have hchq : (Nat.choose (m + 1 + (s + 1)) (s + 1) : ℚ) =
        (Nat.choose (m + 1 + s) s : ℚ) + (Nat.choose (m + (s + 1)) (s + 1) : ℚ) := by
      exact_mod_cast hch
    rw [hchq, pow_succ]
    ring

theorem pow_mul_negBinomSeries (c : ℚ) :
    ∀ m : ℕ, (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ (m + 1) * negBinomSeries c m = 1
  | 0 => by simpa using one_sub_C_mul_X_mul_negBinomSeries_zero c
  | m + 1 => by
    calc (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ (m + 2) * negBinomSeries c (m + 1)
        = (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ (m + 1) *
            ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) * negBinomSeries c (m + 1)) := by
          rw [pow_succ]; ring
      _ = (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ (m + 1) * negBinomSeries c m := by
          rw [one_sub_C_mul_X_mul_negBinomSeries_succ]
      _ = 1 := pow_mul_negBinomSeries c m

theorem constantCoeff_one_sub_C_mul_X_pow (c : ℚ) (m : ℕ) :
    PowerSeries.constantCoeff ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ m) = 1 := by
  simp

theorem negBinomSeries_eq_inv (c : ℚ) (m : ℕ) :
    negBinomSeries c m = ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · rw [mul_comm]
    exact pow_mul_negBinomSeries c m
  · rw [constantCoeff_one_sub_C_mul_X_pow]
    exact one_ne_zero

theorem coeff_inv_one_sub_C_mul_X_pow (c : ℚ) (m s : ℕ) :
    PowerSeries.coeff s (((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))⁻¹) =
      (Nat.choose (m + s) s : ℚ) * c ^ s := by
  rw [← negBinomSeries_eq_inv]
  simp [negBinomSeries]

/-- Möbius map `φ_c(X) = X * (1 - c X)⁻¹` in `ℚ⟦X⟧`. -/
noncomputable def mobiusSeries (c : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.X * (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧)⁻¹

theorem constantCoeff_mobiusSeries (c : ℚ) :
    PowerSeries.constantCoeff (mobiusSeries c) = 0 := by
  simp [mobiusSeries]

theorem hasSubst_mobiusSeries (c : ℚ) : PowerSeries.HasSubst (mobiusSeries c) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_mobiusSeries c)

theorem coeff_mobiusSeries_pow_of_lt (c : ℚ) {d e : ℕ} (h : e < d) :
    PowerSeries.coeff e (mobiusSeries c ^ d) = 0 := by
  rw [mobiusSeries, mul_pow, mul_comm (PowerSeries.X ^ d), PowerSeries.coeff_mul_X_pow']
  simp [not_le.2 h]

/-- Coefficient of `(1 - c X)^r * (mobiusSeries c)^j` equals `qBinom (r - j) (k - j) * (-c)^{k - j}`
for `j ≤ k` (and `0` for `k < j`). -/
theorem coeff_one_sub_pow_mul_mobius_pow (c : ℚ) (r j k : ℕ) (hjk : j ≤ k) :
    PowerSeries.coeff k
      ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ r * mobiusSeries c ^ j) =
      qBinom ((r : ℚ) - (j : ℚ)) (k - j) * (-c) ^ (k - j) := by
  set u : ℚ⟦X⟧ := 1 - PowerSeries.C c * PowerSeries.X
  rw [mobiusSeries, mul_pow, show u ^ r * (PowerSeries.X ^ j * u⁻¹ ^ j) =
      (u ^ r * (u ^ j)⁻¹) * PowerSeries.X ^ j by
    rw [PowerSeries.inv_pow u j]; ring]
  rw [PowerSeries.coeff_mul_X_pow', ite_eq_left hjk]
  by_cases hjr : j ≤ r
  · have hcancel : u ^ r * (u ^ j)⁻¹ = u ^ (r - j) := by
      have hrj : r = (r - j) + j := (Nat.sub_add_cancel hjr).symm
      conv_lhs => rw [hrj, pow_add]
      rw [mul_assoc, PowerSeries.mul_inv_cancel (u ^ j) (by simp [u]), mul_one]
    rw [hcancel, coeff_one_sub_C_mul_X_pow c (r - j) (k - j)]
    have hsub : ((r : ℚ) - (j : ℚ)) = ((r - j : ℕ) : ℚ) := (Nat.cast_sub hjr).symm
    rw [hsub, qBinom_natCast]
  · have hlt : r < j := Nat.lt_of_not_ge hjr
    set m := j - r - 1
    have hjm : j = r + (m + 1) := by omega
    have hcancel : u ^ r * (u ^ j)⁻¹ = (u ^ (m + 1))⁻¹ := by
      rw [hjm, pow_add, PowerSeries.mul_inv_rev, ← mul_assoc,
        mul_comm (u ^ r)]
      calc (u ^ (m + 1))⁻¹ * u ^ r * (u ^ r)⁻¹
          = (u ^ (m + 1))⁻¹ * (u ^ r * (u ^ r)⁻¹) := by ring
        _ = (u ^ (m + 1))⁻¹ := by
            rw [PowerSeries.mul_inv_cancel (u ^ r) (by simp [u]), mul_one]
    rw [hcancel, coeff_inv_one_sub_C_mul_X_pow c m (k - j)]
    have hsub : ((r : ℚ) - (j : ℚ)) = -((m + 1 : ℕ) : ℚ) := by
      rw [hjm]; push_cast; ring
    rw [hsub, qBinom_neg_nat_succ m (k - j)]
    rw [show (-c) ^ (k - j) = (-1 : ℚ) ^ (k - j) * c ^ (k - j) by
      rw [show (-c : ℚ) = (-1 : ℚ) * c by ring, mul_pow]]
    have hpm : (-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (k - j) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (Nat.choose (m + (k - j)) (k - j) : ℚ) * c ^ (k - j)
        = ((-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (k - j)) *
            (Nat.choose (m + (k - j)) (k - j) : ℚ) * c ^ (k - j) := by
          rw [hpm, one_mul]
      _ = (-1 : ℚ) ^ (k - j) * (Nat.choose (m + (k - j)) (k - j) : ℚ) *
            ((-1 : ℚ) ^ (k - j) * c ^ (k - j)) := by ring

/-- Exact `k`-th coefficient of `(1 - c X)^r * f(X / (1 - c X))` in `ℚ⟦X⟧`. -/
theorem coeff_one_sub_pow_mul_subst_mobius (c : ℚ) (r : ℕ) (f : ℚ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k
      ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ r * f.subst (mobiusSeries c)) =
      ∑ j ∈ Finset.range (k + 1),
        PowerSeries.coeff j f *
          qBinom ((r : ℚ) - (j : ℚ)) (k - j) * (-c) ^ (k - j) := by
  -- Compare with replacing `f` by its polynomial truncation of degree `≤ k` (`trunc (k + 1) f`)!
  have htrunc :
      PowerSeries.coeff k
        ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ r * f.subst (mobiusSeries c)) =
      PowerSeries.coeff k
        ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ r *
          (∑ j ∈ Finset.range (k + 1),
            PowerSeries.C (PowerSeries.coeff j f) * mobiusSeries c ^ j)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p.2 ≤ k := by
      have := Finset.mem_antidiagonal.1 hp
      omega
    congr 1
    rw [PowerSeries.coeff_subst' (hasSubst_mobiusSeries c), map_sum]
    have hsupp : Function.support
        (fun d => PowerSeries.coeff d f • PowerSeries.coeff p.2 (mobiusSeries c ^ d)) ⊆
        ↑(Finset.range (k + 1)) := by
      intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hlt : p.2 < d := by omega
      rw [coeff_mobiusSeries_pow_of_lt c hlt, smul_zero] at hd
      exact hd rfl
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_C_mul, smul_eq_mul]
  rw [htrunc, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rw [show (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ r *
      (PowerSeries.C (PowerSeries.coeff j f) * mobiusSeries c ^ j) =
      PowerSeries.C (PowerSeries.coeff j f) *
        ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ r * mobiusSeries c ^ j) by ring]
  rw [PowerSeries.coeff_C_mul, coeff_one_sub_pow_mul_mobius_pow c r j k hjk]
  ring

/-! ## Formal power series ODE, Whitney functional equation, and self-duality -/

/-- Derivative of `1 - c X` in `ℚ⟦X⟧`. -/
theorem derivative_one_sub_C_mul_X (c : ℚ) :
    d⁄dX (1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) = -PowerSeries.C c := by
  ext n
  rw [PowerSeries.coeff_derivative]
  cases n with
  | zero => simp
  | succ n => simp

/-- Derivative of `mobiusSeries c = X * (1 - c X)⁻¹` is `((1 - c X)^2)⁻¹`. -/
theorem derivative_mobiusSeries (c : ℚ) :
    d⁄dX (mobiusSeries c) = ((1 - PowerSeries.C c * PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹ := by
  set u : ℚ⟦X⟧ := 1 - PowerSeries.C c * PowerSeries.X
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by simp [u]
  have hdX : d⁄dX (PowerSeries.X : ℚ⟦X⟧) = 1 := by
    simp
  have huinv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u hu0
  have hu_sum : u + PowerSeries.C c * PowerSeries.X = 1 := by simp only [u]; ring
  rw [mobiusSeries, Derivation.leibniz, hdX, PowerSeries.derivative_inv',
    derivative_one_sub_C_mul_X, smul_eq_mul, smul_eq_mul, ← PowerSeries.inv_pow]
  change PowerSeries.X * (-u⁻¹ ^ 2 * -PowerSeries.C c) + u⁻¹ * 1 = u⁻¹ ^ 2
  calc PowerSeries.X * (-u⁻¹ ^ 2 * -PowerSeries.C c) + u⁻¹ * 1
      = u⁻¹ * (u * u⁻¹) + u⁻¹ ^ 2 * (PowerSeries.C c * PowerSeries.X) := by
        rw [huinv]; ring
    _ = u⁻¹ ^ 2 * (u + PowerSeries.C c * PowerSeries.X) := by ring
    _ = u⁻¹ ^ 2 := by rw [hu_sum, mul_one]

/-- Logarithmic slope series `S_D(X) = ∑_{i ≥ 0} (-1)^i p̃_{i+1}(D) X^i` in `ℚ⟦X⟧`. -/
def ulrichSlopeSeries (D : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun i => (-1 : ℚ) ^ i * ulrichPowerSum D (i + 1)

/-- Formal total Ulrich Chern power series `C_{r,D}(X) = ∑_{j ≥ 0} C_j(r, D) X^j` in `ℚ⟦X⟧`. -/
def ulrichChernSeries (r D : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk (ulrichChern r D)

@[simp]
theorem constantCoeff_ulrichChernSeries (r D : ℚ) :
    PowerSeries.constantCoeff (ulrichChernSeries r D) = 1 := by
  simp [ulrichChernSeries]

/-- Newton's recurrence as a differential equation in `ℚ⟦X⟧`:
`C'_{r,D}(X) = r * S_D(X) * C_{r,D}(X)`. -/
theorem derivative_ulrichChernSeries (r D : ℚ) :
    d⁄dX (ulrichChernSeries r D) =
      PowerSeries.C r * ulrichSlopeSeries D * ulrichChernSeries r D := by
  ext n
  rw [PowerSeries.coeff_derivative, ulrichChernSeries, PowerSeries.coeff_mk,
    mul_comm (ulrichChern r D (n + 1))]
  have hmul := ulrichChern_mul_index r D (Nat.succ_ne_zero n)
  push_cast at hmul
  rw [hmul, mul_assoc, PowerSeries.coeff_C_mul]
  congr 1
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_bij (fun i _ => (i - 1, n + 1 - i)) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.1 hi with ⟨hi1, hin⟩
    rw [Finset.mem_antidiagonal]
    omega
  · intro i₁ hi₁ i₂ hi₂ hpair
    rcases Finset.mem_Icc.1 hi₁ with ⟨h1, _⟩
    rcases Finset.mem_Icc.1 hi₂ with ⟨h2, _⟩
    have := congr_arg Prod.fst hpair
    dsimp at this
    omega
  · intro p hp
    have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.1 hp
    refine ⟨p.1 + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    ext <;> omega
  · intro i hi
    rcases Finset.mem_Icc.1 hi with ⟨hi1, _⟩
    simp only [ulrichSlopeSeries, PowerSeries.coeff_mk,
      show i - 1 + 1 = i by omega]

/-- The slope series `S_D(X)` satisfies the Möbius transformation identity
`((1 - D X)^2)⁻¹ * S_D(X / (1 - D X)) - S_D(X) = D * ((1 - D X)⁻¹ - (1 - X)⁻¹)`. -/
theorem whitney_slope_identity (D : ℚ) :
    ((1 - PowerSeries.C D * PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹ *
        (ulrichSlopeSeries D).subst (mobiusSeries D) -
      ulrichSlopeSeries D =
      PowerSeries.C D *
        ((1 - PowerSeries.C D * PowerSeries.X : ℚ⟦X⟧)⁻¹ -
          (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) := by
  ext n
  -- Observe `((1 - D X)^2)⁻¹ * S.subst φ = (1 - D X)^0 * (1 + X * ...)`? Even simpler:
  -- use `(1 - D X)^0 * ((X^2 * S).subst φ)` shifted by 2, OR compute `[X^n]` directly via `coeff_subst'`!
  rw [map_sub, PowerSeries.coeff_C_mul, map_sub]
  have hinvD : PowerSeries.coeff n ((1 - PowerSeries.C D * PowerSeries.X : ℚ⟦X⟧)⁻¹) = D ^ n := by
    simpa using coeff_inv_one_sub_C_mul_X_pow D 0 n
  have hinv1 : PowerSeries.coeff n ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) = 1 := by
    have h := coeff_inv_one_sub_C_mul_X_pow 1 0 n
    simpa using h
  rw [hinvD, hinv1]
  -- Compute `coeff n (((1 - D X)^2)⁻¹ * (ulrichSlopeSeries D).subst (mobiusSeries D))`.
  set u : ℚ⟦X⟧ := 1 - PowerSeries.C D * PowerSeries.X
  have hlhs :
      PowerSeries.coeff n ((u ^ 2)⁻¹ * (ulrichSlopeSeries D).subst (mobiusSeries D)) =
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ i * ulrichPowerSum D (i + 1) *
            (Nat.choose (n + 1) (i + 1) : ℚ) * D ^ (n - i) := by
    have htrunc :
        PowerSeries.coeff n ((u ^ 2)⁻¹ * (ulrichSlopeSeries D).subst (mobiusSeries D)) =
        PowerSeries.coeff n
          ((u ^ 2)⁻¹ *
            ∑ i ∈ Finset.range (n + 1),
              PowerSeries.C (PowerSeries.coeff i (ulrichSlopeSeries D)) *
                mobiusSeries D ^ i) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : p.2 ≤ n := by have := Finset.mem_antidiagonal.1 hp; omega
      congr 1
      rw [PowerSeries.coeff_subst' (hasSubst_mobiusSeries D), map_sum]
      have hsupp : Function.support
          (fun d => PowerSeries.coeff d (ulrichSlopeSeries D) •
            PowerSeries.coeff p.2 (mobiusSeries D ^ d)) ⊆
          ↑(Finset.range (n + 1)) := by
        intro d hd
        rw [Function.mem_support] at hd
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        rw [coeff_mobiusSeries_pow_of_lt D (by omega : p.2 < d), smul_zero] at hd
        exact hd rfl
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PowerSeries.coeff_C_mul, smul_eq_mul]
    rw [htrunc, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    rw [show (u ^ 2)⁻¹ *
        (PowerSeries.C (PowerSeries.coeff i (ulrichSlopeSeries D)) * mobiusSeries D ^ i) =
        PowerSeries.C (PowerSeries.coeff i (ulrichSlopeSeries D)) *
          (((u ^ (i + 2))⁻¹) * PowerSeries.X ^ i) by
      rw [mobiusSeries, mul_pow, PowerSeries.inv_pow u i]
      have hpow : (u ^ 2)⁻¹ * (u ^ i)⁻¹ = (u ^ (i + 2))⁻¹ := by
        rw [show i + 2 = i + 2 from rfl, pow_add, PowerSeries.mul_inv_rev]
      calc (u ^ 2)⁻¹ *
            (PowerSeries.C (PowerSeries.coeff i (ulrichSlopeSeries D)) *
              (PowerSeries.X ^ i * (u ^ i)⁻¹))
          = PowerSeries.C (PowerSeries.coeff i (ulrichSlopeSeries D)) *
              (((u ^ 2)⁻¹ * (u ^ i)⁻¹) * PowerSeries.X ^ i) := by ring
        _ = PowerSeries.C (PowerSeries.coeff i (ulrichSlopeSeries D)) *
              ((u ^ (i + 2))⁻¹ * PowerSeries.X ^ i) := by rw [hpow]]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', ite_eq_left hin]
    have hinv_coeff := coeff_inv_one_sub_C_mul_X_pow D (i + 1) (n - i)
    rw [show i + 1 + 1 = i + 2 by omega] at hinv_coeff
    rw [hinv_coeff]
    have hch : Nat.choose (i + 1 + (n - i)) (n - i) = Nat.choose (n + 1) (i + 1) := by
      rw [show i + 1 + (n - i) = n + 1 by omega, ← Nat.choose_symm (by omega : i + 1 ≤ n + 1),
        show n + 1 - (i + 1) = n - i by omega]
    rw [hch]
    simp only [ulrichSlopeSeries, PowerSeries.coeff_mk]
    ring
  rw [hlhs]
  -- Peel off `i = n` from `range (n + 1)` (which cancels `coeff n (ulrichSlopeSeries D)`!).
  rw [Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero,
    ulrichSlopeSeries, PowerSeries.coeff_mk]
  -- Remaining sum `∑ i < n` comes directly from `ulrichPowerSum_full_sum D n`!
  have hrec := ulrichPowerSum_full_sum D n
  -- Multiply `hrec` by `(-1)^{n + 1} * D`:
  -- `hrec` says: `∑ k ∈ range (n + 1), choose(n + 1, k) (-D)^{n - k} p̃_k(D) = (-1)^n`.
  -- Peel `k = 0` (`(-D)^n * 1`) from `hrec`:
  rw [Finset.sum_range_succ' _ n] at hrec
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    ulrichPowerSum_zero, mul_one] at hrec
  have hsum_eq :
      ∑ i ∈ Finset.range n,
        (-1 : ℚ) ^ i * ulrichPowerSum D (i + 1) *
          (Nat.choose (n + 1) (i + 1) : ℚ) * D ^ (n - i) =
      (-1 : ℚ) ^ (n + 1) * D *
        ∑ i ∈ Finset.range n,
          (Nat.choose (n + 1) (i + 1) : ℚ) * (-D) ^ (n - (i + 1)) *
            ulrichPowerSum D (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < n := Finset.mem_range.1 hi
    have hpow : (-1 : ℚ) ^ (n + 1) * D * (-D) ^ (n - (i + 1)) =
        (-1 : ℚ) ^ i * D ^ (n - i) := by
      rw [show (-D : ℚ) = (-1 : ℚ) * D by ring, mul_pow]
      have hD1 : D * D ^ (n - (i + 1)) = D ^ (n - i) := by
        rw [show D * D ^ (n - (i + 1)) = D ^ (n - (i + 1) + 1) by rw [pow_succ, mul_comm],
          show n - (i + 1) + 1 = n - i by omega]
      have hs1 : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n - (i + 1)) = (-1 : ℚ) ^ i := by
        have hsq : (-1 : ℚ) ^ (i + 1) * (-1 : ℚ) ^ (i + 1) = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        have hadd : (-1 : ℚ) ^ (n - (i + 1)) * (-1 : ℚ) ^ (i + 1) = (-1 : ℚ) ^ n := by
          rw [← pow_add, show n - (i + 1) + (i + 1) = n by omega]
        calc (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n - (i + 1))
            = (-1 : ℚ) ^ (n + 1) * ((-1 : ℚ) ^ (n - (i + 1)) *
                ((-1 : ℚ) ^ (i + 1) * (-1 : ℚ) ^ (i + 1))) := by rw [hsq, mul_one]
          _ = (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ n * (-1 : ℚ) ^ (i + 1) := by
                rw [← mul_assoc ((-1 : ℚ) ^ (n - (i + 1))), hadd]; ring
          _ = (-1 : ℚ) ^ i := by
                have hnn : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
                  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
                rw [pow_succ ((-1 : ℚ)) n, show (-1 : ℚ) ^ n * -1 * (-1 : ℚ) ^ n * (-1 : ℚ) ^ (i + 1) =
                  ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * ((-1 : ℚ) * (-1 : ℚ) ^ (i + 1)) by ring,
                  hnn, one_mul, pow_succ ((-1 : ℚ)) i]
                ring
      calc (-1 : ℚ) ^ (n + 1) * D * ((-1 : ℚ) ^ (n - (i + 1)) * D ^ (n - (i + 1)))
          = ((-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n - (i + 1))) * (D * D ^ (n - (i + 1))) := by ring
        _ = (-1 : ℚ) ^ i * D ^ (n - i) := by rw [hs1, hD1]
    calc (-1 : ℚ) ^ i * ulrichPowerSum D (i + 1) *
          (Nat.choose (n + 1) (i + 1) : ℚ) * D ^ (n - i)
        = ((-1 : ℚ) ^ i * D ^ (n - i)) *
            (Nat.choose (n + 1) (i + 1) : ℚ) * ulrichPowerSum D (i + 1) := by ring
      _ = (-1 : ℚ) ^ (n + 1) * D *
            ((Nat.choose (n + 1) (i + 1) : ℚ) * (-D) ^ (n - (i + 1)) *
              ulrichPowerSum D (i + 1)) := by
          rw [← hpow]; ring
  rw [hsum_eq]
  have hsub_rec :
      ∑ i ∈ Finset.range n,
        (Nat.choose (n + 1) (i + 1) : ℚ) * (-D) ^ (n - (i + 1)) * ulrichPowerSum D (i + 1) =
      (-1 : ℚ) ^ n - (-D) ^ n := by linarith
  rw [hsub_rec]
  have hnn : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hDn : (-1 : ℚ) ^ (n + 1) * (-D) ^ n = -(D ^ n) := by
    rw [show (-D : ℚ) = (-1 : ℚ) * D by ring, mul_pow, pow_succ ((-1 : ℚ)) n]
    calc ((-1 : ℚ) ^ n * -1) * ((-1 : ℚ) ^ n * D ^ n)
        = -(((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * D ^ n) := by ring
      _ = -(D ^ n) := by rw [hnn, one_mul]
  have h1n : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ n = -1 := by
    rw [pow_succ ((-1 : ℚ)) n]
    calc ((-1 : ℚ) ^ n * -1) * (-1 : ℚ) ^ n
        = -((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) := by ring
      _ = -1 := by rw [hnn]
  calc (-1 : ℚ) ^ (n + 1) * D * ((-1 : ℚ) ^ n - (-D) ^ n) +
        (-1 : ℚ) ^ n * ulrichPowerSum D (n + 1) - (-1 : ℚ) ^ n * ulrichPowerSum D (n + 1)
      = D * ((-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ n - (-1 : ℚ) ^ (n + 1) * (-D) ^ n) := by ring
    _ = D * (D ^ n - 1) := by rw [h1n, hDn]; ring

/-- Constant coefficient of `f.subst (mobiusSeries c)` equals `constantCoeff f`. -/
theorem constantCoeff_subst_mobius (c : ℚ) (f : ℚ⟦X⟧) :
    PowerSeries.constantCoeff (f.subst (mobiusSeries c)) = PowerSeries.constantCoeff f := by
  have h := coeff_one_sub_pow_mul_subst_mobius c 0 f 0
  rw [Finset.sum_range_one] at h
  simpa using h

/-- **Whitney Four-Term Exact Sequence Power Series Identity**:
For every natural rank `r : ℕ` and degree `D : ℕ`,
`(1 - X)^{r D} * C_{r, D}(X) = (1 - D X)^r * C_{r, D}(X / (1 - D X))` in `ℚ⟦X⟧`. -/
theorem whitney_powerSeries_identity (r D : ℕ) :
    (1 - PowerSeries.X : ℚ⟦X⟧) ^ (r * D) * ulrichChernSeries (r : ℚ) (D : ℚ) =
      (1 - PowerSeries.C (D : ℚ) * PowerSeries.X : ℚ⟦X⟧) ^ r *
        (ulrichChernSeries (r : ℚ) (D : ℚ)).subst (mobiusSeries (D : ℚ)) := by
  set Cser := ulrichChernSeries (r : ℚ) (D : ℚ)
  set v : ℚ⟦X⟧ := 1 - PowerSeries.X
  set u : ℚ⟦X⟧ := 1 - PowerSeries.C (D : ℚ) * PowerSeries.X
  set L : ℚ⟦X⟧ := v ^ (r * D) * Cser
  set R : ℚ⟦X⟧ := u ^ r * Cser.subst (mobiusSeries (D : ℚ))
  have hv0 : PowerSeries.constantCoeff v ≠ 0 := by simp [v]
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by simp [u]
  have hR1 : PowerSeries.constantCoeff R = 1 := by
    simp [R, u, Cser, constantCoeff_subst_mobius]
  have hR0 : PowerSeries.constantCoeff R ≠ 0 := by rw [hR1]; exact one_ne_zero
  suffices hLR : L * R⁻¹ = 1 by
    have h1 : (1 : ℚ⟦X⟧) = L * R⁻¹ := hLR.symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hR0, one_mul] at h1
    exact h1.symm
  apply PowerSeries.derivative.ext
  · have hdv : d⁄dX v = -1 := by
      have h := derivative_one_sub_C_mul_X 1
      simp only [map_one, one_mul] at h
      exact h
    have hdu : d⁄dX u = -PowerSeries.C (D : ℚ) := derivative_one_sub_C_mul_X (D : ℚ)
    have hnatC : ∀ m : ℕ, (m : ℚ⟦X⟧) = PowerSeries.C (m : ℚ) := fun m => by
      ext k; cases k <;> simp
    have hdL : d⁄dX L =
        L * (PowerSeries.C (r : ℚ) *
          (ulrichSlopeSeries (D : ℚ) - PowerSeries.C (D : ℚ) * v⁻¹)) := by
      dsimp only [L]
      rw [Derivation.leibniz, PowerSeries.derivative_pow, hdv,
        derivative_ulrichChernSeries (r : ℚ) (D : ℚ), smul_eq_mul, smul_eq_mul]
      change v ^ (r * D) * (PowerSeries.C (r : ℚ) * ulrichSlopeSeries (D : ℚ) * Cser) +
          Cser * (↑(r * D) * v ^ (r * D - 1) * -1) =
        v ^ (r * D) * Cser *
          (PowerSeries.C (r : ℚ) * (ulrichSlopeSeries (D : ℚ) - PowerSeries.C (D : ℚ) * v⁻¹))
      by_cases hz : r * D = 0
      · have hrD : (r : ℚ) * (D : ℚ) = 0 := by exact_mod_cast hz
        have hCD : PowerSeries.C (r : ℚ) * PowerSeries.C (D : ℚ) = 0 := by
          rw [← map_mul, hrD, map_zero]
        simp only [hz, pow_zero, one_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        calc PowerSeries.C (r : ℚ) * ulrichSlopeSeries (D : ℚ) * Cser
            = Cser * (PowerSeries.C (r : ℚ) * ulrichSlopeSeries (D : ℚ) -
                (PowerSeries.C (r : ℚ) * PowerSeries.C (D : ℚ)) * v⁻¹) := by
              rw [hCD, zero_mul, sub_zero]; ring
          _ = Cser *
                (PowerSeries.C (r : ℚ) *
                  (ulrichSlopeSeries (D : ℚ) - PowerSeries.C (D : ℚ) * v⁻¹)) := by
              ring
      · have hsplit : v ^ (r * D - 1) * v = v ^ (r * D) := by
          rw [← pow_succ, show r * D - 1 + 1 = r * D by omega]
        have hvinv : v ^ (r * D - 1) = v ^ (r * D) * v⁻¹ := by
          calc v ^ (r * D - 1) = v ^ (r * D - 1) * (v * v⁻¹) := by
                rw [PowerSeries.mul_inv_cancel v hv0, mul_one]
            _ = (v ^ (r * D - 1) * v) * v⁻¹ := by ring
            _ = v ^ (r * D) * v⁻¹ := by rw [hsplit]
        rw [hnatC (r * D), Nat.cast_mul, map_mul, hvinv]
        ring
    have hdR : d⁄dX R =
        R * (PowerSeries.C (r : ℚ) *
          (((u ^ 2)⁻¹ * (ulrichSlopeSeries (D : ℚ)).subst (mobiusSeries (D : ℚ))) -
            PowerSeries.C (D : ℚ) * u⁻¹)) := by
      dsimp only [R]
      have hm := hasSubst_mobiusSeries (D : ℚ)
      rw [Derivation.leibniz, PowerSeries.derivative_pow, hdu,
        PowerSeries.derivative_subst hm,
        derivative_ulrichChernSeries (r : ℚ) (D : ℚ),
        derivative_mobiusSeries (D : ℚ), smul_eq_mul, smul_eq_mul]
      have hsub_mul :
          (PowerSeries.C (r : ℚ) * ulrichSlopeSeries (D : ℚ) * Cser).subst (mobiusSeries (D : ℚ)) =
            PowerSeries.C (r : ℚ) *
              (ulrichSlopeSeries (D : ℚ)).subst (mobiusSeries (D : ℚ)) *
              Cser.subst (mobiusSeries (D : ℚ)) := by
        rw [← PowerSeries.coe_substAlgHom hm, map_mul, map_mul,
          PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
        rfl
      change u ^ r *
            ((PowerSeries.C (r : ℚ) * ulrichSlopeSeries (D : ℚ) * Cser).subst
              (mobiusSeries (D : ℚ)) * (u ^ 2)⁻¹) +
          Cser.subst (mobiusSeries (D : ℚ)) * (↑r * u ^ (r - 1) * -PowerSeries.C (D : ℚ)) =
        u ^ r * Cser.subst (mobiusSeries (D : ℚ)) *
          (PowerSeries.C (r : ℚ) *
            (((u ^ 2)⁻¹ * (ulrichSlopeSeries (D : ℚ)).subst (mobiusSeries (D : ℚ))) -
              PowerSeries.C (D : ℚ) * u⁻¹))
      rw [hsub_mul]
      by_cases hr : r = 0
      · subst hr; simp
      · have hsplit : u ^ (r - 1) * u = u ^ r := by
          rw [← pow_succ, show r - 1 + 1 = r by omega]
        have huinv : u ^ (r - 1) = u ^ r * u⁻¹ := by
          calc u ^ (r - 1) = u ^ (r - 1) * (u * u⁻¹) := by
                rw [PowerSeries.mul_inv_cancel u hu0, mul_one]
            _ = (u ^ (r - 1) * u) * u⁻¹ := by ring
            _ = u ^ r * u⁻¹ := by rw [hsplit]
        rw [hnatC r, huinv]
        ring
    have hlog :
        (u ^ 2)⁻¹ * (ulrichSlopeSeries (D : ℚ)).subst (mobiusSeries (D : ℚ)) -
          PowerSeries.C (D : ℚ) * u⁻¹ =
        ulrichSlopeSeries (D : ℚ) - PowerSeries.C (D : ℚ) * v⁻¹ := by
      have hw := whitney_slope_identity (D : ℚ)
      dsimp only [u, v]
      calc ((1 - PowerSeries.C (D : ℚ) * PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹ *
              (ulrichSlopeSeries (D : ℚ)).subst (mobiusSeries (D : ℚ)) -
            PowerSeries.C (D : ℚ) * (1 - PowerSeries.C (D : ℚ) * PowerSeries.X : ℚ⟦X⟧)⁻¹
          = (((1 - PowerSeries.C (D : ℚ) * PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹ *
              (ulrichSlopeSeries (D : ℚ)).subst (mobiusSeries (D : ℚ)) -
              ulrichSlopeSeries (D : ℚ)) +
            ulrichSlopeSeries (D : ℚ) -
            PowerSeries.C (D : ℚ) * (1 - PowerSeries.C (D : ℚ) * PowerSeries.X : ℚ⟦X⟧)⁻¹ := by
            ring
        _ = ulrichSlopeSeries (D : ℚ) -
            PowerSeries.C (D : ℚ) * (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ := by
            rw [hw]; ring
    rw [hlog] at hdR
    rw [Derivation.leibniz, PowerSeries.derivative_inv', hdL, hdR, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_one]
    have hRR : R * R⁻¹ = 1 := PowerSeries.mul_inv_cancel R hR0
    set Φ := PowerSeries.C (r : ℚ) * (ulrichSlopeSeries (D : ℚ) - PowerSeries.C (D : ℚ) * v⁻¹)
    change L * (-R⁻¹ ^ 2 * (R * Φ)) + R⁻¹ * (L * Φ) = 0
    calc L * (-R⁻¹ ^ 2 * (R * Φ)) + R⁻¹ * (L * Φ)
        = L * Φ * R⁻¹ * (1 - R * R⁻¹) := by ring
      _ = 0 := by rw [hRR, sub_self, mul_zero]
  · have hL1 : PowerSeries.constantCoeff L = 1 := by simp [L, v, Cser]
    rw [map_mul, PowerSeries.constantCoeff_inv, hL1, hR1, inv_one, mul_one, map_one]

/-- **Exact Triangular Whitney Coefficient Identity**:
For all `r, D, k : ℕ`,
`∑_{j=0}^k (choose(r * D, k - j) - qBinom(r - j, k - j) * D^{k - j}) * (-1)^{k - j} * C_j(r, D) = 0`. -/
theorem whitney_coeff_relation (r D k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      ((Nat.choose (r * D) (k - j) : ℚ) -
        qBinom ((r : ℚ) - (j : ℚ)) (k - j) * (D : ℚ) ^ (k - j)) *
        (-1 : ℚ) ^ (k - j) * ulrichChern (r : ℚ) (D : ℚ) j = 0 := by
  have hid := congr_arg (PowerSeries.coeff k) (whitney_powerSeries_identity r D)
  rw [coeff_one_sub_pow_mul_subst_mobius (D : ℚ) r (ulrichChernSeries (r : ℚ) (D : ℚ)) k] at hid
  rw [PowerSeries.coeff_mul] at hid
  have hlhs :
      (∑ p ∈ Finset.antidiagonal k,
        PowerSeries.coeff p.1 ((1 - PowerSeries.X : ℚ⟦X⟧) ^ (r * D)) *
          PowerSeries.coeff p.2 (ulrichChernSeries (r : ℚ) (D : ℚ))) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (r * D) (k - j) : ℚ) * (-1 : ℚ) ^ (k - j) *
          ulrichChern (r : ℚ) (D : ℚ) j := by
    symm
    refine Finset.sum_bij (fun j _ => (k - j, j)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_antidiagonal]
      have := Finset.mem_range.1 hj
      omega
    · intro j₁ _ j₂ _ h
      exact congr_arg Prod.snd h
    · intro p hp
      have hs := Finset.mem_antidiagonal.1 hp
      refine ⟨p.2, Finset.mem_range.2 (by omega), ?_⟩
      ext
      · dsimp; omega
      · rfl
    · intro j _
      have hc := coeff_one_sub_C_mul_X_pow 1 (r * D) (k - j)
      simp only [map_one, one_mul] at hc
      rw [hc]
      simp only [ulrichChernSeries, PowerSeries.coeff_mk]
  rw [hlhs] at hid
  have hdiff :
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose (r * D) (k - j) : ℚ) * (-1 : ℚ) ^ (k - j) *
          ulrichChern (r : ℚ) (D : ℚ) j) -
      (∑ j ∈ Finset.range (k + 1),
        PowerSeries.coeff j (ulrichChernSeries (r : ℚ) (D : ℚ)) *
          qBinom ((r : ℚ) - (j : ℚ)) (k - j) * (-(D : ℚ)) ^ (k - j)) = 0 :=
    sub_eq_zero.2 hid
  rw [← hdiff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ulrichChernSeries, PowerSeries.coeff_mk,
    show (-(D : ℚ)) ^ (k - j) = (-1 : ℚ) ^ (k - j) * (D : ℚ) ^ (k - j) by
      rw [show (-(D : ℚ)) = (-1 : ℚ) * (D : ℚ) by ring, mul_pow]]
  ring

/-! ## Characteristic-free Chow-ring intersection model on projective hypersurfaces -/

/-- Numerical Chern-data axioms modeling the normalized Chow-ring intersection numbers
`γ_j = (1/D) deg(c_j(E) · h^{m-j})` of a rank-`r` Ulrich vector bundle `E` on an `m`-dimensional
degree-`D` projective hypersurface `X ⊂ ℙ^{m+1}_k` over an algebraically closed field `k` of
arbitrary characteristic `char(k) ≥ 0`. The geometric passage from `E` (via its four-term
resolution, hyperplane intersection, and degree map) to this structure lies outside the formal
proof. -/
structure UlrichHypersurfaceChernData (m D r : ℕ) where
  gamma : ℕ → ℚ
  gamma_zero : gamma 0 = 1
  gamma_nonneg : ∀ j, j ≤ m → 0 ≤ gamma j
  gamma_eq_zero_of_gt_rank : ∀ j, r < j → j ≤ m → gamma j = 0
  whitney_four_term :
    ∀ k, 1 ≤ k → k ≤ m →
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (r * D) (k - j) : ℚ) -
          (Nat.choose (r - j) (k - j) : ℚ) * (D : ℚ) ^ (k - j)) *
          (-1 : ℚ) ^ (k - j) * gamma j = 0

/-- **Numerical Chern-Data Identification of Ulrich Chern Numbers**:
For every `D ≥ 1` and every `j < m` (`0 ≤ j ≤ m - 1`), any `d : UlrichHypersurfaceChernData m D r`
uniquely forces `γ_j = C_j(r, D)`. -/
theorem UlrichHypersurfaceChernData.gamma_eq_ulrichChern
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r) (hD : 1 ≤ D) :
    ∀ j, j < m → d.gamma j = ulrichChern (r : ℚ) (D : ℚ) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjm
    by_cases hj0 : j = 0
    · subst hj0
      rw [d.gamma_zero, ulrichChern_zero]
    · have hk1 : 1 ≤ j + 1 := by omega
      have hkm : j + 1 ≤ m := by omega
      have hw_geom := d.whitney_four_term (j + 1) hk1 hkm
      have hw_univ := whitney_coeff_relation r D (j + 1)
      have hw_geom_q :
          ∑ i ∈ Finset.range (j + 2),
            ((Nat.choose (r * D) (j + 1 - i) : ℚ) -
              qBinom ((r : ℚ) - (i : ℚ)) (j + 1 - i) * (D : ℚ) ^ (j + 1 - i)) *
              (-1 : ℚ) ^ (j + 1 - i) * d.gamma i = 0 := by
        rw [← hw_geom]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := by
          have := Finset.mem_range.1 hi
          omega
        by_cases hir : i ≤ r
        · have hsub : ((r : ℚ) - (i : ℚ)) = ((r - i : ℕ) : ℚ) := (Nat.cast_sub hir).symm
          rw [hsub, qBinom_natCast]
        · have hgt : r < i := Nat.lt_of_not_ge hir
          rw [d.gamma_eq_zero_of_gt_rank i hgt him, mul_zero, mul_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hw_geom_q hw_univ
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, qBinom_zero, pow_zero,
        mul_one, sub_self, zero_mul, add_zero,
        show j + 1 - j = 1 by omega, Nat.choose_one_right, pow_one] at hw_geom_q hw_univ
      have hqb1 : qBinom ((r : ℚ) - (j : ℚ)) 1 = (r : ℚ) - (j : ℚ) := by
        rw [qBinom_succ, qBinom_zero]; simp
      rw [hqb1] at hw_geom_q hw_univ
      have hprev :
          ∑ i ∈ Finset.range j,
            ((Nat.choose (r * D) (j + 1 - i) : ℚ) -
              qBinom ((r : ℚ) - (i : ℚ)) (j + 1 - i) * (D : ℚ) ^ (j + 1 - i)) *
              (-1 : ℚ) ^ (j + 1 - i) * d.gamma i =
          ∑ i ∈ Finset.range j,
            ((Nat.choose (r * D) (j + 1 - i) : ℚ) -
              qBinom ((r : ℚ) - (i : ℚ)) (j + 1 - i) * (D : ℚ) ^ (j + 1 - i)) *
              (-1 : ℚ) ^ (j + 1 - i) * ulrichChern (r : ℚ) (D : ℚ) i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i < j := Finset.mem_range.1 hi
        rw [ih i hij (by omega)]
      rw [hprev] at hw_geom_q
      have hcoeff :
          ((↑(r * D) : ℚ) - ((r : ℚ) - (j : ℚ)) * (D : ℚ)) * (-1 : ℚ) =
            -((j : ℚ) * (D : ℚ)) := by
        push_cast; ring
      rw [hcoeff] at hw_geom_q hw_univ
      have hne : -((j : ℚ) * (D : ℚ)) ≠ 0 := by
        have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hj0
        have hDq : (D : ℚ) ≠ 0 := by positivity
        exact neg_ne_zero.2 (mul_ne_zero hjq hDq)
      apply mul_left_cancel₀ hne
      linarith

/-- Any `d : UlrichHypersurfaceChernData m D r` (`D ≥ 1`) satisfies `0 ≤ C_j(r, D)` for all
`j < m`. -/
theorem UlrichHypersurfaceChernData.ulrichChern_nonneg_of_lt
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r) (hD : 1 ≤ D)
    {j : ℕ} (hjm : j < m) :
    0 ≤ ulrichChern (r : ℚ) (D : ℚ) j := by
  rw [← d.gamma_eq_ulrichChern hD j hjm]
  exact d.gamma_nonneg j (Nat.le_of_lt hjm)

/-- **Linear Rank Lower Bound from Numerical Rank Vanishing Alone**:
For every `m ≥ 1`, `D ≥ 2`, and `r ≥ 1`, any `d : UlrichHypersurfaceChernData m D r` satisfies
`m ≤ (D + 1) * r`. -/
theorem UlrichHypersurfaceChernData.linear_degree_rank_bound
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r) (hr : 1 ≤ r) (hD : 2 ≤ D) :
    m ≤ (D + 1) * r := by
  by_contra hlt
  let S : Finset ℕ := (Finset.range (r + 1)).filter fun j => d.gamma j ≠ 0
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.2 (by omega), by rw [d.gamma_zero]; exact one_ne_zero⟩
  let s : ℕ := S.max' ⟨0, h0S⟩
  have hs_mem : s ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hs_le_r : s ≤ r := by
    have := (Finset.mem_filter.1 hs_mem).1
    have := Finset.mem_range.1 this
    omega
  have hs_ne : d.gamma s ≠ 0 := (Finset.mem_filter.1 hs_mem).2
  have hs_max : ∀ j, s < j → j ≤ r → d.gamma j = 0 := by
    intro j hsj hjr
    by_contra hj_ne
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj_ne⟩
    have hle : j ≤ s := Finset.le_max' S j hjS
    omega
  set k : ℕ := r * D + s
  have hrD : 2 * r ≤ r * D := by
    calc 2 * r = r * 2 := Nat.mul_comm 2 r
      _ ≤ r * D := Nat.mul_le_mul_left r hD
  have hk1 : 1 ≤ k := by omega
  have hkm : k ≤ m := by
    have : k ≤ (D + 1) * r := by
      calc r * D + s ≤ r * D + r := by omega
        _ = (D + 1) * r := by ring
    omega
  have hw := d.whitney_four_term k hk1 hkm
  have hsingle :
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (r * D) (k - j) : ℚ) -
          (Nat.choose (r - j) (k - j) : ℚ) * (D : ℚ) ^ (k - j)) *
          (-1 : ℚ) ^ (k - j) * d.gamma j =
      (-1 : ℚ) ^ (r * D) * d.gamma s := by
    rw [Finset.sum_eq_single s]
    · have hks : k - s = r * D := by omega
      have hch_zero : Nat.choose (r - s) (r * D) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hks, Nat.choose_self, hch_zero]
      simp
    · intro j hj hne
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      by_cases hjs : j < s
      · have hgt1 : r * D < k - j := by omega
        have hgt2 : r - j < k - j := by omega
        rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
        simp
      · have hsj : s < j := by omega
        by_cases hjr : j ≤ r
        · rw [hs_max j hsj hjr, mul_zero]
        · rw [d.gamma_eq_zero_of_gt_rank j (by omega) (by omega), mul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.2 (by omega))
  rw [hsingle] at hw
  have hpm : (-1 : ℚ) ^ (r * D) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hs_ne ((mul_eq_zero.1 hw).resolve_left hpm)

end TruthMines.UlrichBundleRankBounds
