import TruthMines.UnconditionalPrimeGaps.MultiplicativeLargeSieve
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities

/-!
# Bilinear Multiplicative Large Sieve & Vaughan's Identity

Provides two core unconditional engines for Bombieri–Vinogradov:
1. **`bilinear_multiplicative_large_sieve`**: For any `1 ≤ Q₁ ≤ Q₂`, `M₁, L₁, M₂, L₂ : ℕ`, and
   `a, b : ℕ → ℂ`,
   `∑_{q=Q₁}^{Q₂} (q / φ(q)) * ∑*_{χ mod q} ‖∑_{m ∈ (M₁, M₁+L₁]} ∑_{n ∈ (M₂, M₂+L₂]} a_m b_n χ(m n)‖`
   `≤ √(Q₂^2 + 2π L₁) * √(Q₂^2 + 2π L₂) * (∑ ‖a_m‖^2)^{1/2} * (∑ ‖b_n‖^2)^{1/2}`.
2. **`vaughan_identity`**: Exact finite algebraic identity for `ArithmeticFunction.vonMangoldt n`
   for all `1 ≤ U` and `V < n`, decomposing `Λ(n)` into Type I (`d ≤ U`, `m = d k ≤ U V`) and
   Type II (`m > U`, `k > V`) bilinear sums.
-/

set_option autoImplicit false

open scoped BigOperators
open DirichletCharacter ArithmeticFunction Classical

namespace TruthMines.UnconditionalPrimeGaps

/-- Weighted Cauchy–Schwarz inequality on a finite set:
`∑_{i ∈ s} w_i * x_i * y_i ≤ √(∑ w_i * x_i^2) * √(∑ w_i * y_i^2)` for `w_i, x_i, y_i ≥ 0`. -/
lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) {w x y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, w i * (x i * y i)) ≤
      Real.sqrt (∑ i ∈ s, w i * x i ^ 2) * Real.sqrt (∑ i ∈ s, w i * y i ^ 2) := by
  have h1 : (∑ i ∈ s, (Real.sqrt (w i) * x i) * (Real.sqrt (w i) * y i)) ≤
      Real.sqrt (∑ i ∈ s, (Real.sqrt (w i) * x i) ^ 2) *
        Real.sqrt (∑ i ∈ s, (Real.sqrt (w i) * y i) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * x i)
      (fun i => Real.sqrt (w i) * y i)
    have hnnL : 0 ≤ ∑ i ∈ s, (Real.sqrt (w i) * x i) * (Real.sqrt (w i) * y i) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hx i hi))
        (mul_nonneg (Real.sqrt_nonneg _) (hy i hi))
    have hnn1 : 0 ≤ ∑ i ∈ s, (Real.sqrt (w i) * x i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ i ∈ s, (Real.sqrt (w i) * y i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_mul hnn1]
    exact Real.le_sqrt_of_sq_le hsq
  have hL : (∑ i ∈ s, w i * (x i * y i)) =
      ∑ i ∈ s, (Real.sqrt (w i) * x i) * (Real.sqrt (w i) * y i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    calc w i * (x i * y i) = (Real.sqrt (w i) * Real.sqrt (w i)) * (x i * y i) := by
          rw [Real.mul_self_sqrt (hw i hi)]
      _ = (Real.sqrt (w i) * x i) * (Real.sqrt (w i) * y i) := by ring
  have hR1 : (∑ i ∈ s, (Real.sqrt (w i) * x i) ^ 2) = ∑ i ∈ s, w i * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hR2 : (∑ i ∈ s, (Real.sqrt (w i) * y i) ^ 2) = ∑ i ∈ s, w i * y i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hL, ← hR1, ← hR2]
  exact h1

/-- **Unconditional Bilinear Multiplicative Large Sieve Inequality**:
for any `1 ≤ Q₁ ≤ Q₂`, `M₁, L₁, M₂, L₂ : ℕ`, and `a, b : ℕ → ℂ`,
`∑_{q=Q₁}^{Q₂} (q / φ(q)) * ∑*_{χ mod q} ‖∑_{m ∈ (M₁, M₁+L₁]} ∑_{n ∈ (M₂, M₂+L₂]} a_m b_n χ(m n)‖`
`≤ √((Q₂^2 + 2π L₁) * (Q₂^2 + 2π L₂)) * √(∑ ‖a_m‖^2) * √(∑ ‖b_n‖^2)`. -/
theorem bilinear_multiplicative_large_sieve (Q₁ Q₂ M₁ L₁ M₂ L₂ : ℕ)
    (hQ₁ : 1 ≤ Q₁) (hQ₁₂ : Q₁ ≤ Q₂) (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc Q₁ Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁),
          ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂),
            a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
    Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (L₁ : ℝ)) *
      ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), ‖a m‖ ^ 2) *
    Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (L₂ : ℝ)) *
      ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), ‖b n‖ ^ 2) := by
  have hfact : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁),
        ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂),
          a m * b n * χ ((m * n : ℕ) : ZMod q)‖ =
      ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖ *
        ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖ := by
    intro q χ
    rw [← norm_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_mul, map_mul]
    ring
  simp_rw [hfact]
  -- Apply Cauchy-Schwarz inside each q, then across q ∈ Icc Q₁ Q₂:
  have hinner : ∀ q ∈ Finset.Icc Q₁ Q₂,
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖ *
          ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖) ≤
      Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖ ^ 2) *
        Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖ ^ 2) := by
    intro q _
    have hcs := weighted_cauchy_schwarz
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive))
      (w := fun _ => (1 : ℝ))
      (x := fun χ => ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖)
      (y := fun χ => ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖)
      (fun _ _ => zero_le_one) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    simpa only [one_mul] using hcs
  have hstep1 : (∑ q ∈ Finset.Icc Q₁ Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖ *
          ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖)) ≤
      ∑ q ∈ Finset.Icc Q₁ Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
        (Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖ ^ 2) *
          Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖ ^ 2)) :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hinner q hq) (by positivity)
  have hstep2 := weighted_cauchy_schwarz (Finset.Icc Q₁ Q₂)
    (w := fun q => (q : ℝ) / (Nat.totient q : ℝ))
    (x := fun q => Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖ ^ 2))
    (y := fun q => Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖ ^ 2))
    (fun _ _ => by positivity) (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
  have hsq1 : (∑ q ∈ Finset.Icc Q₁ Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
      (Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖ ^ 2)) ^ 2) ≤
      ((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (L₁ : ℝ)) *
        ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), ‖a m‖ ^ 2 := by
    have hrew : ∀ q ∈ Finset.Icc Q₁ Q₂,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          (Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖ ^ 2)) ^ 2 =
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + L₁), a m * χ (m : ZMod q)‖ ^ 2) := by
      intro q _
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [Finset.sum_congr rfl hrew]
    have hsub : Finset.Icc Q₁ Q₂ ⊆ Finset.Icc 1 Q₂ := Finset.Icc_subset_Icc hQ₁ le_rfl
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (multiplicative_large_sieve Q₂ M₁ L₁ (hQ₁.trans hQ₁₂) a)
  have hsq2 : (∑ q ∈ Finset.Icc Q₁ Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
      (Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖ ^ 2)) ^ 2) ≤
      ((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (L₂ : ℝ)) *
        ∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), ‖b n‖ ^ 2 := by
    have hrew : ∀ q ∈ Finset.Icc Q₁ Q₂,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          (Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖ ^ 2)) ^ 2 =
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc (M₂ + 1) (M₂ + L₂), b n * χ (n : ZMod q)‖ ^ 2) := by
      intro q _
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [Finset.sum_congr rfl hrew]
    have hsub : Finset.Icc Q₁ Q₂ ⊆ Finset.Icc 1 Q₂ := Finset.Icc_subset_Icc hQ₁ le_rfl
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (multiplicative_large_sieve Q₂ M₂ L₂ (hQ₁.trans hQ₁₂) b)
  exact hstep1.trans (hstep2.trans (mul_le_mul (Real.sqrt_le_sqrt hsq1) (Real.sqrt_le_sqrt hsq2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-! ### Part 2: Exact Algebraic Vaughan's Identity (1977) -/

/-- Truncated Möbius divisor sum `c_U(m) = ∑_{d ∣ m, d ≤ U} μ(d)`. -/
def truncatedMoebiusSum (U m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (· ≤ U), ((ArithmeticFunction.moebius d : ℤ) : ℝ)

lemma truncatedMoebiusSum_one {U : ℕ} (hU : 1 ≤ U) : truncatedMoebiusSum U 1 = 1 := by
  unfold truncatedMoebiusSum
  have h1 : (1 : ℕ).divisors.filter (· ≤ U) = {1} := by
    ext d; simp; omega
  rw [h1]
  simp

lemma truncatedMoebiusSum_eq_zero_of_lt {U m : ℕ} (hm1 : 1 < m) (hmU : m ≤ U) :
    truncatedMoebiusSum U m = 0 := by
  unfold truncatedMoebiusSum
  have hfilt : m.divisors.filter (· ≤ U) = m.divisors := by
    refine Finset.filter_true_of_mem fun d hd => ?_
    exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hmU
  rw [hfilt]
  have hmu : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ)) = 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.one_apply, show m ≠ 1 by omega, ↓reduceIte] at h
    rw [ArithmeticFunction.mul_apply] at h
    have hsum : (∑ x ∈ m.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) := by
      have h1 : ∀ x ∈ m.divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
            (ArithmeticFunction.moebius x.1 : ℤ) := by
        intro x hx
        have hx2 : x.2 ≠ 0 := by
          have := (Nat.mem_divisorsAntidiagonal.mp hx).1
          intro h0; rw [h0, mul_zero] at this; omega
        simp [ArithmeticFunction.zeta_apply, hx2]
      rw [Finset.sum_congr rfl h1]
      exact Nat.sum_divisorsAntidiagonal (f := fun d _ => (ArithmeticFunction.moebius d : ℤ))
    linarith
  exact_mod_cast hmu

/-- **Exact Vaughan's Identity (1977)** for `1 ≤ U`, `V < n`:
`Λ(n) = ∑_{d ∣ n, d ≤ U} μ(d) log(n / d) - ∑_{d ∣ n, d ≤ U} μ(d) ∑_{k ∣ (n / d), k ≤ V} Λ(k)`
`       - ∑_{k ∣ n, V < k, U < n / k} truncatedMoebiusSum U (n / k) * Λ(k)`. -/
theorem vaughan_identity (U V n : ℕ) (hU : 1 ≤ U) (hn : V < n) :
    Λ n =
      (∑ d ∈ n.divisors.filter (· ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ d ∈ n.divisors.filter (· ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ k ∈ (n / d).divisors.filter (· ≤ V), Λ k) -
      (∑ k ∈ n.divisors.filter (fun k => V < k ∧ U < n / k),
        truncatedMoebiusSum U (n / k) * Λ k) := by
  have hn0 : n ≠ 0 := by omega
  -- Step 1: For every d ∣ n, log(n/d) - ∑_{k ∣ (n/d), k ≤ V} Λ(k) = ∑_{k ∣ (n/d), V < k} Λ(k).
  have hdiff : (∑ d ∈ n.divisors.filter (· ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ d ∈ n.divisors.filter (· ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ k ∈ (n / d).divisors.filter (· ≤ V), Λ k) =
      ∑ d ∈ n.divisors.filter (· ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ k ∈ (n / d).divisors.filter (fun k => V < k), Λ k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_sub]
    congr 1
    have hlog : Real.log ((n / d : ℕ) : ℝ) = ∑ k ∈ (n / d).divisors, Λ k :=
      (ArithmeticFunction.vonMangoldt_sum).symm
    rw [hlog]
    have hpart := Finset.sum_filter_add_sum_filter_not (n / d).divisors (· ≤ V) (fun k => Λ k)
    have hnot : (n / d).divisors.filter (fun k => ¬ k ≤ V) =
        (n / d).divisors.filter (fun k => V < k) := by
      ext k; simp
    rw [hnot] at hpart
    linarith
  -- Step 2: Swap summation order between d and k:
  -- ∑_{d ∣ n, d ≤ U} μ(d) ∑_{k ∣ (n/d), V < k} Λ(k) = ∑_{k ∣ n, V < k} truncatedMoebiusSum U (n/k) * Λ(k).
  have hswap : (∑ d ∈ n.divisors.filter (· ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ k ∈ (n / d).divisors.filter (fun k => V < k), Λ k) =
      ∑ k ∈ n.divisors.filter (fun k => V < k), truncatedMoebiusSum U (n / k) * Λ k := by
    simp_rw [Finset.mul_sum]
    have hL : (∑ d ∈ n.divisors.filter (· ≤ U),
        ∑ k ∈ (n / d).divisors.filter (fun k => V < k),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Λ k) =
        ∑ d ∈ n.divisors.filter (· ≤ U),
          ∑ k ∈ n.divisors.filter (fun k => V < k),
            if d * k ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Λ k else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hk_dvd, hnd0⟩, hVk⟩
        have hdk : d * k ∣ n := by
          rcases hk_dvd with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have hmul := Nat.mul_div_cancel' hd_dvd
          calc n = d * (n / d) := hmul.symm
            _ = d * (k * t) := by rw [ht]
            _ = d * k * t := by ring
        exact ⟨⟨⟨dvd_trans (dvd_mul_left k d) hdk, hn0⟩, hVk⟩, hdk⟩
      · rintro ⟨⟨⟨_, _⟩, hVk⟩, hdk⟩
        refine ⟨⟨?_, Nat.div_ne_zero_iff.mpr ⟨by exact (Nat.pos_of_dvd_of_pos hd_dvd (by omega)).ne',
          Nat.le_of_dvd (by omega) hd_dvd⟩⟩, hVk⟩
        rcases hdk with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        calc n / d = (d * (k * t)) / d := by rw [ht, mul_assoc]
          _ = k * t := Nat.mul_div_cancel_left (k * t) hd_pos
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_dvd : k ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1
    unfold truncatedMoebiusSum
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hdU⟩, hdk⟩
      refine ⟨⟨?_, Nat.div_ne_zero_iff.mpr ⟨by exact (Nat.pos_of_dvd_of_pos hk_dvd (by omega)).ne',
        Nat.le_of_dvd (by omega) hk_dvd⟩⟩, hdU⟩
      rcases hdk with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd (by omega)
      calc n / k = (k * (d * t)) / k := by rw [ht]; ring_nf
        _ = d * t := Nat.mul_div_cancel_left (d * t) hk_pos
    · rintro ⟨⟨hd_dvd, _⟩, hdU⟩
      have hdk : d * k ∣ n := by
        rcases hd_dvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hmul := Nat.mul_div_cancel' hk_dvd
        calc n = k * (n / k) := hmul.symm
          _ = k * (d * t) := by rw [ht]
          _ = d * k * t := by ring
      exact ⟨⟨⟨dvd_trans (dvd_mul_right d k) hdk, hn0⟩, hdU⟩, hdk⟩
  -- Step 3: Split k ∈ n.divisors (V < k) into n/k = 1 (i.e. k = n), 1 < n/k ≤ U (vanishes), and U < n/k.
  rw [hdiff, hswap]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (n.divisors.filter (fun k => V < k)) (fun k => U < n / k)
    (fun k => truncatedMoebiusSum U (n / k) * Λ k)
  have hfilt1 : (n.divisors.filter (fun k => V < k)).filter (fun k => U < n / k) =
      n.divisors.filter (fun k => V < k ∧ U < n / k) := by
    ext k; simp [and_assoc]
  have hrest : (∑ k ∈ (n.divisors.filter (fun k => V < k)).filter (fun k => ¬ U < n / k),
      truncatedMoebiusSum U (n / k) * Λ k) = Λ n := by
    have hn_mem : n ∈ (n.divisors.filter (fun k => V < k)).filter (fun k => ¬ U < n / k) := by
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨dvd_refl n, hn0⟩, hn⟩, ?_⟩
      rw [Nat.div_self (by omega)]
      omega
    rw [Finset.sum_eq_single n]
    · rw [Nat.div_self (by omega), truncatedMoebiusSum_one hU, one_mul]
    · intro k hk hkn
      simp only [Finset.mem_filter, Nat.mem_divisors] at hk
      have hk_dvd : k ∣ n := hk.1.1.1
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd (by omega)
      have hk_lt : k < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hk_dvd) hkn
      have hq_gt1 : 1 < n / k := by
        have hmul := Nat.mul_div_cancel' hk_dvd
        by_contra hle
        have hqle1 : n / k ≤ 1 := by omega
        have : n ≤ k := by nlinarith
        omega
      have hq_leU : n / k ≤ U := by omega
      rw [truncatedMoebiusSum_eq_zero_of_lt hq_gt1 hq_leU, zero_mul]
    · intro hnot; exact absurd hn_mem hnot
  rw [hfilt1, hrest] at hsplit
  linarith

end TruthMines.UnconditionalPrimeGaps
