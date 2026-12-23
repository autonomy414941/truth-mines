module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.Vinogradov

/-!
# The minor arcs in Vinogradov's three primes theorem

For `P ≥ 1` the major arcs are the points within `P / N` of a reduced fraction of denominator at
most `P`. Off the major arcs, Dirichlet's approximation theorem and Vinogradov's estimate give
`|S(α)| ≤ 30 (2 N / √P + N^{4/5}) (1 + log N)⁴` (`norm_primeExpSum_le_of_notMem_majorArcs`).

With the circle-method identity
`∫₀¹ S(α)^k e(-n α) dα = ∑_{n₁ + ⋯ + n_k = n} Λ(n₁) ⋯ Λ(n_k)` (`integral_primeExpSum_pow`, a case
of `integral_sum_mul_fourierChar_pow`) and Parseval (`integral_norm_primeExpSum_sq`), this reduces
the count of ordered representations of `N` as a sum of three prime powers, weighted by
`Λ(n₁) Λ(n₂) Λ(n₃)`, to the major arcs with an explicit error (`norm_ternary_sub_majorArcs_le`).
Taking `P` a power of `1 + log N` makes the error `O(N² / (log N)^A)` for any `A`
(`exists_norm_ternary_sub_majorArcs_le`).

## References

* I. M. Vinogradov, *Representation of an odd number as a sum of three primes*, Dokl. Akad. Nauk
  SSSR 15 (1937).
* H. Davenport, *Multiplicative Number Theory*, §26.
-/

@[expose] public section

open Finset ArithmeticFunction MeasureTheory
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- The major arcs: points within `P / N` of a reduced fraction `a / q` with `1 ≤ q ≤ P`. -/
def majorArcs (N : ℕ) (P : ℝ) : Set ℝ :=
  {α | ∃ (a : ℤ) (q : ℕ), 0 < q ∧ (q : ℝ) ≤ P ∧ IsCoprime a (q : ℤ) ∧ |α - a / q| ≤ P / N}

theorem measurableSet_majorArcs (N : ℕ) (P : ℝ) : MeasurableSet (majorArcs N P) := by
  have h1 : majorArcs N P = ⋃ (a : ℤ) (q : ℕ),
      {α : ℝ | 0 < q ∧ (q : ℝ) ≤ P ∧ IsCoprime a (q : ℤ) ∧ |α - a / q| ≤ P / N} := by
    ext α
    simp [majorArcs]
  rw [h1]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun q ↦ ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ?_))
  exact measurableSet_le (f := fun α : ℝ ↦ |α - a / q|) (by fun_prop) measurable_const

/-- **Vinogradov's bound on the minor arcs** (Davenport, §26). -/
theorem norm_primeExpSum_le_of_notMem_majorArcs {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 1 ≤ P)
    {α : ℝ} (hα : α ∉ majorArcs N P) :
    ‖primeExpSum N α‖ ≤
      30 * (2 * N / √P + (N : ℝ) ^ (4 / 5 : ℝ)) * (1 + Real.log N) ^ 4 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hP0 : 0 < P := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hPN : P ≤ N := by
    by_contra h
    refine hα ⟨round α, 1, one_pos, by simpa using hP, by simpa using isCoprime_one_right, ?_⟩
    have h1 : 1 ≤ P / N := by
      rw [one_le_div hNr]
      exact (not_le.1 h).le
    have h2 := abs_sub_round α
    simp only [Nat.cast_one, div_one]
    linarith
  set n := ⌊(N : ℝ) / P⌋₊ with hn
  have hn0 : 0 < n := Nat.floor_pos.2 (by rwa [one_le_div hP0])
  have hn1 : (n : ℝ) ≤ N / P := Nat.floor_le (by positivity)
  have hn2 : (N : ℝ) / P < n + 1 := Nat.lt_floor_add_one _
  obtain ⟨r, hr, hrn⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn0
  have hd : 0 < r.den := r.den_pos
  have hdr : (0 : ℝ) < r.den := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast hd
  have hrn' : (r.den : ℝ) ≤ n := by exact_mod_cast hrn
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  rw [Rat.cast_def] at hr
  have h1 : |α - r.num / r.den| ≤ 1 / (r.den : ℝ) ^ 2 := by
    refine hr.trans ?_
    rw [sq]
    gcongr
    linarith
  have h2 : P < r.den := by
    by_contra h
    refine hα ⟨r.num, r.den, hd, not_lt.1 h, hcop, hr.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) hNr, one_mul]
    rw [div_lt_iff₀ hP0] at hn2
    nlinarith
  refine (norm_primeExpSum_le hd hcop h1 N).trans ?_
  have h3 : (N : ℝ) / √r.den ≤ N / √P := by
    have := Real.sqrt_pos.2 hP0
    gcongr
  have h4 : √(N * r.den : ℝ) ≤ N / √P := by
    rw [← Real.sqrt_sq hNr.le, ← Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hNr.le]
    refine Real.sqrt_le_sqrt ?_
    calc (N : ℝ) * r.den ≤ N * (N / P) := by gcongr; exact hrn'.trans hn1
      _ = _ := by ring
  have h5 : 2 * N / √P = N / √P + N / √P := by ring
  rw [h5]
  gcongr ?_ * _
  linarith

theorem continuous_primeExpSum (N : ℕ) : Continuous (primeExpSum N) := by
  unfold primeExpSum
  fun_prop

/-- Orthogonality of the additive characters on the unit interval. -/
theorem integral_fourierChar_mul_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, (𝐞 (α * k) : ℂ) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : (2 * Real.pi * k * Complex.I : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, hpi]
    have h1 : ∀ α : ℝ, (𝐞 (α * k) : ℂ) = Complex.exp (2 * Real.pi * k * Complex.I * α) := by
      intro α
      rw [Real.fourierChar_apply]
      congr 1
      push_cast
      ring
    simp only [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (2 * Real.pi * k * Complex.I * (1 : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    rw [h2]
    simp

private lemma coe_fourierChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (𝐞 (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (𝐞 (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, Circle.coe_mul, ih]

/-- **The circle-method identity** for general coefficients `c` with `c 0 = 0`: for `n ≤ N`, the
`n`-th Fourier coefficient of `(∑_{m ≤ N} c(m) e(α m))^k` is the sum of `c(n₁) ⋯ c(n_k)` over
`n₁ + ⋯ + n_k = n`. -/
theorem integral_sum_mul_fourierChar_pow {c : ℕ → ℂ} (hc : c 0 = 0) (k : ℕ) {n N : ℕ}
    (hn : n ≤ N) :
    ∫ α in (0 : ℝ)..1, (∑ m ∈ Ioc 0 N, c m * (𝐞 (α * m) : ℂ)) ^ k * (𝐞 (-(α * n)) : ℂ) =
      ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin k)) n, ∏ i, c (x i) := by
  have h1 : ∀ α : ℝ, (∑ m ∈ Ioc 0 N, c m * (𝐞 (α * m) : ℂ)) ^ k * (𝐞 (-(α * n)) : ℂ) =
      ∑ x ∈ Fintype.piFinset fun _ : Fin k ↦ Ioc 0 N,
        (∏ i, c (x i)) * (𝐞 (α * ((∑ i, (x i : ℤ) - n : ℤ) : ℝ)) : ℂ) := by
    intro α
    have h2 : (∑ m ∈ Ioc 0 N, c m * (𝐞 (α * m) : ℂ)) ^ k =
        ∏ _i : Fin k, ∑ m ∈ Ioc 0 N, c m * (𝐞 (α * m) : ℂ) := by simp
    rw [h2, prod_univ_sum, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    have h3 : (∏ i, (𝐞 (α * x i) : ℂ)) = 𝐞 (∑ i, α * x i) :=
      (coe_fourierChar_sum univ fun i ↦ α * x i).symm
    rw [prod_mul_distrib, h3, mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    push_cast
    congr 3
    rw [mul_sub, mul_sum]
    ring
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_fourierChar_mul_int]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_subset ?_ ?_
    · intro x hx
      rw [mem_filter] at hx
      rw [mem_piAntidiag]
      refine ⟨?_, fun i _ ↦ mem_univ i⟩
      have := sub_eq_zero.1 hx.2
      exact_mod_cast this
    · intro x hx hx'
      rw [mem_piAntidiag] at hx
      rw [mem_filter, not_and_or] at hx'
      have h4 : ∃ i, x i = 0 := by
        rcases hx' with h | h
        · rw [Fintype.mem_piFinset, not_forall] at h
          obtain ⟨i, hi⟩ := h
          refine ⟨i, ?_⟩
          have h5 : x i ≤ n := by
            rw [← hx.1]
            exact single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
          rw [mem_Ioc] at hi
          omega
        · exfalso
          refine h (sub_eq_zero.2 ?_)
          exact_mod_cast hx.1
      obtain ⟨i, hi⟩ := h4
      exact prod_eq_zero (mem_univ i) (by rw [hi, hc])
  · intro x _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The circle-method identity for primes: for `n ≤ N`, the `n`-th Fourier coefficient of `S(α)^k`
counts the representations of `n` as an ordered sum of `k` prime powers, weighted by `Λ`. -/
theorem integral_primeExpSum_pow (k : ℕ) {n N : ℕ} (hn : n ≤ N) :
    ∫ α in (0 : ℝ)..1, primeExpSum N α ^ k * (𝐞 (-(α * n)) : ℂ) =
      ((∑ x ∈ Finset.piAntidiag (univ : Finset (Fin k)) n, ∏ i, Λ (x i) : ℝ) : ℂ) := by
  push_cast
  exact integral_sum_mul_fourierChar_pow (c := fun m ↦ (Λ m : ℂ)) (by simp) k hn

/-- **Parseval's identity** for the exponential sum over primes. -/
theorem integral_norm_primeExpSum_sq (N : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 = ∑ n ∈ Ioc 0 N, Λ n ^ 2 := by
  have h1 : ∀ α : ℝ, ((‖primeExpSum N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
        ((Λ m * Λ n : ℝ) : ℂ) * (𝐞 (α * ((m - n : ℤ) : ℝ)) : ℂ) := by
    intro α
    rw [Complex.ofReal_pow, ← Complex.mul_conj', primeExpSum, map_sum, sum_mul_sum]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
    have h2 : (𝐞 (α * ((m - n : ℤ) : ℝ)) : ℂ) =
        (𝐞 (α * m) : ℂ) * (starRingEnd ℂ) (𝐞 (α * n) : ℂ) := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← AddChar.map_neg_eq_inv,
        ← AddChar.map_add_eq_mul]
      congr 2
      push_cast
      ring
    rw [h2, map_mul (starRingEnd ℂ), Complex.conj_ofReal]
    push_cast
    ring
  have h3 : ((∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ Ioc 0 N, Λ n ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [h1]
    rw [intervalIntegral.integral_finsetSum
      fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _, Complex.ofReal_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral.integral_finsetSum
      fun n _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [intervalIntegral.integral_const_mul, integral_fourierChar_mul_int]
    rw [sum_eq_single_of_mem m hm]
    · simp [sq]
    · intro n _ hnm
      rw [ite_eq_right (by omega), mul_zero]
  exact_mod_cast h3

/-- **Reduction of the ternary Goldbach problem to the major arcs** (Davenport, §26). The number
of representations of `N` as an ordered sum of three prime powers, weighted by `Λ`, differs from the
major-arc integral by at most `162 N² (2 / √P + N^{-1/5}) (1 + log N)⁵`. -/
theorem norm_ternary_sub_majorArcs_le {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 1 ≤ P) :
    ‖((∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, ∏ i, Λ (x i) : ℝ) : ℂ) -
        ∫ α in Set.Ioc 0 1 ∩ majorArcs N P, primeExpSum N α ^ 3 * (𝐞 (-(α * N)) : ℂ)‖ ≤
      162 * N ^ 2 * (2 / √P + (N : ℝ) ^ (-(1 / 5) : ℝ)) * (1 + Real.log N) ^ 5 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hcont := continuous_primeExpSum N
  set f : ℝ → ℂ := fun α ↦ primeExpSum N α ^ 3 * (𝐞 (-(α * N)) : ℂ) with hf
  have hfc : Continuous f := by fun_prop
  have hfi : IntegrableOn f (Set.Ioc 0 1) :=
    (hfc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hgi : IntegrableOn (fun α ↦ ‖primeExpSum N α‖ ^ 2) (Set.Ioc 0 1) :=
    ((hcont.norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  set C : ℝ := 30 * (2 * N / √P + (N : ℝ) ^ (4 / 5 : ℝ)) * (1 + Real.log N) ^ 4 with hC
  have hC0 : 0 ≤ C := by positivity
  rw [← integral_primeExpSum_pow 3 le_rfl, intervalIntegral.integral_of_le zero_le_one,
    ← integral_inter_add_sdiff (measurableSet_majorArcs N P) hfi, add_sub_cancel_left]
  have h1 : ‖∫ α in Set.Ioc 0 1 \ majorArcs N P, f α‖ ≤
      ∫ α in Set.Ioc 0 1 \ majorArcs N P, C * ‖primeExpSum N α‖ ^ 2 := by
    refine norm_integral_le_of_norm_le ((hgi.mono_set Set.sdiff_subset).const_mul C) ?_
    refine (ae_restrict_iff' (measurableSet_Ioc.diff (measurableSet_majorArcs N P))).2
      (Filter.Eventually.of_forall fun α hα ↦ ?_)
    have h2 := norm_primeExpSum_le_of_notMem_majorArcs hN hP hα.2
    rw [hf]
    dsimp only
    rw [norm_mul, Circle.norm_coe, mul_one, norm_pow, pow_succ']
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h3 : ∫ α in Set.Ioc 0 1 \ majorArcs N P, C * ‖primeExpSum N α‖ ^ 2 ≤
      C * ∑ n ∈ Ioc 0 N, Λ n ^ 2 := by
    rw [integral_const_mul, ← integral_norm_primeExpSum_sq,
      intervalIntegral.integral_of_le zero_le_one]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    exact setIntegral_mono_set hgi (Filter.Eventually.of_forall fun α ↦ sq_nonneg _)
      (Filter.Eventually.of_forall Set.sdiff_subset)
  have h4 : (N : ℝ) ^ (4 / 5 : ℝ) = N * (N : ℝ) ^ (-(1 / 5) : ℝ) := by
    rw [← Real.rpow_one_add' hNr.le (by norm_num)]
    norm_num
  refine h1.trans (h3.trans ((mul_le_mul_of_nonneg_left (sum_vonMangoldt_sq_le N) hC0).trans ?_))
  calc C * (5.4 * N * Real.log N) ≤ C * (5.4 * N * (1 + Real.log N)) := by
        gcongr
        linarith
    _ = _ := by
        rw [hC, h4]
        ring

/-- Powers of `1 + log x` are `O(x^{1/5})`, with an explicit constant. -/
theorem one_add_log_pow_le (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    (1 + Real.log x) ^ k ≤ (1 + 5 * k) ^ k * x ^ (1 / 5 : ℝ) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 ≤ x := by linarith
  have h1 := Real.log_le_rpow_div hx0 (by positivity : (0 : ℝ) < 1 / (5 * k))
  have h2 : 1 ≤ x ^ (1 / (5 * k) : ℝ) := Real.one_le_rpow hx (by positivity)
  have h3 : 1 + Real.log x ≤ (1 + 5 * k) * x ^ (1 / (5 * k) : ℝ) := by
    rw [div_div_eq_mul_div, div_one] at h1
    linarith
  have h4 : (x ^ (1 / (5 * k) : ℝ)) ^ k = x ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    congr 1
    field_simp
  rw [← h4, ← mul_pow]
  exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) h3 k

/-- **The minor arcs of the ternary Goldbach problem are negligible** (Davenport, §26): for every
`A`, with major arcs of level `P = (1 + log N)^{2 A + 10}`, the minor arcs contribute
`O(N² / (1 + log N)^A)`. -/
theorem exists_norm_ternary_sub_majorArcs_le (A : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      ‖((∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, ∏ i, Λ (x i) : ℝ) : ℂ) -
          ∫ α in Set.Ioc 0 1 ∩ majorArcs N ((1 + Real.log N) ^ (2 * A + 10)),
            primeExpSum N α ^ 3 * (𝐞 (-(α * N)) : ℂ)‖ ≤
        C * N ^ 2 / (1 + Real.log N) ^ A := by
  refine ⟨162 * (2 + (1 + 5 * (A + 5 : ℕ)) ^ (A + 5)), fun N hN ↦ ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 1 ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
  have hL0 : 0 < 1 + Real.log N := by linarith
  refine (norm_ternary_sub_majorArcs_le hN (one_le_pow₀ hL)).trans ?_
  have h1 : √((1 + Real.log N) ^ (2 * A + 10)) = (1 + Real.log N) ^ (A + 5) := by
    rw [show 2 * A + 10 = (A + 5) * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
  have h2 := one_add_log_pow_le (A + 5) (by omega) (by exact_mod_cast hN : (1 : ℝ) ≤ N)
  have h3 : (N : ℝ) ^ (-(1 / 5) : ℝ) * (1 + Real.log N) ^ (A + 5) ≤
      (1 + 5 * (A + 5 : ℕ)) ^ (A + 5) := by
    rw [Real.rpow_neg hNr.le, inv_mul_le_iff₀ (by positivity), mul_comm]
    exact h2
  rw [h1, le_div_iff₀ (by positivity)]
  calc 162 * (N : ℝ) ^ 2 * (2 / (1 + Real.log N) ^ (A + 5) + (N : ℝ) ^ (-(1 / 5) : ℝ)) *
        (1 + Real.log N) ^ 5 * (1 + Real.log N) ^ A
      = 162 * (N : ℝ) ^ 2 * (2 + (N : ℝ) ^ (-(1 / 5) : ℝ) * (1 + Real.log N) ^ (A + 5)) := by
        field_simp
        ring
    _ ≤ 162 * (N : ℝ) ^ 2 * (2 + (1 + 5 * (A + 5 : ℕ)) ^ (A + 5)) := by gcongr
    _ = _ := by ring

end TruthMines.Core.NumberTheory.Analytic
