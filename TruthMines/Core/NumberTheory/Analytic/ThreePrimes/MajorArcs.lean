module

public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.MajorArcApproximation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The major arcs of the Goldbach problem

* `integral_majorArcs_eq_sum`: for a continuous function of period `1` and `2 P³ < N`, the integral
  over the major arcs in a period is the sum of the integrals over the arcs `|β| ≤ P / N` around the
  reduced fractions `a / q` with `0 ≤ a < q ≤ P`. These arcs are disjoint.
* `norm_integral_majorArcs_sub_le`: if primes up to `N` are distributed over the reduced classes
  modulo `q ≤ P` with error at most `E`, then for sums of `j ≥ 1` primes the major arcs contribute
  `(∑_{q ≤ P} μ(q)^j c_q(n) / φ(q)^j) ∫_{|β| ≤ P / N} T(β)^j e(-β n) dβ + O(P⁵ N^{j - 2} E)`.

The error term `E` is a hypothesis, so the estimate can be used with any form of the prime number
theorem in arithmetic progressions. The three primes theorem is the case `j = 3`, `n = N`.

## References

* H. Davenport, *Multiplicative Number Theory*, §26.
* R. C. Vaughan, *The Hardy–Littlewood Method*, §3.1.
-/

@[expose] public section

open Finset ArithmeticFunction MeasureTheory
open scoped FourierTransform ArithmeticFunction.Moebius

namespace TruthMines.Core.NumberTheory.Analytic

/-- The reduced fractions `a / q` with `0 ≤ a < q ≤ Q`, as pairs `(q, a)`. -/
def reducedFractions (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc 0 Q).sigma fun q ↦ (range q).filter fun a ↦ a.Coprime q

theorem mem_reducedFractions {Q : ℕ} {i : Σ _ : ℕ, ℕ} :
    i ∈ reducedFractions Q ↔ (0 < i.1 ∧ i.1 ≤ Q) ∧ i.2 < i.1 ∧ i.2.Coprime i.1 := by
  simp [reducedFractions]

private theorem card_reducedFractions_le (Q : ℕ) : #(reducedFractions Q) ≤ Q * Q := by
  rw [reducedFractions, card_sigma]
  calc _ ≤ ∑ _q ∈ Ioc 0 Q, Q := sum_le_sum fun q hq ↦
        (card_filter_le _ _).trans (by rw [card_range]; exact (mem_Ioc.1 hq).2)
    _ = _ := by simp

/-- Distinct reduced fractions with denominators at most `P` are at least `1 / P²` apart. -/
private theorem one_div_sq_le_abs_sub {Q : ℕ} {P : ℝ} (hQ : (Q : ℝ) ≤ P) {i j : Σ _ : ℕ, ℕ}
    (hi : i ∈ reducedFractions Q) (hj : j ∈ reducedFractions Q) (hij : i ≠ j) :
    1 / P ^ 2 ≤ |(i.2 / i.1 : ℝ) - j.2 / j.1| := by
  obtain ⟨q, a⟩ := i
  obtain ⟨r, b⟩ := j
  rw [mem_reducedFractions] at hi hj
  obtain ⟨⟨hq, hqQ⟩, haq, ha⟩ := hi
  obtain ⟨⟨hr, hrQ⟩, hbr, hb⟩ := hj
  dsimp only at *
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hqP : (q : ℝ) ≤ P := le_trans (by exact_mod_cast hqQ) hQ
  have hrP : (r : ℝ) ≤ P := le_trans (by exact_mod_cast hrQ) hQ
  have hne : (a * r - b * q : ℤ) ≠ 0 := by
    intro h
    have h1 : a * r = b * q := by
      have : (a * r : ℤ) = b * q := by linarith
      exact_mod_cast this
    have h2 : q ∣ r := ha.symm.dvd_of_dvd_mul_left ⟨b, by rw [h1, mul_comm]⟩
    have h3 : r ∣ q := hb.symm.dvd_of_dvd_mul_left ⟨a, by rw [← h1, mul_comm]⟩
    have h4 : q = r := Nat.dvd_antisymm h2 h3
    subst h4
    have h5 : a = b := Nat.eq_of_mul_eq_mul_right hq h1
    subst h5
    exact hij rfl
  have h1 : (1 : ℝ) ≤ |(a * r - b * q : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have h2 : (a / q : ℝ) - b / r = (a * r - b * q) / (q * r) := by
    field_simp
  rw [h2, abs_div, abs_of_pos (mul_pos hqr hrr)]
  have hP0 : 0 ≤ P := hqr.le.trans hqP
  refine div_le_div₀ (abs_nonneg _) h1 (mul_pos hqr hrr) ?_
  calc (q * r : ℝ) ≤ P * P := by gcongr
    _ = P ^ 2 := by ring

/-- The major arcs in the period `(-1 / (2 P), 1 - 1 / (2 P)]` are the arcs around `a / q` with
`0 ≤ a < q ≤ P`. -/
private theorem Ioc_inter_majorArcs {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 1 ≤ P)
    (hPN : 2 * P ^ 3 < N) :
    Set.Ioc (-(1 / (2 * P))) (-(1 / (2 * P)) + 1) ∩ majorArcs N P =
      ⋃ i ∈ reducedFractions ⌊P⌋₊,
        Set.Icc ((i.2 / i.1 : ℝ) - P / N) ((i.2 / i.1 : ℝ) + P / N) := by
  have hP0 : 0 < P := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : P / N < 1 / (2 * P) := by
    rw [div_lt_div_iff₀ hNr (by positivity)]
    nlinarith [mul_pos hP0 hP0]
  have hhalf : 1 / (2 * P) + 1 / (2 * P) = 1 / P := by
    field_simp
    norm_num
  have hδ0 : 0 < P / N := by positivity
  ext α
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Icc, Set.mem_Ioc, exists_prop,
    mem_reducedFractions, majorArcs, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, a, q, hq, hqP, ha, h3⟩
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hqinv : 1 / P ≤ 1 / q := one_div_le_one_div_of_le hqr hqP
    rw [abs_le] at h3
    have ha0 : 0 ≤ a := by
      have h4 : -(1 / (q : ℝ)) < a / q := by linarith
      rw [neg_div', div_lt_div_iff_of_pos_right hqr] at h4
      have h5 : (-1 : ℤ) < a := by exact_mod_cast h4
      omega
    have haq : a < q := by
      have h4 : (a / q : ℝ) < 1 := by linarith
      rw [div_lt_one hqr] at h4
      exact_mod_cast h4
    lift a to ℕ using ha0
    refine ⟨⟨q, a⟩, ⟨⟨hq, Nat.le_floor hqP⟩, by exact_mod_cast haq,
      Nat.isCoprime_iff_coprime.1 ha⟩, ?_⟩
    simp only [Int.cast_natCast] at h3
    constructor <;> linarith
  · rintro ⟨⟨q, a⟩, ⟨⟨hq, hqP⟩, haq, ha⟩, h1, h2⟩
    dsimp only at *
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hqP' : (q : ℝ) ≤ P := (Nat.le_floor_iff hP0.le).1 hqP
    have hqinv : 1 / P ≤ 1 / q := one_div_le_one_div_of_le hqr hqP'
    have h3 : (0 : ℝ) ≤ a / q := by positivity
    have h4 : (a / q : ℝ) ≤ 1 - 1 / q := by
      rw [one_sub_div hqr.ne', div_le_div_iff_of_pos_right hqr]
      have : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
      linarith
    refine ⟨⟨by linarith, by linarith⟩, a, q, hq, hqP', Nat.isCoprime_iff_coprime.2 ha, ?_⟩
    rw [Int.cast_natCast, abs_le]
    constructor <;> linarith

private theorem add_one_mem_majorArcs {N : ℕ} {P α : ℝ} :
    α + 1 ∈ majorArcs N P ↔ α ∈ majorArcs N P := by
  constructor
  · rintro ⟨a, q, hq, hqP, ha, h⟩
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    refine ⟨a - q, q, hq, hqP, ?_, ?_⟩
    · have h1 := (IsCoprime.add_mul_right_left_iff (z := -1)).2 ha
      rwa [neg_one_mul, ← sub_eq_add_neg] at h1
    · convert h using 2
      push_cast
      field_simp
      ring
  · rintro ⟨a, q, hq, hqP, ha, h⟩
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    refine ⟨a + q, q, hq, hqP, ?_, ?_⟩
    · have h1 := (IsCoprime.add_mul_right_left_iff (z := 1)).2 ha
      rwa [one_mul] at h1
    · convert h using 2
      push_cast
      field_simp
      ring

/-- **The integral over the major arcs**, for a continuous function of period `1`, is the sum of the
integrals over the disjoint arcs around the reduced fractions `a / q` with `0 ≤ a < q ≤ P`. -/
theorem integral_majorArcs_eq_sum {f : ℝ → ℂ} (hf : Continuous f) (hper : Function.Periodic f 1)
    {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 1 ≤ P) (hPN : 2 * P ^ 3 < N) :
    ∫ α in Set.Ioc 0 1 ∩ majorArcs N P, f α =
      ∑ q ∈ Ioc 0 ⌊P⌋₊, ∑ a ∈ range q with a.Coprime q,
        ∫ β in (-(P / N))..(P / N), f (a / q + β) := by
  have hP0 : 0 < P := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ0 : 0 < P / N := by positivity
  have hM := measurableSet_majorArcs N P
  have hshift (c : ℝ) : ∫ α in Set.Ioc c (c + 1) ∩ majorArcs N P, f α =
      ∫ α in c..c + 1, (majorArcs N P).indicator f α := by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator hM]
  have hiper : Function.Periodic ((majorArcs N P).indicator f) 1 := fun α ↦ by
    by_cases h : α ∈ majorArcs N P
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (add_one_mem_majorArcs.2 h), hper]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt add_one_mem_majorArcs.1 h)]
  have h1 : ∫ α in Set.Ioc 0 1 ∩ majorArcs N P, f α =
      ∫ α in Set.Ioc (-(1 / (2 * P))) (-(1 / (2 * P)) + 1) ∩ majorArcs N P, f α := by
    have h2 := hshift 0
    rw [zero_add] at h2
    rw [h2, hshift, ← hiper.intervalIntegral_add_eq 0, zero_add]
  rw [h1, Ioc_inter_majorArcs hN hP hPN, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Icc) ?_
    fun _ _ ↦ hf.integrableOn_Icc, reducedFractions, sum_sigma]
  · refine sum_congr rfl fun q _ ↦ sum_congr rfl fun a _ ↦ ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg]
  · intro i hi j hj hij
    have h2 := one_div_sq_le_abs_sub (Nat.floor_le hP0.le) hi hj hij
    have h3 : P / N + P / N < 1 / P ^ 2 := by
      rw [← two_mul, ← mul_div_assoc, div_lt_div_iff₀ hNr (by positivity)]
      calc (2 : ℝ) * P * P ^ 2 = 2 * P ^ 3 := by ring
        _ < 1 * (N : ℝ) := by linarith
    refine Set.disjoint_left.2 fun α hα hα' ↦ ?_
    rw [Set.mem_Icc] at hα hα'
    have h4 : |(i.2 / i.1 : ℝ) - j.2 / j.1| ≤ P / N + P / N :=
      abs_le.2 ⟨by linarith [hα.1, hα.2, hα'.1, hα'.2], by linarith [hα.1, hα.2, hα'.1, hα'.2]⟩
    linarith

private theorem periodic_primeExpSum_pow (N n k : ℕ) :
    Function.Periodic (fun α ↦ primeExpSum N α ^ k * (𝐞 (-(α * n)) : ℂ)) 1 := by
  intro α
  have h1 : (𝐞 (-((α + 1) * n)) : ℂ) = 𝐞 (-(α * n)) := by
    rw [← fourierChar_add_intCast (-(α * n)) (-(n : ℤ))]
    congr 2
    push_cast
    ring
  have h2 : primeExpSum N (α + 1) = primeExpSum N α := by
    refine sum_congr rfl fun n _ ↦ ?_
    rw [← fourierChar_add_intCast (α * n) n]
    congr 3
    push_cast
    ring
  simp only [h1, h2]

/-- `∑_a e(-a n / q)` over the reduced residues `a` modulo `q` is Ramanujan's sum. -/
private theorem sum_coprime_fourierChar_neg {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ a ∈ range q with a.Coprime q, (𝐞 (-(a / q * n)) : ℂ) = ramanujanSum q n := by
  have h1 : ramanujanSum q n = (starRingEnd ℂ) (ramanujanSum q n) := by
    rw [ramanujanSum_eq_divisorCoeff_mul_moebius, Complex.conj_ofReal]
  rw [h1, ← sum_coprime_fourierChar_eq_ramanujanSum hq, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  congr 3
  ring

private theorem norm_pow_sub_pow_le {x y : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (k : ℕ) :
    ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ ‖x - y‖ * ((k + 1) * B ^ k) := by
  have hB : 0 ≤ B := (norm_nonneg x).trans hx
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x ^ (k + 1 + 1) - y ^ (k + 1 + 1) =
        (x ^ (k + 1) - y ^ (k + 1)) * x + (x - y) * y ^ (k + 1) := by ring
    rw [h1]
    calc _ ≤ ‖x - y‖ * ((k + 1) * B ^ k) * B + ‖x - y‖ * B ^ (k + 1) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
          gcongr
      _ = _ := by
          push_cast
          ring

/-- **The major arcs of the Goldbach problem for sums of `k + 1` primes.** Suppose that `2 P³ < N`
and that for every modulus `q ≤ P`, every reduced class and every `M ≤ N` the primes up to `M` in
the class are counted by `M / φ(q)` with error at most `E`. Then the major arcs contribute the
partial sum of the singular series times the truncated singular integral, up to
`20 (k + 1) (5.4 N)^k P⁵ E / N`. -/
theorem norm_integral_majorArcs_sub_le (k n : ℕ) {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 1 ≤ P)
    (hPN : 2 * P ^ 3 < N) {E : ℝ}
    (hE : ∀ q b : ℕ, 0 < q → (q : ℝ) ≤ P → b.Coprime q → ∀ M ≤ N,
      |∑ n ∈ Ioc 0 M, vonMangoldt.residueClass (b : ZMod q) n - M / q.totient| ≤ E) :
    ‖(∫ α in Set.Ioc 0 1 ∩ majorArcs N P, primeExpSum N α ^ (k + 1) * (𝐞 (-(α * n)) : ℂ)) -
        (∑ q ∈ Ioc 0 ⌊P⌋₊, (μ q : ℂ) ^ (k + 1) * ramanujanSum q n / (q.totient : ℂ) ^ (k + 1)) *
          ∫ β in (-(P / N))..(P / N), linearExpSum N β ^ (k + 1) * (𝐞 (-(β * n)) : ℂ)‖ ≤
      20 * (k + 1) * (5.4 * N) ^ k * P ^ 5 * E / N := by
  have hP0 : 0 < P := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ0 : 0 < P / N := by positivity
  have hE0 : 0 ≤ E :=
    (abs_nonneg _).trans (hE 1 1 one_pos (by simpa using hP) (by simp) 0 (by simp))
  have hE1 : |∑ n ∈ Ioc 0 N, Λ n - N| ≤ E := by
    have h := hE 1 1 one_pos (by simpa using hP) (by simp) N le_rfl
    have h1 : ∀ n : ℕ, vonMangoldt.residueClass ((1 : ℕ) : ZMod 1) n = Λ n := fun n ↦
      Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = ((1 : ℕ) : ZMod 1)})
        (Subsingleton.elim (n : ZMod 1) _) _
    rwa [sum_congr rfl fun n _ ↦ h1 n, Nat.totient_one, Nat.cast_one, div_one] at h
  have hcS := continuous_primeExpSum N
  have hcT := continuous_linearExpSum N
  set J := ∫ β in (-(P / N))..(P / N), linearExpSum N β ^ (k + 1) * (𝐞 (-(β * n)) : ℂ) with hJ
  rw [integral_majorArcs_eq_sum (by fun_prop) (periodic_primeExpSum_pow N n (k + 1)) hN hP hPN]
  -- the main terms
  have hmain : (∑ q ∈ Ioc 0 ⌊P⌋₊,
      (μ q : ℂ) ^ (k + 1) * ramanujanSum q n / (q.totient : ℂ) ^ (k + 1)) * J =
      ∑ q ∈ Ioc 0 ⌊P⌋₊, ∑ a ∈ range q with a.Coprime q, ∫ β in (-(P / N))..(P / N),
        (μ q / q.totient * linearExpSum N β) ^ (k + 1) * (𝐞 (-((a / q + β) * n)) : ℂ) := by
    rw [sum_mul]
    refine sum_congr rfl fun q hq ↦ ?_
    have hq0 := (mem_Ioc.1 hq).1
    have h1 : ∀ a : ℕ, ∫ β in (-(P / N))..(P / N),
        (μ q / q.totient * linearExpSum N β) ^ (k + 1) * (𝐞 (-((a / q + β) * n)) : ℂ) =
          (μ q / q.totient) ^ (k + 1) * (𝐞 (-(a / q * n)) : ℂ) * J := by
      intro a
      rw [hJ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      have h2 : (𝐞 (-((a / q + β) * n)) : ℂ) = 𝐞 (-(a / q * n)) * 𝐞 (-(β * n)) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 3
        ring
      rw [h2]
      ring
    rw [sum_congr rfl fun a _ ↦ h1 a, ← sum_mul, ← mul_sum, sum_coprime_fourierChar_neg hq0,
      div_pow]
    ring
  rw [hmain, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  -- the error on one arc
  have harc : ∀ i ∈ reducedFractions ⌊P⌋₊,
      ‖(∫ β in (-(P / N))..(P / N), primeExpSum N (i.2 / i.1 + β) ^ (k + 1) *
          (𝐞 (-((i.2 / i.1 + β) * n)) : ℂ)) -
        ∫ β in (-(P / N))..(P / N), (μ i.1 / i.1.totient * linearExpSum N β) ^ (k + 1) *
          (𝐞 (-((i.2 / i.1 + β) * n)) : ℂ)‖ ≤
        20 * (k + 1) * (5.4 * N) ^ k * P ^ 3 * E / N := by
    rintro ⟨q, a⟩ hi
    rw [mem_reducedFractions] at hi
    obtain ⟨⟨hq, hqP⟩, haq, ha⟩ := hi
    dsimp only at *
    have hqP' : (q : ℝ) ≤ P := (Nat.le_floor_iff hP0.le).1 hqP
    have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq
    have hφP : (q.totient : ℝ) ≤ P := le_trans (by exact_mod_cast Nat.totient_le q) hqP'
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hbound : ∀ β ∈ Set.uIoc (-(P / N)) (P / N),
        ‖primeExpSum N (a / q + β) ^ (k + 1) * (𝐞 (-((a / q + β) * n)) : ℂ) -
          (μ q / q.totient * linearExpSum N β) ^ (k + 1) * (𝐞 (-((a / q + β) * n)) : ℂ)‖ ≤
            10 * (k + 1) * (5.4 * N) ^ k * P ^ 2 * E := by
      intro β hβ
      rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hβ
      have hβ' : |β| * N ≤ P := by
        rw [← le_div_iff₀ hNr]
        exact abs_le.2 ⟨hβ.1.le, hβ.2⟩
      have h1 := norm_primeExpSum_sub_le hq ha (fun b hb M hM ↦ hE q b hq hqP' hb M hM) hE1 β
      have h2 : E * (q.totient * (1 + 2 * Real.pi * |β| * N) + (q.totient + 1)) ≤
          E * (10 * P ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hE0
        have hpi := Real.pi_lt_d2
        have h3 : 1 + 2 * Real.pi * |β| * N ≤ 7.3 * P := by
          calc 1 + 2 * Real.pi * |β| * N = 1 + 2 * Real.pi * (|β| * N) := by ring
            _ ≤ P + 2 * 3.15 * P := by gcongr
            _ = _ := by ring
        calc _ ≤ P * (7.3 * P) + (P + P) := by gcongr
          _ ≤ _ := by nlinarith
      have h4 : ‖(μ q : ℂ) / q.totient * linearExpSum N β‖ ≤ 5.4 * N := by
        have h5 : ‖(μ q : ℂ) / q.totient‖ ≤ 1 := by
          rw [norm_div, Complex.norm_natCast, Complex.norm_intCast, div_le_one (by linarith)]
          exact le_trans (by exact_mod_cast abs_moebius_le_one) hφ1
        rw [norm_mul]
        calc _ ≤ 1 * (N : ℝ) := mul_le_mul h5 (norm_linearExpSum_le N β) (norm_nonneg _) zero_le_one
          _ ≤ _ := by linarith
      rw [← sub_mul, norm_mul, Circle.norm_coe, mul_one]
      refine (norm_pow_sub_pow_le (norm_primeExpSum_le_trivial N _) h4 k).trans ?_
      calc _ ≤ E * (10 * P ^ 2) * ((k + 1) * (5.4 * N) ^ k) := by
            gcongr
            exact h1.trans h2
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans (le_of_eq ?_)
    rw [abs_of_pos (by linarith)]
    field_simp
    ring
  have hsum : ∑ q ∈ Ioc 0 ⌊P⌋₊, ∑ a ∈ range q with a.Coprime q,
      ((∫ β in (-(P / N))..(P / N), primeExpSum N (a / q + β) ^ (k + 1) *
          (𝐞 (-((a / q + β) * n)) : ℂ)) -
        ∫ β in (-(P / N))..(P / N), (μ q / q.totient * linearExpSum N β) ^ (k + 1) *
          (𝐞 (-((a / q + β) * n)) : ℂ)) =
      ∑ i ∈ reducedFractions ⌊P⌋₊,
        ((∫ β in (-(P / N))..(P / N), primeExpSum N (i.2 / i.1 + β) ^ (k + 1) *
          (𝐞 (-((i.2 / i.1 + β) * n)) : ℂ)) -
        ∫ β in (-(P / N))..(P / N), (μ i.1 / i.1.totient * linearExpSum N β) ^ (k + 1) *
          (𝐞 (-((i.2 / i.1 + β) * n)) : ℂ)) := by
    rw [reducedFractions, sum_sigma]
  rw [hsum]
  have hcard : (#(reducedFractions ⌊P⌋₊) : ℝ) ≤ P ^ 2 := by
    have h1 : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le hP0.le
    calc (#(reducedFractions ⌊P⌋₊) : ℝ) ≤ (⌊P⌋₊ : ℝ) * ⌊P⌋₊ := by
          exact_mod_cast card_reducedFractions_le ⌊P⌋₊
      _ ≤ P * P := by gcongr
      _ = _ := by ring
  calc _ ≤ #(reducedFractions ⌊P⌋₊) * (20 * (k + 1) * (5.4 * N) ^ k * P ^ 3 * E / N) := by
        refine (norm_sum_le_of_le _ harc).trans (le_of_eq ?_)
        rw [sum_const, nsmul_eq_mul]
    _ ≤ P ^ 2 * (20 * (k + 1) * (5.4 * N) ^ k * P ^ 3 * E / N) := by gcongr
    _ = _ := by ring

end TruthMines.Core.NumberTheory.Analytic
