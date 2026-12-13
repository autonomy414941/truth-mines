import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Large logarithmic mass on a sequence of initial prime intervals

An averaging argument in place of the prime number theorem. The sum of
`log p / (p - 1)` is bounded below using a factorial. Averaging the
target sum at `X = N / m` with `1 ≤ m ≤ N` recovers the same prime sum,
up to arbitrarily small relative loss.
-/

open Finset Real Filter
noncomputable section

namespace ExceptionalAbc.PrimeMass

variable {L N P : ℕ} {ρ θ : ℝ}

private def rate (p : ℕ) : ℝ := log p / (p - 1 : ℝ)

private lemma rate_nonneg (p : ℕ) : 0 ≤ rate p := by
  by_cases hp : p = 0
  · simp [rate, hp]
  have h : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
  exact div_nonneg (log_nonneg h) (sub_nonneg.mpr h)

private lemma factorial_bound (hP : 0 < P) :
    log P - 1 ≤ ∑ p ∈ P.factorial.primeFactors, rate p := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  apply le_of_mul_le_mul_left _ hP'
  calc
    _ = P * log P - P := by ring
    _ ≤ log P.factorial := by
      rw [← sum_log_eq_log_factorial]
      exact le_sum_log_nat P
    _ = ∑ p ∈ P.factorial.primeFactors, (P.factorial.factorization p : ℝ) * log p := by
      have h := congrArg (fun n : ℕ => log n)
        (Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero P))
      simp only [Nat.cast_prod, Nat.cast_pow] at h
      rw [log_prod (by
        intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at h
      simpa only [log_pow] using h
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have h : (P.factorial.factorization p : ℝ) ≤ P / (p - 1 : ℝ) := by
        have h₁ : (P.factorial.factorization p : ℝ) ≤ ((P / (p - 1) : ℕ) : ℝ) :=
          by exact_mod_cast Nat.factorization_factorial_le_div_pred hp' P
        have h₂ := h₁.trans Nat.cast_div_le
        rwa [Nat.cast_sub hp'.one_lt.le, Nat.cast_one] at h₂
      refine (mul_le_mul_of_nonneg_right h (log_nonneg (by exact_mod_cast hp'.one_lt.le))).trans_eq ?_
      unfold rate
      ring

private def primes (L P : ℕ) : Finset ℕ := P.factorial.primeFactors.filter (L ≤ ·)

private lemma mem_primes {p : ℕ} (h : p ∈ primes L P) : p.Prime ∧ L ≤ p ∧ p ≤ P := by
  obtain ⟨hp, hl⟩ := mem_filter.mp h
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact ⟨hprime, hl, hprime.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩

private lemma prime_bound (hρ : 0 < ρ) (hP : 0 < P)
    (hL : ∀ p : ℕ, L ≤ p → ρ * p ≤ (p : ℝ) - 1) :
    ρ * (log P - 1 - ∑ p ∈ range L, rate p) ≤ ∑ p ∈ primes L P, log p / (p : ℝ) := by
  have h : log P - 1 - ∑ p ∈ range L, rate p ≤ ∑ p ∈ primes L P, rate p := by
    have e := sum_filter_add_sum_filter_not P.factorial.primeFactors (L ≤ ·) rate
    have le : ∑ p ∈ P.factorial.primeFactors with ¬L ≤ p, rate p ≤ ∑ p ∈ range L, rate p :=
      sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.mpr
        (lt_of_not_ge (mem_filter.mp hp).2)) (fun p _ _ => rate_nonneg p)
    unfold primes
    linarith only [e, le, factorial_bound hP]
  refine (mul_le_mul_of_nonneg_left h hρ.le).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hprime, hl, _⟩ := mem_primes hp
  have hp' : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp₁ : (0 : ℝ) < p := by linarith
  have hp₂ : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold rate
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (hL p hl) (log_nonneg hp'.le)]

/-- Contribution of one prime, before multiplication by its logarithm. -/
private lemma column {p : ℕ} (hp : 0 < p) (hN : 0 < N)
    (hy : 1 ≤ (N : ℝ) / p) (hs : 2 * log ((N : ℝ) / p) + 1 ≤ (1 - ρ) * ((N : ℝ) / p)) :
    ρ * ((N : ℝ) / p) ≤
      ∑ m ∈ Ioc 0 N, max 0 (log ((N : ℝ) / m) - log p) := by
  let y := (N : ℝ) / p
  have h₁ : y ≤ N := div_le_self (by positivity) (by exact_mod_cast hp)
  have h₂ : ⌊y⌋₊ ≤ N := Nat.floor_le_of_le h₁
  have he (m : ℕ) (hm : m ∈ Ioc 0 ⌊y⌋₊) :
      log y - log m ≤ max 0 (log ((N : ℝ) / m) - log p) := by
    apply le_max_of_le_right
    have hm' : 0 < m := (mem_Ioc.mp hm).1
    unfold y
    rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ m ∈ Ioc 0 ⌊y⌋₊, (log y - log m) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      have h₃ : (y - 1) * log y ≤ ⌊y⌋₊ * log y :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.lt_floor_add_one y]) (log_nonneg hy)
      change ρ * y ≤ _
      change 2 * log y + 1 ≤ (1 - ρ) * y at hs
      linarith only [sum_log_le (x := y) hy, h₃, hs]
    _ ≤ ∑ m ∈ Ioc 0 ⌊y⌋₊, max 0 (log ((N : ℝ) / m) - log p) := sum_le_sum he
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h₂)
      (fun _ _ _ => le_max_left _ _)

private lemma harmonic_upper (N : ℕ) (hθ : 0 < θ) :
    ∑ m ∈ Ioc 0 N, θ * ((N : ℝ) / m) ≤ θ * N * (1 + log N) := by
  have h : ∑ m ∈ Ioc 0 N, (m : ℝ)⁻¹ ≤ 1 + log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      ← Icc_add_one_left_eq_Ioc, zero_add] using harmonic_le_one_add_log N
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private def mass (S : Finset ℕ) (X : ℝ) : ℝ :=
  ∑ p ∈ S, log p * max 0 (log X - log p)

private lemma average (hL : 1 ≤ L) (hP : 0 < P) (hρ : 0 < ρ)
    (hcut : ∀ p : ℕ, L ≤ p → ρ * p ≤ (p : ℝ) - 1)
    (hlarge : ∀ y : ℝ, L ≤ y → 2 * log y + 1 ≤ (1 - ρ) * y)
    (e : N = L * P) :
    N * (ρ^2 * (log P - 1 - ∑ p ∈ range L, rate p)) ≤
      ∑ m ∈ Ioc 0 N, mass (primes L P) ((N : ℝ) / m) := by
  have hN : 0 < N := by rw [e]; exact Nat.mul_pos hL hP
  calc
    _ = (N * ρ) * (ρ * (log P - 1 - ∑ p ∈ range L, rate p)) := by ring
    _ ≤ (N * ρ) * ∑ p ∈ primes L P, log p / (p : ℝ) :=
      mul_le_mul_of_nonneg_left (prime_bound hρ hP hcut) (by positivity)
    _ ≤ _ := by
      unfold mass
      rw [mul_sum, sum_comm (s := Ioc 0 N)]
      apply sum_le_sum
      intro p hp
      obtain ⟨hpr, _, hpP⟩ := mem_primes hp
      have hy : (L : ℝ) ≤ (N : ℝ) / p := by
        apply (le_div_iff₀ (by exact_mod_cast hpr.pos : (0 : ℝ) < p)).mpr
        exact_mod_cast (show L * p ≤ N by rw [e]; gcongr)
      have hy' : (1 : ℝ) ≤ (N : ℝ) / p := le_trans (by exact_mod_cast hL) hy
      rw [← mul_sum, show N * ρ * (log p / (p : ℝ)) = log p * (ρ * ((N : ℝ) / p)) by ring]
      exact mul_le_mul_of_nonneg_left (column hpr.pos hN hy' (hlarge _ hy))
        (log_nonneg (by exact_mod_cast hpr.one_lt.le))

private lemma threshold (hρ : ρ < 1) (A : ℝ) :
    ∃ L : ℕ, 2 < L ∧ A ≤ L ∧ (∀ p : ℕ, L ≤ p → ρ * p ≤ (p : ℝ) - 1) ∧
      ∀ y : ℝ, L ≤ y → 2 * log y + 1 ≤ (1 - ρ) * y := by
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := hl.eventually (gt_mem_nhds (show (0 : ℝ) < (1 - ρ) / 3 by linarith))
  obtain ⟨B, hB⟩ := eventually_atTop.mp h
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max A B) (max 2 (3 / (1 - ρ))))
  simp only [max_lt_iff] at hL
  have hL₂ : 2 < L := by exact_mod_cast hL.2.1
  have aux (y : ℝ) (hy : L ≤ y) : 3 < y * (1 - ρ) :=
    (div_lt_iff₀ (by linarith : 0 < 1 - ρ)).mp (hL.2.2.trans_le hy)
  refine ⟨L, hL₂, hL.1.1.le, ?_, ?_⟩
  · intro p hp
    linarith [aux p (by exact_mod_cast hp)]
  · intro y hy
    have hpos : 0 < y := by linarith [hL.2.1]
    have h₁ := (div_lt_iff₀ hpos).mp (hB y (hL.1.2.le.trans hy))
    linarith [aux y hy]

private lemma exists_large_mass (hθ : 0 < θ) (hlt : θ < 1) (A : ℝ) :
    ∃ (X : ℝ) (S : Finset ℕ), 0 < X ∧ (∀ p ∈ S, p.Prime ∧ 2 < p ∧ A ≤ p) ∧
      θ * X < mass S X := by
  let ρ := (1 + θ) / 2
  have hρ : 0 < ρ := by unfold ρ; linarith
  have hρ' : ρ < 1 := by unfold ρ; linarith
  have hdiff : 0 < ρ^2 - θ := by
    unfold ρ
    nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
  obtain ⟨L, hL, hA, hcut, hlarge⟩ := threshold hρ' A
  let C := ∑ p ∈ range L, rate p
  let D := (θ * (1 + log L) + ρ^2 * (1 + C)) / (ρ^2 - θ)
  obtain ⟨P, hP⟩ := exists_nat_gt (exp D)
  have hP' : (0 : ℝ) < P := (exp_pos D).trans hP
  have hP₀ : 0 < P := by exact_mod_cast hP'
  let N := L * P
  have hN : 0 < N := Nat.mul_pos (by omega) hP₀
  have hlog : θ * (1 + log N) < ρ^2 * (log P - 1 - C) := by
    have h₁ : D < log P := by simpa using log_lt_log (exp_pos D) hP
    have h₂ := (div_lt_iff₀ hdiff).mp h₁
    have hl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    rw [show N = L * P by rfl, Nat.cast_mul, log_mul hl.ne' hP'.ne']
    linarith only [h₂]
  have hsum : ∑ m ∈ Ioc 0 N, θ * ((N : ℝ) / m) <
      ∑ m ∈ Ioc 0 N, mass (primes L P) ((N : ℝ) / m) := by
    refine lt_of_le_of_lt (harmonic_upper N hθ) ?_
    rw [mul_comm θ, mul_assoc]
    exact (mul_lt_mul_of_pos_left hlog (by positivity : 0 < (N : ℝ))).trans_le
      (average (by omega) hP₀ hρ hcut hlarge rfl)
  obtain ⟨m, hm, h⟩ := exists_lt_of_sum_lt hsum
  have hm' : 0 < m := (mem_Ioc.mp hm).1
  refine ⟨(N : ℝ) / m, primes L P, by positivity, ?_, h⟩
  intro p hp
  obtain ⟨hpr, hl, _⟩ := mem_primes hp
  exact ⟨hpr, hL.trans_le hl, hA.trans (by exact_mod_cast hl)⟩

/-- For arbitrarily large real cutoffs, a set of odd primes up to the
cutoff has total logarithmic deficit at least `θ X / log X`. -/
theorem exists_primes (hθ : 0 < θ) (hlt : θ < 1) (A : ℝ) :
    ∃ (X : ℝ) (S : Finset ℕ), A ≤ X ∧ 2 < X ∧
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ X) ∧
      θ * X < (∑ p ∈ S, (log X - log p)) * log X := by
  obtain ⟨X, U, hX, hU, h⟩ := exists_large_mass hθ hlt A
  let S := U.filter fun p : ℕ => (p : ℝ) ≤ X
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ X :=
    ⟨(hU p (mem_filter.mp hp).1).1, (hU p (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩
  have bound : θ * X < (∑ p ∈ S, (log X - log p)) * log X := by
    refine h.trans_le ?_
    unfold mass S
    rw [sum_mul, sum_filter]
    apply sum_le_sum
    intro p hp
    have hp' : (0 : ℝ) < p := by exact_mod_cast (hU p hp).1.pos
    split
    · rename_i hle
      have hlog := log_le_log hp' hle
      rw [max_eq_right (sub_nonneg.mpr hlog), mul_comm]
      exact mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hlog)
    · rename_i hgt
      rw [max_eq_left (sub_nonpos.mpr (log_le_log hX (le_of_not_ge hgt))), mul_zero]
  have ne : S.Nonempty := by
    by_contra! h'
    rw [h', sum_empty, zero_mul] at bound
    exact (mul_pos hθ hX).not_gt bound
  obtain ⟨p, hp⟩ := ne
  exact ⟨X, S, (hU p (mem_filter.mp hp).1).2.2.trans (hS p hp).2.2,
    lt_of_lt_of_le (by exact_mod_cast (hS p hp).2.1) (hS p hp).2.2, hS, bound⟩

end ExceptionalAbc.PrimeMass
