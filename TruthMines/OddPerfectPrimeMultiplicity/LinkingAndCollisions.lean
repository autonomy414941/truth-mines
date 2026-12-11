import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.OddPerfectPrimeMultiplicity.EisensteinCyclotomic

/-!
# Euler Form, Prime-Factor Linking, and Linked-Prime Collision Exclusions

This module establishes the structural and Diophantine linking machinery for odd perfect numbers:

1. **Additional mixed Eisenstein exclusions**:
   - `no_cyclotomic_eq_three_mul_cyclotomic`: `Φ₃(x) ≠ 3 Φ₃(a)` for `a ≥ 3` with `Φ₃(a)` prime.
   - `no_three_mul_direct_scaled_cyclotomic`: `Φ₃(x) ≠ 3 Φ₃(a) (3 k² + 3 k + 1)` for odd `a ≥ 3`
     and even `k ≥ 1` with `Φ₃(a)` and `3 k² + 3 k + 1` prime.
2. **Euler's Odd Perfect Number Theorem and Multiplicity-Reserve Accounting**:
   - `euler_odd_perfect_form`: any odd perfect number `N` (`Odd N ∧ σ₁(N) = 2 N`) has a unique
     prime factor `p₀` of odd multiplicity, satisfying `p₀ ≡ 1 (mod 4)`, `v_{p₀}(N) ≡ 1 (mod 4)`,
     `p₀ ≠ 3`, while every other prime factor `p ∣ N` has even multiplicity `≥ 2`.
   - `oddPerfect_factorization_eq_sum`: exact prime-exponent conservation
     `v_q(N) = ∑_{p ∈ N.primeFactors} v_q(σ₁(p^{v_p(N)}))` for every odd prime `q`.
3. **Prime-factorization structure of `Φ₃(p)` and linking/collision exclusions**:
   - Complete prime-factor decompositions of `Φ₃(p)` across `S₁`, `S₂,₁`, `S₂,₂`, `S₃,₁`, `S₃,₂`
     and the all-`W₁` `(B, B, A)` classification for `S₃,₂`.
   - Elementary `Real.sqrt`-free proofs of all Zelinsky and Clayton–Hansen linking disjointness
     and semi-linking bounds, together with the universal `(S₂,₂, S₃,₁)` collision identity
     `Φ₃(p - q₁) = 3 q₁ q₂` and the disjointness theorem `no_sTwoTwo_sThreeOne_both_in_wOne`.
-/

namespace TruthMines.OddPerfectPrimeMultiplicity

open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega ArithmeticFunction.omega

/-! ## Mixed Eisenstein exclusions for `3 Φ₃(a)` and `3 Φ₃(a) (3 k² + 3 k + 1)` -/

private lemma not_unit_linear_aux {m n : ℤ}
    (hm : 2 ≤ m ∨ m ≤ -2) (hn : 2 ≤ n ∨ n ≤ -2) (hmn : 2 ≤ m + n ∨ m + n ≤ -2)
    (h : m = 1 ∨ m = -1 ∨ n = 1 ∨ n = -1 ∨ m + n = 1 ∨ m + n = -1) : False := by
  omega

/-- `Φ₃(x) = 3 Φ₃(a)` has no solution with `a ≥ 3` and `Φ₃(a)` prime. -/
theorem no_cyclotomic_eq_three_mul_cyclotomic {x a : ℕ}
    (ha : 3 ≤ a) (hpa : Nat.Prime (cyclotomicThreeNat a)) :
    cyclotomicThreeNat x ≠ 3 * cyclotomicThreeNat a := by
  intro heq
  have hx_int : (x : ℤ) ^ 2 + (x : ℤ) + 1 =
      (cyclotomicThreeNat a : ℤ) * ((3 : ℕ) : ℤ) := by
    have hcast : ((x ^ 2 + x + 1 : ℕ) : ℤ) =
        ((3 * cyclotomicThreeNat a : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat x : ℕ) : ℤ) = _
      exact_mod_cast heq
    push_cast at hcast ⊢
    linarith
  have hp_three : Nat.Prime 3 := by decide
  have hna : EisensteinInt.norm ⟨(a : ℤ), 1⟩ = (cyclotomicThreeNat a : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  have hn_three : EisensteinInt.norm ⟨1, 1⟩ = ((3 : ℕ) : ℤ) := rfl
  rcases EisensteinInt.two_factor_unit_reduction hpa hp_three hna hn_three hx_int with
    ⟨φ₁, v, hφ₁, hv, hmul⟩
  rcases EisensteinInt.normalize_direct_factor hφ₁ with ⟨u₁, ψ₁, hu₁, hψ₁, rfl⟩
  have hmul' : EisensteinInt.mul u₁ (EisensteinInt.mul ψ₁ ⟨1, 1⟩) =
      EisensteinInt.mul v ⟨(x : ℤ), 1⟩ ∨
      EisensteinInt.mul u₁ (EisensteinInt.mul ψ₁ ⟨1, 1⟩) =
      EisensteinInt.mul v ⟨(x : ℤ) + 1, -1⟩ := by
    rwa [EisensteinInt.mul_assoc] at hmul
  rcases EisensteinInt.absorb_unit_left hu₁ hv hmul' with ⟨v', hv', hw⟩
  have hlin := EisensteinInt.linear_coeff_of_unit_mul hv' hw
  let ua : ℕ := a - 3
  have ha_z : (a : ℤ) = 3 + (ua : ℤ) := by dsimp [ua]; omega
  let w := EisensteinInt.mul ψ₁ ⟨1, 1⟩
  change w.re = 1 ∨ w.re = -1 ∨ w.im = 1 ∨ w.im = -1 ∨ w.re + w.im = 1 ∨ w.re + w.im = -1 at hlin
  rcases hψ₁ with rfl | rfl
  · have hre : w.re = 2 + (ua : ℤ) := by dsimp [w, EisensteinInt.mul]; rw [ha_z]; ring
    have him : w.im = 5 + (ua : ℤ) := by dsimp [w, EisensteinInt.mul]; rw [ha_z]; ring
    exact not_unit_linear_aux (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hlin
  · have hre : w.re = -(2 + (ua : ℤ)) := by dsimp [w, EisensteinInt.mul]; rw [ha_z]; ring
    have him : w.im = 7 + 2 * (ua : ℤ) := by dsimp [w, EisensteinInt.mul]; rw [ha_z]; ring
    exact not_unit_linear_aux (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hlin

/-- `Φ₃(x) = 3 Φ₃(a) (3 k² + 3 k + 1)` has no solution when `a ≥ 3` is odd, `k ≥ 1` is even,
and both `Φ₃(a)` and `3 k² + 3 k + 1` are prime. -/
theorem no_three_mul_direct_scaled_cyclotomic {x a k : ℕ}
    (ha : 3 ≤ a) (ha_odd : Odd a) (hk : 1 ≤ k) (hk_even : Even k)
    (hpa : Nat.Prime (cyclotomicThreeNat a))
    (hpk : Nat.Prime (3 * k ^ 2 + 3 * k + 1)) :
    cyclotomicThreeNat x ≠
      3 * cyclotomicThreeNat a * (3 * k ^ 2 + 3 * k + 1) := by
  intro heq
  have hx_int : (x : ℤ) ^ 2 + (x : ℤ) + 1 =
      (cyclotomicThreeNat a : ℤ) * ((3 * k ^ 2 + 3 * k + 1 : ℕ) : ℤ) * ((3 : ℕ) : ℤ) := by
    have hcast : ((x ^ 2 + x + 1 : ℕ) : ℤ) =
        ((3 * cyclotomicThreeNat a * (3 * k ^ 2 + 3 * k + 1) : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat x : ℕ) : ℤ) = _
      exact_mod_cast heq
    push_cast at hcast ⊢
    linarith
  have hp_three : Nat.Prime 3 := by decide
  have hna : EisensteinInt.norm ⟨(a : ℤ), 1⟩ = (cyclotomicThreeNat a : ℤ) := by
    dsimp [EisensteinInt.norm, cyclotomicThreeNat]; ring
  have hnk : EisensteinInt.norm ⟨2 * (k : ℤ) + 1, -(k : ℤ)⟩ =
      ((3 * k ^ 2 + 3 * k + 1 : ℕ) : ℤ) := by
    dsimp [EisensteinInt.norm]; ring
  have hn_three : EisensteinInt.norm ⟨1, 1⟩ = ((3 : ℕ) : ℤ) := rfl
  rcases EisensteinInt.three_factor_unit_reduction hpa hpk hp_three hna hnk hn_three hx_int with
    ⟨φ₁, φ₂, v, hφ₁, hφ₂, hv, hmul⟩
  rcases EisensteinInt.normalize_direct_factor hφ₁ with ⟨u₁, ψ₁, hu₁, hψ₁, rfl⟩
  have hmul' : EisensteinInt.mul u₁ (EisensteinInt.mul ψ₁ (EisensteinInt.mul φ₂ ⟨1, 1⟩)) =
      EisensteinInt.mul v ⟨(x : ℤ), 1⟩ ∨
      EisensteinInt.mul u₁ (EisensteinInt.mul ψ₁ (EisensteinInt.mul φ₂ ⟨1, 1⟩)) =
      EisensteinInt.mul v ⟨(x : ℤ) + 1, -1⟩ := by
    rwa [EisensteinInt.mul_assoc] at hmul
  rcases EisensteinInt.absorb_unit_left hu₁ hv hmul' with ⟨v', hv', hw⟩
  have hlin := EisensteinInt.linear_coeff_of_unit_mul hv' hw
  let b : ℕ := 3 * k + 1
  have hb_ge : 4 ≤ b := by dsimp [b]; omega
  have hb_odd : Odd b := by
    rcases hk_even with ⟨m, rfl⟩
    refine ⟨3 * m, ?_⟩
    dsimp [b]; ring
  have hφ₂_three : EisensteinInt.mul φ₂ ⟨1, 1⟩ = ⟨(b : ℤ), 1⟩ ∨
      EisensteinInt.mul φ₂ ⟨1, 1⟩ = ⟨1, (b : ℤ)⟩ := by
    rcases hφ₂ with rfl | rfl
    · left; ext <;> dsimp [b, EisensteinInt.mul] <;> ring
    · right; ext <;> dsimp [b, EisensteinInt.conj, EisensteinInt.mul] <;> ring
  let ua : ℕ := a - 3
  let ub : ℕ := b - 3
  have ha_z : (a : ℤ) = 3 + (ua : ℤ) := by dsimp [ua]; omega
  have hb_z : (b : ℤ) = 3 + (ub : ℤ) := by dsimp [ub]; omega
  let w := EisensteinInt.mul ψ₁ (EisensteinInt.mul φ₂ ⟨1, 1⟩)
  change w.re = 1 ∨ w.re = -1 ∨ w.im = 1 ∨ w.im = -1 ∨ w.re + w.im = 1 ∨ w.re + w.im = -1 at hlin
  rcases hψ₁ with rfl | rfl <;> rcases hφ₂_three with h₂ | h₂
  · have hre : w.re = 8 + ((ua * ub + 3 * ua + 3 * ub : ℕ) : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have him : w.im = 7 + (ua : ℤ) + (ub : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    exact not_unit_linear_aux (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hlin
  · have hre : w.re = (a : ℤ) - (b : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; ring
    have him : w.im = 13 + ((ua * ub + 3 * ua + 4 * ub : ℕ) : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have hsum : w.re + w.im = 13 + ((ua * ub + 4 * ua + 3 * ub : ℕ) : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have hre_cases : (a : ℤ) - (b : ℤ) = 1 ∨ (a : ℤ) - (b : ℤ) = -1 := by omega
    rcases ha_odd with ⟨ka, rfl⟩
    rcases hb_odd with ⟨kb, hkb⟩
    rw [hkb] at hre_cases
    push_cast at hre_cases
    omega
  · have hre : w.re = (b : ℤ) - (a : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; ring
    have him : w.im = 13 + ((ua * ub + 4 * ua + 3 * ub : ℕ) : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have hsum : w.re + w.im = 13 + ((ua * ub + 3 * ua + 4 * ub : ℕ) : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have hre_cases : (b : ℤ) - (a : ℤ) = 1 ∨ (b : ℤ) - (a : ℤ) = -1 := by omega
    rcases ha_odd with ⟨ka, rfl⟩
    rcases hb_odd with ⟨kb, hkb⟩
    rw [hkb] at hre_cases
    push_cast at hre_cases
    omega
  · have hre : w.re = -(8 + ((ua * ub + 3 * ua + 3 * ub : ℕ) : ℤ)) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have him : w.im = 15 + ((ua * ub + 4 * ua + 4 * ub : ℕ) : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    have hsum : w.re + w.im = 7 + (ua : ℤ) + (ub : ℤ) := by
      dsimp [w]; rw [h₂]; dsimp [EisensteinInt.mul]; rw [ha_z, hb_z]; ring
    exact not_unit_linear_aux (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hlin

/-! ## Odd perfect numbers, Euler's theorem, and multiplicity conservation -/

/-- A natural number `N` is an **odd perfect number** if `N` is odd and `σ₁(N) = 2 N`. -/
def IsOddPerfect (N : ℕ) : Prop :=
  Odd N ∧ ArithmeticFunction.sigma 1 N = 2 * N

/-- `ω(n)` equals the cardinality of `n.primeFactors`. -/
theorem cardDistinctFactors_eq_card_primeFactors (n : ℕ) :
    ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]

/-- `Ω(n)` equals the sum of `n.factorization p` over `n.primeFactors`. -/
theorem cardFactors_eq_sum_primeFactors (n : ℕ) :
    ArithmeticFunction.cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

theorem oddPerfect_ne_zero {N : ℕ} (hN : IsOddPerfect N) : N ≠ 0 := by
  rcases hN.1 with ⟨k, rfl⟩
  omega

theorem oddPerfect_three_le {N : ℕ} (hN : IsOddPerfect N) : 3 ≤ N := by
  rcases hN with ⟨⟨k, rfl⟩, hσ⟩
  by_cases hk : k = 0
  · subst hk
    change ArithmeticFunction.sigma 1 1 = 2 * 1 at hσ
    rw [ArithmeticFunction.sigma_one] at hσ
    omega
  · omega

theorem odd_prime_of_mem_primeFactors {N p : ℕ} (hodd : Odd N) (hp : p ∈ N.primeFactors) :
    Nat.Prime p ∧ Odd p ∧ 3 ≤ p := by
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hp_ne_two : p ≠ 2 := by
    intro h2
    subst h2
    rcases hdvd with ⟨m, rfl⟩
    rcases hodd with ⟨k, hk⟩
    omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne_two
  have hp_ge : 3 ≤ p := by
    have h2 := hp_prime.two_le
    omega
  exact ⟨hp_prime, hp_odd, hp_ge⟩

private lemma geom_sum_mod_two {p : ℕ} (hp_odd : Odd p) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, p ^ i) % 2 = n % 2
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have hpow_odd : Odd (p ^ n) := Odd.pow hp_odd
    rcases hpow_odd with ⟨m, hm⟩
    have ih := geom_sum_mod_two hp_odd n
    omega

private lemma geom_sum_odd_exponent_pair {p : ℕ} :
    ∀ m : ℕ, ∑ i ∈ Finset.range (2 * m + 2), p ^ i =
      (1 + p) * ∑ j ∈ Finset.range (m + 1), (p ^ 2) ^ j
  | 0 => by simp [Finset.range_add_one]; ring
  | m + 1 => by
    have hstep : 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, geom_sum_odd_exponent_pair m,
      Finset.sum_range_succ _ (m + 1)]
    have hpow : p ^ (2 * m + 2) + p ^ (2 * m + 2 + 1) = (1 + p) * (p ^ 2) ^ (m + 1) := by ring
    linarith

private lemma finset_sum_eq_one_unique {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ}
    (hsum : ∑ x ∈ s, f x = 1) :
    ∃ p₀ ∈ s, f p₀ = 1 ∧ ∀ x ∈ s, x ≠ p₀ → f x = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp at hsum
  | cons a t hat ih =>
    rw [Finset.sum_cons] at hsum
    by_cases hfa : f a = 0
    · rw [hfa, zero_add] at hsum
      rcases ih hsum with ⟨p₀, hp₀, hfp₀, hrest⟩
      refine ⟨p₀, Finset.mem_cons_of_mem hp₀, hfp₀, ?_⟩
      intro x hx hne
      rcases Finset.mem_cons.mp hx with rfl | hxt
      · exact hfa
      · exact hrest x hxt hne
    · have hfa1 : f a = 1 := by omega
      have ht0 : ∑ x ∈ t, f x = 0 := by omega
      have hall0 : ∀ x ∈ t, f x = 0 := (Finset.sum_eq_zero_iff.mp ht0)
      refine ⟨a, Finset.mem_cons_self a t, hfa1, ?_⟩
      intro x hx hne
      rcases Finset.mem_cons.mp hx with rfl | hxt
      · exact False.elim (hne rfl)
      · exact hall0 x hxt

/-- **Multiplicity-Reserve Conservation Identity**: for any odd perfect number `N` and any odd
prime `q`, the `q`-adic valuation of `N` equals the sum over `p ∈ N.primeFactors` of the `q`-adic
valuations of the prime-power divisor sums `σ₁(p^{v_p(N)})`. -/
theorem oddPerfect_factorization_eq_sum {N q : ℕ} (hN : IsOddPerfect N)
    (hq : Nat.Prime q) (hq_ne_two : q ≠ 2) :
    N.factorization q =
      ∑ p ∈ N.primeFactors,
        (ArithmeticFunction.sigma 1 (p ^ (N.factorization p))).factorization q := by
  have hN0 : N ≠ 0 := oddPerfect_ne_zero hN
  have hprod : 2 * N = ∏ p ∈ N.primeFactors,
      ArithmeticFunction.sigma 1 (p ^ (N.factorization p)) := by
    rw [← hN.2, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hN0]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp only [mul_one]
  have htwo_fac : (2 * N).factorization q = N.factorization q := by
    rw [Nat.factorization_mul (by decide) hN0, Finsupp.add_apply]
    have h2q : (2 : ℕ).factorization q = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      have heq := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdvd
      rcases heq with hq1 | hq2
      · exact hq.ne_one hq1
      · exact hq_ne_two hq2
    rw [h2q, zero_add]
  rw [← htwo_fac, hprod, Nat.factorization_prod_apply]
  intro p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  exact Nat.ne_of_gt (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp_prime.ne_zero))

/-- **Euler's Odd Perfect Number Theorem**: every odd perfect number `N` has a unique prime factor
`p₀ ∈ N.primeFactors` of odd multiplicity; this Euler prime satisfies `p₀ ≡ 1 (mod 4)`,
`v_{p₀}(N) ≡ 1 (mod 4)`, and `p₀ ≠ 3`, while every other prime factor `p ∈ N.primeFactors` has
even multiplicity `≥ 2`. -/
theorem euler_odd_perfect_form {N : ℕ} (hN : IsOddPerfect N) :
    ∃ p₀ ∈ N.primeFactors,
      Nat.Prime p₀ ∧ p₀ % 4 = 1 ∧ (N.factorization p₀) % 4 = 1 ∧ p₀ ≠ 3 ∧
      (∀ p ∈ N.primeFactors, p ≠ p₀ →
        Even (N.factorization p) ∧ 2 ≤ N.factorization p) := by
  have hN0 : N ≠ 0 := oddPerfect_ne_zero hN
  let g : ℕ → ℕ := fun p => ArithmeticFunction.sigma 1 (p ^ (N.factorization p))
  have hg_ne : ∀ p ∈ N.primeFactors, g p ≠ 0 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.ne_of_gt (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp_prime.ne_zero))
  have hprod : 2 * N = ∏ p ∈ N.primeFactors, g p := by
    rw [← hN.2, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hN0]
    refine Finset.prod_congr rfl fun p hp => ?_
    dsimp [g]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp only [mul_one]
  have htwo_val : (2 * N).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) hN0, Finsupp.add_apply]
    have h22 : (2 : ℕ).factorization 2 = 1 := (by decide : Nat.Prime 2).factorization_self
    have hN2 : N.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rcases hN.1 with ⟨k, rfl⟩
      omega
    rw [h22, hN2]
  have hsum_two : ∑ p ∈ N.primeFactors, (g p).factorization 2 = 1 := by
    rw [← Nat.factorization_prod_apply hg_ne, ← hprod, htwo_val]
  rcases finset_sum_eq_one_unique hsum_two with ⟨p₀, hp₀_mem, hgp₀, hg_other⟩
  rcases odd_prime_of_mem_primeFactors hN.1 hp₀_mem with ⟨hp₀_prime, hp₀_odd, _⟩
  have hgp_eq : ∀ p ∈ N.primeFactors, g p = ∑ i ∈ Finset.range (N.factorization p + 1), p ^ i := by
    intro p hp
    exact ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)
  have hp₀_odd_exp : Odd (N.factorization p₀) := by
    have h2_dvd : 2 ∣ g p₀ := by
      by_contra hnd
      have hz := Nat.factorization_eq_zero_of_not_dvd hnd
      omega
    have hmod := geom_sum_mod_two hp₀_odd (N.factorization p₀ + 1)
    rw [← hgp_eq p₀ hp₀_mem] at hmod
    have h0 : g p₀ % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd
    rw [h0] at hmod
    rw [Nat.odd_iff]
    omega
  rcases hp₀_odd_exp with ⟨m, hm_eq⟩
  have hpair : g p₀ = (1 + p₀) * ∑ j ∈ Finset.range (m + 1), (p₀ ^ 2) ^ j := by
    rw [hgp_eq p₀ hp₀_mem, hm_eq]
    have hexp : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [hexp, geom_sum_odd_exponent_pair]
  have hnot_four : ¬ (4 ∣ g p₀) := by
    intro h4
    rcases h4 with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      have hg0 := hg_ne p₀ hp₀_mem
      omega
    have hfac4 : (4 * c).factorization 2 = 2 + c.factorization 2 := by
      have h4_eq : (4 : ℕ) = 2 ^ 2 := rfl
      rw [Nat.factorization_mul (by decide) hc0, Finsupp.add_apply, h4_eq,
        Nat.factorization_pow_self (by decide : Nat.Prime 2)]
    rw [← hc, hgp₀] at hfac4
    omega
  have hp₀_mod_four : p₀ % 4 = 1 := by
    rcases hp₀_odd with ⟨kp, hkp⟩
    by_contra hne1
    have hmod3 : p₀ % 4 = 3 := by omega
    have h4_dvd_one_add : 4 ∣ (1 + p₀) := ⟨(1 + p₀) / 4, by omega⟩
    have h4_g : 4 ∣ g p₀ := by
      rw [hpair]
      exact dvd_mul_of_dvd_left h4_dvd_one_add _
    exact hnot_four h4_g
  have hm_even : (m + 1) % 2 = 1 := by
    have hsq_odd : Odd (p₀ ^ 2) := Odd.pow hp₀_odd
    have hmod := geom_sum_mod_two hsq_odd (m + 1)
    by_contra hne1
    have h2_right : 2 ∣ ∑ j ∈ Finset.range (m + 1), (p₀ ^ 2) ^ j := by
      refine ⟨(∑ j ∈ Finset.range (m + 1), (p₀ ^ 2) ^ j) / 2, ?_⟩
      omega
    have h2_left : 2 ∣ (1 + p₀) := ⟨(1 + p₀) / 2, by omega⟩
    have h4_prod : 4 ∣ g p₀ := by
      rw [hpair]
      rcases h2_left with ⟨a, ha⟩
      rcases h2_right with ⟨b, hb⟩
      refine ⟨a * b, ?_⟩
      rw [ha, hb]; ring
    exact hnot_four h4_prod
  have hexp_mod_four : (N.factorization p₀) % 4 = 1 := by omega
  refine ⟨p₀, hp₀_mem, hp₀_prime, hp₀_mod_four, hexp_mod_four, by omega, ?_⟩
  intro p hp_mem hp_ne
  rcases odd_prime_of_mem_primeFactors hN.1 hp_mem with ⟨hp_prime, hp_odd, _⟩
  have hgp0 : (g p).factorization 2 = 0 := hg_other p hp_mem hp_ne
  have hnot_two : ¬ (2 ∣ g p) := by
    intro h2
    rcases h2 with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      have hg0 := hg_ne p hp_mem
      omega
    have hfac2 : (2 * c).factorization 2 = 1 + c.factorization 2 := by
      rw [Nat.factorization_mul (by decide) hc0, Finsupp.add_apply,
        (by decide : Nat.Prime 2).factorization_self]
    rw [← hc, hgp0] at hfac2
    omega
  have hmod := geom_sum_mod_two hp_odd (N.factorization p + 1)
  rw [← hgp_eq p hp_mem] at hmod
  have hgp_mod : g p % 2 = 1 := by omega
  have heven : Even (N.factorization p) := by
    rw [Nat.even_iff]
    omega
  have hpos : 0 < N.factorization p := by
    have hne0 : N.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization])
    omega
  refine ⟨heven, ?_⟩
  rcases heven with ⟨k, hk⟩
  omega

/-! ## Factorization structure of `Φ₃(p) = cyclotomicThreeNat p` -/

theorem cyclotomicThreeNat_strictMono {a b : ℕ} (h : a < b) :
    cyclotomicThreeNat a < cyclotomicThreeNat b := by
  dsimp [cyclotomicThreeNat]
  nlinarith

theorem cyclotomicThreeNat_not_sq {n q : ℕ} (hn : 1 ≤ n) :
    cyclotomicThreeNat n ≠ q ^ 2 := by
  intro heq
  dsimp [cyclotomicThreeNat] at heq
  by_cases hqn : q ≤ n
  · have : q ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hqn 2
    omega
  · have hge : n + 1 ≤ q := by omega
    have : (n + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hge 2
    nlinarith

theorem cyclotomicThreeNat_three_val_of_mod_one {p : ℕ} (hp : p % 3 = 1) :
    (cyclotomicThreeNat p).factorization 3 = 1 ∧
      cyclotomicThreeNat p = 3 * (3 * (p / 3) ^ 2 + 3 * (p / 3) + 1) := by
  let k : ℕ := p / 3
  have hpk : p = 3 * k + 1 := by dsimp [k]; omega
  have hdecomp : cyclotomicThreeNat p = 3 * (3 * k ^ 2 + 3 * k + 1) := by
    dsimp [cyclotomicThreeNat]; rw [hpk]; ring
  refine ⟨?_, hdecomp⟩
  rw [hdecomp, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    (by decide : Nat.Prime 3).factorization_self]
  have hnd : ¬ (3 ∣ (3 * k ^ 2 + 3 * k + 1)) := by omega
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

theorem cyclotomicThreeNat_three_val_of_mod_two {p : ℕ} (hp : p % 3 = 2) :
    (cyclotomicThreeNat p).factorization 3 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  let k : ℕ := p / 3
  have hpk : p = 3 * k + 2 := by dsimp [k]; omega
  have hval : cyclotomicThreeNat p = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by
    dsimp [cyclotomicThreeNat]; rw [hpk]; ring
  omega

/-- Every prime factor of `Φ₃(p)` for `p % 3 = 2` satisfies `q % 3 = 1` (and in particular `7 ≤ q`). -/
theorem prime_dvd_cyclotomicThreeNat_of_mod_two {p q : ℕ} (hp_mod : p % 3 = 2)
    (hq : Nat.Prime q) (hdvd : q ∣ cyclotomicThreeNat p) :
    q % 3 = 1 ∧ 7 ≤ q := by
  have hmod := prime_dvd_cyclotomicThreeNat_mod_three hq hdvd
  have hne3 : q ≠ 3 := by
    intro h3
    subst h3
    have hv0 := cyclotomicThreeNat_three_val_of_mod_two hp_mod
    rcases hdvd with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      have hpos := cyclotomicThreeNat_pos p
      omega
    have hfac : (3 * c).factorization 3 = 1 + c.factorization 3 := by
      rw [Nat.factorization_mul (by decide) hc0, Finsupp.add_apply,
        (by decide : Nat.Prime 3).factorization_self]
    rw [← hc, hv0] at hfac
    omega
  have hq1 : q % 3 = 1 := by
    rcases hmod with rfl | h1
    · exact False.elim (hne3 rfl)
    · exact h1
  have hq_odd : Odd q := by
    by_contra hev
    have h2 : q = 2 := by
      rcases hq.eq_two_or_odd with rfl | ho
      · rfl
      · exact False.elim (hev (Nat.odd_iff.mpr ho))
    omega
  have hq_two_le := hq.two_le
  rcases hq_odd with ⟨k, rfl⟩
  exact ⟨hq1, by omega⟩

private lemma omega_eq_two_factors {m : ℕ} (hm0 : m ≠ 0)
    (hΩ : ArithmeticFunction.cardFactors m = 2) :
    ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ q₁ ≤ q₂ ∧ m = q₁ * q₂ := by
  rw [ArithmeticFunction.cardFactors_apply] at hΩ
  have hprod := Nat.prod_primeFactorsList hm0
  have hprime : ∀ x ∈ m.primeFactorsList, Nat.Prime x :=
    fun _ hx => Nat.prime_of_mem_primeFactorsList hx
  rcases hL : m.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp [hL] at hΩ
  · simp [hL] at hΩ
  · rw [hL] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have ha : Nat.Prime a := hprime a (by simp [hL])
    have hb : Nat.Prime b := hprime b (by simp [hL])
    by_cases hab : a ≤ b
    · exact ⟨a, b, ha, hb, hab, hprod.symm⟩
    · exact ⟨b, a, hb, ha, by omega, by rw [← hprod, mul_comm]⟩
  · simp [hL] at hΩ

private lemma omega_eq_three_factors {m : ℕ} (hm0 : m ≠ 0)
    (hΩ : ArithmeticFunction.cardFactors m = 3) :
    ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧ m = q₁ * q₂ * q₃ := by
  rw [ArithmeticFunction.cardFactors_apply] at hΩ
  have hprod := Nat.prod_primeFactorsList hm0
  have hprime : ∀ x ∈ m.primeFactorsList, Nat.Prime x :=
    fun _ hx => Nat.prime_of_mem_primeFactorsList hx
  rcases hL : m.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · simp [hL] at hΩ
  · simp [hL] at hΩ
  · simp [hL] at hΩ
  · rw [hL] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have ha : Nat.Prime a := hprime a (by simp [hL])
    have hb : Nat.Prime b := hprime b (by simp [hL])
    have hc : Nat.Prime c := hprime c (by simp [hL])
    exact ⟨a, b, c, ha, hb, hc, by rw [← hprod, mul_assoc]⟩
  · simp [hL] at hΩ

/-- Structure of `Φ₃(p)` for `p ∈ S₁` (`p % 3 = 2`, `Ω(Φ₃(p)) = 1`). -/
theorem sOne_factorization {p : ℕ} (hp_mod : p % 3 = 2)
    (hΩ : ArithmeticFunction.cardFactors (cyclotomicThreeNat p) = 1) :
    Nat.Prime (cyclotomicThreeNat p) ∧ (cyclotomicThreeNat p) % 3 = 1 ∧
      7 ≤ cyclotomicThreeNat p := by
  have hprime : Nat.Prime (cyclotomicThreeNat p) :=
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩ
  rcases prime_dvd_cyclotomicThreeNat_of_mod_two hp_mod hprime (dvd_refl _) with ⟨hm, h7⟩
  exact ⟨hprime, hm, h7⟩

/-- Structure of `Φ₃(p)` for `p ∈ S₂,₁` (`p % 3 = 1`, `Ω(Φ₃(p)) = 2`). -/
theorem sTwoOne_factorization {p : ℕ} (hp_ge : 5 ≤ p) (hp_mod : p % 3 = 1)
    (hΩ : ArithmeticFunction.cardFactors (cyclotomicThreeNat p) = 2) :
    let q := cyclotomicThreeNat p / 3
    Nat.Prime q ∧ cyclotomicThreeNat p = 3 * q ∧ q % 3 = 1 ∧ 7 ≤ q ∧
      q = 3 * (p / 3) ^ 2 + 3 * (p / 3) + 1 := by
  rcases cyclotomicThreeNat_three_val_of_mod_one hp_mod with ⟨_, hdecomp⟩
  let k : ℕ := p / 3
  have hk_ge : 2 ≤ k := by dsimp [k]; omega
  let q₀ : ℕ := 3 * k ^ 2 + 3 * k + 1
  have hq_eq : cyclotomicThreeNat p / 3 = q₀ := by
    rw [hdecomp]; exact Nat.mul_div_right q₀ (by decide)
  have hq0_ne : q₀ ≠ 0 := by dsimp [q₀]; omega
  have hΩ_q0 : ArithmeticFunction.cardFactors q₀ = 1 := by
    rw [hdecomp, ArithmeticFunction.cardFactors_mul (by decide) hq0_ne,
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3)] at hΩ
    omega
  have hq_prime : Nat.Prime q₀ := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩ_q0
  dsimp only
  rw [hq_eq]
  refine ⟨hq_prime, hdecomp, by dsimp [q₀]; omega, by dsimp [q₀]; nlinarith, rfl⟩

/-- Structure of `Φ₃(p)` for `p ∈ S₂,₂` (`p % 3 = 2`, `Ω(Φ₃(p)) = 2`): two **distinct** primes
`q₁ < q₂` with `q₁ ≡ q₂ ≡ 1 (mod 3)`. -/
theorem sTwoTwo_factorization {p : ℕ} (hp_ge : 5 ≤ p) (hp_mod : p % 3 = 2)
    (hΩ : ArithmeticFunction.cardFactors (cyclotomicThreeNat p) = 2) :
    ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ q₁ < q₂ ∧
      q₁ % 3 = 1 ∧ q₂ % 3 = 1 ∧ 7 ≤ q₁ ∧ 7 ≤ q₂ ∧
      cyclotomicThreeNat p = q₁ * q₂ := by
  have hm0 : cyclotomicThreeNat p ≠ 0 := Nat.ne_of_gt (cyclotomicThreeNat_pos p)
  rcases omega_eq_two_factors hm0 hΩ with ⟨q₁, q₂, hq₁, hq₂, hle, hprod⟩
  have hne : q₁ ≠ q₂ := by
    intro heq
    subst heq
    exact cyclotomicThreeNat_not_sq (by omega : 1 ≤ p) (by rw [hprod]; ring)
  rcases prime_dvd_cyclotomicThreeNat_of_mod_two hp_mod hq₁ ⟨q₂, hprod⟩ with ⟨hm₁, h7₁⟩
  rcases prime_dvd_cyclotomicThreeNat_of_mod_two hp_mod hq₂ ⟨q₁, by rw [hprod, mul_comm]⟩ with
    ⟨hm₂, h7₂⟩
  exact ⟨q₁, q₂, hq₁, hq₂, by omega, hm₁, hm₂, h7₁, h7₂, hprod⟩

/-- Uniqueness of the ordered prime pair `q₁ ≤ q₂` when `q₁ * q₂ = r₁ * r₂`. -/
theorem ordered_prime_pair_unique {q₁ q₂ r₁ r₂ : ℕ}
    (hq₁ : Nat.Prime q₁) (_hq₂ : Nat.Prime q₂) (hr₁ : Nat.Prime r₁) (hr₂ : Nat.Prime r₂)
    (hq : q₁ ≤ q₂) (hr : r₁ ≤ r₂) (heq : q₁ * q₂ = r₁ * r₂) :
    q₁ = r₁ ∧ q₂ = r₂ := by
  have hdvd : q₁ ∣ r₁ * r₂ := ⟨q₂, heq.symm⟩
  rcases hq₁.dvd_mul.mp hdvd with h1 | h2
  · have heq1 : q₁ = r₁ := ((hr₁.dvd_iff_eq hq₁.ne_one).mp h1).symm
    subst heq1
    have heq2 : q₂ = r₂ := Nat.eq_of_mul_eq_mul_left hq₁.pos heq
    exact ⟨rfl, heq2⟩
  · have heq12 : q₁ = r₂ := ((hr₂.dvd_iff_eq hq₁.ne_one).mp h2).symm
    subst heq12
    have heq21 : q₂ = r₁ := by
      apply Nat.eq_of_mul_eq_mul_left hq₁.pos
      rw [heq, mul_comm]
    subst heq21
    exact ⟨by omega, by omega⟩

/-- Structure of `Φ₃(p')` for `p' ∈ S₃,₁` (`p' % 3 = 1`, `Ω(Φ₃(p')) = 3`): `Φ₃(p') = 3 e d` with
primes `e ≤ d`, `e ≡ d ≡ 1 (mod 3)`, `7 ≤ e ≤ d`. -/
theorem sThreeOne_factorization {p' : ℕ} (hp_mod : p' % 3 = 1)
    (hΩ : ArithmeticFunction.cardFactors (cyclotomicThreeNat p') = 3) :
    ∃ e d : ℕ, Nat.Prime e ∧ Nat.Prime d ∧ e ≤ d ∧
      e % 3 = 1 ∧ d % 3 = 1 ∧ 7 ≤ e ∧ 7 ≤ d ∧
      cyclotomicThreeNat p' = 3 * e * d := by
  rcases cyclotomicThreeNat_three_val_of_mod_one hp_mod with ⟨_, hdecomp⟩
  let m : ℕ := 3 * (p' / 3) ^ 2 + 3 * (p' / 3) + 1
  have hm_ne : m ≠ 0 := by dsimp [m]; omega
  have heq_m : cyclotomicThreeNat p' = 3 * m := hdecomp
  have hΩ_m : ArithmeticFunction.cardFactors m = 2 := by
    rw [heq_m, ArithmeticFunction.cardFactors_mul (by decide) hm_ne,
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3)] at hΩ
    omega
  rcases omega_eq_two_factors hm_ne hΩ_m with ⟨e, d, he, hd, hed, hm_prod⟩
  have hprod : cyclotomicThreeNat p' = 3 * e * d := by
    rw [heq_m, hm_prod, mul_assoc]
  have hm_mod : m % 3 = 1 := by dsimp [m]; omega
  have he_ne3 : e ≠ 3 := by
    intro h3; subst h3
    have : m % 3 = 0 := by rw [hm_prod]; omega
    omega
  have hd_ne3 : d ≠ 3 := by
    intro h3; subst h3
    have : m % 3 = 0 := by rw [hm_prod]; omega
    omega
  have he_mod : e % 3 = 1 := by
    rcases prime_dvd_cyclotomicThreeNat_mod_three he ⟨3 * d, by rw [hprod]; ring⟩ with h3 | h1
    · exact False.elim (he_ne3 h3)
    · exact h1
  have hd_mod : d % 3 = 1 := by
    rcases prime_dvd_cyclotomicThreeNat_mod_three hd ⟨3 * e, by rw [hprod]; ring⟩ with h3 | h1
    · exact False.elim (hd_ne3 h3)
    · exact h1
  have he_odd : Odd e := by
    rcases he.eq_two_or_odd with rfl | ho
    · omega
    · exact Nat.odd_iff.mpr ho
  have hd_odd : Odd d := by
    rcases hd.eq_two_or_odd with rfl | ho
    · omega
    · exact Nat.odd_iff.mpr ho
  have he_two := he.two_le
  have hd_two := hd.two_le
  rcases he_odd with ⟨ke, rfl⟩
  rcases hd_odd with ⟨kd, rfl⟩
  exact ⟨2 * ke + 1, 2 * kd + 1, he, hd, hed, he_mod, hd_mod, by omega, by omega, hprod⟩

/-! ## Elementary divisibility and parity-range helpers for linking collisions -/

private lemma prime_dvd_diff_or_sum_of_dvd_cyclotomic {c x y : ℕ} (hc : Nat.Prime c)
    (hx : c ∣ cyclotomicThreeNat x) (hy : c ∣ cyclotomicThreeNat y) :
    (c : ℤ) ∣ ((x : ℤ) - (y : ℤ)) ∨ (c : ℤ) ∣ ((x : ℤ) + (y : ℤ) + 1) := by
  have hx_z : (c : ℤ) ∣ ((x : ℤ) ^ 2 + (x : ℤ) + 1) := by
    rcases hx with ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    have hcast : ((x ^ 2 + x + 1 : ℕ) : ℤ) = ((c * k : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat x : ℕ) : ℤ) = _
      exact_mod_cast hk
    push_cast at hcast
    exact hcast
  have hy_z : (c : ℤ) ∣ ((y : ℤ) ^ 2 + (y : ℤ) + 1) := by
    rcases hy with ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    have hcast : ((y ^ 2 + y + 1 : ℕ) : ℤ) = ((c * k : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat y : ℕ) : ℤ) = _
      exact_mod_cast hk
    push_cast at hcast
    exact hcast
  have hsub : (c : ℤ) ∣ (((x : ℤ) ^ 2 + (x : ℤ) + 1) - ((y : ℤ) ^ 2 + (y : ℤ) + 1)) :=
    dvd_sub hx_z hy_z
  have hfac : ((x : ℤ) ^ 2 + (x : ℤ) + 1) - ((y : ℤ) ^ 2 + (y : ℤ) + 1) =
      ((x : ℤ) - (y : ℤ)) * ((x : ℤ) + (y : ℤ) + 1) := by ring
  rw [hfac] at hsub
  exact (Nat.prime_iff_prime_int.mp hc).dvd_or_dvd hsub

private lemma even_mul_eq_zero_of_lt_two {c : ℕ} {z : ℤ}
    (_hc_pos : 0 < c) (hc_odd : Odd c) (hdvd : (c : ℤ) ∣ z) (hev : ∃ m : ℤ, z = 2 * m)
    (hlo : -2 * (c : ℤ) < z) (hhi : z < 2 * (c : ℤ)) :
    z = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have hk_range : k = -1 ∨ k = 0 ∨ k = 1 := by
    have h1 : -2 < k := by nlinarith
    have h2 : k < 2 := by nlinarith
    omega
  rcases hc_odd with ⟨kc, hkc⟩
  rcases hev with ⟨m, hm⟩
  rcases hk_range with rfl | rfl | rfl
  · rw [hkc] at hm; push_cast at hm; omega
  · ring
  · rw [hkc] at hm; push_cast at hm; omega

private lemma odd_mul_eq_self_of_lt_three {c : ℕ} {z : ℤ}
    (_hc_pos : 0 < c) (hc_odd : Odd c) (hdvd : (c : ℤ) ∣ z) (hodd : ∃ m : ℤ, z = 2 * m + 1)
    (hlo : 0 < z) (hhi : z < 3 * (c : ℤ)) :
    z = (c : ℤ) := by
  rcases hdvd with ⟨k, rfl⟩
  have hk_range : k = 1 ∨ k = 2 := by
    have h1 : 0 < k := by nlinarith
    have h2 : k < 3 := by nlinarith
    omega
  rcases hc_odd with ⟨kc, hkc⟩
  rcases hodd with ⟨m, hm⟩
  rcases hk_range with rfl | rfl
  · ring
  · rw [hkc] at hm; push_cast at hm; omega

private lemma odd_mul_eq_one_or_three_of_lt_four {c : ℕ} {z : ℤ}
    (_hc_pos : 0 < c) (hc_odd : Odd c) (hdvd : (c : ℤ) ∣ z) (hodd : ∃ m : ℤ, z = 2 * m + 1)
    (hlo : 0 < z) (hhi : z < 4 * (c : ℤ)) :
    z = (c : ℤ) ∨ z = 3 * (c : ℤ) := by
  rcases hdvd with ⟨k, rfl⟩
  have hk_range : k = 1 ∨ k = 2 ∨ k = 3 := by
    have h1 : 0 < k := by nlinarith
    have h2 : k < 4 := by nlinarith
    omega
  rcases hc_odd with ⟨kc, hkc⟩
  rcases hodd with ⟨m, hm⟩
  rcases hk_range with rfl | rfl | rfl
  · left; ring
  · rw [hkc] at hm; push_cast at hm; omega
  · right; ring

/-! ## Linking disjointness, semi-linking, and universal `(S₂,₂, S₃,₁)` collision theorems -/

/-- `A ∩ B = ∅`: no `a ≥ 3` with `Φ₃(a)` prime and `b` can satisfy `Φ₃(b) = 3 Φ₃(a)`. -/
theorem disjoint_direct_and_scaled {a b q : ℕ}
    (ha : 3 ≤ a) (hpa : Nat.Prime (cyclotomicThreeNat a))
    (hqa : q = cyclotomicThreeNat a) (hqb : cyclotomicThreeNat b = 3 * q) :
    False := by
  rw [hqa] at hqb
  exact no_cyclotomic_eq_three_mul_cyclotomic ha hpa hqb

/-- For `p ∈ S₂,₂` (`Φ₃(p) = q₁ * q₂` with `q₁ < q₂`), the larger factor `q₂` never lies in
`A = {Φ₃(a) | a ∈ S₁}`. -/
theorem sTwoTwo_max_not_direct {p q₁ q₂ a : ℕ}
    (hp_prime : Nat.Prime p) (hp_odd : Odd p) (ha_odd : Odd a)
    (hq₁_ge : 2 ≤ q₁) (hq₂_prime : Nat.Prime q₂) (hq_lt : q₁ < q₂)
    (hp_eq : cyclotomicThreeNat p = q₁ * q₂)
    (ha_eq : q₂ = cyclotomicThreeNat a) :
    False := by
  have hq₂_odd : Odd q₂ := by
    rw [ha_eq]; exact cyclotomicThreeNat_odd a
  have hp_lt : p < q₂ := by
    dsimp [cyclotomicThreeNat] at hp_eq
    nlinarith
  have ha_lt : a < q₂ := by
    dsimp [cyclotomicThreeNat] at ha_eq
    nlinarith
  have hdvd := prime_dvd_diff_or_sum_of_dvd_cyclotomic hq₂_prime
    ⟨q₁, by rw [hp_eq, mul_comm]⟩ ⟨1, by rw [ha_eq, mul_one]⟩
  rcases hdvd with hdiff | hsum
  · have h0 : (p : ℤ) - (a : ℤ) = 0 := by
      refine even_mul_eq_zero_of_lt_two hq₂_prime.pos hq₂_odd hdiff ?_ (by omega) (by omega)
      rcases hp_odd with ⟨kp, rfl⟩
      rcases ha_odd with ⟨ka, rfl⟩
      refine ⟨(kp : ℤ) - (ka : ℤ), ?_⟩
      push_cast; ring
    have hpa : p = a := by omega
    subst hpa
    dsimp [cyclotomicThreeNat] at hp_eq ha_eq
    nlinarith [hq₁_ge, hq₂_prime.pos]
  · have hsum_eq : (p : ℤ) + (a : ℤ) + 1 = (q₂ : ℤ) := by
      refine odd_mul_eq_self_of_lt_three hq₂_prime.pos hq₂_odd hsum ?_ (by omega) (by omega)
      rcases hp_odd with ⟨kp, rfl⟩
      rcases ha_odd with ⟨ka, rfl⟩
      refine ⟨(kp : ℤ) + (ka : ℤ) + 1, ?_⟩
      push_cast; ring
    have hpa_sq : p = a ^ 2 := by
      dsimp [cyclotomicThreeNat] at ha_eq
      omega
    subst hpa_sq
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · interval_cases a
      · exact hp_prime.ne_zero rfl
      · exact hp_prime.ne_one rfl
    · have : ¬ Nat.Prime (a ^ 2) := by
        intro hpr
        have hd : a ∣ a ^ 2 := ⟨a, by ring⟩
        rcases (hpr.dvd_iff_eq (by omega : a ≠ 1)).mp hd with heq
        nlinarith
      exact this hp_prime

/-- Distinct primes `p₁, p₂ ∈ S₂,₂` never share their larger prime factor `q₂`. -/
theorem sTwoTwo_max_inj {p₁ p₂ m₁ m₂ q : ℕ}
    (hp₁_mod : p₁ % 3 = 2) (hp₂_mod : p₂ % 3 = 2)
    (hp₁_odd : Odd p₁) (hp₂_odd : Odd p₂)
    (hq_prime : Nat.Prime q) (hq_mod : q % 3 = 1) (hq_odd : Odd q)
    (hm₁_lt : m₁ < q) (hm₂_lt : m₂ < q)
    (h₁ : cyclotomicThreeNat p₁ = m₁ * q) (h₂ : cyclotomicThreeNat p₂ = m₂ * q) :
    p₁ = p₂ := by
  have hp₁_lt : p₁ < q := by dsimp [cyclotomicThreeNat] at h₁; nlinarith
  have hp₂_lt : p₂ < q := by dsimp [cyclotomicThreeNat] at h₂; nlinarith
  rcases prime_dvd_diff_or_sum_of_dvd_cyclotomic hq_prime
    ⟨m₁, by rw [h₁, mul_comm]⟩ ⟨m₂, by rw [h₂, mul_comm]⟩ with hdiff | hsum
  · have h0 : (p₁ : ℤ) - (p₂ : ℤ) = 0 := by
      refine even_mul_eq_zero_of_lt_two hq_prime.pos hq_odd hdiff ?_ (by omega) (by omega)
      rcases hp₁_odd with ⟨k₁, rfl⟩
      rcases hp₂_odd with ⟨k₂, rfl⟩
      refine ⟨(k₁ : ℤ) - (k₂ : ℤ), ?_⟩
      push_cast; ring
    omega
  · have hsum_eq : (p₁ : ℤ) + (p₂ : ℤ) + 1 = (q : ℤ) := by
      refine odd_mul_eq_self_of_lt_three hq_prime.pos hq_odd hsum ?_ (by omega) (by omega)
      rcases hp₁_odd with ⟨k₁, rfl⟩
      rcases hp₂_odd with ⟨k₂, rfl⟩
      refine ⟨(k₁ : ℤ) + (k₂ : ℤ) + 1, ?_⟩
      push_cast; ring
    have hnat : p₁ + p₂ + 1 = q := by omega
    omega

/-- **Exceptional `S₂,₂` Collision Identity**: when `p ∈ S₂,₂` (`Φ₃(p) = q₁ * q₂` with `q₁ < q₂`)
has `q₂ ∈ B` (`Φ₃(a) = 3 q₂` for `a ∈ S₂,₁`), one has `p + a + 1 = q₂`, `q₁ + 2 a = q₂ + 2`,
and `3 * q₁ = Φ₃(a - 3)`. -/
theorem sTwoTwo_exceptional_identity {p a q₁ q₂ : ℕ}
    (hp_mod : p % 3 = 2) (ha_mod : a % 3 = 1) (ha_ge : 7 ≤ a)
    (hp_odd : Odd p) (ha_odd : Odd a)
    (hq₂_prime : Nat.Prime q₂) (hq₂_ge : 7 ≤ q₂) (hq₂_odd : Odd q₂)
    (hq_lt : q₁ < q₂)
    (hp_eq : cyclotomicThreeNat p = q₁ * q₂)
    (ha_eq : cyclotomicThreeNat a = 3 * q₂) :
    p + a + 1 = q₂ ∧ 3 * q₁ = cyclotomicThreeNat (a - 3) := by
  have hp_lt : p < q₂ := by dsimp [cyclotomicThreeNat] at hp_eq; nlinarith
  have ha_lt : a < q₂ := by dsimp [cyclotomicThreeNat] at ha_eq; nlinarith
  rcases prime_dvd_diff_or_sum_of_dvd_cyclotomic hq₂_prime
    ⟨q₁, by rw [hp_eq, mul_comm]⟩ ⟨3, by rw [ha_eq, mul_comm]⟩ with hdiff | hsum
  · have h0 : (p : ℤ) - (a : ℤ) = 0 := by
      refine even_mul_eq_zero_of_lt_two hq₂_prime.pos hq₂_odd hdiff ?_ (by omega) (by omega)
      rcases hp_odd with ⟨kp, rfl⟩
      rcases ha_odd with ⟨ka, rfl⟩
      refine ⟨(kp : ℤ) - (ka : ℤ), ?_⟩
      push_cast; ring
    omega
  · have hsum_eq : (p : ℤ) + (a : ℤ) + 1 = (q₂ : ℤ) := by
      refine odd_mul_eq_self_of_lt_three hq₂_prime.pos hq₂_odd hsum ?_ (by omega) (by omega)
      rcases hp_odd with ⟨kp, rfl⟩
      rcases ha_odd with ⟨ka, rfl⟩
      refine ⟨(kp : ℤ) + (ka : ℤ) + 1, ?_⟩
      push_cast; ring
    have hpa : p + a + 1 = q₂ := by omega
    refine ⟨hpa, ?_⟩
    have hpz : (p : ℤ) = (q₂ : ℤ) - (a : ℤ) - 1 := by omega
    have ha3 : ((a - 3 : ℕ) : ℤ) = (a : ℤ) - 3 := by omega
    have h1 : (p : ℤ) ^ 2 + (p : ℤ) + 1 = (q₁ : ℤ) * (q₂ : ℤ) := by
      have hc : ((p ^ 2 + p + 1 : ℕ) : ℤ) = ((q₁ * q₂ : ℕ) : ℤ) := by
        change ((cyclotomicThreeNat p : ℕ) : ℤ) = _
        exact_mod_cast hp_eq
      push_cast at hc; exact hc
    have h2 : (a : ℤ) ^ 2 + (a : ℤ) + 1 = 3 * (q₂ : ℤ) := by
      have hc : ((a ^ 2 + a + 1 : ℕ) : ℤ) = ((3 * q₂ : ℕ) : ℤ) := by
        change ((cyclotomicThreeNat a : ℕ) : ℤ) = _
        exact_mod_cast ha_eq
      push_cast at hc; exact hc
    have hq₁_rel : (q₂ : ℤ) * ((q₁ : ℤ) - ((q₂ : ℤ) - 2 * (a : ℤ) + 2)) = 0 := by
      rw [hpz] at h1
      linarith
    have hq₁_z : (q₁ : ℤ) = (q₂ : ℤ) - 2 * (a : ℤ) + 2 := by
      rcases mul_eq_zero.mp hq₁_rel with hq0 | hsub
      · omega
      · linarith
    have hz : ((3 * q₁ : ℕ) : ℤ) = ((cyclotomicThreeNat (a - 3) : ℕ) : ℤ) := by
      dsimp [cyclotomicThreeNat]
      rw [ha3, hq₁_z]
      linarith
    exact Int.ofNat.inj hz

/-- All disjointness properties of the exceptional linked prime `q₁ = q_min` when `p ∈ S₂,₂` has
`q₂ ∈ B` (`3 * q₁ = Φ₃(a - 3)` and `p + a + 1 = q₂` for an odd prime `a ≥ 7`, `a % 3 = 1`):
1. `q₁ ∉ A` (`q₁ ≠ Φ₃(b)` for `b ≥ 3` with `Φ₃(b)` prime),
2. `q₁ ∉ B` (`3 * q₁ ≠ Φ₃(b)` for odd `b`),
3. `q₁ ≠ q_max(p₂)` for any `p₂ ∈ S₂,₂`,
4. `q₁` uniquely determines `(a, p)` among exceptional `S₂,₂` primes,
5. `q₁ ≠ d` for any `p' ∈ S₃,₁` (`Φ₃(p') = 3 e d` with `e ≤ d`). -/
theorem sTwoTwo_exceptional_disjoint_direct {a b q₁ : ℕ}
    (hb_ge : 3 ≤ b) (hpb : Nat.Prime (cyclotomicThreeNat b))
    (h_exc : 3 * q₁ = cyclotomicThreeNat (a - 3))
    (hq₁_b : q₁ = cyclotomicThreeNat b) : False := by
  rw [hq₁_b] at h_exc
  exact no_cyclotomic_eq_three_mul_cyclotomic hb_ge hpb h_exc.symm

theorem sTwoTwo_exceptional_disjoint_scaled {a b q₁ : ℕ}
    (ha_ge : 7 ≤ a) (ha_odd : Odd a) (hb_odd : Odd b)
    (h_exc : 3 * q₁ = cyclotomicThreeNat (a - 3))
    (hq₁_b : cyclotomicThreeNat b = 3 * q₁) : False := by
  have heq : a - 3 = b := cyclotomicThreeNat_inj (by omega)
  rcases ha_odd with ⟨ka, hka⟩
  rcases hb_odd with ⟨kb, hkb⟩
  omega

theorem sTwoTwo_exceptional_ne_sTwoTwo_max {a p₂ m₂ q₁ : ℕ}
    (ha_ge : 7 ≤ a) (ha_mod : a % 3 = 1) (ha_odd : Odd a)
    (hp₂_mod : p₂ % 3 = 2) (hp₂_odd : Odd p₂)
    (hq₁_prime : Nat.Prime q₁) (hq₁_ge : 7 ≤ q₁) (hq₁_odd : Odd q₁)
    (hm₂_lt : m₂ < q₁)
    (h_exc : 3 * q₁ = cyclotomicThreeNat (a - 3))
    (hp₂_eq : cyclotomicThreeNat p₂ = m₂ * q₁) : False := by
  have ha3_lt : a - 3 < q₁ := by
    dsimp [cyclotomicThreeNat] at h_exc
    nlinarith
  have hp₂_lt : p₂ < q₁ := by
    dsimp [cyclotomicThreeNat] at hp₂_eq
    nlinarith
  rcases prime_dvd_diff_or_sum_of_dvd_cyclotomic hq₁_prime
    ⟨3, by rw [← h_exc, mul_comm]⟩ ⟨m₂, by rw [hp₂_eq, mul_comm]⟩ with hdiff | hsum
  · rcases hdiff with ⟨k, hk⟩
    have hk_range : k = 0 := by
      have h1 : -(q₁ : ℤ) < ((a - 3 : ℕ) : ℤ) - (p₂ : ℤ) := by omega
      have h2 : ((a - 3 : ℕ) : ℤ) - (p₂ : ℤ) < (q₁ : ℤ) := by omega
      rw [hk] at h1 h2
      have : -1 < k ∧ k < 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rw [hk_range, mul_zero] at hk
    have : a - 3 = p₂ := by omega
    omega
  · rcases hsum with ⟨k, hk⟩
    have hk1 : k = 1 := by
      have h1 : (0 : ℤ) < ((a - 3 : ℕ) : ℤ) + (p₂ : ℤ) + 1 := by omega
      have h2 : ((a - 3 : ℕ) : ℤ) + (p₂ : ℤ) + 1 < 2 * (q₁ : ℤ) := by omega
      rw [hk] at h1 h2
      have : 0 < k ∧ k < 2 := ⟨by nlinarith, by nlinarith⟩
      omega
    rw [hk1, mul_one] at hk
    rcases ha_odd with ⟨ka, hka⟩
    rcases hp₂_odd with ⟨kp₂, hkp₂⟩
    rcases hq₁_odd with ⟨kq₁, hkq₁⟩
    omega

theorem sTwoTwo_exceptional_inj {p₁ a₁ q₂_one p₂ a₂ q₂_two q₁ : ℕ}
    (ha₁_ge : 7 ≤ a₁) (ha₂_ge : 7 ≤ a₂)
    (hpa₁ : p₁ + a₁ + 1 = q₂_one) (hpa₂ : p₂ + a₂ + 1 = q₂_two)
    (ha₁_eq : cyclotomicThreeNat a₁ = 3 * q₂_one)
    (ha₂_eq : cyclotomicThreeNat a₂ = 3 * q₂_two)
    (hexc₁ : 3 * q₁ = cyclotomicThreeNat (a₁ - 3))
    (hexc₂ : 3 * q₁ = cyclotomicThreeNat (a₂ - 3)) :
    p₁ = p₂ := by
  have ha_sub : a₁ - 3 = a₂ - 3 := cyclotomicThreeNat_inj (by omega)
  have ha_eq' : a₁ = a₂ := by omega
  subst ha_eq'
  have hq₂_eq : q₂_one = q₂_two := by omega
  omega

theorem sTwoTwo_exceptional_ne_sThreeOne {a p' e q₁ : ℕ}
    (ha_ge : 7 ≤ a) (ha_mod : a % 3 = 1) (ha_odd : Odd a)
    (hp'_odd : Odd p')
    (he_ge : 7 ≤ e) (he_le : e ≤ q₁)
    (hq₁_prime : Nat.Prime q₁) (hq₁_ge : 7 ≤ q₁) (hq₁_mod : q₁ % 3 = 1) (hq₁_odd : Odd q₁)
    (h_exc : 3 * q₁ = cyclotomicThreeNat (a - 3))
    (hp'_eq : cyclotomicThreeNat p' = 3 * e * q₁) : False := by
  have ha3_lt : a - 3 < q₁ := by
    dsimp [cyclotomicThreeNat] at h_exc; nlinarith
  have hp'_lt : p' < 2 * q₁ := by
    dsimp [cyclotomicThreeNat] at hp'_eq; nlinarith
  rcases prime_dvd_diff_or_sum_of_dvd_cyclotomic hq₁_prime
    ⟨3 * e, by rw [hp'_eq]; ring⟩ ⟨3, by rw [← h_exc, mul_comm]⟩ with hdiff | hsum
  · rcases hdiff with ⟨k, hk⟩
    have hk_pos : k = 1 := by
      have h1 : -(q₁ : ℤ) < (p' : ℤ) - ((a - 3 : ℕ) : ℤ) := by omega
      have h2 : (p' : ℤ) - ((a - 3 : ℕ) : ℤ) < 2 * (q₁ : ℤ) := by omega
      rw [hk] at h1 h2
      have hkr : k = 0 ∨ k = 1 := by
        have : -1 < k ∧ k < 2 := ⟨by nlinarith, by nlinarith⟩
        omega
      rcases hkr with rfl | rfl
      · rcases ha_odd with ⟨ka, hka⟩
        rcases hp'_odd with ⟨kp', hkp'⟩
        omega
      · rfl
    rw [hk_pos, mul_one] at hk
    have h1 : (p' : ℤ) ^ 2 + (p' : ℤ) + 1 = 3 * (e : ℤ) * (q₁ : ℤ) := by
      have hc : ((p' ^ 2 + p' + 1 : ℕ) : ℤ) = ((3 * e * q₁ : ℕ) : ℤ) := by
        change ((cyclotomicThreeNat p' : ℕ) : ℤ) = _
        exact_mod_cast hp'_eq
      push_cast at hc; exact hc
    have h2 : 3 * (q₁ : ℤ) = ((a : ℤ) - 3) ^ 2 + ((a : ℤ) - 3) + 1 := by
      have hc : ((3 * q₁ : ℕ) : ℤ) = (((a - 3) ^ 2 + (a - 3) + 1 : ℕ) : ℤ) := by
        change _ = ((cyclotomicThreeNat (a - 3) : ℕ) : ℤ)
        exact_mod_cast h_exc
      have ha3 : ((a - 3 : ℕ) : ℤ) = (a : ℤ) - 3 := by omega
      push_cast at hc; rw [ha3] at hc; exact hc
    have hp'_z : (p' : ℤ) = (q₁ : ℤ) + (a : ℤ) - 3 := by omega
    have hrel : (q₁ : ℤ) * (3 * (e : ℤ) - ((q₁ : ℤ) + 2 * (a : ℤ) - 2)) = 0 := by
      rw [hp'_z] at h1
      linarith
    have h3e : 3 * (e : ℤ) = (q₁ : ℤ) + 2 * (a : ℤ) - 2 := by
      rcases mul_eq_zero.mp hrel with hq0 | hsub
      · omega
      · linarith
    omega
  · rcases hsum with ⟨k, hk⟩
    have hk2 : k = 2 := by
      have h1 : (0 : ℤ) < (p' : ℤ) + ((a - 3 : ℕ) : ℤ) + 1 := by omega
      have h2 : (p' : ℤ) + ((a - 3 : ℕ) : ℤ) + 1 < 3 * (q₁ : ℤ) := by omega
      rw [hk] at h1 h2
      have hkr : k = 1 ∨ k = 2 := by
        have : 0 < k ∧ k < 3 := ⟨by nlinarith, by nlinarith⟩
        omega
      rcases hkr with rfl | rfl
      · rcases ha_odd with ⟨ka, hka⟩
        rcases hp'_odd with ⟨kp', hkp'⟩
        rcases hq₁_odd with ⟨kq₁, hkq₁⟩
        omega
      · rfl
    rw [hk2] at hk
    have h1 : (p' : ℤ) ^ 2 + (p' : ℤ) + 1 = 3 * (e : ℤ) * (q₁ : ℤ) := by
      have hc : ((p' ^ 2 + p' + 1 : ℕ) : ℤ) = ((3 * e * q₁ : ℕ) : ℤ) := by
        change ((cyclotomicThreeNat p' : ℕ) : ℤ) = _
        exact_mod_cast hp'_eq
      push_cast at hc; exact hc
    have h2 : 3 * (q₁ : ℤ) = ((a : ℤ) - 3) ^ 2 + ((a : ℤ) - 3) + 1 := by
      have hc : ((3 * q₁ : ℕ) : ℤ) = (((a - 3) ^ 2 + (a - 3) + 1 : ℕ) : ℤ) := by
        change _ = ((cyclotomicThreeNat (a - 3) : ℕ) : ℤ)
        exact_mod_cast h_exc
      have ha3 : ((a - 3 : ℕ) : ℤ) = (a : ℤ) - 3 := by omega
      push_cast at hc; rw [ha3] at hc; exact hc
    have hp'_z : (p' : ℤ) = 2 * (q₁ : ℤ) - (a : ℤ) + 2 := by omega
    have hrel : (q₁ : ℤ) * (3 * (e : ℤ) - (4 * (q₁ : ℤ) - 4 * (a : ℤ) + 13)) = 0 := by
      rw [hp'_z] at h1
      linarith
    have h3e : 3 * (e : ℤ) = 4 * (q₁ : ℤ) - 4 * (a : ℤ) + 13 := by
      rcases mul_eq_zero.mp hrel with hq0 | hsub
      · omega
      · linarith
    omega

/-- `ℓ(S₃,₁) ∩ A = ∅`: for `p' ∈ S₃,₁` (`Φ₃(p') = 3 e d` with `e ≤ d`), `d` never equals `Φ₃(a)`
for an odd prime `a` with `a % 3 = 2` (Clayton–Hansen Lemma 4.4). -/
theorem sThreeOne_large_not_direct {p' e d a : ℕ}
    (hp'_prime : Nat.Prime p') (hp'_mod : p' % 3 = 1) (hp'_odd : Odd p')
    (ha_mod : a % 3 = 2) (ha_odd : Odd a)
    (hd_prime : Nat.Prime d) (hd_odd : Odd d) (he_le : e ≤ d)
    (hp'_eq : cyclotomicThreeNat p' = 3 * e * d)
    (ha_eq : d = cyclotomicThreeNat a) : False := by
  have hp'_lt : p' < 2 * d := by dsimp [cyclotomicThreeNat] at hp'_eq; nlinarith
  have ha_lt : a < d := by dsimp [cyclotomicThreeNat] at ha_eq; nlinarith
  rcases prime_dvd_diff_or_sum_of_dvd_cyclotomic hd_prime
    ⟨3 * e, by rw [hp'_eq]; ring⟩ ⟨1, by rw [ha_eq, mul_one]⟩ with hdiff | hsum
  · have h0 : (p' : ℤ) - (a : ℤ) = 0 := by
      refine even_mul_eq_zero_of_lt_two hd_prime.pos hd_odd hdiff ?_ (by omega) (by omega)
      rcases hp'_odd with ⟨kp', rfl⟩
      rcases ha_odd with ⟨ka, rfl⟩
      refine ⟨(kp' : ℤ) - (ka : ℤ), ?_⟩
      push_cast; ring
    omega
  · have hsum_eq : (p' : ℤ) + (a : ℤ) + 1 = (d : ℤ) := by
      refine odd_mul_eq_self_of_lt_three hd_prime.pos hd_odd hsum ?_ (by omega) (by omega)
      rcases hp'_odd with ⟨kp', rfl⟩
      rcases ha_odd with ⟨ka, rfl⟩
      refine ⟨(kp' : ℤ) + (ka : ℤ) + 1, ?_⟩
      push_cast; ring
    have hp'_sq : p' = a ^ 2 := by
      dsimp [cyclotomicThreeNat] at ha_eq
      omega
    subst hp'_sq
    have ha_ge2 : 2 ≤ a := by omega
    have hdvd : a ∣ a ^ 2 := ⟨a, by ring⟩
    rcases (hp'_prime.dvd_iff_eq (by omega : a ≠ 1)).mp hdvd with heq
    nlinarith

/-- `ℓ(S₃,₁) ∩ B = ∅`: for `p' ∈ S₃,₁` (`Φ₃(p') = 3 e d` with `e ≤ d`), `d` never satisfies
`Φ₃(a) = 3 d` for an odd prime `a` with `a % 3 = 1` (Clayton–Hansen Lemma 4.5). -/
theorem sThreeOne_large_not_scaled {p' e d a : ℕ}
    (hp'_mod : p' % 3 = 1) (hp'_odd : Odd p')
    (ha_mod : a % 3 = 1) (ha_odd : Odd a)
    (he_ge : 7 ≤ e) (he_le : e ≤ d)
    (hd_prime : Nat.Prime d) (hd_ge : 7 ≤ d) (hd_mod : d % 3 = 1) (hd_odd : Odd d)
    (hp'_eq : cyclotomicThreeNat p' = 3 * e * d)
    (ha_eq : cyclotomicThreeNat a = 3 * d) : False := by
  have hp'_lt : p' < 2 * d := by dsimp [cyclotomicThreeNat] at hp'_eq; nlinarith
  have ha_lt : a < d := by dsimp [cyclotomicThreeNat] at ha_eq; nlinarith
  rcases prime_dvd_diff_or_sum_of_dvd_cyclotomic hd_prime
    ⟨3 * e, by rw [hp'_eq]; ring⟩ ⟨3, by rw [ha_eq, mul_comm]⟩ with hdiff | hsum
  · have h0 : (p' : ℤ) - (a : ℤ) = 0 := by
      refine even_mul_eq_zero_of_lt_two hd_prime.pos hd_odd hdiff ?_ (by omega) (by omega)
      rcases hp'_odd with ⟨kp', rfl⟩
      rcases ha_odd with ⟨ka, rfl⟩
      refine ⟨(kp' : ℤ) - (ka : ℤ), ?_⟩
      push_cast; ring
    have hpa : p' = a := by omega
    subst hpa
    nlinarith
  · have hsum_eq : (p' : ℤ) + (a : ℤ) + 1 = (d : ℤ) := by
      refine odd_mul_eq_self_of_lt_three hd_prime.pos hd_odd hsum ?_ (by omega) (by omega)
      rcases hp'_odd with ⟨kp', rfl⟩
      rcases ha_odd with ⟨ka, rfl⟩
      refine ⟨(kp' : ℤ) + (ka : ℤ) + 1, ?_⟩
      push_cast; ring
    omega

/-- **Semi-linking of `S₃,₁`** (Clayton–Hansen Lemma 4.2): any two distinct primes `p₁, p₂ ∈ S₃,₁`
sharing the same larger prime factor `d` satisfy `p₁ + p₂ + 1 = 3 d` (so at most two primes in
`S₃,₁` can share `d`). -/
theorem sThreeOne_large_pair_sum {p₁ p₂ e₁ e₂ d : ℕ}
    (hp₁_mod : p₁ % 3 = 1) (hp₂_mod : p₂ % 3 = 1)
    (hp₁_odd : Odd p₁) (hp₂_odd : Odd p₂) (hne : p₁ ≠ p₂)
    (he₁_le : e₁ ≤ d) (he₂_le : e₂ ≤ d)
    (hd_prime : Nat.Prime d) (hd_mod : d % 3 = 1) (hd_odd : Odd d)
    (h₁ : cyclotomicThreeNat p₁ = 3 * e₁ * d)
    (h₂ : cyclotomicThreeNat p₂ = 3 * e₂ * d) :
    p₁ + p₂ + 1 = 3 * d := by
  have hp₁_lt : p₁ < 2 * d := by dsimp [cyclotomicThreeNat] at h₁; nlinarith
  have hp₂_lt : p₂ < 2 * d := by dsimp [cyclotomicThreeNat] at h₂; nlinarith
  rcases prime_dvd_diff_or_sum_of_dvd_cyclotomic hd_prime
    ⟨3 * e₁, by rw [h₁]; ring⟩ ⟨3 * e₂, by rw [h₂]; ring⟩ with hdiff | hsum
  · have h0 : (p₁ : ℤ) - (p₂ : ℤ) = 0 := by
      refine even_mul_eq_zero_of_lt_two hd_prime.pos hd_odd hdiff ?_ (by omega) (by omega)
      rcases hp₁_odd with ⟨k₁, rfl⟩
      rcases hp₂_odd with ⟨k₂, rfl⟩
      refine ⟨(k₁ : ℤ) - (k₂ : ℤ), ?_⟩
      push_cast; ring
    omega
  · have hcases : (p₁ : ℤ) + (p₂ : ℤ) + 1 = (d : ℤ) ∨
        (p₁ : ℤ) + (p₂ : ℤ) + 1 = 3 * (d : ℤ) := by
      refine odd_mul_eq_one_or_three_of_lt_four hd_prime.pos hd_odd hsum ?_ (by omega) (by omega)
      rcases hp₁_odd with ⟨k₁, rfl⟩
      rcases hp₂_odd with ⟨k₂, rfl⟩
      refine ⟨(k₁ : ℤ) + (k₂ : ℤ) + 1, ?_⟩
      push_cast; ring
    rcases hcases with hd1 | hd3
    · omega
    · omega

/-- **Universal `(S₂,₂, S₃,₁)` Collision Identity**: if `p ∈ S₂,₂` (`Φ₃(p) = q₁ c` with `q₁ < c`)
and `p' ∈ S₃,₁` (`Φ₃(p') = 3 q₂ c` with `q₂ ≤ c`) share their larger prime factor `c`, then
`p' + p + 1 = c` (uniquely determining `p'`), `q₁ + 2 ≤ p`, and
`Φ₃(p - q₁) = 3 * q₁ * q₂`. -/
theorem sTwoTwo_sThreeOne_collision_identity {p p' q₁ q₂ c : ℕ}
    (hp_ge : 5 ≤ p) (hp_mod : p % 3 = 2) (hp_odd : Odd p)
    (hp'_ge : 7 ≤ p') (hp'_mod : p' % 3 = 1) (hp'_odd : Odd p')
    (hq₁_lt : q₁ < c) (hq₂_le : q₂ ≤ c)
    (hc_prime : Nat.Prime c) (hc_odd : Odd c)
    (hp_eq : cyclotomicThreeNat p = q₁ * c)
    (hp'_eq : cyclotomicThreeNat p' = 3 * q₂ * c) :
    p' + p + 1 = c ∧ q₁ + 2 ≤ p ∧ cyclotomicThreeNat (p - q₁) = 3 * q₁ * q₂ := by
  have hp_lt : p < c := by dsimp [cyclotomicThreeNat] at hp_eq; nlinarith
  have hp'_lt : p' < 2 * c := by dsimp [cyclotomicThreeNat] at hp'_eq; nlinarith
  have hsum_nat : p' + p + 1 = c := by
    rcases prime_dvd_diff_or_sum_of_dvd_cyclotomic hc_prime
      ⟨3 * q₂, by rw [hp'_eq]; ring⟩ ⟨q₁, by rw [hp_eq, mul_comm]⟩ with hdiff | hsum
    · have h0 : (p' : ℤ) - (p : ℤ) = 0 := by
        refine even_mul_eq_zero_of_lt_two hc_prime.pos hc_odd hdiff ?_ (by omega) (by omega)
        rcases hp'_odd with ⟨kp', rfl⟩
        rcases hp_odd with ⟨kp, rfl⟩
        refine ⟨(kp' : ℤ) - (kp : ℤ), ?_⟩
        push_cast; ring
      omega
    · have h1 : (p' : ℤ) + (p : ℤ) + 1 = (c : ℤ) := by
        refine odd_mul_eq_self_of_lt_three hc_prime.pos hc_odd hsum ?_ (by omega) (by omega)
        rcases hp'_odd with ⟨kp', rfl⟩
        rcases hp_odd with ⟨kp, rfl⟩
        refine ⟨(kp' : ℤ) + (kp : ℤ) + 1, ?_⟩
        push_cast; ring
      omega
  have hq₁_le_p : q₁ + 2 ≤ p := by
    by_contra hnot
    have hge : p - 1 ≤ q₁ := by omega
    have hc_ge : p + 8 ≤ c := by omega
    have hmul_le : (p - 1) * (p + 8) ≤ q₁ * c := Nat.mul_le_mul hge hc_ge
    dsimp [cyclotomicThreeNat] at hp_eq
    have hp_sub : p = 5 + (p - 5) := by omega
    let u : ℕ := p - 5
    have h1 : p - 1 = 4 + u := by dsimp [u]; omega
    have h2 : p + 8 = 13 + u := by dsimp [u]; omega
    have h3 : p = 5 + u := by dsimp [u]; omega
    rw [h1, h2] at hmul_le
    rw [h3] at hp_eq
    nlinarith
  refine ⟨hsum_nat, hq₁_le_p, ?_⟩
  have h1 : (p : ℤ) ^ 2 + (p : ℤ) + 1 = (q₁ : ℤ) * (c : ℤ) := by
    have hc : ((p ^ 2 + p + 1 : ℕ) : ℤ) = ((q₁ * c : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat p : ℕ) : ℤ) = _
      exact_mod_cast hp_eq
    push_cast at hc; exact hc
  have h2 : (p' : ℤ) ^ 2 + (p' : ℤ) + 1 = 3 * (q₂ : ℤ) * (c : ℤ) := by
    have hc : ((p' ^ 2 + p' + 1 : ℕ) : ℤ) = ((3 * q₂ * c : ℕ) : ℤ) := by
      change ((cyclotomicThreeNat p' : ℕ) : ℤ) = _
      exact_mod_cast hp'_eq
    push_cast at hc; exact hc
  have hp'_z : (p' : ℤ) = (c : ℤ) - (p : ℤ) - 1 := by omega
  have hrel : (c : ℤ) * (3 * (q₂ : ℤ) - ((c : ℤ) - 2 * (p : ℤ) - 1 + (q₁ : ℤ))) = 0 := by
    rw [hp'_z] at h2
    linarith
  have h3q₂ : 3 * (q₂ : ℤ) = (c : ℤ) - 2 * (p : ℤ) - 1 + (q₁ : ℤ) := by
    rcases mul_eq_zero.mp hrel with hc0 | hsub
    · omega
    · linarith
  have hsub_z : ((p - q₁ : ℕ) : ℤ) = (p : ℤ) - (q₁ : ℤ) := by omega
  have hz : ((cyclotomicThreeNat (p - q₁) : ℕ) : ℤ) = ((3 * q₁ * q₂ : ℕ) : ℤ) := by
    dsimp [cyclotomicThreeNat]
    rw [hsub_z]
    have hmul : 3 * (q₁ : ℤ) * (q₂ : ℤ) = (q₁ : ℤ) * (3 * (q₂ : ℤ)) := by ring
    rw [hmul, h3q₂]
    nlinarith [h1]
  exact Int.ofNat.inj hz

/-- Predicate stating that `q` is a direct `S₁`-type prime (`q = Φ₃(a)` with `a ≥ 5` odd prime) or
a scaled `S₂,₁`-type prime (`q = 3 k² + 3 k + 1` with `k ≥ 1` even and `q` prime). -/
def IsDirectLinkForm (q : ℕ) : Prop :=
  ∃ a : ℕ, 5 ≤ a ∧ Odd a ∧ Nat.Prime a ∧ Nat.Prime (cyclotomicThreeNat a) ∧
    q = cyclotomicThreeNat a

def IsScaledLinkForm (q : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ Even k ∧ Nat.Prime (3 * k ^ 2 + 3 * k + 1) ∧
    q = 3 * k ^ 2 + 3 * k + 1

/-- **Exclusion of `Φ₃(x) = 3 q₁ q₂` on `(A ∪ B) × (A ∪ B)`**: whenever `q₁, q₂` each belong to
`IsDirectLinkForm` or `IsScaledLinkForm`, `Φ₃(x) ≠ 3 q₁ q₂`. -/
theorem no_three_mul_wOne_pair {x q₁ q₂ : ℕ}
    (hq₁ : IsDirectLinkForm q₁ ∨ IsScaledLinkForm q₁)
    (hq₂ : IsDirectLinkForm q₂ ∨ IsScaledLinkForm q₂) :
    cyclotomicThreeNat x ≠ 3 * q₁ * q₂ := by
  rcases hq₁ with ⟨a₁, ha₁_ge, ha₁_odd, _, hpa₁, rfl⟩ | ⟨k₁, hk₁_ge, hk₁_ev, hpk₁, rfl⟩ <;>
  rcases hq₂ with ⟨a₂, ha₂_ge, ha₂_odd, _, hpa₂, rfl⟩ | ⟨k₂, hk₂_ge, hk₂_ev, hpk₂, rfl⟩
  · exact no_three_mul_double_cyclotomic_ge_five ha₁_ge ha₂_ge hpa₁ hpa₂
  · exact no_three_mul_direct_scaled_cyclotomic (by omega) ha₁_odd (by omega) hk₂_ev hpa₁ hpk₂
  · intro heq
    have hcomm : 3 * (3 * k₁ ^ 2 + 3 * k₁ + 1) * cyclotomicThreeNat a₂ =
        3 * cyclotomicThreeNat a₂ * (3 * k₁ ^ 2 + 3 * k₁ + 1) := by ring
    rw [hcomm] at heq
    exact no_three_mul_direct_scaled_cyclotomic (by omega) ha₂_odd (by omega) hk₁_ev hpa₂ hpk₁ heq
  · exact no_three_mul_two_scaled_cyclotomic (by omega) (by omega) hpk₁ hpk₂

/-- **All-`W₁` `(B, B, A)` Classification for `S₃,₂`**: if `p` is an odd prime `≥ 5` with
`Ω(Φ₃(p)) = 3`, and `Φ₃(p) = q₁ q₂ q₃` where every `qᵢ` belongs to `IsDirectLinkForm` or
`IsScaledLinkForm`, then **at least two** (in fact, **exactly two**) of `(q₁, q₂, q₃)` belong to
`IsScaledLinkForm` and **exactly one** belongs to `IsDirectLinkForm`. -/
theorem sThreeTwo_all_wOne_classification {p : ℕ} (hp_odd : Odd p)
    (hΩ : ArithmeticFunction.cardFactors (cyclotomicThreeNat p) = 3)
    {A B : Finset ℕ}
    (hA_form : ∀ q ∈ A, IsDirectLinkForm q)
    (hB_form : ∀ q ∈ B, IsScaledLinkForm q)
    (hAB_disj : Disjoint A B)
    (hall : ∀ q : ℕ, Nat.Prime q → q ∣ cyclotomicThreeNat p → q ∈ A ∪ B) :
    ∑ q ∈ B, (cyclotomicThreeNat p).factorization q = 2 := by
  have hm0 : cyclotomicThreeNat p ≠ 0 := Nat.ne_of_gt (cyclotomicThreeNat_pos p)
  rcases omega_eq_three_factors hm0 hΩ with ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hprod⟩
  have hm₁ : q₁ ∈ A ∪ B := hall q₁ hq₁ ⟨q₂ * q₃, by rw [hprod, mul_assoc]⟩
  have hm₂ : q₂ ∈ A ∪ B := hall q₂ hq₂ ⟨q₁ * q₃, by rw [hprod]; ring⟩
  have hm₃ : q₃ ∈ A ∪ B := hall q₃ hq₃ ⟨q₁ * q₂, by rw [hprod]; ring⟩
  have hsum_val : ∀ (S : Finset ℕ),
      ∑ q ∈ S, (cyclotomicThreeNat p).factorization q =
        (if q₁ ∈ S then 1 else 0) + (if q₂ ∈ S then 1 else 0) + (if q₃ ∈ S then 1 else 0) := by
    intro S
    rw [hprod, Nat.factorization_mul (Nat.mul_ne_zero hq₁.ne_zero hq₂.ne_zero) hq₃.ne_zero,
      Nat.factorization_mul hq₁.ne_zero hq₂.ne_zero]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have hsingle : ∀ {r : ℕ} (hr : Nat.Prime r),
        ∑ q ∈ S, r.factorization q = if r ∈ S then 1 else 0 := by
      intro r hr
      by_cases hrs : r ∈ S
      · simp only [hrs, ↓reduceIte]
        rw [← Finset.add_sum_erase S _ hrs, hr.factorization_self]
        have h0 : ∑ x ∈ S.erase r, r.factorization x = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne : x ≠ r := (Finset.mem_erase.mp hx).1
          by_cases hx1 : x = 1
          · subst hx1; exact Nat.factorization_one_right r
          · apply Nat.factorization_eq_zero_of_not_dvd
            intro hdvd
            rcases (Nat.dvd_prime hr).mp hdvd with hx1' | hxr
            · exact hx1 hx1'
            · exact hne hxr
        omega
      · simp only [hrs, ↓reduceIte]
        refine Finset.sum_eq_zero fun x hx => ?_
        by_cases hxr : x = r
        · subst hxr; exact False.elim (hrs hx)
        · by_cases hxp : x = 1
          · subst hxp; exact Nat.factorization_one_right r
          · apply Nat.factorization_eq_zero_of_not_dvd
            intro hdvd
            rcases (Nat.dvd_prime hr).mp hdvd with hx1 | hxr'
            · exact hxp hx1
            · exact hxr hxr'
    rw [hsingle hq₁, hsingle hq₂, hsingle hq₃]
  have hnot_B : ∀ {q : ℕ}, q ∈ A → q ∉ B := fun hqA hqB =>
    Finset.disjoint_left.mp hAB_disj hqA hqB
  rcases Finset.mem_union.mp hm₁ with h1A | h1B <;>
  rcases Finset.mem_union.mp hm₂ with h2A | h2B <;>
  rcases Finset.mem_union.mp hm₃ with h3A | h3B
  · rcases hA_form q₁ h1A with ⟨a₁, ha₁5, _, ha₁p, hpa₁, hq₁e⟩
    rcases hA_form q₂ h2A with ⟨a₂, ha₂5, _, ha₂p, hpa₂, hq₂e⟩
    rcases hA_form q₃ h3A with ⟨a₃, ha₃5, _, ha₃p, hpa₃, hq₃e⟩
    rw [hq₁e, hq₂e, hq₃e] at hprod
    exact False.elim (no_triple_cyclotomic_odd_primes hp_odd ha₁p ha₂p ha₃p
      (by omega) (by omega) (by omega) hpa₁ hpa₂ hpa₃ hprod)
  · rcases hA_form q₁ h1A with ⟨a₁, ha₁5, _, _, hpa₁, hq₁e⟩
    rcases hA_form q₂ h2A with ⟨a₂, ha₂5, _, _, hpa₂, hq₂e⟩
    rcases hB_form q₃ h3B with ⟨k₃, hk₃2, _, hpk₃, hq₃e⟩
    rw [hq₁e, hq₂e, hq₃e] at hprod
    exact False.elim (no_two_direct_one_scaled_cyclotomic ha₁5 ha₂5 (by omega) hpa₁ hpa₂ hpk₃ hprod)
  · rcases hA_form q₁ h1A with ⟨a₁, ha₁5, _, _, hpa₁, hq₁e⟩
    rcases hB_form q₂ h2B with ⟨k₂, hk₂2, _, hpk₂, hq₂e⟩
    rcases hA_form q₃ h3A with ⟨a₃, ha₃5, _, _, hpa₃, hq₃e⟩
    have hprod' : cyclotomicThreeNat p =
        cyclotomicThreeNat a₁ * cyclotomicThreeNat a₃ * (3 * k₂ ^ 2 + 3 * k₂ + 1) := by
      rw [hq₁e, hq₂e, hq₃e] at hprod; linarith
    exact False.elim (no_two_direct_one_scaled_cyclotomic ha₁5 ha₃5 (by omega) hpa₁ hpa₃ hpk₂ hprod')
  · have hn1 : q₁ ∉ B := hnot_B h1A
    rw [hsum_val B]; simp only [hn1, h2B, h3B, ↓reduceIte]
  · rcases hB_form q₁ h1B with ⟨k₁, hk₁2, _, hpk₁, hq₁e⟩
    rcases hA_form q₂ h2A with ⟨a₂, ha₂5, _, _, hpa₂, hq₂e⟩
    rcases hA_form q₃ h3A with ⟨a₃, ha₃5, _, _, hpa₃, hq₃e⟩
    have hprod' : cyclotomicThreeNat p =
        cyclotomicThreeNat a₂ * cyclotomicThreeNat a₃ * (3 * k₁ ^ 2 + 3 * k₁ + 1) := by
      rw [hq₁e, hq₂e, hq₃e] at hprod; linarith
    exact False.elim (no_two_direct_one_scaled_cyclotomic ha₂5 ha₃5 (by omega) hpa₂ hpa₃ hpk₁ hprod')
  · have hn2 : q₂ ∉ B := hnot_B h2A
    rw [hsum_val B]; simp only [h1B, hn2, h3B, ↓reduceIte]
  · have hn3 : q₃ ∉ B := hnot_B h3A
    rw [hsum_val B]; simp only [h1B, h2B, hn3, ↓reduceIte]
  · rcases hB_form q₁ h1B with ⟨k₁, hk₁2, _, hpk₁, hq₁e⟩
    rcases hB_form q₂ h2B with ⟨k₂, hk₂2, _, hpk₂, hq₂e⟩
    rcases hB_form q₃ h3B with ⟨k₃, hk₃2, _, hpk₃, hq₃e⟩
    rw [hq₁e, hq₂e, hq₃e] at hprod
    exact False.elim (no_three_scaled_cyclotomic hk₁2 hk₂2 hk₃2 hpk₁ hpk₂ hpk₃ hprod)

end TruthMines.OddPerfectPrimeMultiplicity

