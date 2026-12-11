import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Clement's Congruence Equivalence, Hyperbolic Sieve Core, and Narrow Admissible `k`-Tuples

Establishes non-weakening arithmetic and combinatorial equivalences for the Twin Prime Conjecture
together with the sharp minimal-diameter laws `H(2) = 2`, `H(3) = 6`, `H(4) = 8`, `H(5) = 12`
and pure-kernel certifications of narrow admissible tuples at the Stadlmann (`k = 49`, diameter
`240`) and Polymath8b (`k = 50`, diameter `246`) bounded-gap thresholds:

1. **Euler–Sundaram Hyperbolic Composite-Grid Equivalence (`twinPrimeConjecture_iff_hyperbolicGrid`)**:
   every twin prime pair is either `(3, 5)` or `(6m - 1, 6m + 1)` with `m ≥ 1`, and `(6m - 1, 6m + 1)`
   is a twin prime pair if and only if `m` avoids the three quadratic hyperbolic progressions
   `6ab + a + b`, `6ab - a - b`, and `6ab + a - b` for all `a, b ≥ 1`.
2. **Clement's Congruence Theorem (`clement_twin_prime_iff`, 1949)**:
   for every `n ≥ 2`, `IsTwinPrime n ↔ n * (n + 2) ∣ 4 * ((n - 1).factorial + 1) + n`, yielding an
   exact single-divisibility reformulation of `TwinPrimeConjecture`.
3. **Hardy–Littlewood Admissible `k`-Tuples and Exact Minimal Diameters**:
   any finite shift set realized infinitely often by simultaneous primes is admissible; `(3, 5, 7)`
   is the unique prime `(p, p + 2, p + 4)` triplet; minimal admissible diameters satisfy
   `H(2) = 2`, `H(3) = 6`, `H(4) = 8`, and `H(5) = 12` (the Elliott–Halberstam Maynard–Tao limit);
   and explicit admissible `49`- and `50`-tuples achieve diameters `240` and `246`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.TwinPrimeSieveAndParityBarriers

/-! ## Section 1: Twin prime definitions and unbounded reformulation -/

/-- `p` is the lesser member of a twin prime pair `(p, p + 2)`. -/
def IsTwinPrime (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime

/-- The Twin Prime Conjecture: infinitely many primes `p` have `p + 2` prime. -/
def TwinPrimeConjecture : Prop :=
  {p : ℕ | IsTwinPrime p}.Infinite

/-- Equivalence between set infinitude and existence of arbitrarily large twin primes. -/
theorem twinPrimeConjecture_iff_forall_exists_ge :
    TwinPrimeConjecture ↔ ∀ N : ℕ, ∃ p ≥ N, IsTwinPrime p := by
  rw [TwinPrimeConjecture, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨p, hp, hgt⟩ := h N
    exact ⟨p, Nat.le_of_lt hgt, hp⟩
  · intro h N
    obtain ⟨p, hge, hp⟩ := h (N + 1)
    exact ⟨p, hp, by omega⟩

lemma isTwinPrime_three : IsTwinPrime 3 := by
  refine ⟨by decide, by decide⟩

lemma not_isTwinPrime_two : ¬ IsTwinPrime 2 := by
  rintro ⟨_, h4⟩
  exact absurd h4 (by decide)

lemma isTwinPrime_mod_six {p : ℕ} (hp : IsTwinPrime p) :
    p = 3 ∨ (1 ≤ (p + 1) / 6 ∧ p = 6 * ((p + 1) / 6) - 1) := by
  rcases hp with ⟨hp1, hp2⟩
  have hp_ge2 : 2 ≤ p := hp1.two_le
  by_cases h2 : p = 2
  · subst h2
    exact absurd hp2 (by decide)
  · by_cases h3 : p = 3
    · exact Or.inl h3
    · right
      have hodd : p % 2 = 1 := by
        rcases hp1.eq_two_or_odd with rfl | hodd
        · exact (h2 rfl).elim
        · exact hodd
      have hnot3 : p % 3 ≠ 0 := by
        intro hm0
        have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero hm0
        rcases (Nat.dvd_prime hp1).mp hd3 with h1 | heq
        · omega
        · exact h3 heq.symm
      have hnot1 : p % 3 ≠ 1 := by
        intro hm1
        have hd3 : 3 ∣ p + 2 := Nat.dvd_of_mod_eq_zero (by omega)
        rcases (Nat.dvd_prime hp2).mp hd3 with h1 | heq
        · omega
        · omega
      have hm5 : p % 6 = 5 := by omega
      exact ⟨by omega, by omega⟩

/-! ## Section 2: Euler–Sundaram hyperbolic composite-grid equivalence -/

/-- `m` lies in the three-branch quadratic hyperbolic grid encoding composite factors of
`(6m - 1)` or `(6m + 1)`. -/
def InTwinCompositeGrid (m : ℕ) : Prop :=
  ∃ a ≥ 1, ∃ b ≥ 1,
    m = 6 * a * b + a + b ∨
    m = 6 * a * b - a - b ∨
    m = 6 * a * b + a - b

private lemma factor_mod_six_form {u : ℕ} (hu : 2 ≤ u) (h2 : u % 2 = 1) (h3 : u % 3 ≠ 0) :
    (∃ a ≥ 1, u = 6 * a - 1) ∨ (∃ a ≥ 1, u = 6 * a + 1) := by
  have hmod : u % 6 = 1 ∨ u % 6 = 5 := by omega
  rcases hmod with h1 | h5
  · exact Or.inr ⟨u / 6, by omega, by omega⟩
  · exact Or.inl ⟨u / 6 + 1, by omega, by omega⟩

/-- **Euler–Sundaram Hyperbolic Sieve Characterization**:
for every `m ≥ 1`, `(6m - 1, 6m + 1)` is a twin prime pair if and only if `m` avoids all three
branches of `InTwinCompositeGrid`. -/
private lemma mul_six_sub_sub_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    6 * (6 * a * b - a - b) + 1 = (6 * a - 1) * (6 * b - 1) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : 6 * (a' + 1) * (b' + 1) - (a' + 1) - (b' + 1) =
      6 * a' * b' + 5 * a' + 5 * b' + 4 := by
    have : 6 * (a' + 1) * (b' + 1) = 6 * a' * b' + 6 * a' + 6 * b' + 6 := by ring
    omega
  have h2 : 6 * (a' + 1) - 1 = 6 * a' + 5 := by omega
  have h3 : 6 * (b' + 1) - 1 = 6 * b' + 5 := by omega
  rw [h1, h2, h3]
  ring

private lemma mul_six_add_sub_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    6 * (6 * a * b + a - b) - 1 = (6 * a - 1) * (6 * b + 1) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : 6 * (a' + 1) * (b' + 1) + (a' + 1) - (b' + 1) =
      6 * a' * b' + 7 * a' + 5 * b' + 6 := by
    have : 6 * (a' + 1) * (b' + 1) = 6 * a' * b' + 6 * a' + 6 * b' + 6 := by ring
    omega
  have h2 : 6 * (6 * a' * b' + 7 * a' + 5 * b' + 6) - 1 =
      36 * a' * b' + 42 * a' + 30 * b' + 35 := by
    have : 6 * (6 * a' * b' + 7 * a' + 5 * b' + 6) =
        36 * a' * b' + 42 * a' + 30 * b' + 36 := by ring
    omega
  have h3 : 6 * (a' + 1) - 1 = 6 * a' + 5 := by omega
  rw [h1, h2, h3]
  ring

/-- **Euler–Sundaram Hyperbolic Sieve Characterization**:
for every `m ≥ 1`, `(6m - 1, 6m + 1)` is a twin prime pair if and only if `m` avoids all three
branches of `InTwinCompositeGrid`. -/
theorem isTwinPrime_six_mul_sub_one_iff {m : ℕ} (hm : 1 ≤ m) :
    IsTwinPrime (6 * m - 1) ↔ ¬ InTwinCompositeGrid m := by
  have hadd2 : 6 * m - 1 + 2 = 6 * m + 1 := by omega
  constructor
  · rintro ⟨hp_minus, hp_plus⟩ ⟨a, ha, b, hb, hbranch⟩
    rw [hadd2] at hp_plus
    rcases hbranch with rfl | rfl | rfl
    · have hfac : 6 * (6 * a * b + a + b) + 1 = (6 * a + 1) * (6 * b + 1) := by ring
      rw [hfac] at hp_plus
      exact Nat.not_prime_mul (by omega) (by omega) hp_plus
    · rw [mul_six_sub_sub_eq ha hb] at hp_plus
      exact Nat.not_prime_mul (by omega) (by omega) hp_plus
    · rw [mul_six_add_sub_eq ha hb] at hp_minus
      exact Nat.not_prime_mul (by omega) (by omega) hp_minus
  · intro hnot
    rw [IsTwinPrime, hadd2]
    constructor
    · by_contra hnp
      obtain ⟨u, hu_def⟩ : ∃ u, u = (6 * m - 1).minFac := ⟨_, rfl⟩
      have hu_prime : u.Prime := hu_def ▸ Nat.minFac_prime (by omega)
      have hu2 : 2 ≤ u := hu_prime.two_le
      have hu_dvd : u ∣ 6 * m - 1 := hu_def ▸ Nat.minFac_dvd (6 * m - 1)
      obtain ⟨v, hv_eq⟩ := hu_dvd
      have hv2 : 2 ≤ v := by
        by_contra hlt
        rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
        · omega
        · rw [mul_one] at hv_eq
          exact hnp (hv_eq ▸ hu_prime)
      have hu_odd : u % 2 = 1 := by
        by_contra hev
        have : (u * v) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (by omega)) v)
        rw [← hv_eq] at this
        omega
      have hv_odd : v % 2 = 1 := by
        by_contra hev
        have : (u * v) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) u)
        rw [← hv_eq] at this
        omega
      have hu_3 : u % 3 ≠ 0 := by
        intro h0
        have : (u * v) % 3 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) v)
        rw [← hv_eq] at this
        omega
      have hv_3 : v % 3 ≠ 0 := by
        intro h0
        have : (u * v) % 3 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) u)
        rw [← hv_eq] at this
        omega
      rcases factor_mod_six_form hu2 hu_odd hu_3 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
        rcases factor_mod_six_form hv2 hv_odd hv_3 with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · rw [← mul_six_sub_sub_eq ha hb] at hv_eq
        omega
      · rw [← mul_six_add_sub_eq ha hb] at hv_eq
        exact hnot ⟨a, ha, b, hb, Or.inr (Or.inr (by omega))⟩
      · rw [mul_comm (6 * a + 1) (6 * b - 1), ← mul_six_add_sub_eq hb ha] at hv_eq
        exact hnot ⟨b, hb, a, ha, Or.inr (Or.inr (by omega))⟩
      · rw [show (6 * a + 1) * (6 * b + 1) = 6 * (6 * a * b + a + b) + 1 by ring] at hv_eq
        omega
    · by_contra hnp
      obtain ⟨u, hu_def⟩ : ∃ u, u = (6 * m + 1).minFac := ⟨_, rfl⟩
      have hu_prime : u.Prime := hu_def ▸ Nat.minFac_prime (by omega)
      have hu2 : 2 ≤ u := hu_prime.two_le
      have hu_dvd : u ∣ 6 * m + 1 := hu_def ▸ Nat.minFac_dvd (6 * m + 1)
      obtain ⟨v, hv_eq⟩ := hu_dvd
      have hv2 : 2 ≤ v := by
        by_contra hlt
        rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
        · omega
        · rw [mul_one] at hv_eq
          exact hnp (hv_eq ▸ hu_prime)
      have hu_odd : u % 2 = 1 := by
        by_contra hev
        have : (u * v) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (by omega)) v)
        rw [← hv_eq] at this
        omega
      have hv_odd : v % 2 = 1 := by
        by_contra hev
        have : (u * v) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) u)
        rw [← hv_eq] at this
        omega
      have hu_3 : u % 3 ≠ 0 := by
        intro h0
        have : (u * v) % 3 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) v)
        rw [← hv_eq] at this
        omega
      have hv_3 : v % 3 ≠ 0 := by
        intro h0
        have : (u * v) % 3 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) u)
        rw [← hv_eq] at this
        omega
      rcases factor_mod_six_form hu2 hu_odd hu_3 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
        rcases factor_mod_six_form hv2 hv_odd hv_3 with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · rw [← mul_six_sub_sub_eq ha hb] at hv_eq
        exact hnot ⟨a, ha, b, hb, Or.inr (Or.inl (by omega))⟩
      · rw [← mul_six_add_sub_eq ha hb] at hv_eq
        omega
      · rw [mul_comm (6 * a + 1) (6 * b - 1), ← mul_six_add_sub_eq hb ha] at hv_eq
        omega
      · rw [show (6 * a + 1) * (6 * b + 1) = 6 * (6 * a * b + a + b) + 1 by ring] at hv_eq
        exact hnot ⟨a, ha, b, hb, Or.inl (by omega)⟩

/-- Complete classification of twin primes via the hyperbolic composite grid. -/
theorem isTwinPrime_iff_eq_three_or_hyperbolicGrid (p : ℕ) :
    IsTwinPrime p ↔ p = 3 ∨ ∃ m ≥ 1, p = 6 * m - 1 ∧ ¬ InTwinCompositeGrid m := by
  constructor
  · intro hp
    rcases isTwinPrime_mod_six hp with rfl | ⟨hm, heq⟩
    · exact Or.inl rfl
    · right
      refine ⟨(p + 1) / 6, hm, heq, ?_⟩
      exact (isTwinPrime_six_mul_sub_one_iff hm).mp (heq ▸ hp)
  · rintro (rfl | ⟨m, hm, rfl, hnot⟩)
    · exact isTwinPrime_three
    · exact (isTwinPrime_six_mul_sub_one_iff hm).mpr hnot

/-- **Exact Hyperbolic-Grid Equivalence for the Twin Prime Conjecture**. -/
theorem twinPrimeConjecture_iff_hyperbolicGrid :
    TwinPrimeConjecture ↔ {m : ℕ | 1 ≤ m ∧ ¬ InTwinCompositeGrid m}.Infinite := by
  rw [twinPrimeConjecture_iff_forall_exists_ge, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨p, hge, hp⟩ := h (6 * (N + 1) + 4)
    rcases (isTwinPrime_iff_eq_three_or_hyperbolicGrid p).mp hp with rfl | ⟨m, hm, rfl, hnot⟩
    · omega
    · exact ⟨m, ⟨hm, hnot⟩, by omega⟩
  · intro h N
    obtain ⟨m, ⟨hm, hnot⟩, hgt⟩ := h (N + 1)
    exact ⟨6 * m - 1, by omega, (isTwinPrime_six_mul_sub_one_iff hm).mpr hnot⟩

/-! ## Section 3: Clement's Congruence Theorem (1949) -/

/-- Primality equivalence via Wilson's divisibility `m ∣ (m - 1)! + 1` for `m ≥ 2`. -/
lemma prime_iff_dvd_factorial_add_one {m : ℕ} (hm : 2 ≤ m) :
    m.Prime ↔ m ∣ (m - 1).factorial + 1 := by
  rw [Nat.prime_iff_fac_equiv_neg_one (by omega), ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    exact eq_neg_of_add_eq_zero_left h

private lemma two_mul_dvd_factorial_sub_one {k : ℕ} (hk : 3 ≤ k) :
    (2 * k) ∣ (2 * k - 1).factorial := by
  have h2_dvd : 2 ∣ (k - 1).factorial := by
    simpa using Nat.factorial_dvd_factorial (by omega : 2 ≤ k - 1)
  have hfac_k : k.factorial = k * (k - 1).factorial := by
    rcases k with _ | k'
    · omega
    · simp [Nat.factorial_succ]
  have h2k_dvd_kfac : (2 * k) ∣ k.factorial := by
    rw [hfac_k, mul_comm 2 k]
    exact Nat.mul_dvd_mul_left k h2_dvd
  exact dvd_trans h2k_dvd_kfac (Nat.factorial_dvd_factorial (by omega : k ≤ 2 * k - 1))

private lemma clement_polynomial_identity {n : ℕ} (hn : 2 ≤ n) :
    4 * ((n - 1).factorial + 1) + n + 2 * (n + 2) * (n - 1) * (n - 1).factorial =
      2 * ((n + 1).factorial + 1) + (n + 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  have hf1 : (d + 2 - 1) = d + 1 := by omega
  have hf2 : (d + 2 + 1).factorial = (d + 3) * (d + 2) * (d + 1).factorial := by
    change (d + 3).factorial = _
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hf1, hf2]
  ring

/-- **Clement's Twin Prime Theorem (1949)**:
for every `n ≥ 2`, `(n, n + 2)` is a twin prime pair if and only if
`n * (n + 2) ∣ 4 * ((n - 1).factorial + 1) + n`. -/
theorem clement_twin_prime_iff {n : ℕ} (hn : 2 ≤ n) :
    IsTwinPrime n ↔ n * (n + 2) ∣ 4 * ((n - 1).factorial + 1) + n := by
  constructor
  · rintro ⟨hp, hp2⟩
    have hn_ne2 : n ≠ 2 := by
      rintro rfl
      exact absurd hp2 (by decide)
    have hn_odd : n % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact (hn_ne2 rfl).elim
      · exact hodd
    have hcop_n_2 : Nat.Coprime n 2 :=
      Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hn_odd)
    have hcop : Nat.Coprime n (n + 2) := by
      simpa using hcop_n_2
    have hdvd_n : n ∣ 4 * ((n - 1).factorial + 1) + n := by
      have hw1 : n ∣ (n - 1).factorial + 1 := (prime_iff_dvd_factorial_add_one hn).mp hp
      exact dvd_add (dvd_mul_of_dvd_right hw1 4) (dvd_refl n)
    have hdvd_n2 : (n + 2) ∣ 4 * ((n - 1).factorial + 1) + n := by
      have hw2 : (n + 2) ∣ (n + 1).factorial + 1 := by
        have := (prime_iff_dvd_factorial_add_one (by omega : 2 ≤ n + 2)).mp hp2
        simpa using this
      have hrhs : (n + 2) ∣ 2 * ((n + 1).factorial + 1) + (n + 2) :=
        dvd_add (dvd_mul_of_dvd_right hw2 2) (dvd_refl (n + 2))
      rw [← clement_polynomial_identity hn] at hrhs
      have hterm : (n + 2) ∣ 2 * (n + 2) * (n - 1) * (n - 1).factorial := by
        refine ⟨2 * (n - 1) * (n - 1).factorial, ?_⟩
        ring
      exact (Nat.dvd_add_left hterm).mp hrhs
    exact hcop.mul_dvd_of_dvd_of_dvd hdvd_n hdvd_n2
  · intro hdvd
    have hdvd_n : n ∣ 4 * ((n - 1).factorial + 1) + n :=
      dvd_trans (dvd_mul_right n (n + 2)) hdvd
    have hdvd_n2 : (n + 2) ∣ 4 * ((n - 1).factorial + 1) + n :=
      dvd_trans (dvd_mul_left (n + 2) n) hdvd
    have hn_odd : n % 2 = 1 := by
      by_contra hev
      have h2_dvd : 2 ∣ n := by omega
      obtain ⟨k, rfl⟩ := h2_dvd
      rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
      · norm_num at hdvd
      · norm_num at hdvd
      · have hfac_dvd : (2 * k) ∣ (2 * k - 1).factorial := two_mul_dvd_factorial_sub_one hk3
        have h4_n : (2 * k) ∣ 4 * (2 * k - 1).factorial + (2 * k) :=
          dvd_add (dvd_mul_of_dvd_right hfac_dvd 4) (dvd_refl _)
        have hsum :
            4 * ((2 * k - 1).factorial + 1) + 2 * k =
              (4 * (2 * k - 1).factorial + 2 * k) + 4 := by ring
        rw [hsum] at hdvd_n
        have hdvd4 : (2 * k) ∣ 4 := (Nat.dvd_add_right h4_n).mp hdvd_n
        have hle4 : 2 * k ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
        omega
    have hcop_n_4 : Nat.Coprime n 4 :=
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hn_odd)).pow_right 2
    have hcop_n2_2 : Nat.Coprime (n + 2) 2 :=
      Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have hp : n.Prime := by
      have h4fac : n ∣ 4 * ((n - 1).factorial + 1) :=
        (Nat.dvd_add_left (dvd_refl n)).mp hdvd_n
      have hfac : n ∣ (n - 1).factorial + 1 :=
        hcop_n_4.dvd_of_dvd_mul_left h4fac
      exact (prime_iff_dvd_factorial_add_one hn).mpr hfac
    have hp2 : (n + 2).Prime := by
      have hterm : (n + 2) ∣ 2 * (n + 2) * (n - 1) * (n - 1).factorial :=
        ⟨2 * (n - 1) * (n - 1).factorial, by ring⟩
      have hlhs :
          (n + 2) ∣
            4 * ((n - 1).factorial + 1) + n + 2 * (n + 2) * (n - 1) * (n - 1).factorial :=
        dvd_add hdvd_n2 hterm
      rw [clement_polynomial_identity hn] at hlhs
      have h2fac : (n + 2) ∣ 2 * ((n + 1).factorial + 1) :=
        (Nat.dvd_add_left (dvd_refl (n + 2))).mp hlhs
      have hfac : (n + 2) ∣ (n + 1).factorial + 1 :=
        hcop_n2_2.dvd_of_dvd_mul_left h2fac
      exact (prime_iff_dvd_factorial_add_one (by omega : 2 ≤ n + 2)).mpr (by simpa using hfac)
    exact ⟨hp, hp2⟩

/-- **Exact Clement Single-Divisibility Equivalence for the Twin Prime Conjecture**. -/
theorem twinPrimeConjecture_iff_clement_divisibility :
    TwinPrimeConjecture ↔
      ∀ N : ℕ, ∃ n ≥ max N 2, n * (n + 2) ∣ 4 * ((n - 1).factorial + 1) + n := by
  rw [twinPrimeConjecture_iff_forall_exists_ge]
  constructor
  · intro h N
    obtain ⟨n, hge, htp⟩ := h (max N 2)
    exact ⟨n, hge, (clement_twin_prime_iff (le_trans (le_max_right N 2) hge)).mp htp⟩
  · intro h N
    obtain ⟨n, hge, hdvd⟩ := h N
    exact ⟨n, le_trans (le_max_left N 2) hge,
      (clement_twin_prime_iff (le_trans (le_max_right N 2) hge)).mpr hdvd⟩

/-! ## Section 4: Hardy–Littlewood admissible `k`-tuples and sharp minimal diameters -/

/-- A finite shift set `H ⊆ ℕ` is **admissible** if for every prime `p`, `H` omits at least one
residue class modulo `p`. -/
def IsAdmissibleTuple (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (H.image (· % p)).card < p

/-- Diameter `max H - min H` of a nonempty finite shift set `H`. -/
def tupleDiameter (H : Finset ℕ) (hne : H.Nonempty) : ℕ :=
  H.max' hne - H.min' hne

/-- Any finite tuple `H` admitting infinitely many simultaneous prime translates `n + h` (`h ∈ H`)
is necessarily admissible. -/
theorem isAdmissibleTuple_of_infinite_prime_translates {H : Finset ℕ}
    (hinf : {n : ℕ | ∀ h ∈ H, (n + h).Prime}.Infinite) :
    IsAdmissibleTuple H := by
  intro p hp
  have hsub : H.image (· % p) ⊆ Finset.range p := by
    intro r hr
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt h hp.pos)
  have hle : (H.image (· % p)).card ≤ p := by
    simpa using Finset.card_le_card hsub
  by_contra hnot_lt
  have heq_card : (H.image (· % p)).card = p := by omega
  have heq_set : H.image (· % p) = Finset.range p :=
    Finset.eq_of_subset_of_card_le hsub (by simp [heq_card])
  rw [Set.infinite_iff_exists_gt] at hinf
  obtain ⟨n, hn_primes, hn_gt⟩ := hinf p
  have hn_gt' : p < n := hn_gt
  let r_need : ℕ := (p - n % p) % p
  have hr_mem : r_need ∈ H.image (· % p) := by
    rw [heq_set, Finset.mem_range]
    exact Nat.mod_lt _ hp.pos
  obtain ⟨h, hhH, hh_mod⟩ := Finset.mem_image.mp hr_mem
  have hdvd : p ∣ n + h := by
    apply Nat.dvd_of_mod_eq_zero
    have hn_mod : n % p < p := Nat.mod_lt n hp.pos
    rw [Nat.add_mod, hh_mod]
    dsimp [r_need]
    by_cases h0 : n % p = 0
    · simp [h0]
    · have hlt : p - n % p < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : n % p + (p - n % p) = p := by omega
      rw [this, Nat.mod_self]
  have hprime := hn_primes h hhH
  rcases (Nat.dvd_prime hprime).mp hdvd with h1 | hpeq
  · exact hp.ne_one h1
  · omega

/-- `(3, 5, 7)` is the unique prime triplet of the form `(p, p + 2, p + 4)`. -/
theorem prime_triplet_eq_three {p : ℕ} (hp0 : p.Prime) (hp2 : (p + 2).Prime)
    (hp4 : (p + 4).Prime) : p = 3 := by
  have hp_ge2 : 2 ≤ p := hp0.two_le
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · rcases (Nat.dvd_prime hp0).mp (Nat.dvd_of_mod_eq_zero h0) with hbad | heq
    · omega
    · exact heq.symm
  · rcases (Nat.dvd_prime hp2).mp (Nat.dvd_of_mod_eq_zero (by omega : (p + 2) % 3 = 0)) with
      hbad | heq <;> omega
  · rcases (Nat.dvd_prime hp4).mp (Nat.dvd_of_mod_eq_zero (by omega : (p + 4) % 3 = 0)) with
      hbad | heq <;> omega

/-- Pigeonhole reduction: checking admissibility of `H` reduces to primes `p ≤ H.card`. -/
theorem isAdmissibleTuple_iff_primes_le_card (H : Finset ℕ) :
    IsAdmissibleTuple H ↔ ∀ p ≤ H.card, p.Prime → (H.image (· % p)).card < p := by
  constructor
  · intro hadm p _ hp
    exact hadm p hp
  · intro hsmall p hp
    by_cases hle : p ≤ H.card
    · exact hsmall p hle hp
    · exact lt_of_le_of_lt Finset.card_image_le (by omega)

/-- Omitted-residue witness criterion: if some residue `r < p` is never hit by `h % p` for `h ∈ H`,
then `(H.image (· % p)).card < p`. -/
lemma card_image_mod_lt_of_omitted_residue {H : Finset ℕ} {p r : ℕ} (hp : 0 < p) (hr : r < p)
    (homit : ∀ h ∈ H, h % p ≠ r) :
    (H.image (· % p)).card < p := by
  have hsub : H.image (· % p) ⊆ (Finset.range p).erase r := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨homit h hh, Finset.mem_range.mpr (Nat.mod_lt h hp)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hr), Finset.card_range] at hle
  omega

/-- Every pair of elements in an admissible tuple has identical parity (`a % 2 = b % 2`). -/
lemma eq_mod_two_of_isAdmissibleTuple {H : Finset ℕ} (hadm : IsAdmissibleTuple H)
    {a b : ℕ} (ha : a ∈ H) (hb : b ∈ H) : a % 2 = b % 2 := by
  have h2 := hadm 2 Nat.prime_two
  by_contra hne
  have hcard : ({a % 2, b % 2} : Finset ℕ).card = 2 := Finset.card_pair hne
  have hsub : ({a % 2, b % 2} : Finset ℕ) ⊆ H.image (· % 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem _ ha
    · exact Finset.mem_image_of_mem _ hb
  have := Finset.card_le_card hsub
  omega

/-- No admissible tuple can contain three consecutive even shifts `{a, a + 2, a + 4}`. -/
lemma not_three_consecutive_steps_of_isAdmissibleTuple {H : Finset ℕ}
    (hadm : IsAdmissibleTuple H) (a : ℕ)
    (h0 : a ∈ H) (h2 : a + 2 ∈ H) (h4 : a + 4 ∈ H) : False := by
  have h3 := hadm 3 Nat.prime_three
  have hfull : Finset.range 3 ⊆ H.image (· % 3) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hcases : r = a % 3 ∨ r = (a + 2) % 3 ∨ r = (a + 4) % 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Finset.mem_image_of_mem _ h0
    · exact Finset.mem_image_of_mem _ h2
    · exact Finset.mem_image_of_mem _ h4
  have hle := Finset.card_le_card hfull
  rw [Finset.card_range] at hle
  omega

/-- Sharp lower bound `H(2) ≥ 2` and attainment by `{0, 2}`. -/
theorem admissible_two_tuple_diameter_ge_two {H : Finset ℕ} (hadm : IsAdmissibleTuple H)
    (hcard : H.card = 2) (hne : H.Nonempty) :
    2 ≤ tupleDiameter H hne := by
  have hmin_mem := Finset.min'_mem H hne
  have hmax_mem := Finset.max'_mem H hne
  have hne_ends : H.min' hne ≠ H.max' hne := by
    intro heq
    obtain ⟨a, b, hab, hH⟩ := Finset.card_eq_two.mp hcard
    have haH : a ∈ H := hH ▸ Finset.mem_insert_self a {b}
    have hbH : b ∈ H := hH ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hmin_le_a := Finset.min'_le H a haH
    have hmin_le_b := Finset.min'_le H b hbH
    have ha_le_max := Finset.le_max' H a haH
    have hb_le_max := Finset.le_max' H b hbH
    exact hab (by omega)
  have hlt : H.min' hne < H.max' hne :=
    lt_of_le_of_ne (Finset.min'_le H _ hmax_mem) hne_ends
  have hpar := eq_mod_two_of_isAdmissibleTuple hadm hmin_mem hmax_mem
  dsimp [tupleDiameter]
  omega

theorem isAdmissibleTuple_zero_two : IsAdmissibleTuple ({0, 2} : Finset ℕ) := by
  rw [isAdmissibleTuple_iff_primes_le_card]
  intro p hp_le hp_prime
  have hp2 : p = 2 := by
    have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
    have := hp_prime.two_le
    omega
  subst hp2
  decide

/-- Sharp lower bound `H(3) ≥ 6` and attainment by `{0, 2, 6}`. -/
theorem admissible_three_tuple_diameter_ge_six {H : Finset ℕ} (hadm : IsAdmissibleTuple H)
    (hcard : H.card = 3) (hne : H.Nonempty) :
    6 ≤ tupleDiameter H hne := by
  by_contra hlt6
  let m := H.min' hne
  have hm_mem : m ∈ H := Finset.min'_mem H hne
  have hsub : H ⊆ ({m, m + 2, m + 4} : Finset ℕ) := by
    intro x hx
    have hge : m ≤ x := Finset.min'_le H x hx
    have hle : x ≤ H.max' hne := Finset.le_max' H x hx
    have hpar : x % 2 = m % 2 := eq_mod_two_of_isAdmissibleTuple hadm hx hm_mem
    dsimp [tupleDiameter] at hlt6
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard_rhs : ({m, m + 2, m + 4} : Finset ℕ).card ≤ 3 := by
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
  have heq : H = ({m, m + 2, m + 4} : Finset ℕ) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact not_three_consecutive_steps_of_isAdmissibleTuple hadm m
    (heq ▸ by simp) (heq ▸ by simp) (heq ▸ by simp)

theorem isAdmissibleTuple_zero_two_six : IsAdmissibleTuple ({0, 2, 6} : Finset ℕ) := by
  rw [isAdmissibleTuple_iff_primes_le_card]
  intro p hp_le hp_prime
  have hcard : ({0, 2, 6} : Finset ℕ).card = 3 := by decide
  have hp23 : p = 2 ∨ p = 3 := by
    have := hp_prime.two_le
    omega
  rcases hp23 with rfl | rfl <;> decide

/-- Sharp lower bound `H(4) ≥ 8` and attainment by `{0, 2, 6, 8}`. -/
theorem admissible_four_tuple_diameter_ge_eight {H : Finset ℕ} (hadm : IsAdmissibleTuple H)
    (hcard : H.card = 4) (hne : H.Nonempty) :
    8 ≤ tupleDiameter H hne := by
  by_contra hlt8
  let m := H.min' hne
  have hm_mem : m ∈ H := Finset.min'_mem H hne
  have hsub : H ⊆ ({m, m + 2, m + 4, m + 6} : Finset ℕ) := by
    intro x hx
    have hge : m ≤ x := Finset.min'_le H x hx
    have hle : x ≤ H.max' hne := Finset.le_max' H x hx
    have hpar : x % 2 = m % 2 := eq_mod_two_of_isAdmissibleTuple hadm hx hm_mem
    dsimp [tupleDiameter] at hlt8
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard_rhs : ({m, m + 2, m + 4, m + 6} : Finset ℕ).card ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
  have heq : H = ({m, m + 2, m + 4, m + 6} : Finset ℕ) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact not_three_consecutive_steps_of_isAdmissibleTuple hadm m
    (heq ▸ by simp) (heq ▸ by simp) (heq ▸ by simp)

theorem isAdmissibleTuple_zero_two_six_eight :
    IsAdmissibleTuple ({0, 2, 6, 8} : Finset ℕ) := by
  rw [isAdmissibleTuple_iff_primes_le_card]
  intro p hp_le hp_prime
  have hcard : ({0, 2, 6, 8} : Finset ℕ).card = 4 := by decide
  have hp23 : p = 2 ∨ p = 3 := by
    have := hp_prime.two_le
    have : p ≠ 4 := fun h => absurd (h ▸ hp_prime) (by decide)
    omega
  rcases hp23 with rfl | rfl <;> decide

/-- **Sharp Minimal Diameter `H(5) = 12` at the Elliott–Halberstam Maynard–Tao Dimension `k = 5`**:
every admissible `5`-tuple has diameter at least `12`, achieved by `{0, 2, 6, 8, 12}`. -/
theorem admissible_five_tuple_diameter_ge_twelve {H : Finset ℕ} (hadm : IsAdmissibleTuple H)
    (hcard : H.card = 5) (hne : H.Nonempty) :
    12 ≤ tupleDiameter H hne := by
  by_contra hlt12
  let m := H.min' hne
  have hm_mem : m ∈ H := Finset.min'_mem H hne
  let U : Finset ℕ := {m, m + 2, m + 4, m + 6, m + 8, m + 10}
  have hsub : H ⊆ U := by
    intro x hx
    have hge : m ≤ x := Finset.min'_le H x hx
    have hle : x ≤ H.max' hne := Finset.le_max' H x hx
    have hpar : x % 2 = m % 2 := eq_mod_two_of_isAdmissibleTuple hadm hx hm_mem
    dsimp [tupleDiameter] at hlt12
    simp only [U, Finset.mem_insert, Finset.mem_singleton]
    omega
  -- Among `{m, m+2, m+4}` and `{m+6, m+8, m+10}`, at least one triple cannot lie fully in `H`;
  -- in fact neither triple can lie fully in `H`, so `U \ H` contains at least 2 distinct elements!
  have hmiss1 : ∃ u ∈ ({m, m + 2, m + 4} : Finset ℕ), u ∉ H := by
    by_contra hall1
    push Not at hall1
    exact not_three_consecutive_steps_of_isAdmissibleTuple hadm m
      (hall1 m (by simp)) (hall1 (m + 2) (by simp)) (hall1 (m + 4) (by simp))
  have hmiss2 : ∃ v ∈ ({m + 6, m + 8, m + 10} : Finset ℕ), v ∉ H := by
    by_contra hall2
    push Not at hall2
    have h6 : m + 6 ∈ H := hall2 (m + 6) (by simp)
    have h8 : (m + 6) + 2 ∈ H := by simpa [Nat.add_assoc] using hall2 (m + 8) (by simp)
    have h10 : (m + 6) + 4 ∈ H := by simpa [Nat.add_assoc] using hall2 (m + 10) (by simp)
    exact not_three_consecutive_steps_of_isAdmissibleTuple hadm (m + 6) h6 h8 h10
  obtain ⟨u, hu_mem, hu_not⟩ := hmiss1
  obtain ⟨v, hv_mem, hv_not⟩ := hmiss2
  have huv_ne : u ≠ v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
    omega
  have huU : u ∈ U := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    simp only [U, Finset.mem_insert, Finset.mem_singleton]
    rcases hu_mem with rfl | rfl | rfl <;> simp
  have hvU : v ∈ U := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
    simp only [U, Finset.mem_insert, Finset.mem_singleton]
    rcases hv_mem with rfl | rfl | rfl <;> simp
  have hsub_erase : H ⊆ (U.erase u).erase v := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨fun hxv => hv_not (hxv ▸ hx), ?_⟩
    exact Finset.mem_erase.mpr ⟨fun hxu => hu_not (hxu ▸ hx), hsub hx⟩
  have hU_card : U.card ≤ 6 := by
    dsimp [U]
    iterate 5 refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_of_eq (Finset.card_singleton _)
  have hv_mem_erase : v ∈ U.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, hvU⟩
  have hcard_le4 : ((U.erase u).erase v).card ≤ 4 := by
    rw [Finset.card_erase_of_mem hv_mem_erase, Finset.card_erase_of_mem huU]
    omega
  have := Finset.card_le_card hsub_erase
  omega

theorem isAdmissibleTuple_zero_two_six_eight_twelve :
    IsAdmissibleTuple ({0, 2, 6, 8, 12} : Finset ℕ) := by
  rw [isAdmissibleTuple_iff_primes_le_card]
  intro p hp_le hp_prime
  have hcard : ({0, 2, 6, 8, 12} : Finset ℕ).card = 5 := by decide
  have hp235 : p = 2 ∨ p = 3 ∨ p = 5 := by
    have := hp_prime.two_le
    have : p ≠ 4 := fun h => absurd (h ▸ hp_prime) (by decide)
    omega
  rcases hp235 with rfl | rfl | rfl <;> decide

/-! ## Section 5: Narrow admissible tuples at `H(49) = 240` (Stadlmann) and `H(50) = 246` (Polymath8b) -/

/-- Explicit list of `49` shifts in `[0, 240]` achieving diameter `240` (Stadlmann `k = 49` regime). -/
def narrowTupleList49 : List ℕ :=
  [0, 2, 6, 8, 12, 20, 26, 30, 32, 36, 42, 48, 50, 56, 60, 68, 72, 78, 86, 92, 98, 102, 110,
   116, 120, 126, 132, 138, 140, 146, 152, 156, 158, 162, 168, 170, 176, 180, 182, 186, 188,
   210, 212, 218, 222, 228, 230, 236, 240]

/-- Explicit `Finset ℕ` of `49` shifts achieving diameter `240`. -/
def narrowAdmissible49 : Finset ℕ :=
  narrowTupleList49.toFinset

/-- Explicit list of `50` shifts in `[0, 246]` achieving diameter `246` (Polymath8b `k = 50` regime). -/
def narrowTupleList50 : List ℕ :=
  [0, 2, 6, 8, 12, 18, 20, 26, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102,
   110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 176, 180, 182, 186, 188, 198,
   200, 210, 212, 216, 218, 230, 240, 242, 246]

/-- Explicit `Finset ℕ` of `50` shifts achieving diameter `246`. -/
def narrowAdmissible50 : Finset ℕ :=
  narrowTupleList50.toFinset

private lemma primes_le_fifty_classification {p : ℕ} (hp : p.Prime) (hle : p ≤ 50) :
    p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by
  have hge2 : 2 ≤ p := hp.two_le
  revert hp
  interval_cases p <;> decide

private def omittedResidue49 (p : ℕ) : ℕ :=
  match p with
  | 2 => 1 | 3 => 1 | 5 => 4 | 7 => 3 | 11 => 7 | 13 => 5 | 17 => 11 | 19 => 14
  | 23 => 16 | 29 => 18 | 31 => 4 | 37 => 7 | 41 => 11 | 43 => 1 | 47 => 7
  | _ => 0

private def omittedResidue50 (p : ℕ) : ℕ :=
  match p with
  | 2 => 1 | 3 => 1 | 5 => 4 | 7 => 3 | 11 => 5 | 13 => 1 | 17 => 7 | 19 => 16
  | 23 => 7 | 29 => 5 | 31 => 15 | 37 => 7 | 41 => 3 | 43 => 21 | 47 => 13
  | _ => 0

theorem card_narrowAdmissible49 : narrowAdmissible49.card = 49 := by
  rw [narrowAdmissible49, List.toFinset_card_of_nodup (by decide)]
  decide

theorem narrowAdmissible49_nonempty : narrowAdmissible49.Nonempty := by
  exact ⟨0, by simp [narrowAdmissible49, narrowTupleList49]⟩

theorem diameter_narrowAdmissible49 :
    tupleDiameter narrowAdmissible49 narrowAdmissible49_nonempty = 240 := by
  have h0 : 0 ∈ narrowAdmissible49 := by simp [narrowAdmissible49, narrowTupleList49]
  have h240 : 240 ∈ narrowAdmissible49 := by simp [narrowAdmissible49, narrowTupleList49]
  have hall : ∀ h ∈ narrowTupleList49, h ≤ 240 := by decide
  have hmax : narrowAdmissible49.max' narrowAdmissible49_nonempty = 240 := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun h hh => ?_
      exact hall h (List.mem_toFinset.mp hh)
    · exact Finset.le_max' _ 240 h240
  have hmin : narrowAdmissible49.min' narrowAdmissible49_nonempty = 0 := by
    apply le_antisymm
    · exact Finset.min'_le _ 0 h0
    · exact Nat.zero_le _
  simp [tupleDiameter, hmax, hmin]

/-- **Pure-Kernel Certification of the Diameter-`240` Admissible `49`-Tuple**:
`narrowAdmissible49` is an admissible `49`-tuple of diameter `240`. -/
theorem isAdmissibleTuple_narrowAdmissible49 : IsAdmissibleTuple narrowAdmissible49 := by
  rw [isAdmissibleTuple_iff_primes_le_card, card_narrowAdmissible49]
  intro p hp_le hp_prime
  have hmem := primes_le_fifty_classification hp_prime (by omega)
  have hwit :
      ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ),
        0 < q ∧ omittedResidue49 q < q ∧ ∀ h ∈ narrowTupleList49, h % q ≠ omittedResidue49 q := by
    decide
  obtain ⟨hq_pos, hr_lt, homit_list⟩ := hwit p hmem
  refine card_image_mod_lt_of_omitted_residue hq_pos hr_lt ?_
  intro h hh
  exact homit_list h (List.mem_toFinset.mp hh)

theorem card_narrowAdmissible50 : narrowAdmissible50.card = 50 := by
  rw [narrowAdmissible50, List.toFinset_card_of_nodup (by decide)]
  decide

theorem narrowAdmissible50_nonempty : narrowAdmissible50.Nonempty := by
  exact ⟨0, by simp [narrowAdmissible50, narrowTupleList50]⟩

theorem diameter_narrowAdmissible50 :
    tupleDiameter narrowAdmissible50 narrowAdmissible50_nonempty = 246 := by
  have h0 : 0 ∈ narrowAdmissible50 := by simp [narrowAdmissible50, narrowTupleList50]
  have h246 : 246 ∈ narrowAdmissible50 := by simp [narrowAdmissible50, narrowTupleList50]
  have hall : ∀ h ∈ narrowTupleList50, h ≤ 246 := by decide
  have hmax : narrowAdmissible50.max' narrowAdmissible50_nonempty = 246 := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun h hh => ?_
      exact hall h (List.mem_toFinset.mp hh)
    · exact Finset.le_max' _ 246 h246
  have hmin : narrowAdmissible50.min' narrowAdmissible50_nonempty = 0 := by
    apply le_antisymm
    · exact Finset.min'_le _ 0 h0
    · exact Nat.zero_le _
  simp [tupleDiameter, hmax, hmin]

/-- **Pure-Kernel Certification of the Diameter-`246` Admissible `50`-Tuple (Polymath8b)**:
`narrowAdmissible50` is an admissible `50`-tuple of diameter `246`. -/
theorem isAdmissibleTuple_narrowAdmissible50 : IsAdmissibleTuple narrowAdmissible50 := by
  rw [isAdmissibleTuple_iff_primes_le_card, card_narrowAdmissible50]
  intro p hp_le hp_prime
  have hmem := primes_le_fifty_classification hp_prime hp_le
  have hwit :
      ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ),
        0 < q ∧ omittedResidue50 q < q ∧ ∀ h ∈ narrowTupleList50, h % q ≠ omittedResidue50 q := by
    decide
  obtain ⟨hq_pos, hr_lt, homit_list⟩ := hwit p hmem
  refine card_image_mod_lt_of_omitted_residue hq_pos hr_lt ?_
  intro h hh
  exact homit_list h (List.mem_toFinset.mp hh)

end TruthMines.TwinPrimeSieveAndParityBarriers
