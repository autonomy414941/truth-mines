import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lehmer's Totient Problem and Signed-Prime Spoof Lehmer Factorizations

**Lehmer's Totient Problem** (D. H. Lehmer, *Bull. Amer. Math. Soc.* 38, 1932, 745–751) asks
whether Euler's totient `φ(n)` can divide `n - 1` for any composite integer `n ≥ 2`. Any such
composite counterexample `n` is called a **Lehmer number**, with **Lehmer index**
`k = (n - 1) / φ(n) ≥ 2`.

Writing `n = p₁ ⋯ p_r` into distinct primes, `k · φ(n) = n - 1` takes the Diophantine form
`k · ∏_{j = 1}^r (x_j - 1) = (∏_{j = 1}^r x_j) - 1`. Grant Molnar and Guntas Singh
(`arXiv:2409.17076v2`, November 17, 2025, *Positive spoof Lehmer factorizations*) studied integer
("spoof") solutions to this equation, classifying all positive spoof solutions with `r ≤ 6` factors
and posing in Section 5 the problem of **signed-prime `k`-Lehmer factorizations** (`x_j ∈ {±p :
p prime}` pairwise distinct) with `k ≠ 1`.

This module establishes the foundational definitions and structural reductions:
* Classical Lehmer properties: every Lehmer number `n` is odd, squarefree, satisfies Korselt's
  Carmichael criterion (`(p - 1) ∣ (n - 1)` for all `p ∣ n`), has mutually C-compatible prime
  factors (`¬ (p ∣ q - 1)` for all `p, q ∈ n.primeFactors`), and embeds canonically into
  `IsDistinctSignedPrimeLehmer` with `2 ≤ k` and all positive bases.
* Exact two-factor `1`-Lehmer characterization (`x + y = 2`), Molnar–Singh's twin-prime
  equivalence (`{p, 2 - p}` is a signed-prime `1`-Lehmer factorization iff `p - 2` is prime), and
  the exact two-factor divisor completion identity reducing 2-variable extensions over `ℤ²` to
  divisors of `k * Q * (P - 1) + P`.
-/

set_option autoImplicit false

namespace TruthMines.LehmerTotientSignedSpoofs

/-- A **Lehmer number** is a composite integer `n ≥ 2` satisfying `φ(n) ∣ (n - 1)` (a putative
counterexample to Lehmer's 1932 Totient Conjecture). -/
def IsLehmerNumber (n : ℕ) : Prop :=
  ¬ n.Prime ∧ 2 ≤ n ∧ Nat.totient n ∣ (n - 1)

/-- An integer `x : ℤ` is a **signed prime** (`x ∈ {±p : p prime}`) if `x.natAbs` is prime. -/
def IsSignedPrime (x : ℤ) : Prop :=
  Nat.Prime x.natAbs

/-- A finite set `F : Finset ℤ` of pairwise distinct integers forms a **distinct signed-prime
`k`-Lehmer factorization** (`k : ℤ`, Molnar–Singh `arXiv:2409.17076v2`, Section 5) if `F` is
nonempty, every element of `F` is a signed prime, and
`k * ∏ x ∈ F, (x - 1) = (∏ x ∈ F, x) - 1`. -/
def IsDistinctSignedPrimeLehmer (F : Finset ℤ) (k : ℤ) : Prop :=
  F.Nonempty ∧
    (∀ x ∈ F, IsSignedPrime x) ∧
    k * (∏ x ∈ F, (x - 1)) = (∏ x ∈ F, x) - 1

/-- Every Lehmer number satisfies `4 ≤ n` (in particular `2 < n`) and is odd (`n % 2 = 1`). -/
theorem isLehmerNumber_odd {n : ℕ} (hn : IsLehmerNumber n) :
    4 ≤ n ∧ n % 2 = 1 := by
  obtain ⟨hnotp, hge2, hdvd⟩ := hn
  have hgt3 : 3 < n := by
    by_contra hle3
    have hcases : n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl
    · exact hnotp Nat.prime_two
    · exact hnotp Nat.prime_three
  have heven_tot : Even n.totient := Nat.totient_even (by omega)
  rcases heven_tot with ⟨m, hm⟩
  rcases hdvd with ⟨q, hq⟩
  have hev_sub : (n - 1) % 2 = 0 := by
    have h2 : n - 1 = 2 * (m * q) := by rw [hq, hm]; ring
    omega
  exact ⟨by omega, by omega⟩

/-- Every Lehmer number is squarefree. -/
theorem isLehmerNumber_squarefree {n : ℕ} (hn : IsLehmerNumber n) :
    Squarefree n := by
  obtain ⟨_, hge2, hdvd⟩ := hn
  intro d hd_sq
  by_cases hd1 : d = 1
  · subst hd1; exact isUnit_one
  · exfalso
    have hd0 : d ≠ 0 := by
      intro h0; subst h0; simp only [zero_mul, zero_dvd_iff] at hd_sq; omega
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    have hpd : d.minFac ∣ d := Nat.minFac_dvd d
    have hp_sq_n : d.minFac ^ 2 ∣ n := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul hpd hpd) hd_sq
    have htot_dvd : (d.minFac ^ 2).totient ∣ n.totient := Nat.totient_dvd_of_dvd hp_sq_n
    have htot_sq : (d.minFac ^ 2).totient = d.minFac * (d.minFac - 1) := by
      simpa using Nat.totient_prime_pow_succ hp 1
    have hp_dvd_sub : d.minFac ∣ (n - 1) := by
      have h1 : d.minFac ∣ (d.minFac ^ 2).totient := by rw [htot_sq]; exact dvd_mul_right _ _
      exact dvd_trans h1 (dvd_trans htot_dvd hdvd)
    have hp_dvd_n : d.minFac ∣ n := dvd_trans (dvd_mul_of_dvd_left hpd d) hd_sq
    have hn_eq : (n - 1) + 1 = n := by omega
    have hp_dvd_one : d.minFac ∣ 1 := by
      rcases hp_dvd_sub with ⟨a, ha⟩
      rcases hp_dvd_n with ⟨b, hb⟩
      have hsub : n - (n - 1) = 1 := by omega
      refine ⟨b - a, ?_⟩
      rw [Nat.mul_sub_left_distrib, ← hb, ← ha, hsub]
    exact hp.not_dvd_one hp_dvd_one

/-- For any nonzero squarefree `n`, `n = ∏ p ∈ n.primeFactors, p` and
`φ(n) = ∏ p ∈ n.primeFactors, (p - 1)`. -/
theorem squarefree_prod_and_totient {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    (∏ p ∈ n.primeFactors, p) = n ∧
      (∏ p ∈ n.primeFactors, (p - 1)) = n.totient := by
  have hfac_one : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    by_contra hne1
    have hge2 : 2 ≤ n.factorization p := by omega
    have hdvd_pow : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hp2_dvd : p * p ∣ n := by
      have h1 : p ^ 2 ∣ p ^ n.factorization p := Nat.pow_dvd_pow p hge2
      rw [← sq]
      exact dvd_trans h1 hdvd_pow
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsq p hp2_dvd))
  have hprod_n : (∏ p ∈ n.primeFactors, p) = n := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hfac_one p hp, pow_one]
  refine ⟨hprod_n, ?_⟩
  have hmul := Nat.totient_mul_prod_primeFactors n
  rw [hprod_n, mul_comm n.totient n] at hmul
  exact (Nat.mul_left_cancel (Nat.pos_of_ne_zero hn0) hmul).symm

/-- **Korselt Criterion, Mutual C-Compatibility, and Index Lower Bound (`2 ≤ k`)**:
For every Lehmer number `n`, `(p - 1) ∣ (n - 1)` for every `p ∈ n.primeFactors`, no prime factor
`p` divides `q - 1` for another prime factor `q`, and the Lehmer index `(n - 1) / φ(n)` is at
least `2`. -/
theorem isLehmerNumber_korselt_and_c_compatible {n : ℕ} (hn : IsLehmerNumber n) :
    (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) ∧
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) ∧
      (∃ k : ℕ, 2 ≤ k ∧ k * n.totient = n - 1) := by
  have hsq := isLehmerNumber_squarefree hn
  obtain ⟨hnotp, hge2, hdvd⟩ := hn
  obtain ⟨hprod_n, hprod_tot⟩ := squarefree_prod_and_totient (by omega) hsq
  have hkorselt : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) := by
    intro p hp
    have hd1 : (p - 1) ∣ ∏ q ∈ n.primeFactors, (q - 1) := Finset.dvd_prod_of_mem _ hp
    rw [hprod_tot] at hd1
    exact dvd_trans hd1 hdvd
  have hc_compat : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1)) := by
    intro p hp q hq hpq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_sub : p ∣ (n - 1) := dvd_trans hpq (hkorselt q hq)
    have hp_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    rcases hp_sub with ⟨a, ha⟩
    rcases hp_n with ⟨b, hb⟩
    have h1 : p ∣ 1 := ⟨b - a, by rw [Nat.mul_sub_left_distrib, ← hb, ← ha]; omega⟩
    exact hp_prime.not_dvd_one h1
  rcases hdvd with ⟨k, hk_eq⟩
  have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hk_ge2 : 2 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hk_eq; omega
    · by_cases hk1 : k = 1
      · subst hk1; simp at hk_eq
        have hp_iff := (Nat.totient_eq_iff_prime (p := n) (by omega)).mp hk_eq.symm
        exact False.elim (hnotp hp_iff)
      · omega
  exact ⟨hkorselt, hc_compat, k, hk_ge2, by rw [mul_comm]; exact hk_eq.symm⟩

/-- Every classical Lehmer number `n` yields a distinct signed-prime `k`-Lehmer factorization of
cardinality `n.primeFactors.card` with `2 ≤ k` and all positive prime elements. -/
theorem exists_distinctSignedPrimeLehmer_of_isLehmerNumber {n : ℕ} (hn : IsLehmerNumber n) :
    ∃ (F : Finset ℤ) (k : ℤ),
      2 ≤ k ∧
      F.card = n.primeFactors.card ∧
      (∀ x ∈ F, 0 < x) ∧
      IsDistinctSignedPrimeLehmer F k := by
  have hsq := isLehmerNumber_squarefree hn
  obtain ⟨_, _, k_nat, hk_ge2, hk_eq⟩ := isLehmerNumber_korselt_and_c_compatible hn
  obtain ⟨_, hge2, _⟩ := hn
  obtain ⟨hprod_n, hprod_tot⟩ := squarefree_prod_and_totient (by omega) hsq
  let F : Finset ℤ := n.primeFactors.image (fun p : ℕ => (p : ℤ))
  have hinj : Set.InjOn (fun p : ℕ => (p : ℤ)) (n.primeFactors : Set ℕ) :=
    fun _ _ _ _ hEq => Int.ofNat.inj hEq
  have hcard : F.card = n.primeFactors.card := Finset.card_image_of_injOn hinj
  have hne_pf : n.primeFactors.Nonempty := by
    refine ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩
  refine ⟨F, (k_nat : ℤ), by omega, hcard, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    omega
  · refine ⟨hne_pf.image _, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      simpa [IsSignedPrime] using Nat.prime_of_mem_primeFactors hp
    · have hprodF : (∏ x ∈ F, x) = (n : ℤ) := by
        rw [Finset.prod_image hinj, ← Nat.cast_prod, hprod_n]
      have hprodF_sub : (∏ x ∈ F, (x - 1)) = (n.totient : ℤ) := by
        rw [Finset.prod_image hinj]
        have hcast : (∏ p ∈ n.primeFactors, ((p : ℤ) - 1)) =
            ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℤ) := by
          rw [Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
          omega
        rw [hcast, hprod_tot]
      rw [hprodF, hprodF_sub]
      have hk_int : (k_nat : ℤ) * (n.totient : ℤ) = ((n - 1 : ℕ) : ℤ) := by
        exact_mod_cast hk_eq
      have hsub_int : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      linarith

/-- **Two-Factor `1`-Lehmer Characterization**:
For distinct integers `x ≠ y`, `(x - 1)(y - 1) = x * y - 1` holds if and only if `x + y = 2`. -/
theorem two_factor_one_lehmer_iff (x y : ℤ) :
    1 * ((x - 1) * (y - 1)) = x * y - 1 ↔ x + y = 2 := by
  constructor <;> intro h <;> linarith

/-- **Molnar–Singh Twin-Prime `1`-Lehmer Equivalence** (`arXiv:2409.17076v2`, Section 5):
For any prime `p ≥ 5`, the pair `{(p : ℤ), 2 - (p : ℤ)}` forms a distinct signed-prime `1`-Lehmer
factorization if and only if `p - 2` is prime (i.e. `(p - 2, p)` is a twin prime pair). -/
theorem twin_prime_signed_lehmer_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsDistinctSignedPrimeLehmer {(p : ℤ), 2 - (p : ℤ)} 1 ↔ (p - 2).Prime := by
  have hne : (p : ℤ) ≠ 2 - (p : ℤ) := by omega
  have habs : (2 - (p : ℤ)).natAbs = p - 2 := by omega
  constructor
  · rintro ⟨_, hprimes, _⟩
    have h2 : IsSignedPrime (2 - (p : ℤ)) := hprimes _ (by simp)
    unfold IsSignedPrime at h2
    rwa [habs] at h2
  · intro hp2
    refine ⟨by simp, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa [IsSignedPrime] using hp
      · unfold IsSignedPrime
        rwa [habs]
    · rw [Finset.prod_pair hne, Finset.prod_pair hne]
      ring

/-- **Exact Two-Factor Divisor Completion Identity**:
For any prefix products `P, Q : ℤ` and index `k : ℤ` with `D = k * Q - P ≠ 0`, two integers
`x, y : ℤ` satisfy `k * Q * (x - 1) * (y - 1) = P * x * y - 1` if and only if
`(D * x - k * Q) * (D * y - k * Q) = k * Q * (P - 1) + P`, reducing all 2-factor integer
completions over `ℤ²` to the finite divisor set of `k * Q * (P - 1) + P`. -/
theorem two_factor_divisor_completion_iff {P Q k x y : ℤ} (hD : k * Q - P ≠ 0) :
    k * Q * (x - 1) * (y - 1) = P * x * y - 1 ↔
      ((k * Q - P) * x - k * Q) * ((k * Q - P) * y - k * Q) = k * Q * (P - 1) + P := by
  have hident :
      ((k * Q - P) * x - k * Q) * ((k * Q - P) * y - k * Q) - (k * Q * (P - 1) + P) =
        (k * Q - P) * (k * Q * (x - 1) * (y - 1) - (P * x * y - 1)) := by
    ring
  constructor
  · intro h
    have hz : k * Q * (x - 1) * (y - 1) - (P * x * y - 1) = 0 := sub_eq_zero.mpr h
    rw [hz, mul_zero] at hident
    exact sub_eq_zero.mp hident
  · intro h
    have hz : ((k * Q - P) * x - k * Q) * ((k * Q - P) * y - k * Q) - (k * Q * (P - 1) + P) = 0 :=
      sub_eq_zero.mpr h
    rw [hz] at hident
    rcases mul_eq_zero.mp hident.symm with h0 | h0
    · exact False.elim (hD h0)
    · exact sub_eq_zero.mp h0

end TruthMines.LehmerTotientSignedSpoofs
