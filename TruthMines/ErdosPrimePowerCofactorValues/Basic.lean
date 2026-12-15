module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Erdős's Prime-Power Cofactor Sum $w_1(n)$: Algebraic Structure and Parity Rigidity

Following Erdős (*Congress. Numer.* XXVII (1980), 3–21), Guy (*Unsolved Problems in Number Theory*,
Problem B41), OEIS `A028236` / `A066504`, and John M. Campbell (`arXiv:2611.07617v1`, Nov 5, 2026),
we define the prime-power cofactor sum
$$w_1(n) = \sum_{p^{\alpha_p} \parallel n} \frac{n}{p^{\alpha_p}} \quad (n \ge 1, \; w_1(1) = 0)$$
and its value-set counting function
$$V(x) = \bigl|\{w_1(n) : 1 \le n \le x\}\bigr|.$$

## Main results in this module

* `coprime_self_primePowerCofactorSum`: $\gcd(n, w_1(n)) = 1$ for all $n \ge 1$.
* `primePowerCofactorSum_mul_of_coprime`: twisted-Leibniz identity
  $w_1(a b) = a \, w_1(b) + b \, w_1(a)$ for coprime $a, b \ge 1$.
* `odd_primePowerCofactorSum_of_even` & `exists_odd_mem_of_even_mem_valueSet`: **exact parity
  rigidity**—for every even integer $n \ge 2$, $w_1(n)$ is odd, so every even value in
  $\{w_1(n) : 1 \le n \le x\}$ arises from an odd input $n \le x$.
-/

public noncomputable section

open Finset

namespace TruthMines.ErdosPrimePowerCofactorValues

/-! ### 1. Definitions and foundational evaluations -/

/-- Erdős's prime-power cofactor sum $w_1(n) = \sum_{p \in \mathrm{primeFactors}(n)} n / p^{v_p(n)}$,
taking $w_1(0) = w_1(1) = 0$. -/
@[expose] def primePowerCofactorSum (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n / p ^ (n.factorization p)

/-- The finite set $\{w_1(n) : 1 \le n \le \lfloor x \rfloor_+\}$ of values attained up to $x$. -/
@[expose] def valueSet (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).image primePowerCofactorSum

/-- Erdős's value-counting function $V(x) = |\{w_1(n) : 1 \le n \le x\}|$. -/
@[expose] def valueCount (x : ℝ) : ℕ :=
  (valueSet x).card

theorem primePowerCofactorSum_def (n : ℕ) :
    primePowerCofactorSum n = ∑ p ∈ n.primeFactors, n / p ^ (n.factorization p) := rfl

theorem valueSet_def (x : ℝ) :
    valueSet x = (Finset.Icc 1 ⌊x⌋₊).image primePowerCofactorSum := rfl

theorem valueCount_def (x : ℝ) :
    valueCount x = (valueSet x).card := rfl

@[simp] theorem primePowerCofactorSum_zero : primePowerCofactorSum 0 = 0 := by
  simp [primePowerCofactorSum]

@[simp] theorem primePowerCofactorSum_one : primePowerCofactorSum 1 = 0 := by
  simp [primePowerCofactorSum]

/-- For every prime $p$ and exponent $k \ge 1$, $w_1(p^k) = 1$. -/
theorem primePowerCofactorSum_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    primePowerCofactorSum (p ^ k) = 1 := by
  have hpf : (p ^ k).primeFactors = {p} := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    refine ⟨fun ⟨hq, hqd, _⟩ ↦ (hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqd) |>.symm, ?_⟩
    rintro rfl
    exact ⟨hp, dvd_pow_self q (by omega), pow_ne_zero k hp.ne_zero⟩
  rw [primePowerCofactorSum, hpf, Finset.sum_singleton,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.div_self (pow_pos hp.pos k)]

@[simp] theorem primePowerCofactorSum_prime {p : ℕ} (hp : p.Prime) :
    primePowerCofactorSum p = 1 := by
  simpa using primePowerCofactorSum_prime_pow hp le_rfl

/-- For every integer $n > 1$, $w_1(n) \ge 1$. -/
theorem primePowerCofactorSum_pos {n : ℕ} (hn : 1 < n) : 0 < primePowerCofactorSum n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  rw [primePowerCofactorSum]
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (f := fun q ↦ n / q ^ (n.factorization q))
      (fun _ _ ↦ Nat.zero_le _) hmem)
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p))
    (pow_pos hp.pos (n.factorization p))

/-! ### 2. Coprimality, no fixed points, and twisted-Leibniz multiplicativity -/

/-- For every positive integer $n$, $\gcd(n, w_1(n)) = 1$. -/
theorem coprime_self_primePowerCofactorSum {n : ℕ} (hn : 1 ≤ n) :
    n.Coprime (primePowerCofactorSum n) := by
  refine Nat.coprime_of_dvd fun p hp hpn hpw ↦ ?_
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  rw [primePowerCofactorSum, ← Finset.add_sum_erase _ _ hmem] at hpw
  have hdvd_rest : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q ^ (n.factorization q) := by
    refine Finset.dvd_sum fun q hq ↦ ?_
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqmem⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hqmem
    have hcop : p.Coprime (q ^ (n.factorization q)) :=
      ((Nat.coprime_primes hp hq_pr).mpr hqp.symm).pow_right _
    have hmul : n = (n / q ^ (n.factorization q)) * q ^ (n.factorization q) :=
      (Nat.div_mul_cancel (Nat.ordProj_dvd n q)).symm
    exact hcop.dvd_of_dvd_mul_right (hmul ▸ hpn)
  have hdvd_term : p ∣ n / p ^ (n.factorization p) := (Nat.dvd_add_iff_left hdvd_rest).mpr hpw
  exact Nat.not_dvd_ordCompl hp (by omega) hdvd_term

/-- Twisted-Leibniz identity: for coprime positive integers $a, b$,
$w_1(a b) = a \, w_1(b) + b \, w_1(a)$. -/
theorem primePowerCofactorSum_mul_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : a.Coprime b) :
    primePowerCofactorSum (a * b) =
      a * primePowerCofactorSum b + b * primePowerCofactorSum a := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  rw [primePowerCofactorSum, hcop.primeFactors_mul,
    Finset.sum_union hcop.disjoint_primeFactors, add_comm (a * _) (b * _)]
  congr 1
  · rw [primePowerCofactorSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpb : ¬ p ∣ b := fun hdiv ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdiv)
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
    rw [mul_comm a b, Nat.mul_div_assoc b (Nat.ordProj_dvd a p)]
  · rw [primePowerCofactorSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpa : ¬ p ∣ a := fun hdiv ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdiv (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpa, zero_add,
      Nat.mul_div_assoc a (Nat.ordProj_dvd b p)]

/-- Prime-factor specialization: if $a \ge 1$ and $p$ is a prime with $p \nmid a$, then
$w_1(a p) = p \, w_1(a) + a$. -/
theorem primePowerCofactorSum_mul_prime {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hpa : ¬ p ∣ a) :
    primePowerCofactorSum (a * p) = p * primePowerCofactorSum a + a := by
  rw [primePowerCofactorSum_mul_of_coprime ha hp.one_le (hp.coprime_iff_not_dvd.mpr hpa).symm,
    primePowerCofactorSum_prime hp, mul_one, add_comm]

/-! ### 3. Growth bounds and exact parity rigidity -/

/-- Pointwise upper bound $w_1(n) \le n \, \omega(n)$ for all $n : ℕ$. -/
theorem primePowerCofactorSum_le_mul_card_primeFactors (n : ℕ) :
    primePowerCofactorSum n ≤ n * n.primeFactors.card := by
  rw [primePowerCofactorSum]
  calc ∑ p ∈ n.primeFactors, n / p ^ (n.factorization p)
      ≤ ∑ _p ∈ n.primeFactors, n := Finset.sum_le_sum fun _ _ ↦ Nat.div_le_self _ _
    _ = n * n.primeFactors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Logarithmic upper bound $w_1(n) \le n \frac{\log n}{\log 2}$ for all $n \ge 1$. -/
theorem primePowerCofactorSum_le_mul_log_div_log_two {n : ℕ} (hn : 1 ≤ n) :
    (primePowerCofactorSum n : ℝ) ≤ (n : ℝ) * (Real.log n / Real.log 2) := by
  have h2pow : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hl := Real.log_le_log (by positivity)
      (by exact_mod_cast h2pow : (2 : ℝ) ^ n.primeFactors.card ≤ n)
    rwa [Real.log_pow] at hl
  calc (primePowerCofactorSum n : ℝ)
      ≤ (n : ℝ) * (n.primeFactors.card : ℝ) := by
        exact_mod_cast primePowerCofactorSum_le_mul_card_primeFactors n
    _ ≤ (n : ℝ) * (Real.log n / Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg n)

/-- Lower bound $n / 2 \le w_1(n)$ whenever $2 \parallel n$ (i.e. $2 \mid n$ and $\neg 4 \mid n$). -/
theorem half_le_primePowerCofactorSum_of_two_exact {n : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) :
    n / 2 ≤ primePowerCofactorSum n := by
  have hn0 : n ≠ 0 := fun h0 ↦ h4 (h0 ▸ dvd_zero 4)
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hfac1 : n.factorization 2 = 1 := by
    have hge1 : 1 ≤ n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2
    have hlt2 : ¬ 2 ≤ n.factorization 2 := fun hge2 ↦
      h4 (by simpa using (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mpr hge2)
    omega
  rw [primePowerCofactorSum]
  calc n / 2 = n / 2 ^ (n.factorization 2) := by rw [hfac1, pow_one]
    _ ≤ ∑ p ∈ n.primeFactors, n / p ^ (n.factorization p) :=
        Finset.single_le_sum (f := fun p ↦ n / p ^ (n.factorization p))
          (fun _ _ ↦ Nat.zero_le _) hmem

/-- **Exact Even-Input Parity Rigidity**: for every even positive integer $n \ge 2$,
$w_1(n)$ is strictly odd. -/
theorem odd_primePowerCofactorSum_of_even {n : ℕ} (hn : 1 ≤ n) (heven : 2 ∣ n) :
    Odd (primePowerCofactorSum n) := by
  have hn0 : n ≠ 0 := by omega
  let a := n.factorization 2
  have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 heven
  let m := n / 2 ^ a
  have hnm : 2 ^ a * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hnm; omega
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hcop : (2 ^ a).Coprime m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).pow_left a
  rw [← hnm, primePowerCofactorSum_mul_of_coprime (Nat.one_le_pow a 2 zero_lt_two) hm_pos hcop,
    primePowerCofactorSum_prime_pow Nat.prime_two ha_pos, mul_one]
  have h2_even : Even (2 ^ a * primePowerCofactorSum m) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨k, hk⟩
    rw [hk, pow_succ', mul_assoc]
    exact even_two_mul _
  have hm_odd' : Odd m := Nat.not_even_iff_odd.mp (fun h ↦ hm_odd (even_iff_two_dvd.mp h))
  exact h2_even.add_odd hm_odd'

/-- Every even value $v \in \mathrm{valueSet}(x)$ (including $v = 0 = w_1(1)$) is attained at an
odd integer $n \in [1, \lfloor x \rfloor_+]$. -/
theorem exists_odd_mem_of_even_mem_valueSet {x : ℝ} {v : ℕ}
    (hv : v ∈ valueSet x) (heven : Even v) :
    ∃ n ∈ Finset.Icc 1 ⌊x⌋₊, ¬ 2 ∣ n ∧ primePowerCofactorSum n = v := by
  rcases Finset.mem_image.mp hv with ⟨n, hnI, rfl⟩
  by_cases h2 : 2 ∣ n
  · exfalso
    exact (Nat.not_even_iff_odd.mpr
      (odd_primePowerCofactorSum_of_even (Finset.mem_Icc.mp hnI).1 h2)) heven
  · exact ⟨n, hnI, h2, rfl⟩


end TruthMines.ErdosPrimePowerCofactorValues
