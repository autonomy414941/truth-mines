module

public import TruthMines.Results.OddPerfectCubicGap.Basic
public import TruthMines.Results.OddPerfectPrimeMultiplicity.LinkingAndCollisions

/-!
# Isolating two prime powers in the divisor-sum identity

For a prime divisor of multiplicity one, Euler's theorem gives even
multiplicities at all other primes. Choose a prime `r` whose divisor
sum contains `q`. Remove the powers of `r` from all remaining divisor
sums and keep their product `W`.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open Finset OddPerfectPrimeMultiplicity
variable {N q : ℕ}

/-- The divisor sum of the exact prime power of `p` in `N` for prime `p`. -/
def block (N p : ℕ) := series p (N.factorization p+1)

theorem block_pos (N p : ℕ) : 0 < block N p := series_pos p (Nat.succ_pos _)

theorem not_dvd_block {p : ℕ} (hp : p.Prime) (N : ℕ) : ¬p ∣ block N p :=
  fun hd => hp.not_dvd_one (((series_mod_self p (N.factorization p)).dvd_iff dvd_rfl).mp hd)

theorem blocks (hN : IsOddPerfect N) : 2*N = ∏ p ∈ N.primeFactors, block N p := by
  rw [← hN.2,ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (oddPerfect_ne_zero hN)]
  simp only [mul_one,block,series]

theorem higher_power (hN : IsOddPerfect N) (hq : q ∈ N.primeFactors)
    (hf : 2 ≤ N.factorization q) : q^4 ≤ 2*N := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd : block N q ∣ 2*N := by rw [blocks hN]; exact dvd_prod_of_mem _ hq
  have hcop := (hp.coprime_iff_not_dvd.mpr (not_dvd_block hp N)).pow_left (N.factorization q)
  have h := hcop.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right (Nat.ordProj_dvd N q) 2) hd
  have hpos := oddPerfect_three_le hN
  calc
    _ = q^2 * q^2 := by ring
    _ ≤ q^N.factorization q * block N q := Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hf)
      ((Nat.pow_le_pow_right hp.pos hf).trans (series_large _ (by omega)).le)
    _ ≤ _ := Nat.le_of_dvd (by omega) h

/-- The selected incoming edge at a prime of multiplicity one. -/
structure Split (N q : ℕ) where
  r : ℕ
  S : ℕ
  perfect : IsOddPerfect N
  qmem : q ∈ N.primeFactors
  once : N.factorization q = 1
  rmem : r ∈ N.primeFactors
  rne : r ≠ q
  eqn : block N r = S*q

theorem exists_split (hN : IsOddPerfect N) (hq : q ∈ N.primeFactors)
    (hf : N.factorization q = 1) : Nonempty (Split N q) := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd : q ∣ ∏ p ∈ N.primeFactors, block N p := by
    rw [← blocks hN]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
  obtain ⟨r,hr,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hne : r ≠ q := by rintro rfl; exact not_dvd_block hp N hdiv
  obtain ⟨S,hS⟩ := hdiv
  exact ⟨⟨r,S,hN,hq,hf,hr,hne,hS.trans (mul_comm q S)⟩⟩

namespace Split
variable (X : Split N q)

def m := N.factorization X.r
def v := (q+1).factorization X.r
def others := (N.primeFactors.erase q).erase X.r
def a (p : ℕ) := (block N p).factorization X.r
def k (p : ℕ) := block N p / X.r ^ X.a p
def U := ∏ p ∈ X.others, p ^ N.factorization p
def W := ∏ p ∈ X.others, X.k p

include X

theorem primeQ : q.Prime := Nat.prime_of_mem_primeFactors X.qmem
theorem primeR : X.r.Prime := Nat.prime_of_mem_primeFactors X.rmem
theorem r3 : 3 ≤ X.r := (odd_prime_of_mem_primeFactors X.perfect.1 X.rmem).2.2
theorem rmem' : X.r ∈ N.primeFactors.erase q := mem_erase.mpr ⟨X.rne,X.rmem⟩
theorem hS : 0 < X.S := Nat.pos_of_mul_pos_right (X.eqn ▸ block_pos N X.r)
theorem hk (p : ℕ) : 0 < X.k p := Nat.ordCompl_pos _ (block_pos N p).ne'
theorem hW : 0 < X.W := prod_pos (fun p _ => X.hk p)

theorem other_even {p : ℕ} (hp : p ∈ N.primeFactors) (hne : p ≠ q) :
    Even (N.factorization p) ∧ 2 ≤ N.factorization p := by
  obtain ⟨q',-,-,-,-,-,he⟩ := euler_odd_perfect_form X.perfect
  have hqq : q = q' := by
    by_contra hn
    have := (he _ X.qmem hn).2
    have := X.once
    omega
  exact he _ hp (hqq ▸ hne)

theorem m2 : 2 ≤ X.m := (X.other_even X.rmem X.rne).2
theorem odd_length : Odd (X.m+1) := (X.other_even X.rmem X.rne).1.add_one

theorem block_q : block N q = q+1 := by
  unfold block
  rw [X.once]
  simp [series_succ]

theorem block_eq (p : ℕ) : block N p = X.k p * X.r^X.a p := by
  rw [mul_comm]
  exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem total : N = q * (X.r^X.m * X.U) := by
  have h := Nat.prod_primeFactors_pow_factorization (oddPerfect_ne_zero X.perfect)
  rw [← mul_prod_erase _ _ X.qmem,← mul_prod_erase _ _ X.rmem',X.once,pow_one] at h
  exact h

theorem supply : X.m = X.v + ∑ p ∈ X.others, X.a p := by
  have h : X.m = ∑ p ∈ N.primeFactors, X.a p := by
    unfold m
    refine (oddPerfect_factorization_eq_sum X.perfect X.primeR
      (by have := X.r3; omega)).trans (sum_congr rfl ?_)
    intro p hp
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    rfl
  have hq : X.a q = X.v := by unfold a; rw [X.block_q]; rfl
  have hr : X.a X.r = 0 := Nat.factorization_eq_zero_of_not_dvd (not_dvd_block X.primeR N)
  rw [← add_sum_erase _ _ X.qmem,← add_sum_erase _ _ X.rmem',hq,hr,zero_add] at h
  exact h

theorem balance : 2*X.r^X.v*X.U = (q+1)*X.S*X.W := by
  have h := blocks X.perfect
  rw [← mul_prod_erase _ _ X.qmem,← mul_prod_erase _ _ X.rmem',X.block_q,X.eqn] at h
  have hp : (∏ p ∈ X.others, block N p) = X.W * X.r^(∑ p ∈ X.others, X.a p) := by
    simp_rw [X.block_eq,prod_mul_distrib,prod_pow_eq_pow_sum]
    rfl
  change 2*N = (q+1)*(X.S*q*(∏ p ∈ X.others, block N p)) at h
  rw [hp] at h
  conv_lhs at h => rw [X.total,X.supply,pow_add]
  have hpos := Nat.mul_pos X.primeQ.pos (pow_pos X.primeR.pos (∑ p ∈ X.others, X.a p))
  apply Nat.eq_of_mul_eq_mul_left hpos
  linear_combination h

end Split
end TruthMines.Results.OddPerfectCubicGap
