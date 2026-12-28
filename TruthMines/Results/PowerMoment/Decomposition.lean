module

public import TruthMines.Results.PowerMoment.SimplePrimes

/-! # Factoring off the primes appearing with multiplicity one -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

def quad (e : ℕ) := (e - 3*(e%2))/2
def cube (e : ℕ) := if e ≤ 1 then 0 else e%2

def squarePart (n : ℕ) := ∏ p ∈ n.primeFactors, p^quad (n.factorization p)
def cubePart (n : ℕ) := ∏ p ∈ n.primeFactors, p^cube (n.factorization p)

lemma parts {n : ℕ} (hn : 0 < n) :
    good n * (squarePart n)^2 * (cubePart n)^3 = n := by
  have he := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at he
  refine Eq.trans ?_ he
  unfold good simple squarePart cubePart
  rw [prod_filter,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  have hd := h.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have heq := h.pow_dvd_iff_le_factorization (k := 2) hn.ne'
  rw [← pow_mul,← pow_mul]
  split_ifs with hs
  · rw [one_mul,← pow_add]
    congr 1
    unfold quad cube
    split <;> omega
  · have hu : n.factorization p = 1 := by omega
    rw [hu]
    norm_num [quad,cube]

lemma squarePart_pos (n : ℕ) : 0 < squarePart n :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma cubePart_pos (n : ℕ) : 0 < cubePart n :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

end PowerMoment
