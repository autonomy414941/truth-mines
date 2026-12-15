import TruthMines.PolynomialPowerFree.ChineseRemainder

/-!
# A finite sieve with an absolute error bound

Expand the excluded local factors over subsets of primes. The map
from subsets to squarefree moduli is injective, so each absolute
discrepancy is charged at most once.
-/

open Filter Polynomial Real Finset

noncomputable section

namespace PolynomialPowerFree

private lemma congruence_prod (F : ℤ[X]) (k n : ℕ) (s : Finset Nat.Primes) :
    congruence F (modulus s ^ k) n = ∏ p ∈ s, congruence F (p.val ^ k) n := by
  induction s using Finset.induction_on with
  | empty => simp [modulus, congruence]
  | @insert p s hp ih =>
    rw [prod_insert hp, ← ih, modulus_insert hp, mul_pow]
    have hc := (modulus_coprime hp).pow k k
    have hd : p.val^k * modulus s^k ∣ value F n ↔
        p.val^k ∣ value F n ∧ modulus s^k ∣ value F n :=
      ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
       fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [congruence, hd]
    split_ifs <;> simp_all

private lemma expand (w : Nat.Primes → ℝ) (s : Finset Nat.Primes) :
    ∏ p ∈ s, (1-w p) = ∑ t ∈ s.powerset, (-1 : ℝ)^#t * ∏ p ∈ t, w p := by
  simp only [sub_eq_add_neg, prod_one_add, prod_neg]

def localProduct (F : ℤ[X]) (k : ℕ) (s : Finset Nat.Primes) :=
  ∏ p ∈ s, (1 - frequency F k p.val)

def survives (F : ℤ[X]) (k n : ℕ) (s : Finset Nat.Primes) : ℝ :=
  if value F n = 0 then 0 else ∏ p ∈ s, (1 - congruence F (p.val ^ k) n)

def sifted (F : ℤ[X]) (k N : ℕ) (s : Finset Nat.Primes) :=
  ∑ n ∈ range N, survives F k n s

lemma local_expansion (F : ℤ[X]) (k : ℕ) (s : Finset Nat.Primes) :
    localProduct F k s = ∑ t ∈ s.powerset, (-1 : ℝ)^#t * frequency F k (modulus t) := by
  simp only [localProduct, frequency_prod]
  exact expand _ _

lemma sifted_expansion (F : ℤ[X]) (k N : ℕ) (s : Finset Nat.Primes) :
    sifted F k N s = ∑ t ∈ s.powerset, (-1 : ℝ)^#t * actual F k N (modulus t) := by
  simp only [sifted, actual, mul_sum]
  rw [sum_comm (s := s.powerset)]
  apply sum_congr rfl
  intro n _
  by_cases hn : value F n = 0
  · simp [hn, survives, hit]
  have he (m : ℕ) : hit F k m n = congruence F (m^k) n := by simp [hit, hn, congruence]
  simp only [survives, hn, ite_false, he, congruence_prod]
  exact expand _ _

theorem finite_sieve (F : ℤ[X]) (k N : ℕ) (s : Finset Nat.Primes)
    (hs : Summable (discrepancy F k N)) :
    |sifted F k N s - N * localProduct F k s| ≤ ∑' m, discrepancy F k N m := by
  rw [local_expansion, sifted_expansion, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (hs.sum_le_tsum (s.powerset.image modulus) (fun _ _ => abs_nonneg _))
  rw [sum_image modulus_injective.injOn]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm (N : ℝ), ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
  exact le_rfl

end PolynomialPowerFree
