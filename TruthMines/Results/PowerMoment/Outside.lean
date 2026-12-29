module

public import TruthMines.Results.PowerMoment.Support

/-! # Primes outside the coefficient support -/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory ABC.Effective AbcCounting
  Vojta.Unbounded.LinearForms
open scoped Classical
noncomputable section
namespace PowerMoment

/-- Outside a common exceptional set of primes, suppose every prime
divisor occurs with multiplicity at least three. -/
theorem outside {t : RawTriple} (ht : Admissible t) {D : ℕ} (hD : 0 < D)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ D →
      p ∣ t.1 * t.2.1 * t.2.2 → p^3 ∣ t.1 * t.2.1 * t.2.2) :
    ∃ R : ℕ, 0 < R ∧ rad t ∣ D * R ∧ R ≤ t.2.2 := by
  let n := t.1 * t.2.1 * t.2.2
  have hn : n ≠ 0 := (Nat.mul_pos (Nat.mul_pos ht.1 ht.2.1)
    (AbcCounting.sum_pos ht)).ne'
  let s := n.primeFactors.filter (fun p => ¬ p ∣ D)
  refine ⟨∏ p ∈ s, p,prod_pos (fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos),?_,?_⟩
  · rw [rad,ABC.radical_eq,Nat.radical_eq_prod_primeFactors,
      ← prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ∣ D)]
    refine mul_dvd_mul ?_ dvd_rfl
    have hs : n.primeFactors.filter (fun p => p ∣ D) ⊆ D.primeFactors := by
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hD.ne'⟩
    exact (prod_dvd_prod_of_subset _ _ (fun n => n) hs).trans (Nat.prod_primeFactors_dvd _)
  have hc : (∏ p ∈ s, p)^3 ∣ n := by
    have he := Nat.prod_factorization_pow_eq_self hn
    rw [Nat.prod_factorization_eq_prod_primeFactors] at he
    rw [← prod_pow,← he]
    refine (prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)).trans
      (prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p) (filter_subset _ _))
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact pow_dvd_pow _ ((hprime.pow_dvd_iff_le_factorization hn).mp
      (h p hprime hd (Nat.dvd_of_mem_primeFactors hp)))
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hc).trans
  have hsum := ht.2.2.1
  unfold n
  rw [pow_succ,sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))

end PowerMoment
