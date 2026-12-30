module

public import TruthMines.Results.PowerTwists.Denominator
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Grouping primes in the denominator

For a valuation k, place its remainder in a single slot and
its quotient in the last slot. Thus the product of corrections
is m-free even if the denominator is very far from squarefree.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

variable {m : ℕ}

private def allocate (k : ℕ) (i : Fin m) :=
  (if place i = m then k/m else 0) + (if place i = k%m then 1 else 0)

private lemma at_place (f : Fin m → ℕ) {j : ℕ} (hj : 0 < j) (h : j ≤ m) (a : ℕ) :
    ∑ i : Fin m, f i * (if place i = j then a else 0) = f ⟨j-1,by omega⟩ * a := by
  let t : Fin m := ⟨j-1,by omega⟩
  have ht : place t = j := Nat.sub_add_cancel hj
  rw [sum_eq_single_of_mem t (mem_univ _) ?_,ite_eq_left ht]
  intro i _ hi
  rw [ite_eq_right (show place i ≠ j from fun he => hi
    (Fin.ext (Nat.succ.inj (he.trans ht.symm)))),mul_zero]

private lemma allocated (hm : 0 < m) (r k : ℕ) :
    (∑ i : Fin m, place i * allocate k i) = k ∧
    (∑ i : Fin m, padding r i * allocate k i) < m := by
  let t : Fin m := ⟨m-1,by omega⟩
  have ht : place t = m := Nat.sub_add_cancel hm
  have hp : padding r t = 0 := by simp [padding,ht]
  simp only [allocate,mul_add,sum_add_distrib,at_place _ hm le_rfl]
  rw [ht,hp,zero_mul,zero_add]
  rcases Nat.eq_zero_or_pos (k%m) with h|h
  · have hh (i : Fin m) : place i ≠ k%m := by rw [h]; exact (place_pos _).ne'
    simp only [ite_eq_right (hh _),mul_zero,sum_const_zero,add_zero]
    exact ⟨by simpa only [h,add_zero] using Nat.div_add_mod k m,hm⟩
  have hl := (Nat.mod_lt k hm).le
  rw [at_place _ h hl,at_place _ h hl,mul_one,mul_one]
  exact ⟨by change m*(k/m) + (k%m-1+1) = k; rw [Nat.sub_add_cancel h,Nat.div_add_mod],padding_lt ..⟩

private lemma make_slot (b : ℕ) (i : Fin m) : ∃ n : ℕ, 0 < n ∧
    ∀ p : ℕ, n.factorization p = allocate (b.factorization p) i := by
  have h₀ : allocate 0 i = 0 := by simp [allocate,(place_pos i).ne']
  let v := b.factorization.mapRange (fun k => allocate k i) h₀
  have hs (p : ℕ) (hp : p ∈ v.support) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (n := b) (Finsupp.support_mapRange hp)
  refine ⟨v.prod (· ^ ·),Nat.pos_of_ne_zero (Finsupp.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hs p hp).ne_zero),?_⟩
  intro p
  rw [Nat.factorization_prod_pow_eq_self hs]
  rfl

lemma slot_valuation {s : Fin m → ℕ} (hs : ∀ i, 0 < s i) (e : Fin m → ℕ) (p : ℕ) :
    (∏ i, s i ^ e i).factorization p = ∑ i, e i * (s i).factorization p := by
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hs i).ne')]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

theorem decompose (hm : 0 < m) (r : ℕ) {b : ℕ} (hb : b ≠ 0) :
    ∃ s : Fin m → ℕ, (∀ i, 0 < s i) ∧ denom s = b ∧ Free m (extra r s) := by
  choose s hs hv using make_slot (m := m) b
  refine ⟨s,hs,Nat.eq_of_factorization_eq (denom_pos hs).ne' hb ?_,?_⟩
  · intro p
    rw [denom,slot_valuation hs]
    simp only [hv]
    exact (allocated hm r _).1
  intro p hp
  have hl := (p.property.pow_dvd_iff_le_factorization (extra_pos r hs).ne').mp hp
  rw [extra,slot_valuation hs] at hl
  simp only [hv] at hl
  exact (allocated hm r _).2.not_ge hl

end PowerTwists
