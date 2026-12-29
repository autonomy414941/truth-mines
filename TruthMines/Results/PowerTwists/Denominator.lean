module

public import TruthMines.Results.PowerTwists.Statement
public import TruthMines.Results.PowerTwists.Classes

/-!
# Denominator exponents

Slot i carries primes to the exponent e = i+1. The last slot
can absorb an arbitrary m-th power. The correction exponent
is the least nonnegative residue of −r e modulo m.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {m : ℕ}

lemma place_pos (i : Fin m) : 0 < place i := Nat.succ_pos _

lemma place_le (i : Fin m) : place i ≤ m := i.isLt

lemma padding_lt (r : ℕ) (i : Fin m) : padding r i < m :=
  Nat.mod_lt _ (i.pos)

lemma padded (r : ℕ) (i : Fin m) : m ∣ r * place i + padding r i := by
  rw [Nat.dvd_iff_mod_eq_zero,padding,Nat.add_mod_mod,← Nat.mod_add_mod,
    Nat.add_sub_of_le (Nat.mod_lt _ i.pos).le,Nat.mod_self]

lemma short_slot {r : ℕ} {i : Fin m} (h : padding r i = 0) : m ≤ place i * m.gcd r := by
  have hd := padded r i
  rw [h,add_zero] at hd
  rw [mul_comm,← Nat.gcd_mul_right]
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos i.pos (place_pos _)))
    (Nat.dvd_gcd (dvd_mul_right ..) hd)

def denom (s : Fin m → ℕ) := ∏ i, s i ^ place i

def extra (r : ℕ) (s : Fin m → ℕ) := ∏ i, s i ^ padding r i

def bare (r : ℕ) (s : Fin m → ℕ) := ∏ i, if padding r i = 0 then s i else 1

lemma denom_pos {s : Fin m → ℕ} (hs : ∀ i, 0 < s i) : 0 < denom s :=
  prod_pos fun i _ => pow_pos (hs i) _

lemma extra_pos (r : ℕ) {s : Fin m → ℕ} (hs : ∀ i, 0 < s i) : 0 < extra r s :=
  prod_pos fun i _ => pow_pos (hs i) _

lemma bare_pos (r : ℕ) {s : Fin m → ℕ} (hs : ∀ i, 0 < s i) : 0 < bare r s :=
  prod_pos fun i _ => by split <;> [exact hs i; exact Nat.zero_lt_one]

lemma extra_dvd (r : ℕ) (s : Fin m → ℕ) : extra r s ∣ denom s ^ m := by
  rw [denom,← prod_pow,extra]
  apply prod_dvd_prod_of_dvd
  intro i _
  rw [← pow_mul]
  exact pow_dvd_pow _ ((padding_lt r i).le.trans (Nat.le_mul_of_pos_left _ (place_pos _)))

lemma denom_dvd (s : Fin m → ℕ) : denom s ∣ (∏ i, s i)^m := by
  rw [denom,← prod_pow]
  exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (place_le i)

lemma exposed (r : ℕ) (s : Fin m → ℕ) : (∏ i, s i) ∣ bare r s * extra r s := by
  rw [bare,extra,← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro i _
  split
  · exact dvd_mul_right ..
  · rename_i h; rw [one_mul]; exact dvd_pow_self _ h

lemma bare_dvd (r : ℕ) (s : Fin m → ℕ) : bare r s ^ m ∣ denom s ^ m.gcd r := by
  rw [bare,denom,← prod_pow,← prod_pow]
  apply prod_dvd_prod_of_dvd
  intro i _
  rw [← pow_mul]
  split
  · rename_i h; exact pow_dvd_pow _ (short_slot h)
  · simp

lemma complete_power (r : ℕ) {s : Fin m → ℕ} (hs : ∀ i, 0 < s i) :
    ∃ z : ℕ, 0 < z ∧ denom s ^ r * extra r s = z ^ m := by
  choose k hk using (fun i : Fin m => padded r i)
  refine ⟨∏ i, s i ^ k i,prod_pos (fun i _ => pow_pos (hs i) _),?_⟩
  rw [denom,extra,← prod_pow,← prod_mul_distrib,← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul,← pow_add,mul_comm (place i),hk i,mul_comm m, pow_mul]

end PowerTwists
