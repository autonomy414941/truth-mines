module

public import TruthMines.Results.SphericalPoints.Dihedral
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Data.Fintype.Prod

/-!
# The spherical signatures

Use a cyclic order on the three positions. Write `p` for the three
exponents and `n` for the corresponding degrees of the binary forms.
The common degree of the powers is `m`. Thus `∑ 1/p - 1 = 2/m`.
-/

@[expose] public section

namespace SphericalPoints

inductive Slot where
  | a | b | c
  deriving DecidableEq

namespace Slot

instance : Fintype Slot := ⟨{a,b,c}, by intro i; cases i <;> simp⟩

def next : Slot → Slot
  | a => b
  | b => c
  | c => a

def prev : Slot → Slot
  | a => c
  | b => a
  | c => b

@[simp] lemma next_next (i : Slot) : i.next.next = i.prev := by cases i <;> rfl
@[simp] lemma next_prev (i : Slot) : i.next.prev = i := by cases i <;> rfl
@[simp] lemma prev_prev (i : Slot) : i.prev.prev = i.next := by cases i <;> rfl
@[simp] lemma prev_next (i : Slot) : i.prev.next = i := by cases i <;> rfl

theorem casesOf (i j : Slot) : j = i ∨ j = i.next ∨ j = i.prev := by
  cases i <;> cases j <;> simp [next, prev]

end Slot

def vec {α : Type*} (x y z : α) : Slot → α
  | .a => x
  | .b => y
  | .c => z

def Terminates (n j k : ℕ) : Prop :=
  Table.Stops n j k ∨ (n = j ∧ k = 2) ∨ (n = k ∧ j = 2)

structure Signature where
  p : Slot → ℕ
  n : Slot → ℕ
  m : ℕ
  hp : ∀ i, 2 ≤ p i
  hn : ∀ i, 2 ≤ n i
  product : ∀ i, n i * p i = m
  sum : n .a + n .b + n .c = m+2
  stop : ∀ i, Terminates (n i) (n i.next) (n i.prev)

namespace Signature

variable (s : Signature)

lemma balance (i : Slot) : s.n i + s.n i.next + s.n i.prev = s.m+2 := by
  have := s.sum
  cases i <;> simp only [Slot.next, Slot.prev] <;> omega

lemma hm : 4 ≤ s.m := by
  rw [← s.product .a]
  exact Nat.mul_le_mul (s.hn _) (s.hp _)

lemma ppos (i : Slot) : 0 < s.p i := lt_of_lt_of_le (by decide : 0 < 2) (s.hp _)

lemma npos (i : Slot) : 0 < s.n i := lt_of_lt_of_le (by decide : 0 < 2) (s.hn _)

lemma prod_cast {R : Type*} [CommRing R] (i : Slot) :
    (s.n i : R) * s.p i = s.m := by rw [← Nat.cast_mul, s.product]

lemma balance_cast {R : Type*} [CommRing R] (i : Slot) :
    (s.n i : R) + s.n i.next + s.n i.prev = s.m+2 := by
  rw [← Nat.cast_add, ← Nat.cast_add, s.balance, Nat.cast_add, Nat.cast_ofNat]

end Signature

end SphericalPoints
