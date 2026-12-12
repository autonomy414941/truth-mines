module

public import TruthMines.BookRamsey.Defects

/-!
# Encoding two-colour book Ramsey numbers
-/

@[expose] public section

namespace TruthMines.BookRamsey
open Finset

/-- Edges coloured true are red. The diagonal is unused. -/
structure Colouring (V : Type*) where
  edge : V → V → Bool
  sym : ∀ i j, edge i j = edge j i

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Colouring

variable (G : Colouring V)

/-- The pages of a monochromatic book with spine ij. -/
def pages (i j : V) := univ.filter fun k => k ≠ i ∧ k ≠ j ∧
  G.edge i k = G.edge i j ∧ G.edge j k = G.edge i j

def redDegree (i : V) := (univ.filter fun j => j ≠ i ∧ G.edge i j = true).card

/-- No red book of size a and no blue book of size a + 4. -/
def Avoids (a : ℕ) : Prop :=
  ∀ i j, i ≠ j → (G.pages i j).card < if G.edge i j then a else a+4

def deviation (a : ℕ) (i : V) : ℤ := G.redDegree i - 2*(a : ℤ) - 3

def shift (a : ℕ) (i j : V) : ℤ :=
  if j = i then 2 + 2 * G.deviation a i else if G.edge i j then 1 else -1

def unused (a : ℕ) (i j : V) : ℤ :=
  if j = i then 0 else (if G.edge i j then (a : ℤ)-1 else a+3) - (G.pages i j).card

theorem shift_sym (a : ℕ) (i j : V) : G.shift a i j = G.shift a j i := by
  by_cases h : i = j
  · subst j; rfl
  simp [shift, h, Ne.symm h, G.sym i j]

theorem unused_sym (a : ℕ) (i j : V) : G.unused a i j = G.unused a j i := by
  by_cases h : i = j
  · subst j; rfl
  have p : G.pages i j = G.pages j i := by
    ext k
    simp [pages, G.sym i j, and_comm, and_left_comm]
  simp [unused, h, Ne.symm h, G.sym i j, p]

theorem shift_row {a : ℕ} (size : Fintype.card V = 4*a+9) (i : V) :
    ∑ j, G.shift a i j = 4 * G.deviation a i := by
  have e (j : V) : G.shift a i j =
      (if j = i then 3 + 2 * G.deviation a i else 0) +
      (if j ≠ i ∧ G.edge i j = true then (2 : ℤ) else 0) - 1 := by
    by_cases h : j = i
    · simp [shift, h]; ring
    cases b : G.edge i j <;> simp [shift,h,b]
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
    ← sum_filter, sum_const, card_univ, size, nsmul_eq_mul, deviation, redDegree]
  push_cast
  ring

private theorem product {a : ℕ} {i j : V} (h : i ≠ j) (k : V) :
    G.shift a i k * G.shift a j k =
    (if k ∈ G.pages i j then (4 : ℤ) else 0) - 1 -
    G.shift a i j * (G.shift a i k + G.shift a j k) +
    (if k = i then 2 + G.shift a i j * (4 + 4*G.deviation a i) else 0) +
    (if k = j then 2 + G.shift a i j * (4 + 4*G.deviation a j) else 0) := by
  by_cases hi : k = i
  · subst k
    cases e : G.edge i j <;> simp [shift, pages, h, Ne.symm h, ← G.sym i j, e] <;> ring
  by_cases hj : k = j
  · subst k
    cases e : G.edge i j <;> simp [shift, pages, Ne.symm h, e] <;> ring
  cases e : G.edge i j <;> cases f : G.edge i k <;> cases g : G.edge j k <;>
    norm_num [shift, pages, Ne.symm h, e, f, g, hi, hj]

theorem shift_dot {a : ℕ} (size : Fintype.card V = 4*a+9) (i j : V) (h : i ≠ j) :
    ∑ k, G.shift a i k * G.shift a j k = -1 - 4 * G.unused a i j := by
  simp only [G.product (a := a) h, sum_add_distrib, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true, ← mul_sum, G.shift_row size, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, card_univ, nsmul_eq_mul, size]
  cases e : G.edge i j <;> simp only [shift, unused, Ne.symm h, e, Bool.false_eq_true,
    ite_false, ite_true] <;> push_cast <;> ring

def system {a : ℕ} (size : Fintype.card V = 4*a+9) (h : G.Avoids a) : System V where
  M := G.shift a
  y := G.deviation a
  D := G.unused a
  sym := G.shift_sym a
  sign i j hij := by simp [shift, Ne.symm hij]
  diag i := by simp [shift]
  row := G.shift_row size
  dsym := G.unused_sym a
  dnn i j := by
    by_cases he : j = i
    · simp [unused, he]
    have hi := h i j (Ne.symm he)
    cases e : G.edge i j <;> simp [unused, he, e] at hi ⊢ <;> omega
  dz i := by simp [unused]
  dot := G.shift_dot size

end Colouring
end TruthMines.BookRamsey
