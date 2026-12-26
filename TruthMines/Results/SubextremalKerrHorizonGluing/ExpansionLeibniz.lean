module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionCode
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEulerAlgebra
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Derivatives and finite sums for the coefficient calculation
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open Finset

def higher (n : ℕ) (f : A) := D^[n] f

@[simp] lemma higher_zero (f : A) : higher 0 f = f := rfl

lemma higher_succ (n : ℕ) (f : A) : higher (n+1) f = D (higher n f) :=
  Function.iterate_succ_apply' _ _ _

lemma higher_shift (n : ℕ) (f : A) : higher (n+1) f = higher n (D f) :=
  Function.iterate_succ_apply _ _ _

@[simp] lemma higher_vanish (n : ℕ) : higher n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [higher_succ, ih, D_zero]

lemma higher_add (n : ℕ) (x y : A) : higher n (x+y) = higher n x + higher n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [higher_succ, ih, D_add]

lemma higher_neg (n : ℕ) (x : A) : higher n (-x) = -higher n x := by
  have h := higher_add n x (-x)
  simpa using (eq_neg_of_add_eq_zero_left (show higher n (-x)+higher n x = 0 by
    rw [add_comm, ← h, add_neg_cancel, higher_vanish]))

lemma D_sum {ι : Type} (s : Finset ι) (f : ι → A) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, D_add, ih, sum_insert ha]

lemma leibniz (n : ℕ) (x y : A) :
    higher n (x*y) = ∑ i ∈ range (n+1), (n.choose i : A) * higher i x * higher (n-i) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [higher_succ, ih, D_sum]
    simp only [D_mul, D_nat, zero_mul, zero_add, ← higher_succ, sum_add_distrib]
    rw [sum_range_succ' (fun i => ((n+1).choose i:A)*higher i x*higher (n+1-i) y),
      sum_range_succ' (fun i => (n.choose i:A)*higher i x*higher (n-i+1) y)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.add_sub_add_right]
    rw [sum_range_succ (fun i => (n.choose (i+1):A)*higher (i+1) x*higher (n-i) y)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, add_assoc]
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [show n-(i+1)+1 = n-i by have := mem_range.mp hi; omega]

/-- A sharing-friendly fold for zero testing in the kernel. -/
def total {R : Type} [Add R] [Zero R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | j+1 => total f j + f j

lemma code_sum {e : Data} (n : ℕ) {f : ℕ → A} {c : ℕ → Code}
    (hf : ∀ i < n, Code.represents e (f i) (c i)) :
    Code.represents e (∑ i ∈ range n, f i) (total c n) := by
  induction n with
  | zero => rw [sum_range_zero]; exact Code.represents.zero _
  | succ n ih =>
    rw [sum_range_succ, total]
    exact (ih (fun i hi => hf i (by omega))).add (hf n (by omega))

def chooseScale (n i : ℕ) (a : Code) : Code :=
  if n.choose i = 1 then a else Code.nat (n.choose i) * a

lemma match_choose {e : Data} {x : A} {a : Code}
    (hx : Code.represents e x a) (n i : ℕ) :
    Code.represents e ((n.choose i:A)*x) (chooseScale n i a) := by
  unfold chooseScale
  split
  · rename_i h
    rwa [h, Nat.cast_one, one_mul]
  · exact (Code.represents.nat e _).mul hx

/-- A derivative of order zero or one does not require a binomial sum. -/
def product (a b : ℕ → Code) : ℕ → Code
  | 0 => a 0*b 0
  | 1 => a 0*b 1 + a 1*b 0
  | n+2 => total (fun i => chooseScale (n+2) i (a i) * b (n+2-i)) (n+3)

lemma product_eq (a b : ℕ → Code) (n : ℕ) : product a b n =
    total (fun i => chooseScale n i (a i) * b (n-i)) (n+1) := by
  rcases n with _|_|n <;> rfl

end TruthMines.SubextremalKerrHorizonGluing.Expansion
