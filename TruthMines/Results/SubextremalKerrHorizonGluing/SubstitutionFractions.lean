module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubstitutionGaussian
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Exact fractions with a fixed family of denominator factors
-/

@[expose] public section
namespace TruthMines.SubextremalKerrHorizonGluing.Substitution


abbrev Slot := Fin 7
abbrev Exponents := Slot → ℕ
abbrev Factors (H : Type) := Slot → Number H

variable {R H : Type} [CommRing R] [CommSemiring H]

/-- Only the powers of the factors need to be carried along. The factors need
not be distinct or irreducible. -/
structure Basis (P : Plane R H) (L : Factors H) where
  val : Slot → R
  regular : ∀ i, IsUnit (val i)
  code : ∀ i, Matches P (val i) (L i)

structure Fraction (H : Type) where
  num : Number H
  den : Exponents

def factorCode (L : Factors H) (d : Exponents) : Number H :=
  let q := fun i => (L i).power (d i)
  q 0 * q 1 * q 2 * q 3 * q 4 * q 5 * q 6

def factor (u : Slot → R) (d : Exponents) : R := ∏ i, u i ^ d i

lemma factor_zero (u : Slot → R) : factor u 0 = 1 := by simp [factor]

lemma factor_add (u : Slot → R) (a b : Exponents) :
    factor u (a+b) = factor u a * factor u b := by
  simp [factor, pow_add, Finset.prod_mul_distrib]

lemma factor_sub (u : Slot → R) {a b : Exponents} (h : a ≤ b) :
    factor u a * factor u (b-a) = factor u b := by
  rw [← factor_add, show a+(b-a) = b from funext (fun i => Nat.add_sub_of_le (h i))]

namespace Fraction

def neg (a : Fraction H) : Fraction H := ⟨-a.num,a.den⟩

def mul (a b : Fraction H) : Fraction H := ⟨a.num*b.num,a.den+b.den⟩

def add (L : Factors H) (a b : Fraction H) : Fraction H :=
  let d := fun i => max (a.den i) (b.den i)
  ⟨a.num * factorCode L (d-a.den) + b.num * factorCode L (d-b.den), d⟩

end Fraction

variable {P : Plane R H} {L : Factors H} (B : Basis P L)

lemma Basis.factor_unit (d : Exponents) : IsUnit (factor B.val d) := by
  exact IsUnit.prod_iff.mpr fun i _ => (B.regular i).pow _

lemma Basis.factor_code (d : Exponents) : Matches P (factor B.val d) (factorCode L d) := by
  have h := fun i => (B.code i).pow (d i)
  have ht := ((((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).mul (h 4)).mul (h 5)).mul (h 6)
  rw [show factor B.val d = B.val 0 ^ d 0 * B.val 1 ^ d 1 * B.val 2 ^ d 2 *
      B.val 3 ^ d 3 * B.val 4 ^ d 4 * B.val 5 ^ d 5 * B.val 6 ^ d 6 by
    simp [factor, Slot, Fin.prod_univ_succ, mul_assoc]]
  exact ht

def Encodes (x : R) (a : Fraction H) : Prop :=
  Matches P (x * factor B.val a.den) a.num

namespace Encodes
variable {B} {x y : R} {a b : Fraction H}

lemma num {n : Number H} (hx : Matches P x n) : Encodes B x ⟨n,0⟩ := by
  simpa [Encodes, factor_zero] using hx

lemma neg (hx : Encodes B x a) : Encodes B (-x) a.neg := by
  unfold Encodes Fraction.neg
  simp only [neg_mul]
  exact Matches.neg hx

lemma mul (hx : Encodes B x a) (hy : Encodes B y b) :
    Encodes B (x*y) (a.mul b) := by
  unfold Encodes Fraction.mul
  simp only [factor_add, mul_mul_mul_comm x y]
  exact Matches.mul hx hy

lemma scale (hx : Encodes B x a) {d : Exponents} (hd : a.den ≤ d) :
    Matches P (x * factor B.val d) (a.num * factorCode L (d-a.den)) := by
  have h := Matches.mul hx (B.factor_code (d-a.den))
  rwa [mul_assoc, factor_sub _ hd] at h

lemma add (hx : Encodes B x a) (hy : Encodes B y b) :
    Encodes B (x+y) (Fraction.add L a b) := by
  unfold Encodes Fraction.add
  dsimp only
  rw [add_mul]
  exact (hx.scale (fun _ => Nat.le_max_left _ _)).add
    (hy.scale (fun _ => Nat.le_max_right _ _))

lemma sound (hx : Encodes B x a) (hr : a.num.re = 0) (hi : a.num.im = 0)
    (hc : P.test.small a.num.size) : x = 0 :=
  (B.factor_unit _).mul_left_eq_zero.mp (Matches.sound hx hr hi hc)

end Encodes

end TruthMines.SubextremalKerrHorizonGluing.Substitution
