import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-! # Positive triples, content and linear relations among powers -/

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

abbrev J := Fin 3
abbrev Triple := J → ℕ
abbrev Dirs := J → ℤ

def Box (B : ℕ) (x : Triple) := ∀ i, 0 < x i ∧ x i ≤ B

def Primitive (x : Triple) := ∀ d : ℕ, (∀ i, d ∣ x i) → d = 1

def sumPow (k : ℕ) (x : Triple) := ∑ i, x i ^ k

def Relation (k : ℕ) (x : Triple) (v : Dirs) :=
  (∀ i, v i ≠ 0) ∧ ∑ i, v i * (x i : ℤ)^(k - 1) = 0

def Long (k U : ℕ) (x : Triple) :=
  ∀ v, Relation k x v → ∃ j, U ≤ (v j).natAbs

def Curve (d a b c : ℕ) (x : Triple) :=
  a * x 0 ^ d + b * x 1 ^ d = c * x 2 ^ d

abbrev Conic := Curve 2

variable {x y : Triple} {B : ℕ}

lemma Long.one (k : ℕ) (x : Triple) : Long k 1 x :=
  fun _ h => ⟨0,Int.natAbs_pos.mpr (h.1 _)⟩

lemma eq_of_cross (hx : Box B x) (px : Primitive x) (py : Primitive y)
    (h : ∀ i, x i * y 2 = y i * x 2) : x = y := by
  let g := Nat.gcd (x 2) (y 2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (hx 2).1
  have hc : Nat.Coprime (x 2 / g) (y 2 / g) :=
    Nat.coprime_div_gcd_div_gcd hg
  have he (i) : x i * (y 2 / g) = y i * (x 2 / g) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_assoc,mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),h]
  have h₁ := px (x 2 / g) fun i => hc.dvd_of_dvd_mul_right
    (by rw [he]; exact dvd_mul_left _ _)
  have h₂ := py (y 2 / g) fun i => hc.symm.dvd_of_dvd_mul_right
    (by rw [← he]; exact dvd_mul_left _ _)
  funext i
  simpa only [h₁,h₂,mul_one] using he i

end PowerMoment
