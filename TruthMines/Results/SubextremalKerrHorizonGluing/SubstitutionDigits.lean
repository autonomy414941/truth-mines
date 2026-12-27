module

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Tactic.Ring

/-!
# Exact substitution by an integer with a checked coefficient bound
-/

@[expose] public section
namespace TruthMines.SubextremalKerrHorizonGluing.Substitution


/-- A relation between a value in a ring, an integer code and a cost.
Soundness is needed only when the integer is zero. Each new variable adds
one cost, bounding the absolute sum of the integer coefficients in it. -/
structure Test (R H : Type) [CommRing R] [CommSemiring H] where
  holds : R → ℤ → H → Prop
  small : H → Prop
  lower : ∀ {a b}, small (a+b) → small a
  zero : holds 0 0 0
  one : holds 1 1 1
  add : ∀ {x y a b c d}, holds x a c → holds y b d → holds (x+y) (a+b) (c+d)
  neg : ∀ {x a c}, holds x a c → holds (-x) (-a) c
  mul : ∀ {x y a b c d}, holds x a c → holds y b d → holds (x*y) (a*b) (c*d)
  sound : ∀ {x a c}, holds x a c → a = 0 → small c → x = 0

variable {R H : Type} [CommRing R] [CommSemiring H]

def integers (R : Type) [CommRing R] : Test R ℕ where
  holds x a _ := x = (a : R)
  small _ := True
  lower _ := trivial
  zero := by simp
  one := by simp
  add := by intros; simp_all
  neg := by intros; simp_all
  mul := by intros; simp_all
  sound := by intros; simp_all

variable (T : Test R H) (X : R) (B : ℕ)

/-- A finite sum of terms of degree below n. The coefficient relation may
itself be obtained by another substitution. -/
inductive Digits : ℕ → R → ℤ → ℕ × H → Prop
  | zero {n} : Digits n 0 0 0
  | mono {n j x a c} (hj : j < n) (hx : T.holds x a c) :
      Digits n (x*X^j) (a*(B : ℤ)^j) (a.natAbs,c)
  | add {n x y a b c d} (hx : Digits n x a c) (hy : Digits n y b d) :
      Digits n (x+y) (a+b) (c+d)

namespace Digits
variable {T X B} {n l : ℕ} {x y : R} {a b : ℤ} {c d : ℕ × H}

lemma widen (hx : Digits T X B n x a c) (h : n ≤ l) : Digits T X B l x a c := by
  induction hx with
  | zero => exact .zero
  | mono hj hx => exact .mono (lt_of_lt_of_le hj h) hx
  | add _ _ ih ik => exact .add ih ik

lemma neg (hx : Digits T X B n x a c) : Digits T X B n (-x) (-a) c := by
  induction hx with
  | zero => simpa using (Digits.zero (T := T) (X := X) (B := B))
  | mono hj hx => simpa [neg_mul] using (Digits.mono (T := T) (X := X) (B := B) hj (T.neg hx))
  | add _ _ ih ik => simpa only [neg_add] using ih.add ik

lemma mul_mono (hx : Digits T X B n x a c) {j : ℕ} {d : H} (hj : j < l)
    (hy : T.holds y b d) :
    Digits T X B (n+l) (x*(y*X^j)) (a*(b*(B : ℤ)^j)) (c*(b.natAbs,d)) := by
  induction hx with
  | zero => simp only [zero_mul]; exact .zero
  | @mono i x a c hi hx =>
    have h := Digits.mono (T := T) (X := X) (B := B)
      (Nat.add_lt_add hi hj) (T.mul hx hy)
    rw [pow_add, pow_add, Int.natAbs_mul] at h
    convert h using 1 <;> ring
  | add _ _ ih ik =>
    rw [add_mul, add_mul, add_mul]
    exact ih.add ik

lemma mul (hx : Digits T X B n x a c) (hy : Digits T X B l y b d) :
    Digits T X B (n+l) (x*y) (a*b) (c*d) := by
  induction hy with
  | zero => simp only [mul_zero]; exact .zero
  | mono hj hy => exact hx.mul_mono hj hy
  | add _ _ ih ik =>
    rw [mul_add, mul_add, mul_add]
    exact ih.add ik

end Digits

end TruthMines.SubextremalKerrHorizonGluing.Substitution
