module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionGrid

/-!
# Sparse arithmetic and exact zero tests
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


/-- A missing entry stands for a literal zero and propagates without
constructing a common denominator. -/
inductive Code where
  | zero
  | frac (a : Fraction Size)

namespace Code

instance : Zero Code := ⟨zero⟩
instance : One Code := ⟨frac ⟨1,0⟩⟩
instance : Add Code := ⟨fun a b =>
  match a,b with
  | zero, x => x
  | x, zero => x
  | frac x, frac y => frac (Fraction.add denominators x y)⟩

instance : Neg Code := ⟨fun a => match a with
  | zero => zero
  | frac x => frac x.neg⟩
instance : Sub Code := ⟨fun a b => a + -b⟩
instance : Mul Code := ⟨fun a b =>
  match a,b with
  | zero, _ => zero
  | _, zero => zero
  | frac x, frac y => frac (x.mul y)⟩

def coeff (n : Num) := frac ⟨n,0⟩
def nat (n : ℕ) := coeff (int n)

def single (i : Slot) : Exponents := fun j => if j = i then 1 else 0
def reciprocal (i : Slot) : Code := frac ⟨1, single i⟩

def check : Code → Bool
  | zero => true
  | frac a =>
      a.num.re == 0 && a.num.im == 0 &&
      decide (a.num.size.1 < bz) && decide (a.num.size.2.1 < bb) &&
      decide (a.num.size.2.2.1 < bm)

def represents (e : Data) (x : A) : Code → Prop
  | zero => x = 0
  | frac a => Encodes (basis e) x a

end Code

namespace Code.represents
variable {e : Data} {x y : A} {a b : Code}

lemma zero (e : Data) : represents e 0 0 := rfl
lemma one (e : Data) : represents e 1 1 := Encodes.num (Matches.one _)

lemma coeff {c : Num} (h : Matches (grid e) x c) :
    represents e x (Code.coeff c) := Encodes.num h

lemma nat (e : Data) (n : ℕ) : represents e (n:A) (Code.nat n) := by
  rw [← Int.cast_natCast]
  exact coeff (match_int e _)

lemma add (hx : represents e x a) (hy : represents e y b) : represents e (x+y) (a+b) := by
  cases a with
  | zero => rw [show x = 0 from hx, zero_add]; exact hy
  | frac a =>
    cases b with
    | zero => rw [show y = 0 from hy, add_zero]; exact hx
    | frac b => exact Encodes.add hx hy

lemma neg (hx : represents e x a) : represents e (-x) (-a) := by
  cases a with
  | zero => rw [show x = 0 from hx, neg_zero]; exact zero _
  | frac _ => exact Encodes.neg hx

lemma sub (hx : represents e x a) (hy : represents e y b) : represents e (x-y) (a-b) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma mul (hx : represents e x a) (hy : represents e y b) : represents e (x*y) (a*b) := by
  cases a with
  | zero => rw [show x = 0 from hx, zero_mul]; exact zero _
  | frac a =>
    cases b with
    | zero => rw [show y = 0 from hy, mul_zero]; exact zero _
    | frac b => exact Encodes.mul hx hy

lemma inverse (i : Slot) (hx : x * factors e i = 1) :
    represents e x (Code.reciprocal i) := by
  have he : factor (factors e) (Code.single i) = factors e i := by
    simp [factor, Code.single]
  change Matches (grid e) (x * factor (factors e) (Code.single i)) 1
  rw [he, hx]
  exact Matches.one _

theorem sound (hx : represents e x a) (ha : a.check = true) : x = 0 := by
  cases a with
  | zero => exact hx
  | frac a =>
    simp only [Code.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨⟨hr,hi⟩,hz⟩,hb⟩,hm⟩ := ha
    exact Encodes.sound hx hr hi ⟨hz,hb,hm,trivial⟩
end Code.represents

end TruthMines.SubextremalKerrHorizonGluing.Expansion
