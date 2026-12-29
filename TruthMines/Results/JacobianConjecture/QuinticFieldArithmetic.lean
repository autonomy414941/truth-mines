module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring


/-!
# Computable Integer Polynomial and Quintic Number-Ring Evaluators

Pure-kernel (`decide`-compatible, zero `native_decide`) arithmetic and evaluation homomorphisms for:

- `ZPoly := List Int`: univariate polynomials in `ℤ[x]` (little-endian).
- `ZPoly2 := List ZPoly`, `ZPoly3 := List ZPoly2`: multivariate polynomials in `ℤ[b₂][b₁][b₀]`.
- `ZPolyZ := List ZPoly3`: polynomials in `ℤ[b₂, b₁, b₀][z]` lifting to `Polynomial R`.
- `Qw`: elements of the quintic number ring `ℤ[w] / (w^5 - w^4 + 3 w^3 + 3 w^2 + 26)`.
- `QwPoly := List Qw`: univariate polynomials in `(ℤ[w] / (P_w))[z]` lifting to `Polynomial R`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConjecture

/-! ### 1. Univariate integer polynomials `ZPoly` -/

abbrev ZPoly := List Int

namespace ZPoly

def eval {R : Type*} [CommRing R] (x : R) : ZPoly → R
  | [] => 0
  | a :: as => (a : R) + x * eval x as

def add : ZPoly → ZPoly → ZPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: add as bs

def neg (p : ZPoly) : ZPoly :=
  p.map (- ·)

def sub (p q : ZPoly) : ZPoly :=
  add p (neg q)

def smul (c : Int) (p : ZPoly) : ZPoly :=
  p.map (c * ·)

def mul : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | a :: as, q => add (smul a q) (0 :: mul as q)

def isZero : ZPoly → Bool
  | [] => true
  | a :: as => (a == 0) && isZero as

@[simp]
theorem eval_nil {R : Type*} [CommRing R] (x : R) : eval x [] = 0 := rfl

@[simp]
theorem eval_cons {R : Type*} [CommRing R] (x : R) (a : Int) (as : ZPoly) :
    eval x (a :: as) = (a : R) + x * eval x as := rfl

theorem eval_add {R : Type*} [CommRing R] (x : R) (p q : ZPoly) :
    eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a as ih =>
      cases q with
      | nil => simp [add]
      | cons b bs =>
          simp only [add, eval_cons, Int.cast_add, ih]
          ring

theorem eval_neg {R : Type*} [CommRing R] (x : R) (p : ZPoly) :
    eval x (neg p) = -eval x p := by
  induction p with
  | nil => simp [neg]
  | cons a as ih =>
      simp only [neg, List.map_cons, eval_cons, Int.cast_neg]
      rw [show List.map (- ·) as = neg as from rfl, ih]
      ring

theorem eval_sub {R : Type*} [CommRing R] (x : R) (p q : ZPoly) :
    eval x (sub p q) = eval x p - eval x q := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_smul {R : Type*} [CommRing R] (x : R) (c : Int) (p : ZPoly) :
    eval x (smul c p) = (c : R) * eval x p := by
  induction p with
  | nil => simp [smul]
  | cons a as ih =>
      simp only [smul, List.map_cons, eval_cons, Int.cast_mul]
      rw [show List.map (c * ·) as = smul c as from rfl, ih]
      ring

theorem eval_mul {R : Type*} [CommRing R] (x : R) (p q : ZPoly) :
    eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mul]
  | cons a as ih =>
      simp only [mul, eval_add, eval_smul, eval_cons, Int.cast_zero, zero_add, ih]
      ring

theorem eval_eq_zero_of_isZero {R : Type*} [CommRing R] (x : R) {p : ZPoly}
    (h : isZero p = true) : eval x p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
      rw [eval_cons, h.1, Int.cast_zero, ih h.2, mul_zero, add_zero]

end ZPoly

/-! ### 2. Multivariate integer polynomials `ZPoly2` (`ℤ[b₂][b₁]`) and `ZPoly3` (`ℤ[b₂][b₁][b₀]`) -/

abbrev ZPoly2 := List ZPoly

namespace ZPoly2

def eval {R : Type*} [CommRing R] (b2 b1 : R) : ZPoly2 → R
  | [] => 0
  | a :: as => ZPoly.eval b2 a + b1 * eval b2 b1 as

def add : ZPoly2 → ZPoly2 → ZPoly2
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => ZPoly.add a b :: add as bs

def neg (p : ZPoly2) : ZPoly2 :=
  p.map ZPoly.neg

def sub (p q : ZPoly2) : ZPoly2 :=
  add p (neg q)

def smulZ (c : ZPoly) (p : ZPoly2) : ZPoly2 :=
  p.map (ZPoly.mul c)

def smulInt (c : Int) (p : ZPoly2) : ZPoly2 :=
  p.map (ZPoly.smul c)

def mul : ZPoly2 → ZPoly2 → ZPoly2
  | [], _ => []
  | a :: as, q => add (smulZ a q) ([] :: mul as q)

def isZero : ZPoly2 → Bool
  | [] => true
  | a :: as => ZPoly.isZero a && isZero as

@[simp]
theorem eval_nil {R : Type*} [CommRing R] (b2 b1 : R) : eval b2 b1 [] = 0 := rfl

@[simp]
theorem eval_cons {R : Type*} [CommRing R] (b2 b1 : R) (a : ZPoly) (as : ZPoly2) :
    eval b2 b1 (a :: as) = ZPoly.eval b2 a + b1 * eval b2 b1 as := rfl

theorem eval_add {R : Type*} [CommRing R] (b2 b1 : R) (p q : ZPoly2) :
    eval b2 b1 (add p q) = eval b2 b1 p + eval b2 b1 q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a as ih =>
      cases q with
      | nil => simp [add]
      | cons b bs =>
          simp only [add, eval_cons, ZPoly.eval_add, ih]
          ring

theorem eval_neg {R : Type*} [CommRing R] (b2 b1 : R) (p : ZPoly2) :
    eval b2 b1 (neg p) = -eval b2 b1 p := by
  induction p with
  | nil => simp [neg]
  | cons a as ih =>
      simp only [neg, List.map_cons, eval_cons, ZPoly.eval_neg]
      rw [show List.map ZPoly.neg as = neg as from rfl, ih]
      ring

theorem eval_sub {R : Type*} [CommRing R] (b2 b1 : R) (p q : ZPoly2) :
    eval b2 b1 (sub p q) = eval b2 b1 p - eval b2 b1 q := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_smulZ {R : Type*} [CommRing R] (b2 b1 : R) (c : ZPoly) (p : ZPoly2) :
    eval b2 b1 (smulZ c p) = ZPoly.eval b2 c * eval b2 b1 p := by
  induction p with
  | nil => simp [smulZ]
  | cons a as ih =>
      simp only [smulZ, List.map_cons, eval_cons, ZPoly.eval_mul]
      rw [show List.map (ZPoly.mul c) as = smulZ c as from rfl, ih]
      ring

theorem eval_smulInt {R : Type*} [CommRing R] (b2 b1 : R) (c : Int) (p : ZPoly2) :
    eval b2 b1 (smulInt c p) = (c : R) * eval b2 b1 p := by
  induction p with
  | nil => simp [smulInt]
  | cons a as ih =>
      simp only [smulInt, List.map_cons, eval_cons, ZPoly.eval_smul]
      rw [show List.map (ZPoly.smul c) as = smulInt c as from rfl, ih]
      ring

theorem eval_mul {R : Type*} [CommRing R] (b2 b1 : R) (p q : ZPoly2) :
    eval b2 b1 (mul p q) = eval b2 b1 p * eval b2 b1 q := by
  induction p with
  | nil => simp [mul]
  | cons a as ih =>
      simp only [mul, eval_add, eval_smulZ, eval_cons, ZPoly.eval_nil, zero_add, ih]
      ring

theorem eval_eq_zero_of_isZero {R : Type*} [CommRing R] (b2 b1 : R) {p : ZPoly2}
    (h : isZero p = true) : eval b2 b1 p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [isZero, Bool.and_eq_true] at h
      rw [eval_cons, ZPoly.eval_eq_zero_of_isZero b2 h.1, ih h.2, mul_zero, add_zero]

end ZPoly2

abbrev ZPoly3 := List ZPoly2

namespace ZPoly3

def eval {R : Type*} [CommRing R] (b2 b1 b0 : R) : ZPoly3 → R
  | [] => 0
  | a :: as => ZPoly2.eval b2 b1 a + b0 * eval b2 b1 b0 as

def add : ZPoly3 → ZPoly3 → ZPoly3
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => ZPoly2.add a b :: add as bs

def neg (p : ZPoly3) : ZPoly3 :=
  p.map ZPoly2.neg

def sub (p q : ZPoly3) : ZPoly3 :=
  add p (neg q)

def smul2 (c : ZPoly2) (p : ZPoly3) : ZPoly3 :=
  p.map (ZPoly2.mul c)

def smulZ (c : ZPoly) (p : ZPoly3) : ZPoly3 :=
  p.map (ZPoly2.smulZ c)

def smulInt (c : Int) (p : ZPoly3) : ZPoly3 :=
  p.map (ZPoly2.smulInt c)

def mul : ZPoly3 → ZPoly3 → ZPoly3
  | [], _ => []
  | a :: as, q => add (smul2 a q) ([] :: mul as q)

def shiftB1 : Nat → ZPoly3 → ZPoly3
  | 0, p => p
  | k + 1, p => shiftB1 k (p.map ([] :: ·))

def shiftB0 : Nat → ZPoly3 → ZPoly3
  | 0, p => p
  | k + 1, p => [] :: shiftB0 k p

def monomShift (e1 e0 : Nat) (p : ZPoly3) : ZPoly3 :=
  shiftB0 e0 (shiftB1 e1 p)

def dotZ : List ZPoly → List ZPoly3 → ZPoly3
  | [], _ => []
  | _, [] => []
  | v :: vs, p :: ps => add (smulZ v p) (dotZ vs ps)

def isZero : ZPoly3 → Bool
  | [] => true
  | a :: as => ZPoly2.isZero a && isZero as

@[simp]
theorem eval_nil {R : Type*} [CommRing R] (b2 b1 b0 : R) : eval b2 b1 b0 [] = 0 := rfl

@[simp]
theorem eval_cons {R : Type*} [CommRing R] (b2 b1 b0 : R) (a : ZPoly2) (as : ZPoly3) :
    eval b2 b1 b0 (a :: as) = ZPoly2.eval b2 b1 a + b0 * eval b2 b1 b0 as := rfl

theorem eval_add {R : Type*} [CommRing R] (b2 b1 b0 : R) (p q : ZPoly3) :
    eval b2 b1 b0 (add p q) = eval b2 b1 b0 p + eval b2 b1 b0 q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a as ih =>
      cases q with
      | nil => simp [add]
      | cons b bs =>
          simp only [add, eval_cons, ZPoly2.eval_add, ih]
          ring

theorem eval_neg {R : Type*} [CommRing R] (b2 b1 b0 : R) (p : ZPoly3) :
    eval b2 b1 b0 (neg p) = -eval b2 b1 b0 p := by
  induction p with
  | nil => simp [neg]
  | cons a as ih =>
      simp only [neg, List.map_cons, eval_cons, ZPoly2.eval_neg]
      rw [show List.map ZPoly2.neg as = neg as from rfl, ih]
      ring

theorem eval_sub {R : Type*} [CommRing R] (b2 b1 b0 : R) (p q : ZPoly3) :
    eval b2 b1 b0 (sub p q) = eval b2 b1 b0 p - eval b2 b1 b0 q := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_smul2 {R : Type*} [CommRing R] (b2 b1 b0 : R) (c : ZPoly2) (p : ZPoly3) :
    eval b2 b1 b0 (smul2 c p) = ZPoly2.eval b2 b1 c * eval b2 b1 b0 p := by
  induction p with
  | nil => simp [smul2]
  | cons a as ih =>
      simp only [smul2, List.map_cons, eval_cons, ZPoly2.eval_mul]
      rw [show List.map (ZPoly2.mul c) as = smul2 c as from rfl, ih]
      ring

theorem eval_smulZ {R : Type*} [CommRing R] (b2 b1 b0 : R) (c : ZPoly) (p : ZPoly3) :
    eval b2 b1 b0 (smulZ c p) = ZPoly.eval b2 c * eval b2 b1 b0 p := by
  induction p with
  | nil => simp [smulZ]
  | cons a as ih =>
      simp only [smulZ, List.map_cons, eval_cons, ZPoly2.eval_smulZ]
      rw [show List.map (ZPoly2.smulZ c) as = smulZ c as from rfl, ih]
      ring

theorem eval_smulInt {R : Type*} [CommRing R] (b2 b1 b0 : R) (c : Int) (p : ZPoly3) :
    eval b2 b1 b0 (smulInt c p) = (c : R) * eval b2 b1 b0 p := by
  induction p with
  | nil => simp [smulInt]
  | cons a as ih =>
      simp only [smulInt, List.map_cons, eval_cons, ZPoly2.eval_smulInt]
      rw [show List.map (ZPoly2.smulInt c) as = smulInt c as from rfl, ih]
      ring

theorem eval_mul {R : Type*} [CommRing R] (b2 b1 b0 : R) (p q : ZPoly3) :
    eval b2 b1 b0 (mul p q) = eval b2 b1 b0 p * eval b2 b1 b0 q := by
  induction p with
  | nil => simp [mul]
  | cons a as ih =>
      simp only [mul, eval_add, eval_smul2, eval_cons, ZPoly2.eval_nil, zero_add, ih]
      ring

theorem eval_map_cons_nil {R : Type*} [CommRing R] (b2 b1 b0 : R) (p : ZPoly3) :
    eval b2 b1 b0 (p.map ([] :: ·)) = b1 * eval b2 b1 b0 p := by
  induction p with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, eval_cons, ZPoly2.eval_cons, ZPoly.eval_nil, zero_add, ih]
      ring

theorem eval_shiftB1 {R : Type*} [CommRing R] (b2 b1 b0 : R) (e1 : Nat) (p : ZPoly3) :
    eval b2 b1 b0 (shiftB1 e1 p) = b1 ^ e1 * eval b2 b1 b0 p := by
  induction e1 generalizing p with
  | zero => simp [shiftB1]
  | succ k ih =>
      rw [shiftB1, ih, eval_map_cons_nil, pow_succ]
      ring

theorem eval_shiftB0 {R : Type*} [CommRing R] (b2 b1 b0 : R) (e0 : Nat) (p : ZPoly3) :
    eval b2 b1 b0 (shiftB0 e0 p) = b0 ^ e0 * eval b2 b1 b0 p := by
  induction e0 with
  | zero => simp [shiftB0]
  | succ k ih =>
      simp only [shiftB0, eval_cons, ZPoly2.eval_nil, zero_add, ih, pow_succ]
      ring

theorem eval_monomShift {R : Type*} [CommRing R] (b2 b1 b0 : R) (e1 e0 : Nat) (p : ZPoly3) :
    eval b2 b1 b0 (monomShift e1 e0 p) = b1 ^ e1 * b0 ^ e0 * eval b2 b1 b0 p := by
  rw [monomShift, eval_shiftB0, eval_shiftB1]
  ring

theorem eval_dotZ {R : Type*} [CommRing R] (b2 b1 b0 : R) :
    ∀ (vs : List ZPoly) (ps : List ZPoly3),
      eval b2 b1 b0 (dotZ vs ps) =
        ((List.zipWith (fun v p => ZPoly.eval b2 v * eval b2 b1 b0 p) vs ps).sum)
  | [], _ => by simp [dotZ]
  | _ :: _, [] => by simp [dotZ]
  | v :: vs, p :: ps => by
      simp [dotZ, eval_add, eval_smulZ, eval_dotZ b2 b1 b0 vs ps]

theorem eval_eq_zero_of_isZero {R : Type*} [CommRing R] (b2 b1 b0 : R) {p : ZPoly3}
    (h : isZero p = true) : eval b2 b1 b0 p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [isZero, Bool.and_eq_true] at h
      rw [eval_cons, ZPoly2.eval_eq_zero_of_isZero b2 b1 h.1, ih h.2, mul_zero, add_zero]

end ZPoly3

/-! ### 3. Univariate polynomials `ZPolyZ` over `ZPoly3` (`ℤ[b₂, b₁, b₀][z]`) -/

abbrev ZPolyZ := List ZPoly3

namespace ZPolyZ

noncomputable def toPoly {R : Type*} [CommRing R] (b2 b1 b0 : R) : ZPolyZ → Polynomial R
  | [] => 0
  | c :: cs => Polynomial.C (ZPoly3.eval b2 b1 b0 c) + Polynomial.X * toPoly b2 b1 b0 cs

def coeff : Nat → ZPolyZ → ZPoly3
  | _, [] => []
  | 0, c :: _ => c
  | m + 1, _ :: cs => coeff m cs

def add : ZPolyZ → ZPolyZ → ZPolyZ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => ZPoly3.add a b :: add as bs

def neg (p : ZPolyZ) : ZPolyZ :=
  p.map ZPoly3.neg

def sub (p q : ZPolyZ) : ZPolyZ :=
  add p (neg q)

def smul3 (c : ZPoly3) (p : ZPolyZ) : ZPolyZ :=
  p.map (ZPoly3.mul c)

def smulInt (c : Int) (p : ZPolyZ) : ZPolyZ :=
  p.map (ZPoly3.smulInt c)

def shiftX (p : ZPolyZ) : ZPolyZ :=
  [] :: p

def mul : ZPolyZ → ZPolyZ → ZPolyZ
  | [], _ => []
  | a :: as, q => add (smul3 a q) ([] :: mul as q)

def derivAux : Int → ZPolyZ → ZPolyZ
  | _, [] => []
  | k, c :: cs => ZPoly3.smulInt k c :: derivAux (k + 1) cs

def deriv : ZPolyZ → ZPolyZ
  | [] => []
  | _ :: cs => derivAux 1 cs

@[simp]
theorem toPoly_nil {R : Type*} [CommRing R] (b2 b1 b0 : R) : toPoly b2 b1 b0 [] = 0 := rfl

@[simp]
theorem toPoly_cons {R : Type*} [CommRing R] (b2 b1 b0 : R) (c : ZPoly3) (cs : ZPolyZ) :
    toPoly b2 b1 b0 (c :: cs) =
      Polynomial.C (ZPoly3.eval b2 b1 b0 c) + Polynomial.X * toPoly b2 b1 b0 cs := rfl

theorem coeff_toPoly {R : Type*} [CommRing R] (b2 b1 b0 : R) :
    ∀ (p : ZPolyZ) (m : Nat),
      (toPoly b2 b1 b0 p).coeff m = ZPoly3.eval b2 b1 b0 (coeff m p)
  | [], m => by simp [coeff]
  | c :: cs, 0 => by simp [coeff]
  | c :: cs, m + 1 => by
      simp [coeff, Polynomial.coeff_X_mul, coeff_toPoly b2 b1 b0 cs m]

theorem toPoly_add {R : Type*} [CommRing R] (b2 b1 b0 : R) (p q : ZPolyZ) :
    toPoly b2 b1 b0 (add p q) = toPoly b2 b1 b0 p + toPoly b2 b1 b0 q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a as ih =>
      cases q with
      | nil => simp [add]
      | cons b bs =>
          simp only [add, toPoly_cons, ZPoly3.eval_add, map_add, ih]
          ring

theorem toPoly_neg {R : Type*} [CommRing R] (b2 b1 b0 : R) (p : ZPolyZ) :
    toPoly b2 b1 b0 (neg p) = -toPoly b2 b1 b0 p := by
  induction p with
  | nil => simp [neg]
  | cons a as ih =>
      simp only [neg, List.map_cons, toPoly_cons, ZPoly3.eval_neg, map_neg]
      rw [show List.map ZPoly3.neg as = neg as from rfl, ih]
      ring

theorem toPoly_sub {R : Type*} [CommRing R] (b2 b1 b0 : R) (p q : ZPolyZ) :
    toPoly b2 b1 b0 (sub p q) = toPoly b2 b1 b0 p - toPoly b2 b1 b0 q := by
  rw [sub, toPoly_add, toPoly_neg, sub_eq_add_neg]

theorem toPoly_smul3 {R : Type*} [CommRing R] (b2 b1 b0 : R) (c : ZPoly3) (p : ZPolyZ) :
    toPoly b2 b1 b0 (smul3 c p) = Polynomial.C (ZPoly3.eval b2 b1 b0 c) * toPoly b2 b1 b0 p := by
  induction p with
  | nil => simp [smul3]
  | cons a as ih =>
      simp only [smul3, List.map_cons, toPoly_cons, ZPoly3.eval_mul, map_mul]
      rw [show List.map (ZPoly3.mul c) as = smul3 c as from rfl, ih]
      ring

theorem toPoly_smulInt {R : Type*} [CommRing R] (b2 b1 b0 : R) (c : Int) (p : ZPolyZ) :
    toPoly b2 b1 b0 (smulInt c p) = (c : Polynomial R) * toPoly b2 b1 b0 p := by
  induction p with
  | nil => simp [smulInt]
  | cons a as ih =>
      simp only [smulInt, List.map_cons, toPoly_cons, ZPoly3.eval_smulInt, map_mul, map_intCast]
      rw [show List.map (ZPoly3.smulInt c) as = smulInt c as from rfl, ih]
      ring

theorem toPoly_shiftX {R : Type*} [CommRing R] (b2 b1 b0 : R) (p : ZPolyZ) :
    toPoly b2 b1 b0 (shiftX p) = Polynomial.X * toPoly b2 b1 b0 p := by
  simp [shiftX]

theorem toPoly_mul {R : Type*} [CommRing R] (b2 b1 b0 : R) (p q : ZPolyZ) :
    toPoly b2 b1 b0 (mul p q) = toPoly b2 b1 b0 p * toPoly b2 b1 b0 q := by
  induction p with
  | nil => simp [mul]
  | cons a as ih =>
      simp only [mul, toPoly_add, toPoly_smul3, toPoly_cons, ZPoly3.eval_nil, map_zero,
        zero_add, ih]
      ring

private theorem toPoly_derivAux {R : Type*} [CommRing R] (b2 b1 b0 : R) :
    ∀ (cs : ZPolyZ) (k : Int),
      toPoly b2 b1 b0 (derivAux k cs) =
        (k : Polynomial R) * toPoly b2 b1 b0 cs +
          Polynomial.X * Polynomial.derivative (toPoly b2 b1 b0 cs)
  | [], _ => by simp [derivAux]
  | c :: cs, k => by
      simp only [derivAux, toPoly_cons, ZPoly3.eval_smulInt, map_mul, map_intCast,
        toPoly_derivAux b2 b1 b0 cs (k + 1), Int.cast_add, Int.cast_one, map_add,
        Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X]
      ring

theorem toPoly_deriv {R : Type*} [CommRing R] (b2 b1 b0 : R) :
    ∀ (p : ZPolyZ), toPoly b2 b1 b0 (deriv p) = Polynomial.derivative (toPoly b2 b1 b0 p)
  | [] => by simp [deriv]
  | c :: cs => by
      simp only [deriv, toPoly_cons, map_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        toPoly_derivAux b2 b1 b0 cs 1, Int.cast_one]

end ZPolyZ

/-! ### 4. Quintic number ring `Qw = ℤ[w] / (w^5 - w^4 + 3 w^3 + 3 w^2 + 26)` and `QwPoly` -/

structure Qw where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  deriving DecidableEq, Repr

namespace Qw

def zero : Qw := ⟨0, 0, 0, 0, 0⟩

def ofInt (n : Int) : Qw := ⟨n, 0, 0, 0, 0⟩

def varW : Qw := ⟨0, 1, 0, 0, 0⟩

def eval {R : Type*} [CommRing R] (w : R) (a : Qw) : R :=
  (a.c0 : R) + (a.c1 : R) * w + (a.c2 : R) * w ^ 2 + (a.c3 : R) * w ^ 3 + (a.c4 : R) * w ^ 4

def add (a b : Qw) : Qw :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩

def neg (a : Qw) : Qw :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩

def sub (a b : Qw) : Qw :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩

def smul (k : Int) (a : Qw) : Qw :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4⟩

/-- Multiplication in `ℤ[w] / (w^5 - w^4 + 3 w^3 + 3 w^2 + 26)` using
- `w^5 ≡ w^4 - 3 w^3 - 3 w^2 - 26`
- `w^6 ≡ -2 w^4 - 6 w^3 - 3 w^2 - 26 w - 26`
- `w^7 ≡ -8 w^4 + 3 w^3 - 20 w^2 - 26 w + 52`
- `w^8 ≡ -5 w^4 + 4 w^3 - 2 w^2 + 52 w + 208`. -/
def mul (a b : Qw) : Qw :=
  let d0 := a.c0 * b.c0
  let d1 := a.c0 * b.c1 + a.c1 * b.c0
  let d2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let d3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let d4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let d5 := a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1
  let d6 := a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2
  let d7 := a.c3 * b.c4 + a.c4 * b.c3
  let d8 := a.c4 * b.c4
  ⟨d0 - 26 * d5 - 26 * d6 + 52 * d7 + 208 * d8,
   d1 - 26 * d6 - 26 * d7 + 52 * d8,
   d2 - 3 * d5 - 3 * d6 - 20 * d7 - 2 * d8,
   d3 - 3 * d5 - 6 * d6 + 3 * d7 + 4 * d8,
   d4 + d5 - 2 * d6 - 8 * d7 - 5 * d8⟩

def pow (a : Qw) : Nat → Qw
  | 0 => ofInt 1
  | k + 1 => mul (pow a k) a

def dot : List Qw → List Qw → Qw
  | [], _ => zero
  | _, [] => zero
  | a :: as, b :: bs => add (mul a b) (dot as bs)

@[simp]
theorem eval_zero {R : Type*} [CommRing R] (w : R) : eval w zero = 0 := by
  simp [eval, zero]

@[simp]
theorem eval_ofInt {R : Type*} [CommRing R] (w : R) (n : Int) : eval w (ofInt n) = (n : R) := by
  simp [eval, ofInt]

@[simp]
theorem eval_varW {R : Type*} [CommRing R] (w : R) : eval w varW = w := by
  simp [eval, varW]

theorem eval_add {R : Type*} [CommRing R] (w : R) (a b : Qw) :
    eval w (add a b) = eval w a + eval w b := by
  simp only [eval, add, Int.cast_add]
  ring

theorem eval_neg {R : Type*} [CommRing R] (w : R) (a : Qw) :
    eval w (neg a) = -eval w a := by
  simp only [eval, neg, Int.cast_neg]
  ring

theorem eval_sub {R : Type*} [CommRing R] (w : R) (a b : Qw) :
    eval w (sub a b) = eval w a - eval w b := by
  simp only [eval, sub, Int.cast_sub]
  ring

theorem eval_smul {R : Type*} [CommRing R] (w : R) (k : Int) (a : Qw) :
    eval w (smul k a) = (k : R) * eval w a := by
  simp only [eval, smul, Int.cast_mul]
  ring

theorem eval_mul {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (a b : Qw) :
    eval w (mul a b) = eval w a * eval w b := by
  simp only [eval, mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    (-(a.c1 : R) * (b.c4 : R) - (a.c2 : R) * (b.c3 : R) -
      (a.c3 : R) * (b.c2 : R) - (a.c4 : R) * (b.c1 : R)
     + ((a.c2 : R) * (b.c4 : R) + (a.c3 : R) * (b.c3 : R) + (a.c4 : R) * (b.c2 : R)) * (-w - 1)
     + ((a.c3 : R) * (b.c4 : R) + (a.c4 : R) * (b.c3 : R)) * (-w ^ 2 - w + 2)
     + (a.c4 : R) * (b.c4 : R) * (-w ^ 3 - w ^ 2 + 2 * w + 8)) * hw

theorem eval_pow {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (a : Qw) :
    ∀ k : Nat, eval w (pow a k) = (eval w a) ^ k
  | 0 => by simp [pow]
  | k + 1 => by rw [pow, eval_mul hw, eval_pow hw a k, pow_succ]

theorem eval_dot {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) :
    ∀ (xs ys : List Qw),
      eval w (dot xs ys) = (List.zipWith (fun a b => eval w a * eval w b) xs ys).sum
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | a :: as, b :: bs => by
      simp [dot, eval_add, eval_mul hw, eval_dot hw as bs]

end Qw

abbrev QwPoly := List Qw

namespace QwPoly

noncomputable def toPoly {R : Type*} [CommRing R] (w : R) : QwPoly → Polynomial R
  | [] => 0
  | c :: cs => Polynomial.C (Qw.eval w c) + Polynomial.X * toPoly w cs

def coeff : Nat → QwPoly → Qw
  | _, [] => Qw.zero
  | 0, c :: _ => c
  | m + 1, _ :: cs => coeff m cs

def ofPolyCoeff (n : Nat) (f : Nat → Qw) : QwPoly :=
  (List.range n).map f

def add : QwPoly → QwPoly → QwPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => Qw.add a b :: add as bs

def neg (p : QwPoly) : QwPoly :=
  p.map Qw.neg

def sub (p q : QwPoly) : QwPoly :=
  add p (neg q)

def smulQw (c : Qw) (p : QwPoly) : QwPoly :=
  p.map (Qw.mul c)

def smulInt (c : Int) (p : QwPoly) : QwPoly :=
  p.map (Qw.smul c)

def shiftX (p : QwPoly) : QwPoly :=
  Qw.zero :: p

def mul : QwPoly → QwPoly → QwPoly
  | [], _ => []
  | a :: as, q => add (smulQw a q) (Qw.zero :: mul as q)

def derivAux : Int → QwPoly → QwPoly
  | _, [] => []
  | k, c :: cs => Qw.smul k c :: derivAux (k + 1) cs

def deriv : QwPoly → QwPoly
  | [] => []
  | _ :: cs => derivAux 1 cs

def isZero : QwPoly → Bool
  | [] => true
  | a :: as => (a == Qw.zero) && isZero as

@[simp]
theorem toPoly_nil {R : Type*} [CommRing R] (w : R) : toPoly w [] = 0 := rfl

@[simp]
theorem toPoly_cons {R : Type*} [CommRing R] (w : R) (c : Qw) (cs : QwPoly) :
    toPoly w (c :: cs) = Polynomial.C (Qw.eval w c) + Polynomial.X * toPoly w cs := rfl

theorem coeff_toPoly {R : Type*} [CommRing R] (w : R) :
    ∀ (p : QwPoly) (m : Nat),
      (toPoly w p).coeff m = Qw.eval w (coeff m p)
  | [], m => by simp [coeff]
  | c :: cs, 0 => by simp [coeff]
  | c :: cs, m + 1 => by
      simp [coeff, Polynomial.coeff_X_mul, coeff_toPoly w cs m]

theorem toPoly_add {R : Type*} [CommRing R] (w : R) (p q : QwPoly) :
    toPoly w (add p q) = toPoly w p + toPoly w q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a as ih =>
      cases q with
      | nil => simp [add]
      | cons b bs =>
          simp only [add, toPoly_cons, Qw.eval_add, map_add, ih]
          ring

theorem toPoly_neg {R : Type*} [CommRing R] (w : R) (p : QwPoly) :
    toPoly w (neg p) = -toPoly w p := by
  induction p with
  | nil => simp [neg]
  | cons a as ih =>
      simp only [neg, List.map_cons, toPoly_cons, Qw.eval_neg, map_neg]
      rw [show List.map Qw.neg as = neg as from rfl, ih]
      ring

theorem toPoly_sub {R : Type*} [CommRing R] (w : R) (p q : QwPoly) :
    toPoly w (sub p q) = toPoly w p - toPoly w q := by
  rw [sub, toPoly_add, toPoly_neg, sub_eq_add_neg]

theorem toPoly_smulQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (c : Qw) (p : QwPoly) :
    toPoly w (smulQw c p) = Polynomial.C (Qw.eval w c) * toPoly w p := by
  induction p with
  | nil => simp [smulQw]
  | cons a as ih =>
      simp only [smulQw, List.map_cons, toPoly_cons, Qw.eval_mul hw, map_mul]
      rw [show List.map (Qw.mul c) as = smulQw c as from rfl, ih]
      ring

theorem toPoly_smulInt {R : Type*} [CommRing R] (w : R) (c : Int) (p : QwPoly) :
    toPoly w (smulInt c p) = (c : Polynomial R) * toPoly w p := by
  induction p with
  | nil => simp [smulInt]
  | cons a as ih =>
      simp only [smulInt, List.map_cons, toPoly_cons, Qw.eval_smul, map_mul, map_intCast]
      rw [show List.map (Qw.smul c) as = smulInt c as from rfl, ih]
      ring

theorem toPoly_shiftX {R : Type*} [CommRing R] (w : R) (p : QwPoly) :
    toPoly w (shiftX p) = Polynomial.X * toPoly w p := by
  simp [shiftX]

theorem toPoly_mul {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (p q : QwPoly) :
    toPoly w (mul p q) = toPoly w p * toPoly w q := by
  induction p with
  | nil => simp [mul]
  | cons a as ih =>
      simp only [mul, toPoly_add, toPoly_smulQw hw, toPoly_cons, Qw.eval_zero, map_zero,
        zero_add, ih]
      ring

private theorem toPoly_derivAux {R : Type*} [CommRing R] (w : R) :
    ∀ (cs : QwPoly) (k : Int),
      toPoly w (derivAux k cs) =
        (k : Polynomial R) * toPoly w cs +
          Polynomial.X * Polynomial.derivative (toPoly w cs)
  | [], _ => by simp [derivAux]
  | c :: cs, k => by
      simp only [derivAux, toPoly_cons, Qw.eval_smul, map_mul, map_intCast,
        toPoly_derivAux w cs (k + 1), Int.cast_add, Int.cast_one, map_add,
        Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X]
      ring

theorem toPoly_deriv {R : Type*} [CommRing R] (w : R) :
    ∀ (p : QwPoly), toPoly w (deriv p) = Polynomial.derivative (toPoly w p)
  | [] => by simp [deriv]
  | c :: cs => by
      simp only [deriv, toPoly_cons, map_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        toPoly_derivAux w cs 1, Int.cast_one]

theorem toPoly_eq_zero_of_isZero {R : Type*} [CommRing R] (w : R) {p : QwPoly}
    (h : isZero p = true) : toPoly w p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
      rw [toPoly_cons, h.1, Qw.eval_zero, map_zero, ih h.2, mul_zero, add_zero]

end QwPoly

end TruthMines.JacobianConjecture
