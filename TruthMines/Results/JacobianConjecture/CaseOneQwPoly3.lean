module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.Defs
public import TruthMines.Results.JacobianConjecture.DarbouxBands
public import TruthMines.Results.JacobianConjecture.QuinticFieldArithmetic


/-!
# Three-Variable Quintic Number-Ring Polynomials `QwPoly3` and Computable Bracket Pairing

Pure-kernel (`decide`-compatible, zero `native_decide`) arithmetic and evaluation homomorphisms for
three-variable polynomials `QwPoly3` in `(ℤ[w] / (w^5 - w^4 + 3 w^3 + 3 w^2 + 26))[u₀, u₁, u₂]`,
together with the exact computable lattice-pair expansion `bracketPairsAt i j` of
`coeffXY (jacobianBracket P Q) i j` for polynomials supported in `inCaseOnePolygonP/Q`.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

/-! ### 1. Univariate `QwPoly1` (`Qw[u₀]`), bivariate `QwPoly2` (`Qw[u₀][u₁]`),
    and trivariate `QwPoly3` (`Qw[u₀, u₁][u₂]`) -/

abbrev QwPoly1 := List Qw

namespace QwPoly1

def eval {R : Type*} [CommRing R] (w u0 : R) : QwPoly1 → R
  | [] => 0
  | a :: as => Qw.eval w a + u0 * eval w u0 as

def add : QwPoly1 → QwPoly1 → QwPoly1
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => Qw.add a b :: add as bs

def neg (p : QwPoly1) : QwPoly1 :=
  p.map Qw.neg

def sub (p q : QwPoly1) : QwPoly1 :=
  add p (neg q)

def smulQw (c : Qw) (p : QwPoly1) : QwPoly1 :=
  p.map (Qw.mul c)

def smulInt (k : Int) (p : QwPoly1) : QwPoly1 :=
  p.map (Qw.smul k)

def mul : QwPoly1 → QwPoly1 → QwPoly1
  | [], _ => []
  | a :: as, q => add (smulQw a q) (Qw.zero :: mul as q)

def isZero : QwPoly1 → Bool
  | [] => true
  | a :: as => (a == Qw.zero) && isZero as

@[simp]
theorem eval_nil {R : Type*} [CommRing R] (w u0 : R) : eval w u0 [] = 0 := rfl

@[simp]
theorem eval_cons {R : Type*} [CommRing R] (w u0 : R) (a : Qw) (as : QwPoly1) :
    eval w u0 (a :: as) = Qw.eval w a + u0 * eval w u0 as := rfl

theorem eval_add {R : Type*} [CommRing R] (w u0 : R) (p q : QwPoly1) :
    eval w u0 (add p q) = eval w u0 p + eval w u0 q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a as ih =>
      cases q with
      | nil => simp [add]
      | cons b bs =>
          simp only [add, eval_cons, Qw.eval_add, ih]
          ring

theorem eval_neg {R : Type*} [CommRing R] (w u0 : R) (p : QwPoly1) :
    eval w u0 (neg p) = -eval w u0 p := by
  induction p with
  | nil => simp [neg]
  | cons a as ih =>
      simp only [neg, List.map_cons, eval_cons, Qw.eval_neg]
      rw [show List.map Qw.neg as = neg as from rfl, ih]
      ring

theorem eval_sub {R : Type*} [CommRing R] (w u0 : R) (p q : QwPoly1) :
    eval w u0 (sub p q) = eval w u0 p - eval w u0 q := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_smulQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 : R) (c : Qw) (p : QwPoly1) :
    eval w u0 (smulQw c p) = Qw.eval w c * eval w u0 p := by
  induction p with
  | nil => simp [smulQw]
  | cons a as ih =>
      simp only [smulQw, List.map_cons, eval_cons, Qw.eval_mul hw]
      rw [show List.map (Qw.mul c) as = smulQw c as from rfl, ih]
      ring

theorem eval_smulInt {R : Type*} [CommRing R] (w u0 : R) (k : Int) (p : QwPoly1) :
    eval w u0 (smulInt k p) = (k : R) * eval w u0 p := by
  induction p with
  | nil => simp [smulInt]
  | cons a as ih =>
      simp only [smulInt, List.map_cons, eval_cons, Qw.eval_smul]
      rw [show List.map (Qw.smul k) as = smulInt k as from rfl, ih]
      ring

theorem eval_mul {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 : R) (p q : QwPoly1) :
    eval w u0 (mul p q) = eval w u0 p * eval w u0 q := by
  induction p with
  | nil => simp [mul]
  | cons a as ih =>
      simp only [mul, eval_add, eval_smulQw hw, eval_cons, Qw.eval_zero, zero_add, ih]
      ring

theorem eval_eq_zero_of_isZero {R : Type*} [CommRing R] (w u0 : R) {p : QwPoly1}
    (h : isZero p = true) : eval w u0 p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
      rw [eval_cons, h.1, Qw.eval_zero, ih h.2, mul_zero, add_zero]

end QwPoly1

abbrev QwPoly2 := List QwPoly1

namespace QwPoly2

def eval {R : Type*} [CommRing R] (w u0 u1 : R) : QwPoly2 → R
  | [] => 0
  | a :: as => QwPoly1.eval w u0 a + u1 * eval w u0 u1 as

def add : QwPoly2 → QwPoly2 → QwPoly2
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => QwPoly1.add a b :: add as bs

def neg (p : QwPoly2) : QwPoly2 :=
  p.map QwPoly1.neg

def sub (p q : QwPoly2) : QwPoly2 :=
  add p (neg q)

def smul1 (c : QwPoly1) (p : QwPoly2) : QwPoly2 :=
  p.map (QwPoly1.mul c)

def smulQw (c : Qw) (p : QwPoly2) : QwPoly2 :=
  p.map (QwPoly1.smulQw c)

def smulInt (k : Int) (p : QwPoly2) : QwPoly2 :=
  p.map (QwPoly1.smulInt k)

def mul : QwPoly2 → QwPoly2 → QwPoly2
  | [], _ => []
  | a :: as, q => add (smul1 a q) ([] :: mul as q)

def isZero : QwPoly2 → Bool
  | [] => true
  | a :: as => QwPoly1.isZero a && isZero as

@[simp]
theorem eval_nil {R : Type*} [CommRing R] (w u0 u1 : R) : eval w u0 u1 [] = 0 := rfl

@[simp]
theorem eval_cons {R : Type*} [CommRing R] (w u0 u1 : R) (a : QwPoly1) (as : QwPoly2) :
    eval w u0 u1 (a :: as) = QwPoly1.eval w u0 a + u1 * eval w u0 u1 as := rfl

theorem eval_add {R : Type*} [CommRing R] (w u0 u1 : R) (p q : QwPoly2) :
    eval w u0 u1 (add p q) = eval w u0 u1 p + eval w u0 u1 q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a as ih =>
      cases q with
      | nil => simp [add]
      | cons b bs =>
          simp only [add, eval_cons, QwPoly1.eval_add, ih]
          ring

theorem eval_neg {R : Type*} [CommRing R] (w u0 u1 : R) (p : QwPoly2) :
    eval w u0 u1 (neg p) = -eval w u0 u1 p := by
  induction p with
  | nil => simp [neg]
  | cons a as ih =>
      simp only [neg, List.map_cons, eval_cons, QwPoly1.eval_neg]
      rw [show List.map QwPoly1.neg as = neg as from rfl, ih]
      ring

theorem eval_sub {R : Type*} [CommRing R] (w u0 u1 : R) (p q : QwPoly2) :
    eval w u0 u1 (sub p q) = eval w u0 u1 p - eval w u0 u1 q := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_smul1 {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 u1 : R) (c : QwPoly1) (p : QwPoly2) :
    eval w u0 u1 (smul1 c p) = QwPoly1.eval w u0 c * eval w u0 u1 p := by
  induction p with
  | nil => simp [smul1]
  | cons a as ih =>
      simp only [smul1, List.map_cons, eval_cons, QwPoly1.eval_mul hw]
      rw [show List.map (QwPoly1.mul c) as = smul1 c as from rfl, ih]
      ring

theorem eval_smulQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 u1 : R) (c : Qw) (p : QwPoly2) :
    eval w u0 u1 (smulQw c p) = Qw.eval w c * eval w u0 u1 p := by
  induction p with
  | nil => simp [smulQw]
  | cons a as ih =>
      simp only [smulQw, List.map_cons, eval_cons, QwPoly1.eval_smulQw hw]
      rw [show List.map (QwPoly1.smulQw c) as = smulQw c as from rfl, ih]
      ring

theorem eval_smulInt {R : Type*} [CommRing R] (w u0 u1 : R) (k : Int) (p : QwPoly2) :
    eval w u0 u1 (smulInt k p) = (k : R) * eval w u0 u1 p := by
  induction p with
  | nil => simp [smulInt]
  | cons a as ih =>
      simp only [smulInt, List.map_cons, eval_cons, QwPoly1.eval_smulInt]
      rw [show List.map (QwPoly1.smulInt k) as = smulInt k as from rfl, ih]
      ring

theorem eval_mul {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 u1 : R) (p q : QwPoly2) :
    eval w u0 u1 (mul p q) = eval w u0 u1 p * eval w u0 u1 q := by
  induction p with
  | nil => simp [mul]
  | cons a as ih =>
      simp only [mul, eval_add, eval_smul1 hw, eval_cons, QwPoly1.eval_nil, zero_add, ih]
      ring

theorem eval_eq_zero_of_isZero {R : Type*} [CommRing R] (w u0 u1 : R) {p : QwPoly2}
    (h : isZero p = true) : eval w u0 u1 p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [isZero, Bool.and_eq_true] at h
      rw [eval_cons, QwPoly1.eval_eq_zero_of_isZero w u0 h.1, ih h.2, mul_zero, add_zero]

end QwPoly2

abbrev QwPoly3 := List QwPoly2

namespace QwPoly3

def ofQw (c : Qw) : QwPoly3 := [[[c]]]

def ofInt (n : Int) : QwPoly3 := [[[Qw.ofInt n]]]

def eval {R : Type*} [CommRing R] (w u0 u1 u2 : R) : QwPoly3 → R
  | [] => 0
  | a :: as => QwPoly2.eval w u0 u1 a + u2 * eval w u0 u1 u2 as

def add : QwPoly3 → QwPoly3 → QwPoly3
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => QwPoly2.add a b :: add as bs

def neg (p : QwPoly3) : QwPoly3 :=
  p.map QwPoly2.neg

def sub (p q : QwPoly3) : QwPoly3 :=
  add p (neg q)

def smul2 (c : QwPoly2) (p : QwPoly3) : QwPoly3 :=
  p.map (QwPoly2.mul c)

def smulQw (c : Qw) (p : QwPoly3) : QwPoly3 :=
  p.map (QwPoly2.smulQw c)

def smulInt (k : Int) (p : QwPoly3) : QwPoly3 :=
  p.map (QwPoly2.smulInt k)

def mul : QwPoly3 → QwPoly3 → QwPoly3
  | [], _ => []
  | a :: as, q => add (smul2 a q) ([] :: mul as q)

def dot : List QwPoly3 → List QwPoly3 → QwPoly3
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => add (mul a b) (dot as bs)

def dotQw : List Qw → List QwPoly3 → QwPoly3
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => add (smulQw a b) (dotQw as bs)

def isZero : QwPoly3 → Bool
  | [] => true
  | a :: as => QwPoly2.isZero a && isZero as

@[simp]
theorem eval_nil {R : Type*} [CommRing R] (w u0 u1 u2 : R) : eval w u0 u1 u2 [] = 0 := rfl

@[simp]
theorem eval_cons {R : Type*} [CommRing R] (w u0 u1 u2 : R) (a : QwPoly2) (as : QwPoly3) :
    eval w u0 u1 u2 (a :: as) = QwPoly2.eval w u0 u1 a + u2 * eval w u0 u1 u2 as := rfl

@[simp]
theorem eval_ofQw {R : Type*} [CommRing R] (w u0 u1 u2 : R) (c : Qw) :
    eval w u0 u1 u2 (ofQw c) = Qw.eval w c := by
  simp [ofQw]

@[simp]
theorem eval_ofInt {R : Type*} [CommRing R] (w u0 u1 u2 : R) (n : Int) :
    eval w u0 u1 u2 (ofInt n) = (n : R) := by
  simp [ofInt]

theorem eval_add {R : Type*} [CommRing R] (w u0 u1 u2 : R) (p q : QwPoly3) :
    eval w u0 u1 u2 (add p q) = eval w u0 u1 u2 p + eval w u0 u1 u2 q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a as ih =>
      cases q with
      | nil => simp [add]
      | cons b bs =>
          simp only [add, eval_cons, QwPoly2.eval_add, ih]
          ring

theorem eval_neg {R : Type*} [CommRing R] (w u0 u1 u2 : R) (p : QwPoly3) :
    eval w u0 u1 u2 (neg p) = -eval w u0 u1 u2 p := by
  induction p with
  | nil => simp [neg]
  | cons a as ih =>
      simp only [neg, List.map_cons, eval_cons, QwPoly2.eval_neg]
      rw [show List.map QwPoly2.neg as = neg as from rfl, ih]
      ring

theorem eval_sub {R : Type*} [CommRing R] (w u0 u1 u2 : R) (p q : QwPoly3) :
    eval w u0 u1 u2 (sub p q) = eval w u0 u1 u2 p - eval w u0 u1 u2 q := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_smul2 {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 u1 u2 : R)
    (c : QwPoly2) (p : QwPoly3) :
    eval w u0 u1 u2 (smul2 c p) = QwPoly2.eval w u0 u1 c * eval w u0 u1 u2 p := by
  induction p with
  | nil => simp [smul2]
  | cons a as ih =>
      simp only [smul2, List.map_cons, eval_cons, QwPoly2.eval_mul hw]
      rw [show List.map (QwPoly2.mul c) as = smul2 c as from rfl, ih]
      ring

theorem eval_smulQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 u1 u2 : R)
    (c : Qw) (p : QwPoly3) :
    eval w u0 u1 u2 (smulQw c p) = Qw.eval w c * eval w u0 u1 u2 p := by
  induction p with
  | nil => simp [smulQw]
  | cons a as ih =>
      simp only [smulQw, List.map_cons, eval_cons, QwPoly2.eval_smulQw hw]
      rw [show List.map (QwPoly2.smulQw c) as = smulQw c as from rfl, ih]
      ring

theorem eval_smulInt {R : Type*} [CommRing R] (w u0 u1 u2 : R) (k : Int) (p : QwPoly3) :
    eval w u0 u1 u2 (smulInt k p) = (k : R) * eval w u0 u1 u2 p := by
  induction p with
  | nil => simp [smulInt]
  | cons a as ih =>
      simp only [smulInt, List.map_cons, eval_cons, QwPoly2.eval_smulInt]
      rw [show List.map (QwPoly2.smulInt k) as = smulInt k as from rfl, ih]
      ring

theorem eval_mul {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 u1 u2 : R) (p q : QwPoly3) :
    eval w u0 u1 u2 (mul p q) = eval w u0 u1 u2 p * eval w u0 u1 u2 q := by
  induction p with
  | nil => simp [mul]
  | cons a as ih =>
      simp only [mul, eval_add, eval_smul2 hw, eval_cons, QwPoly2.eval_nil, zero_add, ih]
      ring

theorem eval_dot {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 u1 u2 : R) :
    ∀ (ps qs : List QwPoly3),
      eval w u0 u1 u2 (dot ps qs) =
        (List.zipWith (fun p q => eval w u0 u1 u2 p * eval w u0 u1 u2 q) ps qs).sum
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | p :: ps, q :: qs => by
      simp [dot, eval_add, eval_mul hw, eval_dot hw u0 u1 u2 ps qs]

theorem eval_dotQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 u1 u2 : R) :
    ∀ (cs : List Qw) (ps : List QwPoly3),
      eval w u0 u1 u2 (dotQw cs ps) =
        (List.zipWith (fun c p => Qw.eval w c * eval w u0 u1 u2 p) cs ps).sum
  | [], _ => by simp [dotQw]
  | _ :: _, [] => by simp [dotQw]
  | c :: cs, p :: ps => by
      simp [dotQw, eval_add, eval_smulQw hw, eval_dotQw hw u0 u1 u2 cs ps]

theorem eval_eq_zero_of_isZero {R : Type*} [CommRing R] (w u0 u1 u2 : R) {p : QwPoly3}
    (h : isZero p = true) : eval w u0 u1 u2 p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [isZero, Bool.and_eq_true] at h
      rw [eval_cons, QwPoly2.eval_eq_zero_of_isZero w u0 u1 h.1, ih h.2, mul_zero, add_zero]

end QwPoly3

/-! ### 2. Computable Lattice-Pair Expansion of `coeffXY (jacobianBracket P Q) i j` -/

section ComputableBracketExpansion

def inCaseOnePBool (a b : ℕ) : Bool :=
  decide (a ≤ 8 ∧ b ≤ a + 8 ∧ 2 * a ≤ b + 2)

def inCaseOneQBool (c d : ℕ) : Bool :=
  decide (c ≤ 12 ∧ d ≤ c + 12 ∧ 2 * c ≤ d + 3 ∧ c ≤ 2 * d)

/-- Active non-collinear lattice pairs `((a, b), (c, d), a*d - b*c)` inside
`inCaseOnePolygonP × inCaseOnePolygonQ` contributing to `x^i y^j` in `[P, Q]`
(`a + c = i + 1`, `b + d = j + 1`, `a d - b c ≠ 0`). -/
def bracketPairsAt (i j : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ) × Int) :=
  (List.range (i + 2)).flatMap fun a =>
    (List.range (j + 2)).filterMap fun b =>
      let c := i + 1 - a
      let d := j + 1 - b
      let det : Int := (a : Int) * (d : Int) - (b : Int) * (c : Int)
      if inCaseOnePBool a b && inCaseOneQBool c d && decide (det ≠ 0) then
        some ((a, b), (c, d), det)
      else
        none

private theorem list_sum_filterMap_range {R : Type*} [AddCommMonoid R]
    (n : ℕ) (p : ℕ → Bool) (g : ℕ → R) :
    ((List.range n).filterMap (fun k => if p k then some (g k) else none)).sum =
      ∑ k ∈ Finset.range n, (if p k then g k else 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.filterMap_append, List.sum_append, ih, Finset.sum_range_succ]
      by_cases h : p m = true
      · simp [h]
      · simp [h]

private theorem list_sum_flatMap_range {R : Type*} [AddCommMonoid R]
    (n : ℕ) (f : ℕ → List R) :
    ((List.range n).flatMap f).sum = ∑ k ∈ Finset.range n, (f k).sum := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

private theorem sum_antidiagonal_xyExp {R : Type*} [AddCommMonoid R]
    (i j : ℕ) (F : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) → R) :
    ∑ p ∈ Finset.antidiagonal (xyExp i j), F p.1 p.2 =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        F (xyExp a b) (xyExp (i - a) (j - b)) := by
  classical
  let e : (ℕ × ℕ) ↪ (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    { toFun := fun ab => (xyExp ab.1 ab.2, xyExp (i - ab.1) (j - ab.2))
      inj' := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        have h1 := xyExp_inj (Prod.mk.inj h).1
        exact Prod.ext h1.1 h1.2 }
  have hmap :
      (Finset.range (i + 1) ×ˢ Finset.range (j + 1)).map e =
        Finset.antidiagonal (xyExp i j) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_map, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal,
      Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, heq⟩
      obtain ⟨hu, hv⟩ := Prod.mk.inj heq
      dsimp [e] at hu hv
      rw [← hu, ← hv, xyExp_add]
      congr 1 <;> omega
    · intro huv
      have h0 : u 0 + v 0 = i := by
        have h := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv
        simpa only [Finsupp.coe_add, Pi.add_apply, xyExp_zero] using h
      have h1 : u 1 + v 1 = j := by
        have h := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv
        simpa only [Finsupp.coe_add, Pi.add_apply, xyExp_one] using h
      have hv0 : v 0 = i - u 0 := by omega
      have hv1 : v 1 = j - u 1 := by omega
      refine ⟨u 0, u 1, ⟨by omega, by omega⟩, ?_⟩
      change (xyExp (u 0) (u 1), xyExp (i - u 0) (j - u 1)) = (u, v)
      refine Prod.ext (xyExp_eta u) ?_
      rw [← hv0, ← hv1]
      exact xyExp_eta v
  rw [← hmap, Finset.sum_map, Finset.sum_product]
  rfl

/-- **Exact computable expansion of `coeffXY (jacobianBracket P Q) i j`** over any commutative
ring `R` for `P, Q` supported in `inCaseOnePolygonP` and `inCaseOnePolygonQ`. -/
theorem coeffXY_jacobianBracket_eq_sum_bracketPairsAt {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin 2) R}
    (hP : SupportedIn inCaseOnePolygonP P)
    (hQ : SupportedIn inCaseOnePolygonQ Q)
    (i j : ℕ) :
    coeffXY (jacobianBracket P Q) i j =
      ((bracketPairsAt i j).map fun entry =>
        (entry.2.2 : R) * coeffXY P entry.1.1 entry.1.2 * coeffXY Q entry.2.1.1 entry.2.1.2).sum := by
  classical
  -- Express RHS as double Finset sum over a ∈ range (i + 2), b ∈ range (j + 2)
  have hRHS :
      ((bracketPairsAt i j).map fun entry =>
        (entry.2.2 : R) * coeffXY P entry.1.1 entry.1.2 * coeffXY Q entry.2.1.1 entry.2.1.2).sum =
      ∑ a ∈ Finset.range (i + 2), ∑ b ∈ Finset.range (j + 2),
        ((((a : Int) * ((j + 1 - b : ℕ) : Int) - (b : Int) * ((i + 1 - a : ℕ) : Int) : Int) : R) *
          coeffXY P a b * coeffXY Q (i + 1 - a) (j + 1 - b)) := by
    unfold bracketPairsAt
    rw [List.map_flatMap, list_sum_flatMap_range]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [List.map_filterMap]
    have hfm :
        ((List.range (j + 2)).filterMap fun b =>
          Option.map
            (fun entry : (ℕ × ℕ) × (ℕ × ℕ) × Int =>
              (entry.2.2 : R) * coeffXY P entry.1.1 entry.1.2 * coeffXY Q entry.2.1.1 entry.2.1.2)
            (if inCaseOnePBool a b && inCaseOneQBool (i + 1 - a) (j + 1 - b) &&
                decide (((a : Int) * ((j + 1 - b : ℕ) : Int) -
                  (b : Int) * ((i + 1 - a : ℕ) : Int)) ≠ 0) then
              some ((a, b), (i + 1 - a, j + 1 - b),
                (a : Int) * ((j + 1 - b : ℕ) : Int) - (b : Int) * ((i + 1 - a : ℕ) : Int))
             else none)) =
        (List.range (j + 2)).filterMap fun b =>
          if (inCaseOnePBool a b && inCaseOneQBool (i + 1 - a) (j + 1 - b) &&
              decide (((a : Int) * ((j + 1 - b : ℕ) : Int) -
                (b : Int) * ((i + 1 - a : ℕ) : Int)) ≠ 0)) then
            some ((((a : Int) * ((j + 1 - b : ℕ) : Int) -
              (b : Int) * ((i + 1 - a : ℕ) : Int) : Int) : R) *
              coeffXY P a b * coeffXY Q (i + 1 - a) (j + 1 - b))
          else none := by
      refine List.filterMap_congr fun b _ => ?_
      split_ifs <;> rfl
    rw [hfm, list_sum_filterMap_range]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hcond :
        (inCaseOnePBool a b && inCaseOneQBool (i + 1 - a) (j + 1 - b) &&
          decide (((a : Int) * ((j + 1 - b : ℕ) : Int) -
            (b : Int) * ((i + 1 - a : ℕ) : Int)) ≠ 0)) = true
    · simp only [hcond, ↓reduceIte]
    · simp only [hcond]
      change 0 = _
      by_cases hPab : inCaseOnePolygonP a b
      · by_cases hQcd : inCaseOnePolygonQ (i + 1 - a) (j + 1 - b)
        · have hdet0 :
              (a : Int) * ((j + 1 - b : ℕ) : Int) -
                (b : Int) * ((i + 1 - a : ℕ) : Int) = 0 := by
            by_contra hne
            have h1 : inCaseOnePBool a b = true := decide_eq_true hPab
            have h2 : inCaseOneQBool (i + 1 - a) (j + 1 - b) = true := decide_eq_true hQcd
            have h3 : decide (((a : Int) * ((j + 1 - b : ℕ) : Int) -
              (b : Int) * ((i + 1 - a : ℕ) : Int)) ≠ 0) = true := decide_eq_true hne
            rw [h1, h2, h3] at hcond
            exact hcond rfl
          rw [hdet0, Int.cast_zero, zero_mul, zero_mul]
        · rw [coeffXY_eq_zero_of_not_mem hQ hQcd, mul_zero]
      · rw [coeffXY_eq_zero_of_not_mem hP hPab, mul_zero, zero_mul]
  rw [hRHS]
  -- Now expand coeffXY (jacobianBracket P Q) i j and match both products!
  unfold jacobianBracket
  rw [coeffXY_sub]
  unfold coeffXY
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    sum_antidiagonal_xyExp i j (fun u v =>
      (MvPolynomial.pderiv (0 : Fin 2) P).coeff u * (MvPolynomial.pderiv (1 : Fin 2) Q).coeff v),
    sum_antidiagonal_xyExp i j (fun u v =>
      (MvPolynomial.pderiv (1 : Fin 2) P).coeff u * (MvPolynomial.pderiv (0 : Fin 2) Q).coeff v)]
  have hFirst :
      ∑ a₀ ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (MvPolynomial.pderiv (0 : Fin 2) P).coeff (xyExp a₀ b) *
          (MvPolynomial.pderiv (1 : Fin 2) Q).coeff (xyExp (i - a₀) (j - b)) =
      ∑ a ∈ Finset.range (i + 2), ∑ b ∈ Finset.range (j + 2),
        ((a : Int) * ((j + 1 - b : ℕ) : Int) : R) *
          P.coeff (xyExp a b) * Q.coeff (xyExp (i + 1 - a) (j + 1 - b)) := by
    -- Reindex outer sum a = a₀ + 1 (a = 0 term is 0) and inner sum b (b = j + 1 term is 0)
    rw [Finset.sum_range_succ' _ (i + 1)]
    simp only [Nat.cast_zero, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
    have ha₀_le : a₀ ≤ i := by have := Finset.mem_range.mp ha₀; omega
    rw [Finset.sum_range_succ _ (j + 1)]
    have hlast0 :
        (((a₀ + 1 : ℕ) : Int) * ((j + 1 - (j + 1) : ℕ) : Int) : R) *
          P.coeff (xyExp (a₀ + 1) (j + 1)) *
          Q.coeff (xyExp (i + 1 - (a₀ + 1)) (j + 1 - (j + 1))) = 0 := by
      simp
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_le : b ≤ j := by have := Finset.mem_range.mp hb; omega
    change coeffXY (MvPolynomial.pderiv (0 : Fin 2) P) a₀ b *
        coeffXY (MvPolynomial.pderiv (1 : Fin 2) Q) (i - a₀) (j - b) = _
    rw [coeffXY_pderiv_zero, coeffXY_pderiv_one]
    unfold coeffXY
    have hi_sub : i - a₀ = i + 1 - (a₀ + 1) := by omega
    have hj_sub : j - b + 1 = j + 1 - b := by omega
    rw [hi_sub, hj_sub]
    push_cast
    ring
  have hSecond :
      ∑ a ∈ Finset.range (i + 1), ∑ b₀ ∈ Finset.range (j + 1),
        (MvPolynomial.pderiv (1 : Fin 2) P).coeff (xyExp a b₀) *
          (MvPolynomial.pderiv (0 : Fin 2) Q).coeff (xyExp (i - a) (j - b₀)) =
      ∑ a ∈ Finset.range (i + 2), ∑ b ∈ Finset.range (j + 2),
        ((b : Int) * ((i + 1 - a : ℕ) : Int) : R) *
          P.coeff (xyExp a b) * Q.coeff (xyExp (i + 1 - a) (j + 1 - b)) := by
    rw [Finset.sum_range_succ _ (i + 1)]
    have hlastA :
        ∑ b ∈ Finset.range (j + 2),
          ((b : Int) * ((i + 1 - (i + 1) : ℕ) : Int) : R) *
            P.coeff (xyExp (i + 1) b) *
            Q.coeff (xyExp (i + 1 - (i + 1)) (j + 1 - b)) = 0 := by
      simp
    rw [hlastA, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ i := by have := Finset.mem_range.mp ha; omega
    rw [Finset.sum_range_succ' _ (j + 1)]
    simp only [Nat.cast_zero, Int.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun b₀ hb₀ => ?_
    have hb₀_le : b₀ ≤ j := by have := Finset.mem_range.mp hb₀; omega
    change coeffXY (MvPolynomial.pderiv (1 : Fin 2) P) a b₀ *
        coeffXY (MvPolynomial.pderiv (0 : Fin 2) Q) (i - a) (j - b₀) = _
    rw [coeffXY_pderiv_one, coeffXY_pderiv_zero]
    unfold coeffXY
    have hi_sub : i - a + 1 = i + 1 - a := by omega
    have hj_sub : j - b₀ = j + 1 - (b₀ + 1) := by omega
    rw [hi_sub, hj_sub]
    push_cast
    ring
  rw [hFirst, hSecond, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

end ComputableBracketExpansion

end TruthMines.JacobianConjecture
