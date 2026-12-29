module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.Arithmetic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Division-free coefficient arithmetic for all fixed orders. -/

@[expose] public section

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

abbrev Code := Fin 4 → Fin 5
def rows : List (Fin 4) := [0,1,2,3]
def starAt (p : Code) (i : Fin 4) : Bool := p i == 4
def hasCol (p : Code) (j : Fin 4) : Bool := (rows.map p).contains j.castSucc
def countStar (p : Code) : ℕ := (rows.filter (starAt p)).length
def valid (p : Code) : Bool := decide (((rows.map p).filter (· != 4)).Nodup)

def c₀ : G := gi (-31) 13
def cBar : G := gi (-31) (-13)
def eta : G := gi (-19) 15

/-- A single recipe can be interpreted in Gaussian integers, dense integer
polynomials, and their complex evaluations. No algebraic axiom is assumed of
the four operations by the recipe itself. -/
structure Ops (V : Type*) where
  c : G → V
  add : V → V → V
  neg : V → V
  mul : V → V → V

def power {V : Type*} (o : Ops V) (x : V) : ℕ → V
  | 0 => o.c 1
  | k+1 => o.mul (power o x k) x

/-- Value and first derivative of a product, with a separate derivative
provided for every factor (in particular zero for constant factors). -/
def jet {V : Type*} (o : Ops V) : List (V × V) → V × V
  | [] => (o.c 1, o.c 0)
  | (v,d) :: l =>
    let r := jet o l
    (o.mul v r.1, o.add (o.mul d r.1) (o.mul v r.2))

def coreA (i : Fin 4) : G := aZ i.castSucc
def coreB (i : Fin 4) : G := bZ i.castSucc

/-- The real part of this expression is the cleared gap below the spectral
bound. Its common positive denominator at q>0 is 1130^4 q^13. The proof does
not divide by individual matching sums. -/
def clear {V : Type*} (o : Ops V) (p : Code) (q : V) (t₀ t₁ : G) : V :=
  let add := o.add
  let mul := o.mul
  let C := o.c
  let sub := fun x y => add x (o.neg y)
  let qSq := mul q q
  let kqSq := mul (C 1130) qSq
  let present := (rows.filter fun i => !(starAt p i)).map
    fun i => mul q (C (coreA i + bZ (p i)))
  let missing := (rows.filter fun j => !(hasCol p j)).map
    fun j => add (mul q (C (t₀ + coreB j))) (C t₁)
  let y := jet o ((present ++ missing).map fun v => (v,C 1))
  let d := jet o (rows.map fun i => if starAt p i then
    (add kqSq (mul (C cBar) (sub (mul (C (coreA i - t₀)) q) (C t₁))), C 1)
    else (kqSq,C 0))
  let value := add
    (mul (add (mul (sub q (C (countStar p : G))) y.1) (mul (C c₀) (mul qSq y.2))) d.1)
    (mul (mul kqSq y.1) d.2)
  sub (mul (C ((-309144007 : G)*1130^4)) (power o q 13)) (mul (C eta) value)

def gOps : Ops G := ⟨id,(·+·),Neg.neg,(·*·)⟩

/-- Coefficients in ascending order, without any need to trim trailing zeros. -/
abbrev Dense := List G

def dadd : Dense → Dense → Dense
  | [], t => t
  | h::t, [] => h::t
  | a::s, b::t => (a+b)::dadd s t

def dmul : Dense → Dense → Dense
  | [], _ => []
  | [a], t => t.map (a*·)
  | a::b::s, t => dadd (t.map (a*·)) (0 :: dmul (b::s) t)

def dOps : Ops Dense := ⟨fun g => [g],dadd,List.map Neg.neg,dmul⟩

def atEight (p : Code) : Dense := clear dOps p [8,1] (gi 8 (-116)) (gi 600 230)

def shortTest (p : Code) : Bool :=
  ([1,2,3,4,5,6,7] : List ℕ).all fun q =>
    decide (countStar p > q ∨
      0 ≤ (clear gOps p (q : G) (gi 135 (-100)) 0).re)

def longTest (p : Code) : Bool := (atEight p).all fun v => decide (0 ≤ v.re)

theorem code_eta (p : Code) : p = ![p 0,p 1,p 2,p 3] := by
  funext i
  fin_cases i <;> rfl

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
