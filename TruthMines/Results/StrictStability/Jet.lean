module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic

/-!
Here z = 2u. Integral jets in u suffice, including for 840 times the
logarithm of a unit series. The local computation adapts equations
(23)–(25) of Du, *A candidate counterexample to the finiteness conjecture for rational matrices*.
-/

@[expose] public section

namespace TruthMines.Results.StrictStability

abbrev Word := List Bool

def spin (a : Bool) : ℤ := if a then -1 else 1

structure Jet where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  a8 : ℤ
  deriving DecidableEq

namespace Jet

def add (p q : Jet) : Jet :=
  ⟨p.a0+q.a0, p.a1+q.a1, p.a2+q.a2, p.a3+q.a3, p.a4+q.a4, p.a5+q.a5, p.a6+q.a6, p.a7+q.a7, p.a8+q.a8⟩

def scale (a : ℤ) (p : Jet) : Jet :=
  ⟨a*p.a0, a*p.a1, a*p.a2, a*p.a3, a*p.a4, a*p.a5, a*p.a6, a*p.a7, a*p.a8⟩

def shift (p : Jet) : Jet :=
  ⟨0, p.a0, p.a1, p.a2, p.a3, p.a4, p.a5, p.a6, p.a7⟩

def const (a : ℤ) : Jet :=
  ⟨a,0,0,0,0,0,0,0,0⟩

def mul (p q : Jet) : Jet :=
  ⟨p.a0*q.a0,
    p.a0*q.a1 + p.a1*q.a0,
    p.a0*q.a2 + p.a1*q.a1 + p.a2*q.a0,
    p.a0*q.a3 + p.a1*q.a2 + p.a2*q.a1 + p.a3*q.a0,
    p.a0*q.a4 + p.a1*q.a3 + p.a2*q.a2 + p.a3*q.a1 + p.a4*q.a0,
    p.a0*q.a5 + p.a1*q.a4 + p.a2*q.a3 + p.a3*q.a2 + p.a4*q.a1 + p.a5*q.a0,
    p.a0*q.a6 + p.a1*q.a5 + p.a2*q.a4 + p.a3*q.a3 + p.a4*q.a2 + p.a5*q.a1 + p.a6*q.a0,
    p.a0*q.a7 + p.a1*q.a6 + p.a2*q.a5 + p.a3*q.a4 + p.a4*q.a3 + p.a5*q.a2 + p.a6*q.a1 + p.a7*q.a0,
    p.a0*q.a8 + p.a1*q.a7 + p.a2*q.a6 + p.a3*q.a5 + p.a4*q.a4 + p.a5*q.a3 + p.a6*q.a2 + p.a7*q.a1 + p.a8*q.a0⟩

/-- Solve q * r = p in the case q.a0 = 1. -/
def quot (p q : Jet) : Jet :=
  let r0 := p.a0
  let r1 := p.a1 - q.a1*r0
  let r2 := p.a2 - q.a2*r0 - q.a1*r1
  let r3 := p.a3 - q.a3*r0 - q.a2*r1 - q.a1*r2
  let r4 := p.a4 - q.a4*r0 - q.a3*r1 - q.a2*r2 - q.a1*r3
  let r5 := p.a5 - q.a5*r0 - q.a4*r1 - q.a3*r2 - q.a2*r3 - q.a1*r4
  let r6 := p.a6 - q.a6*r0 - q.a5*r1 - q.a4*r2 - q.a3*r3 - q.a2*r4 - q.a1*r5
  let r7 := p.a7 - q.a7*r0 - q.a6*r1 - q.a5*r2 - q.a4*r3 - q.a3*r4 - q.a2*r5 - q.a1*r6
  let r8 := p.a8 - q.a8*r0 - q.a7*r1 - q.a6*r2 - q.a5*r3 - q.a4*r4 - q.a3*r5 - q.a2*r6 - q.a1*r7
  ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩

/-- The diagonal square, with K = 2k. -/
def diag (K : ℤ) : Jet :=
  let e := (2-K)^2
  let a := 2*(2-K)*(1-K)-e
  ⟨1,0,a,0,e*a,0,e*(e*a-a^2),0,e*(e^2*a-3*e*a^2+a^3)⟩

def den (K : ℤ) (a : Bool) (r : Jet) : Jet :=
  add (diag K) (scale (-K * spin a) (shift r))

def ratio (K : ℤ) : Word → Jet
  | [] => const 0
  | a::w =>
    let r := ratio K w
    add (const (spin a)) (quot (scale 2 (shift r)) (den K a r))

/-- The negative logarithm multiplied by 840 for input 1 - y. -/
def series (y : Jet) : Jet :=
  let t8 := mul y (const 105)
  let t7 := mul y (add (const 120) t8)
  let t6 := mul y (add (const 140) t7)
  let t5 := mul y (add (const 168) t6)
  let t4 := mul y (add (const 210) t5)
  let t3 := mul y (add (const 280) t4)
  let t2 := mul y (add (const 420) t3)
  let t1 := mul y (add (const 840) t2)
  t1

def lg (p : Jet) := series (add (const 1) (scale (-1) p))

def localJet (K : ℤ) (a : Bool) (w : Word) : Jet :=
  add (lg (diag K)) (scale (-2) (lg (den K a (ratio K w))))

def mix (a : Bool) (w : Word) : Jet :=
  add (scale 4 (localJet 1 a w))
    (add (scale (-5) (localJet 2 a w)) (scale 2 (localJet 3 a w)))

end Jet

end TruthMines.Results.StrictStability
