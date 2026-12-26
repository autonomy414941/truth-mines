module

public import TruthMines.Results.AdderRate.Exact
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial data for the biased and reflected estimates
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

def Coeff.deriv : List ℤ → List ℤ
  | [] => []
  | _::l => Coeff.add l (0::deriv l)

def Poly.deriv (f : Poly) : Poly := ⟨Coeff.deriv f.nums, f.den, f.pos⟩

private theorem diff_value (l : List ℤ) (x : ℝ) :
    HasDerivAt (Coeff.value l) (Coeff.value (Coeff.deriv l) x) x := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons a l ih =>
    rw [Coeff.deriv, Coeff.value_add, Coeff.value, Int.cast_zero, zero_add]
    convert ((hasDerivAt_id' x).mul ih).const_add (a:ℝ) using 1
    · rfl
    rw [one_mul]

theorem Poly.diff (f : Poly) (x : ℝ) :
    HasDerivAt f.val (f.deriv.val x) x := (diff_value f.nums x).div_const _

namespace Data

open Poly

/-- Each phase is parametrized by x from zero to one. The actual probability
of marking a disagreement is p = start + speed * x. The log partition bound
per slot is V minus log(1-p). -/
structure Path where
  start : Poly
  speed : Poly
  invSpeed : Poly
  V : Poly
  w : Poly
  R : Poly
  B : Poly
  slope : Poly
  C : Poly

def upper := frac 693147181 1000000000
def lower := frac 693147180 1000000000

def lo (x : Poly) :=
  x + frac 1 2*x^2 + frac 1 3*x^3 + frac 1 4*x^4 + frac 1 5*x^5 +
    frac 1 6*x^6 + frac 1 7*x^7 + frac 1 8*x^8
def hi (x : Poly) := lo x + frac 2 9*x^9
def c (r : Poly) :=
  1 + frac 1 3*r + frac 1 5*r^2 + frac 1 7*r^3 + frac 1 9*r^4 + frac 1 11*r^5
def tail (r : Poly) :=
  frac 1 6*r^2 + frac 2 15*r^3 + frac 3 28*r^4 + frac 4 45*r^5 + frac 5 66*r^6

def rHigh : Poly := ⟨[57,140,137],1000,by decide⟩

def biased : Path where
  start := frac 11 100
  speed := frac 91 200
  invSpeed := frac 200 91
  V := ⟨[967651779,-254834270,-53213002,-19027786,-10056453,1919807,-10231595,7004414,
    -3274363],1000000000,by decide⟩
  w := ⟨[356199960,-236171463,-70395831,-39958436,7878128,-17552358],1000000000,by decide⟩
  R := rHigh
  B := 2*upper - c rHigh + tail rHigh
  slope := 2*c rHigh - lower
  C := c rHigh

def reflected : Path where
  start := 0
  speed := frac 11 100
  invSpeed := frac 100 11
  V := ⟨[1025793168,-55016789,-2831591,-258713,-34276],1000000000,by decide⟩
  w := 0
  R := ⟨[2,535],10000,by decide⟩
  B := frac 611451819 1000000000
  slope := hi (frac 11 100) + frac 712399920 1000000000
  C := 1

namespace Path

variable (f : Path)

def p := f.start+f.speed*X
def q := frac 1 2*(1-f.R)
def nu := 2*upper+hi f.R-f.B
def D := (1-f.p)*f.slope + f.p*f.nu
def lengthScale := f.invSpeed*(1-f.p)
def tax := f.w-f.D*f.lengthScale*f.w.deriv
def gap :=
  f.V - (f.B - lo (f.p*(1-f.q)) + f.D*(1+f.lengthScale*f.V.deriv))
def headroom :=
  f.C*(1-f.p+f.p*f.q) - f.tax*(1-f.p+2*f.p*f.q*f.C)

end Path

end Data

end TruthMines.Results.AdderRate
