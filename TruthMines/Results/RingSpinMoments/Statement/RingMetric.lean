module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TruthMines.Results.RingSpinMoments.Statement.Radial

/-! The balanced vacuum ring, k = 1 and signature −++++.
Polynomial numerators of Pomeransky and Senkov, hep-th/0612005,
equations (1)–(5). The angles below are ordered φ, ψ. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


namespace RingData

variable (r : RingData)

def radialFactor : ℂ := 2 / (1 - (r.nu : ℂ))^2

def axisFactor : ℂ := 2 / (1 - (r.nu : ℂ))

/-- Multiplier of G(x) in the numerator of F(x,y), evaluated at y. -/
def fLeft : ℂ[X] :=
  let l := (r.l : ℂ)
  let n := (r.nu : ℂ)
  (1-X^2) * (C (((1-n)^2-l^2)*(1+n)) + X*C (l*(1-l^2+2*n-3*n^2)))

/-- Multiplier of G(y) in the numerator of F(x,y), evaluated at x. -/
def fRight : ℂ[X] :=
  let l := (r.l : ℂ)
  let n := (r.nu : ℂ)
  C (2*l^2) + X*C (l*((1-n)^2+l^2)) + X^2*C (((1-n)^2-l^2)*(1+n)) +
    X^3*C (l*(1-l^2-3*n^2+2*n^3)) - X^4*C ((1-n)*n*(-1+l^2+n^2))

variable {S : Type*} [CommRing S] [Algebra ℂ S]

def H (x y : S) : S :=
  let l := algebraMap ℂ S (r.l : ℂ)
  let n := algebraMap ℂ S (r.nu : ℂ)
  1+l^2-n^2+2*l*n*(1-x^2)*y+2*l*x*(1-y^2*n^2)+x^2*y^2*n*(1-l^2-n^2)

/-- The coefficient of the base metric after multiplication by (x−y)². -/
def base (x y : S) : S := algebraMap ℂ S r.radialFactor * r.H x y

/-- The angular polynomial (x−y)² F(x,y). -/
def fStar (x y : S) : S :=
  algebraMap ℂ S r.radialFactor *
    (aeval x r.G * aeval y r.fLeft + aeval y r.G * aeval x r.fRight)

/-- The mixed angular polynomial (x−y) J(x,y). -/
def jStar (x y : S) : S :=
  let l := algebraMap ℂ S (r.l : ℂ)
  let n := algebraMap ℂ S (r.nu : ℂ)
  algebraMap ℂ S r.radialFactor * (1-x^2)*(1-y^2)*l*algebraMap ℂ S (r.z : ℂ) *
    (1+l^2-n^2+2*(x+y)*l*n-x*y*n*(1-l^2-n^2))

/-- The square of H(x,y) times the shift covector on ∂φ + s ∂ψ. -/
def shiftSq (s : ℂ) (x y : S) : S :=
  let l := algebraMap ℂ S (r.l : ℂ)
  let n := algebraMap ℂ S (r.nu : ℂ)
  let a := algebraMap ℂ S (s/(1-(r.l : ℂ)+(r.nu : ℂ)))
  4*l^2*((1+n)^2-l^2) *
    ((1-x^2)*y*algebraMap ℂ S (r.z : ℂ) +
      a*(1+y)*(1+l-n+x^2*y*n*(1-l-n)+2*n*x*(1-y)))^2

/-- The numerator of (1−f)/(x−y) after multiplying by H(x,y). -/
def lapseFactor (x y : S) : S :=
  let l := algebraMap ℂ S (r.l : ℂ)
  let n := algebraMap ℂ S (r.nu : ℂ)
  2*l*(1-n)*(1-n*x*y)

end RingData

end TruthMines.Results.RingSpinMoments
