module

public import TruthMines.Results.RingSpinMoments.ProfileRing
public import TruthMines.Results.RingSpinMoments.RingDiagonal

/-! Real factors of the ring polynomials after removal of the zeros
at the rotation axes. These will be compared with the component
formulas after scalar extension. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


def c (r : RingData) : ℝ := 2 / (1-r.nu)
def k (r : RingData) : ℝ := 2 / (1-r.nu)^2
def g0 (r : RingData) : ℝ := 2 * (1-r.l+r.nu)
def mass (r : RingData) : ℝ := 4*r.l^2*((1+r.nu)^2-r.l^2)

variable (r : RingData) {S : Type*} [CommRing S] [Algebra ℝ S]


def g (x : S) : S := (1-x) * (1+algebraMap ℝ S r.l*x+algebraMap ℝ S r.nu*x^2)

def G (x : S) : S := (1+x) * g r x

def Gp (x : S) : S :=
  let l := algebraMap ℝ S r.l
  let n := algebraMap ℝ S r.nu
  (-2*x) * (1+l*x+n*x^2) + (1-x^2)*(l+2*n*x)

def H (x y : S) : S :=
  let l := algebraMap ℝ S r.l
  let n := algebraMap ℝ S r.nu
  1+l^2-n^2+2*l*n*(1-x^2)*y+2*l*x*(1-y^2*n^2)+x^2*y^2*n*(1-l^2-n^2)

def P (x y : S) : S := algebraMap ℝ S (k r) * H r x y

/-- F(x,y) multiplied by (x−y)² and divided by 1+y. -/
def F (x y : S) : S :=
  let l := algebraMap ℝ S r.l
  let n := algebraMap ℝ S r.nu
  algebraMap ℝ S (k r) *
    (G r x * (1-y) * (((1-n)^2-l^2)*(1+n) + y*l*(1-l^2+2*n-3*n^2)) +
    g r y * (2*l^2 + x*l*((1-n)^2+l^2) + x^2*((1-n)^2-l^2)*(1+n) +
      x^3*l*(1-l^2-3*n^2+2*n^3) - x^4*(1-n)*n*(-1+l^2+n^2)))

/-- J multiplied by x−y after removal of both axis factors. -/
def J (x y : S) : S :=
  let l := algebraMap ℝ S r.l
  let n := algebraMap ℝ S r.nu
  algebraMap ℝ S (k r) * (1-x)*(1-y)*l*algebraMap ℝ S r.z*
    (1+l^2-n^2+2*(x+y)*l*n-x*y*n*(1-l^2-n^2))

def mx (x y : S) : S := (1-x)*y*algebraMap ℝ S r.z

def my (x y : S) : S :=
  let l := algebraMap ℝ S r.l
  let n := algebraMap ℝ S r.nu
  algebraMap ℝ S ((1-r.l+r.nu)⁻¹) * (1+l-n+x^2*y*n*(1-l-n)+2*n*x*(1-y))

def lapse (x y : S) : S :=
  let l := algebraMap ℝ S r.l
  let n := algebraMap ℝ S r.nu
  2*l*(1-n)*(1-n*x*y)

end Chart

end TruthMines.Results.RingSpinMoments
