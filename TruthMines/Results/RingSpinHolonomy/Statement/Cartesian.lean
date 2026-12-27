module

public import TruthMines.Results.RingSpinHolonomy.Statement.Frames

/-! Cartesian second-order metric in normalized coordinates at a regular intersection of axes. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

abbrev Bilin := V →L[ℝ] V →L[ℝ] ℝ
abbrev Coefficients := Ix → Ix → Bilin

def axis (i : Ix) : V := Pi.single i 1
def coord (i : Ix) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
def product (i j : Ix) : Bilin := (coord i).smulRight (coord j)

def axisMetric (Q : Coefficients) (x : V) : Matrix Ix Ix ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + Q i j x x

/-- Curvature of the Cartesian metric at its origin, with inverse metric
and both derivatives computed by the Core coordinate operators. -/
def axisR (Q : Coefficients) : Ix → Ix → Ix → Ix → ℝ :=
  riemann (partialAlong axis) (christoffel (partialAlong axis) (axisMetric Q)) 0

/-- Coefficients in the regular polar expansion, referred to a frame
orthonormal at the origin. Radial and angular derivatives in the same
plane are independent. The last coefficient multiplies the angular cross term. -/
structure Polar where
  pp : ℝ
  qq : ℝ
  cp : ℝ
  cq : ℝ
  pq : ℝ
  qp : ℝ
  cross : ℝ

/-- In Cartesian coordinates the radial and angular one-forms on a
plane have numerators (x,y) and (-y,x). A radial cross derivative
multiplies the full Euclidean metric on the other plane. -/
def Polar.cart (p : Polar) : Coefficients :=
  let l := product 0 0 + product 1 1
  let r := product 2 2 + product 3 3
  let a := p.pp • product 0 0 + p.cp • product 1 1 + p.pq • r
  let b := p.pp • product 1 1 + p.cp • product 0 0 + p.pq • r
  let c := p.qq • product 2 2 + p.cq • product 3 3 + p.qp • l
  let d := p.qq • product 3 3 + p.cq • product 2 2 + p.qp • l
  let e := (p.pp - p.cp) • product 0 1
  let f := (p.qq - p.cq) • product 2 3
  let g := p.cross • product 1 3
  let h := (-p.cross) • product 1 2
  let i := (-p.cross) • product 0 3
  let j := p.cross • product 0 2
  ![![a,e,g,h], ![e,b,i,j], ![g,i,c,f], ![h,j,f,d]]

end TruthMines.Results.RingSpinHolonomy
