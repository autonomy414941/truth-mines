module

public import TruthMines.Results.RingSpinMoments.Statement.Line
public import TruthMines.Results.RingSpinMoments.Statement.Operators
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature

/-! Spin connections in a smooth inverted chart. We write the spatial
metric as 1+t H and the frame as 1+t L. The connection law allows
all symmetric frame changes of this form, including the symmetric
orthonormal frame. The frame may be specified on the end alone. -/
@[expose] public noncomputable section
open Matrix Filter
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


/-- Real symmetric Cartesian components that extend smoothly across
the inversion point. -/
structure SymmetricField where
  coeffs : MatFn
  real : ∀ i j p, ((value p (coeffs i j)).re : ℂ) = value p (coeffs i j)
  symm : ∀ i j, coeffs i j = coeffs j i

def full (H : SymmetricField) : MatFn := 1 + t • H.coeffs

def realMatrix (H : SymmetricField) (p : Point) : Matrix Axis Axis ℝ :=
  ((value p).mapMatrix (full H)).map Complex.re

def physical (i : Axis) (f : Point → ℝ) (p : Point) : ℝ :=
  fderiv ℝ f p (frame i p)

/-- Real Levi-Civita symbols with the output lowered, in the Cartesian
frame, extended by scalars for the spin representation. -/
def lowered (H : SymmetricField) (p : Point) (i : Axis) : Mat :=
  Matrix.of fun a b => (((∑ c, realMatrix H p a c *
    Coordinate.christoffel physical (realMatrix H) p c i b) : ℝ) : ℂ)

/-- The rotation form in the chosen frame. Columns of the frame
matrix are the basis vectors. -/
def rotation (H L : SymmetricField) (p : Point) (i : Axis) : Mat :=
  let E := (value p).mapMatrix (full L)
  let g := (value p).mapMatrix (full H)
  let dE : Mat := Matrix.of fun j k =>
    (physical i (fun q => realMatrix L q j k) p : ℂ)
  Eᵀ * (lowered H p i * E + g * dE)

def spin (M : Mat) : Mat :=
  (1/4 : ℂ) • ∑ j, ∑ k, M j k • bivector j k

/-- The trace-free chiral blocks of the physical connection are the
ordinary spin term, a finite collection of invariant responses and
a smooth remainder with two factors of t. The mixed blocks have
no symbol restriction beyond reversal symmetry. -/
def SpinEnd (H : SymmetricField) (B : MatFn) (A : Axis → MatFn) : Prop :=
  Reversal A ∧ ∃ (L : SymmetricField) (ops : List (Correction B))
    (R : Axis → MatFn), ∀ᶠ p in 𝓝[≠] (0 : Point), ∀ i,
    ScalarBlocks (value p t • (value p).mapMatrix (A i) - spin (rotation H L p i) -
      value p t • (value p).mapMatrix (corrections ops i) -
      (value p t)^2 • (value p).mapMatrix (R i))

end Kelvin

end TruthMines.Results.RingSpinMoments
