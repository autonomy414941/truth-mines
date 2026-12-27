module

public import TruthMines.Results.RingSpinMoments.Statement.SpinEnd
public import TruthMines.Results.RingSpinMoments.Statement.RingMetric

/-! Component identities on a regular inverted end. No formal null
directions, angular moments or radial equation occur in the hypotheses.
The two angular coordinate fields in physical Cartesian components
are the infinitesimal rotations of p divided by t. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


abbrev Moving := Axis → FieldFn

def radialOne : Moving := ![coord 0, coord 1, 0, 0]

def angular (s : ℂ) : Moving :=
  ![-coord 1, coord 0, s • (-coord 3), s • coord 2]

def evaluate (M : MatFn) (v w : Moving) : FieldFn :=
  ∑ i, ∑ j, v i * w j * M i j

def directional (v : Moving) (f : FieldFn) : FieldFn := ∑ i, v i * cart i f

/-- Equality of physical component functions in a punctured neighborhood
of the inversion point. -/
def Near (f g : FieldFn) : Prop :=
  ∀ᶠ p in 𝓝[≠] (0 : Point), value p f = value p g

variable (r : RingData) (H : SymmetricField) (x d : FieldFn)

/-- Base metric on two radial vector fields, multiplied by
(x−y)² G(x) G(y) to remove poles at the two axes. -/
def RadialEntry (v : Moving) : Prop :=
  let y := x-t*d
  Near ((x-y)^2 * aeval x r.G * aeval y r.G * evaluate (full H) coord v)
    (r.base x y * (directional coord x * directional v x * aeval y r.G -
      directional coord y * directional v y * aeval x r.G))

/-- Angular metric on ∂φ + s ∂ψ. Here x−y = t d. -/
def AngularEntry (s : ℂ) : Prop :=
  let y := x-t*d
  let a := algebraMap ℂ FieldFn s
  Near (r.H x y * r.H y x * d^2 * evaluate (full H) (angular s) (angular s))
    (r.H x y * (r.fStar y x - a^2 * r.fStar x y - 2*a*(x-y)*r.jStar x y) -
      (x-y)^2 * r.shiftSq s x y)

/-- A subset of the end equations of the balanced vacuum ring. H and B
are the divided Cartesian fields (h−I)/t and β ⊗ β / ((1−f)t).
Each angular equality is a polynomial identity in the angular slope.
Only the displayed circularity and metric components are needed. -/
structure RingEnd (r : RingData) (H : SymmetricField) (B : MatFn) (x d : FieldFn) : Prop where
  infinity : value 0 x = -1
  scale : value 0 d ≠ 0
  radial : RadialEntry r H x d coord
  mixed : RadialEntry r H x d radialOne
  angles : ∀ s, AngularEntry r H x d s
  orthogonal : ∀ s, Near (evaluate H.coeffs coord (angular s)) 0
  shift : ∀ s,
    let y := x-t*d
    Near (d * r.lapseFactor x y * r.H x y * evaluate B (angular s) (angular s))
      (r.shiftSq s x y)
  noRadialShift : ∀ v : Moving, Near (evaluate B coord v) 0
  symmetric : ∀ i j, B i j = B j i

end Kelvin

end TruthMines.Results.RingSpinMoments
