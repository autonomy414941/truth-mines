module

public import TruthMines.Results.RingSpinHolonomy.Statement.Cartesian
public import TruthMines.Results.RingSpinHolonomy.Statement.Natural

/-! Spatial spin curvature on the circular slice, in the Cartesian weight frame. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

/-- Clifford action of the 03 bivector, with γᵢ² = -1. -/
def other : EndS := -(mixed * plane₂)

/-- The infinitesimal lift of a skew curvature operator. -/
def spinAction (R : Ix → Ix → ℝ) : EndS :=
  (-1/2 : ℝ) • (R 0 1 • plane₁ + R 0 2 • mixed + R 0 3 • other +
    R 1 2 • adjacent + R 1 3 • flipLift + R 2 3 • plane₂)

def Polar.R (p : Polar) := axisR p.cart

def Polar.spin (p : Polar) (i j : Ix) : EndS :=
  spinAction (fun a b => p.R a b i j)

/-- Diagonal Ricci and conformal curvature entries. At the ring center
the remaining entries are fixed by the torus and zero scalar curvature. -/
def Polar.data (p : Polar) (rates : Pair) : Data :=
  (rates, ricci (fun _ : V => p.R) 0 0 0, -2 * p.R 0 2 0 2, p.R 0 1 2 3)

/-- Curvature including the full endomorphism-valued connection correction. -/
def Polar.modified {n : ℕ} (p : Polar) (rates : Pair) (jets : Extra n × Extra n)
    (A : Law n) (i j : Ix) : EndS := p.spin i j + delta A (p.data rates, jets) i j

end TruthMines.Results.RingSpinHolonomy
