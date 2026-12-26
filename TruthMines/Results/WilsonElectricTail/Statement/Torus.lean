module

public import TruthMines.Results.WilsonElectricTail.Statement.Lattice

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

namespace Box

variable (B : Box)

/-- The six neighbors in order -y,+y,-z,+z,-t,+t. -/
def axis (d : Fin 6) : Fin 3 := ![0,0,1,1,2,2] d

def rev (d : Fin 6) : Fin 6 := ![1,0,3,2,5,4] d

def shift (d : Fin 6) : B.V :=
  if d.val % 2 = 0 then -B.vec (axis d) else B.vec (axis d)

def hop (x : B.Half) (v : B.V) (d : Fin 6) : G :=
  if d.val % 2 = 0 then (B.layer x 0 (v+B.shift d,axis d))⁻¹
  else B.layer x 0 (v,axis d)

/-- The five outward plaquettes at a neighbor exclude the return direction. -/
def path (d : Fin 6) (j : Fin 5) (x : B.Half) : G :=
  let e := (rev d).succAbove j
  B.hop x 0 d * B.hop x (B.shift d) e * B.line x 0 (B.shift d+B.shift e)

def frame : Frame B.Half where
  side i := B.path (i.castLE (by decide))
  past := B.path 4
  future := B.path 5

def patch : Finset B.V := insert 0 (Finset.univ.image B.shift)

/-- On the near cut retain the edges whose *both* endpoints lie outside
the seven-site patch. Its internal and outward edges occur in the star. -/
def remainder : Finset (B.V × Fin 3) :=
  Finset.univ.filter fun p => p.1 ∉ B.patch ∧ p.1 + B.vec p.2 ∉ B.patch

def exterior (b : ℝ) (l r : B.Half) : ℝ :=
  B.inside b l * B.inside b r * B.opposite b l r *
    ∏ p ∈ B.remainder, W b (B.near p l * (B.near p r)⁻¹)

/-- Periodic SU(2) Wilson partition function in reflection coordinates.
A crossing edge is the product of the left half and the inverse right
half. The six adjacent crossing edges are transported to the origin
via `hop` on the two sides, preserving their Haar integration. -/
def Z (b : ℝ) : ℝ :=
  assemble B.dh (B.exterior b) (ordinary b B.frame)

/-- Single-link spin n/2 probability in the doubled-link convention,
with a Wilson time slice split into two half spatial actions. -/
def prob (b : ℝ) (n : ℕ) : ℝ :=
  assemble B.dh (B.exterior b) (inserted b n B.frame) / B.Z b

end Box

end TruthMines.Results.WilsonElectricTail
