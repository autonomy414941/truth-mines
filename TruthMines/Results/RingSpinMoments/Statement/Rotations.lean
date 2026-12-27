module

public import TruthMines.Results.RingSpinMoments.Statement.Kelvin

/-! Null-pair scalings and the extension of rotations by a trivial scalar slot. -/
@[expose] public noncomputable section
open Matrix
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


structure Dual (x y : Vec) : Prop where
  xx : x ⬝ᵥ x = 0
  yy : y ⬝ᵥ y = 0
  xy : x ⬝ᵥ y = 1

/-- A complex rotation, diagonal on a hyperbolic pair and the identity
on its orthogonal complement. The two eigenvalues are r and its inverse. -/
def turn (x y : Vec) (r : ℂ) (u : Vec) : Vec :=
  u + ((r - 1) * (u ⬝ᵥ y)) • x + ((r⁻¹ - 1) * (u ⬝ᵥ x)) • y

/-- Scalars, vectors and two-tensors fit in the tensor square of
the sum of the standard and trivial representations. -/
abbrev Slot := Option Axis
abbrev Lifted := Slot → ℂ

def spatial (u : Lifted) : Vec := fun i => u (some i)

def embed (x : Vec) : Lifted
  | none => 0
  | some i => x i

def extendTurn (x y : Vec) (r : ℂ) (u : Lifted) : Lifted
  | none => u none
  | some i => turn x y r (spatial u) i

end Kelvin

end TruthMines.Results.RingSpinMoments
