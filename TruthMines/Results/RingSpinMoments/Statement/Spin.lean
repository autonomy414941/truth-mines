module

public import TruthMines.Results.RingSpinMoments.Statement.Kelvin
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! The four-dimensional Cartesian Dirac module with Clifford squares −1. -/
@[expose] public noncomputable section
open Complex Filter Matrix
open scoped Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


/-- In the ordered tensor product basis, these are i times the Pauli
products X ⊗ 1, Y ⊗ 1, Z ⊗ X and Z ⊗ Y. -/
def gamma : Axis → Mat :=
  ![!![0,0,I,0; 0,0,0,I; I,0,0,0; 0,I,0,0],
    !![0,0,1,0; 0,0,0,1; -1,0,0,0; 0,-1,0,0],
    !![0,I,0,0; I,0,0,0; 0,0,0,-I; 0,0,-I,0],
    !![0,1,0,0; -1,0,0,0; 0,0,0,-1; 0,0,1,0]]

def bivector (a b : Axis) : Mat := -(gamma a * gamma b)

def parity : Axis → ℂ := ![1,-1,-1,1]

/-- Rotation by π in each of the two planes. The minus sign is the
one-form index. The spin action is diagonal, up to a common phase. -/
def Reversal (A : Axis → MatFn) : Prop :=
  ∀ᶠ p in 𝓝 (0 : Point), ∀ i a b,
    value (-p) (A i a b) = -(parity a * parity b) * value p (A i a b)

/-- Indices of the positive and negative half-spin pairs. -/
def fstSpin (τ : Bool) : Axis := if τ then 0 else 1
def sndSpin (τ : Bool) : Axis := if τ then 3 else 2

/-- The trace-free components of both chiral blocks vanish. This
leaves the two scalar parts and both mixed blocks unrestricted. -/
def ScalarBlocks (M : Mat) : Prop :=
  ∀ τ : Bool, M (fstSpin τ) (sndSpin τ) = 0 ∧
    M (sndSpin τ) (fstSpin τ) = 0 ∧
    M (fstSpin τ) (fstSpin τ) = M (sndSpin τ) (sndSpin τ)

end Kelvin

end TruthMines.Results.RingSpinMoments
