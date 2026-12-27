module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Basic

/-! The four complex spin weights at a fixed point of two spatial rotations. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

abbrev Ix := Fin 4
abbrev V := Ix → ℝ
abbrev S := Ix → ℂ
abbrev EndS := Matrix Ix Ix ℂ
abbrev Form := Ix → EndS

/-- In the joint weight basis for the two oriented coordinate planes these are
the lifts of their volume elements, with Clifford convention γᵢ² = -1. -/
def plane₁ : EndS := diagonal ![-I, -I, I, I]
def plane₂ : EndS := diagonal ![-I, I, -I, I]

/-- The Clifford product γ₀γ₂. -/
def mixed : EndS := !![0,0,0,1; 0,0,1,0; 0,-1,0,0; -1,0,0,0]

/-- The product γ₁γ₃ lifts simultaneous reflection of the odd axes. -/
def flipLift : EndS := !![0,0,0,-1; 0,0,1,0; 0,-1,0,0; 1,0,0,0]

/-- Complex scalar multiples of a spin lift have the same conjugation action.
This involution exchanges the two oriented planes. -/
def exchangeLift : EndS := !![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,-1]

/-- Product γ₁γ₂. -/
def adjacent : EndS := !![0,0,0,-I; 0,0,-I,0; 0,-I,0,0; -I,0,0,0]

/-- Twice the spin lift of the cycle (1 2 3) fixing coordinate 0. -/
def cycleLift : EndS := 1 + adjacent + plane₂ - flipLift

/-- The two quarter turns lifted up to a common real scale. -/
def turn₁ : EndS := 1 + plane₁
def turn₂ : EndS := 1 + plane₂

/-- A necessary condition even for a connection twisted by an arbitrary
complex line. The scalar eigenvalues for different two-planes are independent. -/
def CommonLine (F G : EndS) : Prop :=
  ∃ v : S, v ≠ 0 ∧ ∃ a b : ℂ, F *ᵥ v = a • v ∧ G *ᵥ v = b • v

end TruthMines.Results.RingSpinHolonomy
