module

public import TruthMines.DiffusionSingularity.Kinetics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace TruthMines.DiffusionSingularity

open Set Real
open scoped ContDiff

abbrev Evolution (J : Type) := J → ℝ → ℝ → ℝ

def state {J : Type} (u : Evolution J) (t x : ℝ) : J → ℝ := fun i => u i t x

def cylinder (T : ℝ) := Ico (0:ℝ) T ×ˢ Icc (-π) π

/-- Componentwise classical equations, with no derivative required at
time zero, one-sided Neumann data, and the PDE only in the open interval.
These weak regularity requirements also suffice for uniqueness. -/
structure ClassicalSolution {J : Type} [DecidableEq J] (d : J → ℝ)
    (L : List (Exchange J)) (T : ℝ) (u : Evolution J) : Prop where
  continuous : ∀ i, ContinuousOn (fun p : ℝ × ℝ => u i p.1 p.2) (cylinder T)
  neumann : ∀ i t, t ∈ Ioo 0 T → ∀ x, x = -π ∨ x = π →
    HasDerivWithinAt (u i t) 0 (Icc (-π) π) x
  space : ∀ i t, t ∈ Ioo 0 T → ∀ x, x ∈ Ioo (-π) π →
    DifferentiableAt ℝ (u i t) x ∧ DifferentiableAt ℝ (deriv (u i t)) x
  pde : ∀ i t, t ∈ Ioo 0 T → ∀ x, x ∈ Ioo (-π) π →
    HasDerivAt (fun r => u i r x)
      (d i * deriv (deriv (u i t)) x + field L (state u t x) i) t

/-- Smooth positive initial functions satisfying the Neumann condition. -/
def Compatible {J : Type} (u : J → ℝ → ℝ) : Prop :=
  ∀ i, ContDiff ℝ ∞ (u i) ∧ (∀ x ∈ Icc (-π) π, 0 < u i x) ∧
    HasDerivAt (u i) 0 (-π) ∧ HasDerivAt (u i) 0 π

end TruthMines.DiffusionSingularity
