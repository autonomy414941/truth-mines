module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Analysis.Real.Sqrt

/-!
# Arithmetic of the family of discriminant eight

The ring is ℤ[X]/(X² - 2) in the standard two-coordinate model. The
absolute ideal norm is the index of the additive subgroup, as in
Mathlib's definition of the absolute norm of a nonzero ideal.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.DiscEight

open Filter Topology Real Set

abbrev R := QuadraticAlgebra ℤ 2 0

/-- The fundamental unit in the positive real embedding. -/
def u₀ : ℝ := 1+√2

def x₁ (z : R) : ℝ := z.re + √2*z.im
def x₂ (z : R) : ℝ := z.re - √2*z.im

abbrev NonzeroIdeal := {I : Ideal R // I ≠ ⊥}

def index (I : Ideal R) : ℕ := Submodule.cardQuot I

end TruthMines.Results.SubWeyl.DiscEight
