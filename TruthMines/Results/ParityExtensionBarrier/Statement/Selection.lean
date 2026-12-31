module
public import TruthMines.Core.Complexity.Threshold.DepthTwo
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Exact parity tests with arbitrary choices of auxiliary witnesses

E can be a complex data space regarded as a real inner product space.
The vector space F parametrizes data operators after fixing a witness
on all auxiliary registers. There is no restriction on how the choice
of parameter depends on a vector in the accepting sector. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

open Module
variable {n : ℕ} {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TruthMines.Core.Complexity.Threshold

abbrev Label (n : ℕ) := Fin n → Bool

def sign (s x : Label n) : ℝ := (ipSign s x : ℝ)

def sector (V : Label n → E) (s : Label n) (p : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ (V '' {x | sign s x = p})

def rejects (A : E →ₗ[ℝ] E) (W : Submodule ℝ E) : Prop :=
  ∀ x ∈ W, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ

/-- For each vector in the even sector an individual operator may be chosen.
Its kernel contains this vector. It rejects every nonzero odd vector. -/
def selective (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (V : Label n → E) : Prop :=
  ∀ s, ∀ y ∈ sector V s 1, ∃ a, T a y = 0 ∧ rejects (T a) (sector V s (-1))

/-- One operator for an entire even sector. -/
def simultaneous (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (V : Label n → E) : Prop :=
  ∀ s, ∃ a, (∀ y ∈ sector V s 1, T a y = 0) ∧ rejects (T a) (sector V s (-1))

/-- A column sign change of the Walsh matrix with positive diagonal. -/
def pattern (s t : Label n) : ℝ := sign s t * sign t t

def matchesPattern (M : Label n → Label n → ℝ) : Prop :=
  (∀ s t, 0 ≤ M s t) ∧ (∀ t, 0 < M t t) ∧
    ∀ s t, pattern s t * M s t = M s t

end
end TruthMines.Results.ParityExtensionBarrier
