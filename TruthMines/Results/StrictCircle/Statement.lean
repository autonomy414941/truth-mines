module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Definitions

public import TruthMines.Results.GraphCompleteness.Statement
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statements for a left jump in the asymptotic spectrum at the pentagon

Declares `Apart`, `fraction`, `parameters`, and the headline theorems
`Claim.common_point` and `Claim.problem_7_1`, answering Problem 7.1 of
de Boer, Buys and Zuiddam (arXiv:2404.16763).
-/

@[expose] public noncomputable section

open scoped Classical
open TruthMines.Core.Combinatorics.GraphSpectrum TruthMines.Results.GraphCompleteness Filter Topology

namespace TruthMines.Results.StrictCircle

variable {p : ℕ}

def Apart (q : ℕ) (x y : Fin p) := x.val + q ≤ y.val ∧ y.val + q ≤ x.val + p

def fraction (p q : ℕ) : Graph where
  V := Fin p
  D := {
    Adj := fun x y => x ≠ y ∧ (Apart q x y ∨ Apart q y x)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

def parameters (n : ℕ) := (↑(5*n+2 : ℕ) : ℝ) / ↑(2*n+1 : ℕ)

def Claim.common_point : Prop :=
  ∃ (F : Graph → ℝ) (ε : ℝ), Spectral Graph.Small F ∧ 0 < ε ∧
    ∀ p q : ℕ, 0 < p → 2*p < 5*q → F (fraction p q) + ε ≤ F (fraction 5 2)

/-- Left continuity fails even for strictly increasing parameters
and a fixed witness in the spectrum. Distance here is the supremum
over the infinite graph spectrum, which extends every finite point. -/
def Claim.problem_7_1 : Prop :=
  (∀ n : ℕ, 2 ≤ parameters n ∧ parameters n < 5/2) ∧ StrictMono parameters ∧
  Tendsto parameters atTop (𝓝 (5/2 : ℝ)) ∧
  ∃ (F : Graph → ℝ) (ε : ℝ), Spectral Graph.Small F ∧ 0 < ε ∧
    ∀ n : ℕ, ε ≤ F (fraction 5 2) - F (fraction (5*n+2) (2*n+1)) ∧
      ε ≤ distance (fraction (5*n+2) (2*n+1)) (fraction 5 2)

end TruthMines.Results.StrictCircle
