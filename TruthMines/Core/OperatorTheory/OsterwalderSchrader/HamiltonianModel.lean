module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianCoordinates
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianResolvent
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicMeasure

/-!
# Specification of the global spectral logarithm of a positive transfer

The desired Hamiltonian is a genuine possibly unbounded Mathlib partial operator
on the full orthogonal complement of the transfer kernel. Its resolvent, graph,
domain, nonnegativity and zero-energy space are specified independently of any
chosen cyclic observable.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian

open CyclicSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Transfer coordinate expressed in the bounded logarithmic resolvent scale. -/
def resolventCoordinate : C(unitInterval, ℝ) :=
  timeCoordinate.comp ⟨logarithmicCoordinates, logarithmicCoordinates.continuous⟩

/-- Inverse continuous scalar coordinate for recovery of the original transfer. -/
def heatCoordinate : C(unitInterval, ℝ) :=
  timeCoordinate.comp ⟨logarithmicCoordinates.symm, logarithmicCoordinates.symm.continuous⟩

/-- Continuous scalar transform of the actual transfer, with zero extension at its kernel.
No spectral gap or injectivity is required. -/
def boundedLogResolvent (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) : H →L[ℂ] H :=
  realCalculus T hT hn resolventCoordinate

/-- Recover a transfer from its positive resolvent coordinate by the inverse bounded
continuous functional calculus. This is the resolvent form of exp(−H). -/
def recoverHeat (R : H →L[ℂ] H) (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) : H →L[ℂ] H :=
  realCalculus R hR hn heatCoordinate

/-- The graph encodes (1+A)⁻¹=R on the global supported Hilbert space. Density alone is
not a proxy for self-adjointness; the actual Mathlib unbounded adjoint is asserted. -/
def IsLogHamiltonian (T R : H →L[ℂ] H) (A : T.kerᗮ →ₗ.[ℂ] T.kerᗮ) : Prop :=
  IsSelfAdjoint A ∧ A.IsClosed ∧ Dense (A.domain : Set T.kerᗮ) ∧
    (∀ x : A.domain, 0 ≤ (inner ℂ (x : T.kerᗮ) (A x)).re) ∧
    (∀ y z : T.kerᗮ, (y,z) ∈ A.graph ↔ R ((y:H)+(z:H)) = (y:H)) ∧
    (∀ y : T.kerᗮ, y ∈ A.domain ↔ ∃ u : T.kerᗮ, R (u:H) = (y:H)) ∧
    ∀ y : T.kerᗮ, (y,0) ∈ A.graph ↔ T (y:H) = (y:H)

/-- The complete supported logarithm: exact global operator, maximal domain, uniqueness,
and recovery of the original transfer including its kernel. -/
def HasGlobalLogHamiltonian (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) : Prop :=
  let R := boundedLogResolvent T hT hn
  (∃ hR : R.IsPositive, ∃ hnR : ‖R‖ ≤ 1, recoverHeat R hR hnR = T ∧ R.ker = T.ker) ∧
    ∃! A : T.kerᗮ →ₗ.[ℂ] T.kerᗮ, IsLogHamiltonian T R A

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian
