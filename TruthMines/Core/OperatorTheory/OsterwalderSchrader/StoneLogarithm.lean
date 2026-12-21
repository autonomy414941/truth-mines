module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianSupported
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneHamiltonian

/-! # Global real-time evolution of the spectral logarithm on the actual transfer support -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

open LogHamiltonian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unique maximal logarithm of the original bounded transfer has a unique strongly
continuous unitary group on its entire support, with its precise derivative graph. -/
def HasLogHamiltonianDynamics (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) : Prop :=
  ∃! A : T.kerᗮ →ₗ.[ℂ] T.kerᗮ, IsLogHamiltonian T (boundedLogResolvent T hT hn) A ∧
    HasHamiltonianDynamics A

theorem global_log_stone (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    HasLogHamiltonianDynamics T hT hn := by
  obtain ⟨_,A,hA,uniq⟩ := global_log_hamiltonian T hT hn
  exact ⟨A,⟨hA,nonnegative_selfAdjoint_stone A hA.1 hA.2.2.2.1⟩,fun B hB => uniq B hB.1⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
