module

public import TruthMines.Results.RingSpinMoments.Statement.RingEnd

/-! An obstruction to projectively parallel spinors at the spatial
end of a balanced vacuum black ring. The two spins, the one-spin
limit and the extremal boundary are allowed. The connection may be
chosen separately for each exterior. -/
@[expose] public noncomputable section
namespace TruthMines.Results.RingSpinMoments


open Kelvin

/-- The indicated metric entries and the local spin-connection law
exclude a nonzero asymptotic parallel line. -/
def Claim.no_parallel_line : Prop :=
  ∀ (r : RingData) (H : SymmetricField) (B : MatFn) (x d : FieldFn) (A : Axis → MatFn),
    RingEnd r H B x d → SpinEnd H B A → ¬ ParallelLine A

end TruthMines.Results.RingSpinMoments
