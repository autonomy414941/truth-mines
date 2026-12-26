module

public import TruthMines.Results.LiftComposition.Statement.Readout

/-! A gap obstruction for alphabet reduction by edge replacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

/-- Two covers exhibit a constant logical gap between them.
For every edge replacement, any physical witness for the YES cover
transfers to one product assignment on the NO cover with a loss
controlled only by the score bound and the size of each vertex readout.
In particular there is no hypothesis on the form of the YES witness. -/
def Claim.liftGap : Prop :=
  ∀ (R : Type) [Fintype R] [Nonempty R], ∃ σ τ : Twist R,
    (∃ w : Wave R, unit w ∧ logical σ w = 0) ∧
    (∀ w : Wave R, unit w → 1 / 88 ≤ logical τ w) ∧
    ∀ (X U T : Type) [Fintype X] [Fintype U] [Fintype T]
      (H : Gadget R X U T) (M : ℝ), 0 < M → 2 ≤ Fintype.card U →
      (∀ i j t a b z, |H.score i j t a b z| ≤ M) →
      ∀ w, H.state w → ∃ u, H.legal u ∧
        H.productEnergy τ u ≤ H.energy σ w +
          4 * M * Real.sqrt (Real.log (Fintype.card U) / Fintype.card (Part R))

end TruthMines.Results.LiftComposition
