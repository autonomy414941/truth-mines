module

public import TruthMines.Results.LiftComposition.Statement.Local

/-! A decision obstruction to quantum alphabet reduction by edge replacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

/-- The two regular covers have a constant logical promise gap. Yet for
every qubit replacement, each state on the parallel cover transfers to
one pure product assignment on the crossed cover. The error depends
on the locality k and the per-term list size h, never the padded block
length or the number of tests. There is no encoding assumption. -/
def Claim.liftGap : Prop :=
  ∀ (R : Type) [Fintype R] [Nonempty R],
    (∃ w : Wave R, unit w ∧ logical (parallel R) w = 0) ∧
    (∀ w : Wave R, unit w → 1 / 88 ≤ logical (crossed R) w) ∧
    ∀ (T : Type) [Fintype T] (m h k : ℕ), 0 < h →
    ∀ (H : Replacement R T m h k) (ψ : Layout R (Bits m) → ℂ), unit ψ →
      ∃ u : Site R → Bits m → ℂ, (∀ a, unit (u a)) ∧ unit (tensor u) ∧
        H.energy (crossed R) (tensor u) ≤ H.energy (parallel R) ψ +
          4 * 3^k * Real.sqrt (h * Real.log 6 / Fintype.card (Part R))

end TruthMines.Results.LiftComposition
