module

public import TruthMines.Results.LiftComposition.Statement.Local

/-! A decision obstruction to quantum alphabet reduction by edge replacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

set_option synthInstance.maxSize 256 in
/-- The two regular covers have a constant logical promise gap. Yet for
every qubit replacement, each state on the parallel cover transfers to
one pure product assignment on the crossed cover. The error depends
on the locality k and the per-term list size h, never the padded block
length or the number of tests. There is no encoding assumption.
Conversely, for 2^q = 4|R| and a partition into |I| groups,
physical tests of locality 2q and width q|I| separate the very same
pair at outer degree 2|I||R| with the full promised constant. -/
def Claim.liftGap : Prop :=
  ∀ (R : Type) [Fintype R] [Nonempty R],
    (∃ w : Wave R, unit w ∧ logical (parallel R) w = 0) ∧
    (∀ w : Wave R, unit w → 1 / 88 ≤ logical (crossed R) w) ∧
    (∀ (T : Type) [Fintype T] (m h k : ℕ), 0 < h →
      ∀ (H : Replacement R T m h k) (ψ : Layout R (Bits m) → ℂ), unit ψ →
        ∃ u : Site R → Bits m → ℂ, (∀ a, unit (u a)) ∧ unit (tensor u) ∧
          H.energy (crossed R) (tensor u) ≤ H.energy (parallel R) ψ +
            4 * 3^k * Real.sqrt (h * Real.log 6 / Fintype.card (Part R))) ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (q : ℕ), Fintype.card (Letter R) = 2^q →
      ∃ H : Replacement (I × R) Unit (Fintype.card I * q) (Fintype.card I * q) (q+q),
        (∃ ψ, unit ψ ∧ H.energy (parallel (I × R)) ψ = 0) ∧
        ∀ ψ, unit ψ → 1 / 88 ≤ H.energy (crossed (I × R)) ψ

end TruthMines.Results.LiftComposition
