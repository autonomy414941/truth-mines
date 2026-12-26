module

public import TruthMines.Results.StanleyIdeal.Statement
public import TruthMines.Results.StanleyIdeal.Certificate

/-!
# From interval partitions to Stanley decompositions

Re-exports `supp`, `flag`, and lifts Boolean interval partitions to fine-multigraded
Stanley decompositions via `TruthMines.Core.Combinatorics.Partitions.lift_stanley`.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset Core.Combinatorics

export TruthMines.Core.Combinatorics (supp mem_supp flag supp_flag)

variable {W : Type} [Fintype W]

variable [DecidableEq W] {D : Set (Finset W)}

theorem lift_partition {Q : Set (Finset W × Finset W)}
    (hc : ∀ s ∈ D, ∀ t ∈ D, ∀ u, s ⊆ u → u ⊆ t → u ∈ D) (hq : Partitions D Q) :
    ∃ P, Decomposes D P ∧ ∀ p ∈ P, ∃ q ∈ Q, p.free = q.2 :=
  hq.lift_stanley (fun q hqm u h₁ h₂ =>
    hc _ (hq.1 q hqm).1 _ (hq.1 q hqm).2.1 u h₁ h₂)

end TruthMines.Results.StanleyIdeal
