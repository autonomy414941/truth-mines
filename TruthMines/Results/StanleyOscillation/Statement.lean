module

public import TruthMines.Core.Combinatorics.StanleyDecomposition

/-!
# Statement: Nonconvergence of Stanley depth for quotients by ordinary powers

Specification for `quotient_oscillation`.
-/

@[expose] public section

namespace TruthMines.Results.StanleyOscillation

open Core.Combinatorics

inductive V
  | u | v | a₁ | a₂ | b₁ | b₂ | p | q | r
  deriving DecidableEq

open V in
instance : Fintype V :=
  ⟨{u,v,a₁,a₂,b₁,b₂,p,q,r}, fun i => by cases i <;> decide⟩

/-- The threshold at two alternates at every positive integer. Finite
decompositions exist at all indices, including the even ones. -/
def Claim.quotient_oscillation : Prop :=
  ∃ I : Set (V → ℕ), I.Nonempty ∧ 0 ∉ I ∧ Upper I ∧
    ∀ k : ℕ, 0 < k → (∃ P, Decomposes (ordinary I k)ᶜ P) ∧
      ((∃ P, Decomposes (ordinary I k)ᶜ P ∧ ∀ s ∈ P, 2 ≤ s.free.card) ↔ k%2 = 1)

end TruthMines.Results.StanleyOscillation
