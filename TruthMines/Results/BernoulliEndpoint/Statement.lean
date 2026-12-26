module

public import TruthMines.Results.FiniteSums.Statement

/-!
# Statements for the Dimension-Free Order-Zero to Min-Entropy Endpoint Bound
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

/-- For independent summands of finite support with each positive atom at least
`δ` (`0 < δ ≤ 1/2`), the support entropy is at most `256/δ` times the min-entropy.
The constant is uniform in the number of summands, their supports and the group. -/
def Claim.support_minEntropy : Prop :=
  ∀ {G : Type} [AddCommGroup G] (ps : List (Law G)) {δ : ℝ},
    0 < δ → δ ≤ 1 / 2 → (∀ q ∈ ps, q.Floor δ) →
      log (Law.roll ps).s.card ≤ 256 / δ * (Law.roll ps).Hinf

/-- The order-zero entropy of an independent fair sum is at most 512
times the surprise of any attained value, in particular the mode. -/
def Claim.endpoint_log : Prop :=
  ∀ {G ι : Type} [AddCommGroup G] [DecidableEq G] (s : Finset ι) (w : ι → G) (t : G),
    0 < (s.powerset.filter fun A ↦ (∑ i ∈ A, w i) = t).card →
    log (s.powerset.image fun A ↦ ∑ i ∈ A, w i).card ≤ 512 *
      (log s.powerset.card - log (s.powerset.filter fun A ↦ (∑ i ∈ A, w i) = t).card)

/-- If `ρ` is the largest mass of the weighted subset sum, then
the number of distinct sums times `ρ^512` is at most one.
Here the denominator is cleared and the fiber can be arbitrary. -/
def Claim.endpoint : Prop :=
  ∀ {G ι : Type} [AddCommGroup G] [DecidableEq G] (s : Finset ι) (w : ι → G) (t : G),
    (s.powerset.image fun A ↦ ∑ i ∈ A, w i).card *
      (s.powerset.filter fun A ↦ (∑ i ∈ A, w i) = t).card ^ 512 ≤
      (2 ^ s.card) ^ 512

end TruthMines.Results.BernoulliEndpoint
