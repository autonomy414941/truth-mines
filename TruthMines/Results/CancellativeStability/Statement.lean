module

public import TruthMines.Results.CancellativeRegion.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Statement: The quadratic cost of imbalance for cancellative pairs

Specification for `quadratic_imbalance`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.CancellativeStability

open Filter Real TruthMines.Cancellative

/-- Sharp order of the cost of an imbalance of at least d nats per coordinate.
The converse holds at every length and the examples exist at every sufficiently
large length. -/
def Claim.quadratic_imbalance : Prop :=
  ∀ {d : ℝ}, 0 < d → d ≤ 1/25 →
    (∀ (n : ℕ) (F G : Family (Fin n)), F.Nonempty → G.Nonempty →
      Decodes F G → Decodes G F → n*d ≤ |log F.card - log G.card| →
      log F.card + log G.card ≤ n*(2*log (3/2)-d^2/8)) ∧
    ∀ᶠ n : ℕ in atTop, ∃ F G : Family (Fin n), F.Nonempty ∧ G.Nonempty ∧
      Decodes F G ∧ Decodes G F ∧ n*d ≤ log F.card - log G.card ∧
      n*(2*log (3/2)-3*d^2/4) ≤ log F.card + log G.card

end TruthMines.Results.CancellativeStability
