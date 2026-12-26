module

public import TruthMines.Results.Sandglass.Statement

/-!
# Statement: A bound below 2.2ⁿ for recovering pairs

Specification for `recovering_pair_bound` and `recovering_pair_bound_nat`
via the antithetic second draw coupling.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SandglassCoupling

open Finset TruthMines.Sandglass

/-- Every pair of recovering families on an n-set has product at most (2199/1000)ⁿ. -/
def Claim.recovering_pair_bound : Prop :=
  ∀ {I : Type} [Fintype I] {𝒜 ℬ : Finset (Finset I)}, Recovering 𝒜 ℬ →
    (𝒜.card : ℝ) * ℬ.card ≤ (2.199 : ℝ) ^ Fintype.card I

def Claim.recovering_pair_bound_nat : Prop :=
  ∀ {n : ℕ} {S T : Finset (Finset (Fin n))}, Recovering S T →
    S.card * T.card * 1000^n ≤ 2199^n

end TruthMines.Results.SandglassCoupling
