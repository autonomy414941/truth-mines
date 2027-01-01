module

public import TruthMines.Results.LargeAlphabetDeletion.Statement

/-!
# Statements for the crossover law for large-alphabet deletion capacity

Declares `gain`, `copies`, `envelope`, and the headline claims
`Claim.crossover_bounds`, `Claim.capacity_crossover`, and `Claim.crossover_limit`.
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Real Filter Topology LargeAlphabetDeletion

/-- The gain in nats per surviving symbol at A = (1-d) log q. -/
def gain (A : ℝ) (k : ℕ) : ℝ := log k - (k-1)*A/2

def copies (A : ℝ) : ℕ := ⌈1 / (exp (A/2) - 1)⌉₊

def envelope (A : ℝ) : ℝ := gain A (copies A)

/-- An explicit finite-alphabet error bound, simultaneous in d. -/
def Claim.crossover_bounds : Prop :=
  ∀ {q : ℕ} {d : ℝ}, 2 ≤ q → 4 ≤ log q → 1 ≤ log (log q) →
    132*log (log q) ≤ log q → 0 < d → d < 1 →
    |(capacity q d - benchmark q d)/(1-d) - envelope ((1-d)*log q)| ≤
      142*log (log q)/log q

/-- The alphabet threshold is independent of the survival probability. -/
def Claim.capacity_crossover : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ q : ℕ in atTop, ∀ d : ℝ, 0 < d → d < 1 →
      |(capacity q d - benchmark q d)/(1-d) - envelope ((1-d)*log q)| < ε

/-- The nontrivial interpolation at survival probability A / log q. -/
def Claim.crossover_limit : Prop :=
  ∀ {A : ℝ}, 0 < A →
    Tendsto (fun q : ℕ => (capacity q (1-A/log q) - benchmark q (1-A/log q))/(A/log q))
      atTop (𝓝 (envelope A))

end

end TruthMines.Results.DeletionCrossover
