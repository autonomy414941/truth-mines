module

public import TruthMines.Core.InformationTheory.DeletionChannel.Words
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Statements for large-alphabet deletion capacity at fixed deletion probability

Uses the shared Core finite-alphabet deletion kernel and declares `Law`, `marginal`, `information`, `block`, `capacity`,
`benchmark`, `phi`, `noise`, `priceOne`, `priceTwo`, `excess` and the five
headline claims: `Claim.capacity_le`, `Claim.capacity_bounds`,
`Claim.correction_order`, `Claim.capacity_limit`, and `Claim.capacity_coefficient`.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real Filter Topology

variable {q n : ℕ} {d : ℝ}

/-- An arbitrary law on the length-n input words. Values elsewhere are immaterial. -/
structure Law (q n : ℕ) where
  p : Word q → ℝ
  nonneg : ∀ x ∈ words q n, 0 ≤ p x
  total : ∑ x ∈ words q n, p x = 1

def marginal (d : ℝ) (P : Law q n) (y : Word q) : ℝ :=
  ∑ x ∈ words q n, P.p x * channel d x y

/-- Mutual information in nats, as the expected log likelihood ratio. -/
def information (d : ℝ) (P : Law q n) : ℝ :=
  ∑ x ∈ words q n, P.p x * (avg d x (fun y => log (channel d x y)) -
    avg d x (fun y => log (marginal d P y)))

/-- Shannon's block information capacity per input symbol. -/
def block (q : ℕ) (d : ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range fun P : Law q n => information d P / n)

/-- The Dobrushin capacity formula, using subadditivity of block information. -/
def capacity (q : ℕ) (d : ℝ) : ℝ :=
  sInf (Set.range fun n : ℕ => block q d (n+1))

/-- Uniform-input benchmark obtained by charging the full mask entropy. -/
def benchmark (q : ℕ) (d : ℝ) : ℝ :=
  (1-d)*log q + d*log d + (1-d)*log (1-d)

def phi (x : ℝ) : ℝ := x * log x

/-- Negative binary entropy of one deletion flag. -/
def noise (d : ℝ) : ℝ := phi d + phi (1-d)

def priceOne (d : ℝ) : ℝ := d * (1 - log d - log (1-d)) / (1-d)
def priceTwo (d : ℝ) : ℝ := -(d*d*log d) / (1-d)^2

def excess (d : ℝ) : ℝ := exp (priceOne d + priceTwo d) - 1

/-- Non-asymptotic upper bound on deletion capacity via the common output measure. -/
def Claim.capacity_le : Prop :=
  ∀ {q : ℕ} {d : ℝ}, 2 ≤ q → 0 < d → d < 1 →
    capacity q d ≤ noise d + (1-d)*log (q + excess d)

/-- Two-sided bounds, with the same power of q on both sides. -/
def Claim.capacity_bounds : Prop :=
  ∀ {q : ℕ} {d : ℝ}, 2 ≤ q → 0 < d → d < 1 →
    2 * (d*(1-d)) * log 2 / q ≤ capacity q d - benchmark q d ∧
    capacity q d - benchmark q d ≤ (1-d) * (exp (priceOne d + priceTwo d) - 1) / q

/-- The gap above the benchmark has order exactly 1/q for every fixed d. -/
def Claim.correction_order : Prop :=
  ∀ {d : ℝ}, 0 < d → d < 1 →
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
      c / q ≤ capacity q d - benchmark q d ∧ capacity q d - benchmark q d ≤ C / q

/-- The gap to the erasure bound tends to the entropy of one deletion flag. -/
def Claim.capacity_limit : Prop :=
  ∀ {d : ℝ}, 0 < d → d < 1 →
    Tendsto (fun q : ℕ => (1-d)*log q - capacity q d) atTop
      (𝓝 (-(d*log d + (1-d)*log (1-d))))

/-- Large-alphabet deletion capacity through the first reciprocal power of q. -/
def Claim.capacity_coefficient : Prop :=
  ∀ {d : ℝ}, 0 < d → d < 1 →
    Tendsto (fun q : ℕ => q*(capacity q d - benchmark q d)) atTop
      (𝓝 ((1-d)*((2:ℝ) ^ (2*d/(1-d)) - 1)))

end

end TruthMines.Results.LargeAlphabetDeletion
