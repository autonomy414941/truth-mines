module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Countable

/-!
# Definitions and Claims for Oscillation of Ewens Invariant-Set Probabilities

Defines the limiting Poisson model (`weight`, `conditionalHit`, `hit`, `delta`, `scaled`,
`exceptional`) of Burnette (`arXiv:2611.41875`, §6) and declares `Claim.exceptional_finite`
and `Claim.exceptional_countable`.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Classical

namespace TruthMines.Probability.EwensInvariantSets

/-- Weight of an ordered sample of cycle lengths from `1` through `k`. -/
def weight {k m : ℕ} (x : Fin m → Fin k) : ℝ :=
  ∏ i, ((x i).val + 1 : ℝ)⁻¹

/-- Conditional probability of hitting `k` given `m` cycles. Each length `j`
has probability proportional to `1 / j`. Occurrences are distinguished. -/
def conditionalHit (k m : ℕ) : ℝ :=
  (∑ x : Fin m → Fin k, if ∃ S : Finset (Fin m), ∑ i ∈ S, ((x i).val + 1) = k
    then weight x else 0) / ∑ x : Fin m → Fin k, weight x

/-- Mix over the Poisson total with mean `θ` times the `k`-th harmonic number. -/
def hit (θ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(θ * harmonic k)) *
    ∑' m : ℕ, conditionalHit k m * ((θ * (harmonic k : ℝ)) ^ m / m.factorial)

/-- The exponent `D(θ) + 1 - θ` at `θ = exp s`. -/
def delta (s : ℝ) : ℝ :=
  Real.exp s - (1 + Real.log (Real.log 2) + s) / Real.log 2

def scaled (s : ℝ) (k : ℕ) : ℝ :=
  Real.log k ^ (3 / 2 : ℝ) * (k : ℝ) ^ delta s * hit (Real.exp s) k

/-- The log parameters with a finite strictly positive leading constant. -/
def exceptional : Set ℝ :=
  {s | ∃ q : ℝ, 0 < q ∧ Tendsto (scaled s) atTop (𝓝 q)}

/-- In an interval with bounded normalized sequences at its two endpoints,
only finitely many exceptions occur in any compact subinterval. -/
def Claim.exceptional_finite : Prop :=
  ∀ {a b c d : ℝ}, a < c → d < b →
    BddAbove (range (scaled a)) → BddAbove (range (scaled b)) →
    (exceptional ∩ Icc c d).Finite

/-- Without any order estimates, there are at most countably many
log parameters with a positive constant equivalent. -/
def Claim.exceptional_countable : Prop :=
  exceptional.Countable

end TruthMines.Probability.EwensInvariantSets
