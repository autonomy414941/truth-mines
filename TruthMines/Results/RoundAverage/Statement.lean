module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace
public import TruthMines.Results.CircularTrace.Statement

/-!
# Statements for subpolynomial average-case circular trace reconstruction

Declares `averageError` and the headline claim
`Claim.average_circular_trace_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Real Filter CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

/-- Average failure to recover the input up to rotation for iid fair bits
and independent circular traces. -/
def averageError (p : Parameter) (n M : ℕ) (D : List Bits → Bits) :=
  (source n).E fun x => prob (sample (circular p x) M) (fun u => ¬ List.IsRotated x (D u))

/-- At every fixed deletion probability in (0,1), given any positive ε,
all sufficiently large lengths admit a deterministic estimator with
average failure at most 1/n^10 using at most n^ε circular traces.
The sharper explicit bound is quasipolynomial in log n. -/
def Claim.average_circular_trace_reconstruction : Prop :=
  ∀ (p : Parameter) (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (decode : List Bits → Bits),
      (M:ℝ) ≤ exp (10^47/(1-p.d)^2 * log (log n)^131) ∧ (M:ℝ) ≤ (n:ℝ)^ε ∧
        averageError p n M decode ≤ 1/n^10

end

end TruthMines.Results.RoundAverage
