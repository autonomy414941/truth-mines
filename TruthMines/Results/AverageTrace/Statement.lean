module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace

/-!
# Statements for average-case deletion trace reconstruction

Uses the shared Core trace experiment and declares `risk` and the headline claim
`Claim.average_trace_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real Filter
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

def risk (p : Parameter) (n t : ℕ) (decode : List Bits → Bits) :=
  (source n).E fun x => prob (sample (trace p x) t) (fun r => decode r ≠ x)

/-- For every fixed deletion probability strictly between zero and one,
and all sufficiently large n, a deterministic decoder recovers an iid fair
binary word with failure probability at most 1/n. The number of independent
traces is at most exp(10^44 (log log n)^131). -/
def Claim.average_trace_reconstruction : Prop :=
  ∀ (p : Parameter),
    ∀ᶠ n : ℕ in atTop, ∃ (t : ℕ) (decode : List Bits → Bits),
      (t:ℝ) ≤ exp (10^44*(log (log n))^131) ∧ risk p n t decode ≤ 1/n

end

end TruthMines.Results.AverageTrace
