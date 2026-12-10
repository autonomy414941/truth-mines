import TruthMines.Frontier
import TruthMines.MultiplicativeComplexity.OutputProjections

/-!
# Separations with few AND gates or few outputs

Obuchi's map separates multiplicative complexity from quadratic multiplicative complexity with
six inputs, five outputs, and six AND gates. The propositions here ask how small a separation
can be.

Five of the six questions below are settled in Lean in companion modules of this directory:
* `FiveGateOptimality` proves `noSeparationUpToFiveGatesOnSixInputs` and
  `not_separationWithFiveGates` (via the general `t ≤ 5` theorem `qmcLe_of_mcLe_le_five`,
  machine-checking the small-budget result of `my-name-is-yu/math`).
* `FourOutputSeparation` proves `separationWithFourOutputs` with exact costs `MC = 6` and
  `qMC = 7` on the six-input, four-output witness from `my-name-is-yu/math`.
* `OutputProjectionLowerBounds` proves `otherOutputProjectionsNeedSixGates`, machine-checking the
  five-gate unrestricted lower bounds for the 28 non-exceptional output directions from
  `experiments/output-projections` and `experiments/few-gate-separations`.
* `FiveInputOptimality` proves `not_separationOnFiveInputs`, machine-checking the five-input
  optimality result reported computationally in `xennygrimmato/math`.

The remaining question `SeparationWithThreeOutputs` stays open: external checks in
`my-name-is-yu/math` and `xennygrimmato/math` rule out separations on six inputs (and
`my-name-is-yu/math` also rules out seven inputs), leaving eight or more inputs open.
-/

namespace TruthMines.MultiplicativeComplexity

open SixVsSeven

/-- On six inputs, a map that has a quadratic circuit and a circuit with at most five AND gates
has a quadratic circuit with the same number of AND gates.

Outside this library, checked on 2026-11-30: `my-name-is-yu/math` gives a written and finite-search
proof for every number of inputs, and `experiments/few-gate-separations` checks six inputs by C
search. Settled in Lean for all input counts by `qmcLe_of_mcLe_le_five` and
`noSeparationUpToFiveGatesOnSixInputs` in `FiveGateOptimality`. -/
@[open_question, search_keys "quadratic-mc-gap" "multiplicative complexity quadratic circuits"]
def NoSeparationUpToFiveGatesOnSixInputs : Prop :=
  ∀ (k : ℕ) (f : (Fin 6 → F) → Fin k → F), (∃ t, QMCLe f t) → ∀ t ≤ 5, MCLe f t → QMCLe f t

/-- Up to a multiple of a nonzero direction other than the three with bit masks 8, 16, and 24,
no circuit with five AND gates computes `Qmap`.

Supported computationally by `experiments/few-gate-separations` and
`experiments/output-projections`, and settled in Lean by `otherOutputProjectionsNeedSixGates` in
`OutputProjectionLowerBounds`. -/
@[open_question, search_keys "quadratic-mc-gap" "multiplicative complexity quadratic circuits"]
def OtherOutputProjectionsNeedSixGates : Prop :=
  ∀ m : Fin 32, m ≠ 0 → m ≠ 8 → m ≠ 16 → m ≠ 24 → ∀ e : (Fin 6 → F) → F,
    ¬ MCLe (fun x a => Qmap x a + OutputProjections.direction m a * e x) 5

/-- Some map with three outputs separates the two measures.

Outside this library, checked on 2026-11-30: `my-name-is-yu/math` and `xennygrimmato/math` find
none on seven or fewer inputs and leave eight or more inputs open. -/
@[open_question, search_keys "quadratic-mc-gap" "multiplicative complexity quadratic circuits"]
def SeparationWithThreeOutputs : Prop :=
  ∃ (n : ℕ) (f : (Fin n → F) → Fin 3 → F), Separates f

/-- Some map with four outputs separates the two measures.

Outside this library, checked on 2026-11-30: `my-name-is-yu/math` and `xennygrimmato/math` each
report such a map on six inputs, the first with Lean proofs. Settled in Lean in this library by
`separationWithFourOutputs` in `FourOutputSeparation` (with exact bounds `MC = 6` and `qMC = 7`). -/
@[open_question, search_keys "quadratic-mc-gap" "multiplicative complexity quadratic circuits"]
def SeparationWithFourOutputs : Prop :=
  ∃ (n : ℕ) (f : (Fin n → F) → Fin 4 → F), Separates f

/-- Some map on five inputs separates the two measures.

Outside this library, checked on 2026-11-30: `xennygrimmato/math` reports by computation that no
such map exists. Settled negatively in Lean by `not_separationOnFiveInputs` in
`FiveInputOptimality`. -/
@[open_question, search_keys "quadratic-mc-gap" "multiplicative complexity quadratic circuits"]
def SeparationOnFiveInputs : Prop :=
  ∃ (k : ℕ) (f : (Fin 5 → F) → Fin k → F), Separates f

/-- Some map separates the two measures with at most five AND gates.

Outside this library, checked on 2026-11-30: `my-name-is-yu/math` gives a written and finite-search
proof that no such map exists. Settled negatively in Lean by `not_separationWithFiveGates` in
`FiveGateOptimality`. -/
@[open_question, search_keys "quadratic-mc-gap" "multiplicative complexity quadratic circuits"]
def SeparationWithFiveGates : Prop :=
  ∃ (n k : ℕ) (f : (Fin n → F) → Fin k → F), (∃ t, QMCLe f t) ∧ MCLe f 5 ∧ ¬ QMCLe f 5

end TruthMines.MultiplicativeComplexity
