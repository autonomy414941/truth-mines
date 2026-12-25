-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Statement.Defs

/-!
# Statements for the Boolean-Closure Oracle Separation

Claims the existence of an oracle `A` where the Boolean closure of `NP^A` collapses
to `P^{NP^A}` and `Difference (UP^A)` while staying strictly inside the polynomial
hierarchy and separated from `BPP^{NP^A}`, as well as a simultaneous separation from
any countable family of polynomial-time coherent (quantum) query algorithms.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle.Claim

/-- There exists an oracle realizing the clocked binary world separating the Boolean
closure of `NP` from the polynomial hierarchy and `BPP^NP`. -/
def world : Prop :=
  ∃ A, Oracle.Stack.World A

/-- For any countable family of polynomial-time coherent query circuit families, there
exists an oracle realizing `World` that simultaneously defeats every family with gap
`5 / 12`. -/
def quantum_world : Prop :=
  ∀ C : ℕ → Oracle.Stack.CircuitFamily,
    ∃ A, Oracle.Stack.World A ∧ Oracle.Stack.HardFor A C (5 / 12)

end TruthMines.Results.BooleanOracle.Claim
