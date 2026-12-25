-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Statement.Defs

/-!
# Statements for the Collapsed Boolean Hierarchy Oracle

Claims the existence of an oracle `A` where the Boolean hierarchy over `NP^A` collapses
to `P^{NP^A}` and `Difference (UP^A)` while staying strictly inside the polynomial
hierarchy, with a single tally witness in `PH^A` (with unambiguous projections for both
the language and its complement) lying outside both the Boolean closure of `NP^A` and
`BPP^{NP^A}`, as well as defeating any prescribed countable family of polynomial-time
coherent (quantum) query algorithms.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle.Claim

/-- There exists an oracle realizing the clocked binary world where the Boolean hierarchy
over `NP` collapses to `P^NP` and `Difference UP`, remains strictly contained in `PH`, and
admits an explicit tally witness in `PH` outside both the Boolean closure of `NP` and
`BPP^NP`. -/
def world : Prop :=
  ∃ A, Oracle.Stack.World A

/-- For any countable family of polynomial-time coherent query circuit families, there
exists an oracle realizing `World` that simultaneously defeats every family with gap
`5 / 12`. -/
def quantum_world : Prop :=
  ∀ C : ℕ → Oracle.Stack.CircuitFamily,
    ∃ A, Oracle.Stack.World A ∧ Oracle.Stack.HardFor A C (5 / 12)

end TruthMines.Results.BooleanOracle.Claim
