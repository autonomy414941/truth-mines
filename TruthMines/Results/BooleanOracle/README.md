# Boolean-Closure Oracle Separation

Formalization of an oracle separating the Boolean closure of `NP` (collapsing to `P^{NP}` and the difference hierarchy over `UP`) from the polynomial hierarchy, `BPP^{NP}`, and any countable family of polynomial-time coherent (quantum) query algorithms.

## Public Claims

- `TruthMines.Results.BooleanOracle.Claim.world` / `TruthMines.Results.BooleanOracle.world` ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean)): existence of an oracle `A` satisfying `Oracle.Stack.World A`.
- `TruthMines.Results.BooleanOracle.Claim.quantum_world` / `TruthMines.Results.BooleanOracle.quantum_world` ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean)): for every countable family `C : ℕ → Oracle.Stack.CircuitFamily`, existence of an oracle `A` satisfying `Oracle.Stack.World A ∧ Oracle.Stack.HardFor A C (5 / 12)`.

## Documentation

See the companion exposition in [boolean-oracle/README.md](../../../boolean-oracle/README.md), [boolean-oracle/Proof.md](../../../boolean-oracle/Proof.md), and [boolean-oracle/Details.md](../../../boolean-oracle/Details.md).
