# Propositional Proof Complexity

Shared graduate- and research-level foundation infrastructure for **Propositional Proof Complexity** under `TruthMines/Core/Complexity/ProofComplexity/`, built directly on [`TruthMines.Core.Complexity.CookLevin`](../CookLevin/README.md) and [`TruthMines.Core.Complexity.FiniteStackTM2`](../FiniteStackTM2/README.md).

All results are proved unconditionally in Lean 4 using only the standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and full Lean 4.35 `module` isolation.

## Integration with `CookLevin` and `FiniteStackTM2`

Rather than introducing a disconnected complexity-class or CNF representation, this package builds directly on existing `TruthMines.Core.Complexity` abstractions:

- **Uniform polynomial time & classes:** `CookReckhow.lean` defines `InCoNP`, `CoNPHard`, `CoNPComplete`, `NPeqCoNP`, and `UNSAT` directly on `CookLevin.InNP`, `CookLevin.PolyTimeReducible`, `CookLevin.pairBoolEncoding`, `CookLevin.decodeCNFBits`, `CookLevin.SAT`, and Mathlib's `Turing.TM2ComputableInPolyTime`, reusing `CookLevin.sat_npComplete`, `CookLevin.TM2Closure` (`hornerPolyCarryFinStackTM2`, `cmpLenTagFinStackTM2`, `guardOptFinStackTM2`, `InNP.of_reducible`), and `FiniteStackTM2` (`FinStackTM2ComputableInPolyTime`, `compFinStackTM2`, `outLenPoly`, `evalsTo_embedStmtR`).
- **CNF / literal representation:** `Resolution.lean`, `SizeWidth.lean`, and `ExpLowerBound.lean` operate over `CookLevin.Lit`, with explicit semantic bridges (`toResClause`, `toResCNF`, `toResCNF_satisfiable_iff`, `cnf_unsatisfiable_iff_refutable`, `cnf_unsatisfiable_iff_tree_refutable`) connecting `ResCNF` (`Finset (Finset CookLevin.Lit)`) directly to `CookLevin.CNF`.

## Module Overview

| Module | Contents & Headline Theorems |
| --- | --- |
| [`CookReckhow.lean`](CookReckhow.lean) | `coNP`-completeness of `SATᶜ` (`satCompl_coNPComplete`) and `UNSAT` (`unsat_coNPComplete`); verifier-based `ProofSystem` and Cook–Reckhow surjective-function `CRProofSystem` with `Simulates`, `PSimulates` (reflexive, transitive, preserves `IsPolyBounded`), `PEquiv`, and poly-time conversions between both formulations; `exists_polyBounded_proofSystem_iff_inNP`, `exists_polyBounded_crProofSystem_iff_inNP`; the **Cook–Reckhow theorem** (`cook_reckhow_of_coNPComplete`, `cook_reckhow_satCompl`, `cook_reckhow_unsat`, `cook_reckhow_surjective_of_coNPComplete`, `cook_reckhow_surjective_satCompl`, `cook_reckhow_surjective_unsat`). |
| [`Resolution.lean`](Resolution.lean) | Clauses (`ResClause`), CNFs (`ResCNF`), clause/CNF width, variable sets, literal restriction (`restrictCNF`), DAG-like Resolution (`ResDerivation`, `ResRefutation`), tree-like Resolution (`TreeResDerivation`), tree-to-DAG conversion (`TreeResDerivation.toResRefutation`), restriction lemmas (`ResDerivation.restrict`, `ResRefutation.restrict`, `TreeResDerivation.restrict`), soundness (`ResDerivation.sound`, `ResRefutation.unsatisfiable`, `TreeResDerivation.sound`, `TreeResDerivation.unsatisfiable`), refutational completeness (`resolution_complete_tree`, `resolution_complete`, `cnf_unsatisfiable_iff_refutable`, `cnf_unsatisfiable_iff_tree_refutable`), and minimum refutation width (`minResWidth`, `minResWidth_le_vars_card`). |
| [`SizeWidth.lean`](SizeWidth.lean) | **Ben-Sasson–Wigderson (2001) size–width trade-offs:** exact tree-like lower bound `2 ^ (minResWidth F - cnfWidth F) ≤ d.leafCount ≤ d.size` (`bsw_tree_width_bound`, `bsw_tree_leafCount_lower_bound`, `bsw_tree_size_lower_bound`), iterative restriction width-reduction lemma (`bsw_width_reduction`), and general DAG-like exponential size–width lower bounds (`bsw_dag_size_lower_bound` with exponent `(w - w₀ - 1)² / (8n)`, and `bsw_dag_size_lower_bound_of_gap` with exponent `(w - w₀)² / (10n)` for `w ≥ w₀ + 2`). |
| [`ExpLowerBound.lean`](ExpLowerBound.lean) | Tseitin contradictions `tseitinResCNF` / `tseitinCNF` over finite simple graphs with odd-charge unsatisfiability (`tseitin_unsatisfiable`); Ben-Sasson–Wigderson linear width lower bound `e ≤ minResWidth (tseitinResCNF G f)` (`tseitin_width_lower_bound`) and general size lower bound (`tseitin_size_lower_bound`); Pinsker counting existence proof of connected bounded-degree expanders (`exists_connected_expander`: `deg ≤ 22`, `|E| ≤ 11n`, balanced edge expansion `≥ n / 64` for all `n ≥ 200`); unconditional exponential DAG Resolution size lower bound (`exists_bounded_width_cnf_exp_resolution_lower_bound`: for all `n ≥ 2816`, a bounded-width `CookLevin.CNF` with width `≤ 22`, `≤ 11n` variables, `minResWidth ≥ n / 64`, and `S(π) ≥ exp(n / 3300000)`); and concrete small-`n` witnesses (`witness_tseitin_K3`, `witness_tseitin_K4_width_gap`). |
| [`ProofComplexity.lean`](ProofComplexity.lean) | Umbrella module re-exporting all four submodules. |

## Scope Notes

- The expander family in `ExpLowerBound.lean` is proved to exist unconditionally for all `n ≥ 200` via Pinsker's probabilistic/counting argument over the `n`-cycle superposed with `10` permutations (avoiding unproved assumptions about explicit algebraic expanders), complemented by explicit concrete graphs `K_3` and `K_4` for small-`n` non-vacuous witnesses.
- Stronger proof systems (Cutting Planes, Polynomial Calculus, Frege, Extended Frege) and interactive or quantum proof complexity are left for follow-up foundation PRs building on `CookReckhow` and `Resolution`.

## References

- S. A. Cook and R. A. Reckhow, *The relative efficiency of propositional proof systems*, Journal of Symbolic Logic 44(1) (1979), 36–50.
- G. S. Tseitin, *On the complexity of derivation in propositional calculus*, Seminars in Mathematics, V. A. Steklov Mathematical Institute 8 (1970), 115–125.
- M. S. Pinsker, *On the complexity of a concentrator*, 7th International Teletraffic Congress (1973), 318/1–318/4.
- A. Haken, *The intractability of resolution*, Theoretical Computer Science 39 (1985), 297–308.
- A. Urquhart, *Hard examples for resolution*, Journal of the ACM 34(1) (1987), 209–219.
- E. Ben-Sasson and A. Wigderson, *Short proofs are narrow — resolution made simple*, Journal of the ACM 48(2) (2001), 149–169.
- J. Krajíček, *Proof Complexity*, Cambridge University Press (2019).
