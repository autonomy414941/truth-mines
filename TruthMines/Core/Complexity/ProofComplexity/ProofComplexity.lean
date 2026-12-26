module

public import TruthMines.Core.Complexity.ProofComplexity.CookReckhow
public import TruthMines.Core.Complexity.ProofComplexity.Resolution
public import TruthMines.Core.Complexity.ProofComplexity.SizeWidth
public import TruthMines.Core.Complexity.ProofComplexity.ExpLowerBound

/-!
# Propositional Proof Complexity

Umbrella module exporting propositional proof complexity foundations built directly on
`TruthMines.Core.Complexity.CookLevin` and `TruthMines.Core.Complexity.FiniteStackTM2`:

- `CookReckhow`: Cook–Reckhow (1979) propositional proof systems (both verifier-based
  `ProofSystem` and surjective-function `CRProofSystem`), `p`-simulation preorder and
  `p`-equivalence, `coNP`-completeness of `SATᶜ` and `UNSAT`, and the Cook–Reckhow theorem
  relating polynomially bounded proof systems to `NP = coNP`.
- `Resolution`: DAG-like and tree-like propositional Resolution over `CookLevin.Lit` /
  `CookLevin.CNF`, size and width measures, restriction lemmas, soundness, and refutational
  completeness.
- `SizeWidth`: Ben-Sasson–Wigderson (2001) size–width trade-off theorems for tree-like and
  general DAG-like Resolution.
- `ExpLowerBound`: Tseitin contradictions on bounded-degree graphs, the Ben-Sasson–Wigderson
  linear width lower bound via edge expansion, Pinsker's counting existence of bounded-degree
  connected expanders, an unconditional exponential DAG Resolution size lower bound for
  bounded-width `CookLevin.CNF` formulas, and concrete small-`n` witnesses (`K_3`, `K_4`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
