# Equivalence of Holroyd–Liggett's Two Critical Coloring Problems

Establishes an explicit bijection (`contract` and `expand`) between all stationary
one-dependent proper four-colorings of `ℤ` and all stationary two-dependent proper
three-colorings of `ℤ`, proving that the two uniqueness questions in Holroyd and Liggett,
*Finitely dependent coloring* (Forum Math. Pi 4, 2016, open problem (i)) are equivalent.

## Formal statements and verification

- [Statement.lean](Statement.lean) declares `Claim.contract_law`, `Claim.expand_law`,
  `Claim.contract_expand`, `Claim.expand_contract`, and `Claim.uniqueness_iff`.
- [Solution.lean](Solution.lean) proves all five claims from the internal proof modules
  (ending at [Equivalence.lean](Equivalence.lean)).

```sh
lake build TruthMines.Results.FourColor.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/FourColor/*.lean
```
