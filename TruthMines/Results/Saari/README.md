# Planar Saari Rigidity for Arbitrary Masses in Two Complex Modes

Proves that every centered collision-free solution of the planar Newtonian `N`-body problem
with arbitrary positive masses and constant polar inertia whose positions span at most two
complex dimensions rotates uniformly, with no bound on the number of bodies.

## Formal statements and verification

- [Statement.lean](Statement.lean) declares `Claim.saari_planar_rank_two`.
- [Solution.lean](Solution.lean) proves the claim from the internal proof modules
  (ending at [Rotation.lean](Rotation.lean)).

```sh
lake build TruthMines.Results.Saari.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/Saari/*.lean
```
