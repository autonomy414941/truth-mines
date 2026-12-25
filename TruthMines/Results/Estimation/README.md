# Mitter Multiplier Rigidity and Solvability from a Restricted Levine Order Test

In the Euclidean estimation algebra (acting on smooth real functions on a finite-dimensional
Euclidean space), the Mitter conjecture asserts that every multiplication operator in the
algebra is affine, and the Levine conjecture bounds the differential order of every element
by two (Yau, Chen, Jiao, Kang, Sun, and Tao, *Principles of Nonlinear Filtering Theory*, §6.1).

With affine observations, even the restriction of the Levine test to two repetitions of a
single affine multiplier from the algebra followed by one arbitrary smooth multiplier
(`AffineTest`) implies solvability and full multiplier rigidity across all ranks.

## Formal statements and verification

- [Statement.lean](Statement.lean) declares `Claim.solvable_of_affine_test`,
  `Claim.affine_of_test`, and `Claim.mitter_of_levine`.
- [Solution.lean](Solution.lean) proves all three claims from the internal proof modules
  (ending at [Mitter.lean](Mitter.lean)).

```sh
lake build TruthMines.Results.Estimation.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/Estimation/*.lean
```
