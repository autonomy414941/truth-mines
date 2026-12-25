# Gaussian Polynomial Unlinking in Dimension Three

For arbitrary degrees, two independent homogeneous real polynomials of a standard
three-dimensional Gaussian depend, in some orthogonal coordinates, on disjoint coordinate
blocks (the homogeneous U-conjecture in three dimensions).

## Formal statements and verification

- [Statement.lean](Statement.lean) declares `Claim.unlink_nonconstant` (intrinsic line-versus-plane
  separation) and `Claim.homogeneous_unlinking` (full linear isometry equivalence and
  complementary coordinate blocks, including constants).
- [Solution.lean](Solution.lean) proves both claims from the internal proof modules
  (ending at [Main.lean](Main.lean)).

```sh
lake build TruthMines.Results.Unlinking.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/Unlinking/*.lean
```
