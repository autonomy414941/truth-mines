# A counterexample to the Das–De–Mondal class-number congruence

For the primes 5, 13, 101 and 109, their product is P = 715585. With q = 131,
n = Pq = 93741635. Both reduced-form counts are 32 modulo 64. The congruence
in [Theorem 1.2](https://arxiv.org/abs/2604.23482v1) predicts a difference of 32.

- `Statement.lean` defines the congruent-number elliptic curve `congruentCurve`,
  two-torsion predicate `IsTwoTorsionPoint`, real/p-adic/adelic two-covering
  solubility, Gauss reduced binary quadratic form class numbers
  `imagQuadFormClassNumber`, `IsCongruentNumber`, `dasDeMondalMatrix`, and all
  headline `Claim.*` propositions.
- `ReducedFormClassNumbers.lean` certifies the counts 480 for P and 2336 for n.
- `UnconditionalCorankPairShaAndClassRank.lean` verifies the matrix rank 3,
  the Legendre symbols, an explicit rational right triangle and an infinite-order
  point.
- `Solution.lean` proves `dasDeMondalTheorem1_2ClassCongruence_false` and
  `dasDeMondal_theorem1_2_counterexample_verified` for the arithmetic implication
  (together with the Mordell–Weil rank and adelic solubility claims below). The
  interpretation of reduced forms as ideal classes and the finiteness of the
  cohomological Sha[2] in hypothesis (c) are external; the latter follows from
  finiteness of the 2-Selmer group.

## Descent and local solubility

`WeierstrassTwoDescentAndHeight.lean` proves the Kummer criterion for independence
and the two-torsion characterization for positive odd squarefree n.
`freeRankPair_twin_2035` and `freeRankPair_3790603195` (exported in `Solution.lean`)
exhibit two independent rational points on each of the corresponding curves.

`AdelicDiagonalSolubility.lean` proves the diagonal family theorem
(`adelicTwoCoveringSoluble_diagonal_family`) over the reals and every p-adic field.
Its applications include 25715 (`adelicTwoCoveringSoluble_25715`) and 414859355
(`adelicTwoCoveringSoluble_414859355`, proved via `GaussianBiquadraticDiagonalTorsor.lean`).
Local solubility alone leaves global solubility undecided.

## Verification

From the repository root:

```bash
lake build TruthMines.Results.BsdCorankPairSelmerObstructions.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/BsdCorankPairSelmerObstructions/*.lean
```
