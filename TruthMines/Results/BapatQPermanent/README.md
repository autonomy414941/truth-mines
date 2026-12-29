# Real $q$-permanent monotonicity

An order-272 integer matrix (from the removed `experiments/bapat-q-permanent-conjecture` directory)
has decreasing $q$-permanent on $[24999999/25000000,1]$.
This directory proves the implication from the three explicit numerical
conditions in `certificate` to the full conclusion for the matrix.
The accompanying experiment supplies and checks those inputs in exact arithmetic
outside Lean.

All declarations below are in `TruthMines.Results.BapatQPermanent`.

| Module | Main results |
| --- | --- |
| [Endpoint](Endpoint.lean) | `signed_inner_cross` counts inversions by marking two ordered factors. `hasDerivAt_qPermanent_one` gives the complex derivative at 1 of the Gram $q$-permanent. |
| [EdgeExpansion](EdgeExpansion.lean) | `EdgeExpansion.schur_psd` proves positivity for the permutation kernel. `EdgeExpansion.tail_mono` controls the higher terms of a product of pair factors. |
| [Comparison](Comparison.lean) | `compare_qPermanent` bounds the variation of the terms of degree at least two in $(1-q)/(1+q)$. `strictAntiOn_of_mass` turns a signed sum bound into strict decrease over a closed interval for any real positive semidefinite matrix. `endpoint_lower` gives a quantitative change in value. |
| [Inflation](Inflation.lean) | `norm_linForm_mul` gives the adjoint identity for multiplication by a linear form. `diagonal_bound` and `signedSum_mono` control both statistics on adding the identity. |
| [Realification](Realification.lean) | `paired_gram` represents a real Gram matrix using a complex alphabet and its conjugate. `pure_bound` keeps two orthogonal projections of the signed form. |
| [Binary](Binary.lean) | `binary_mass` evaluates the projected norm using a binary polynomial of degree $n-2$. |
| [Scan](Scan.lean) | `scan_polynomials` proves that the row recurrence implements the two polynomials used in the bound. |
| [Certificate](Certificate.lean) | `certificate` proves positive definiteness, non-diagonality, strict decrease and an explicit lower bound for the endpoint ratio. `pad_zero` and `lift_counterexample` preserve the full polynomial at all larger orders. |

The proof reuses the Fischer inner product and Gram permanent identity in
[FischerMoments](../CholletBipartiteCorrelations/FischerMoments.lean).
From the project root, build and inspect the theorem statements and axiom dependencies with

```sh
lake build TruthMines.Results.BapatQPermanent.Certificate
python3 -B tools/verify_lean.py --compiled --jobs 2 --timeout 900 TruthMines/Results/BapatQPermanent/*.lean
```
