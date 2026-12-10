# Audit of the few-gate multiplicative complexity submission

The submitted revision is `3a1ca5fd5b7e77403c9b05f9d50797200617499e`. The four families of results below have prior statements or proofs. Preserve the Lean development here for reuse.

| Submitted result | Prior evidence |
| --- | --- |
| Every quadratic map with an unrestricted circuit of at most five AND gates has a quadratic circuit within the same budget. | The [small-budget proof](https://github.com/my-name-is-yu/math/blob/4165e72ce83ddefaa1d7dc7d22939825cd6c6b7a/research/mul5/small-budget/README.md) treats arbitrary input and output counts. It uses a written reduction and finite enumeration. |
| A six-input map with four outputs separates the two circuit models. | The [published four-output example](https://github.com/my-name-is-yu/math/blob/4165e72ce83ddefaa1d7dc7d22939825cd6c6b7a/research/mul5/four-output-gap/README.md) has the same four coordinates in the same order. Evaluating both maps gives identical outputs on all 64 inputs. |
| Every quadratic map on five inputs admits an optimal quadratic circuit. | [Theorem 5](https://github.com/xennygrimmato/math/blob/fd384d85275b5ba53c59f8884db6c746e06c2011/research/mm/quadratic-question.md#L263-L300) reports the result by exhaustive computation for up to five inputs and any number of outputs. |
| The 28 nonexceptional four-output projections of Obuchi's map require six AND gates. | The repository already records the [unrestricted lower bound](../../experiments/few-gate-separations/README.md#what-follows-for-the-output-projections) and [quadratic costs](../../experiments/output-projections/README.md#quadratic-gates-for-every-projection). |

## Claim and proof

The docstring on `fourOutputMap` claims quadratic multiplicative complexity 7. The theorem `not_qmcLe_fourOutputMap_six` gives the lower bound 7. The submitted upper witness in `exists_qmcLe_fourOutputMap` has ten gates. The resulting interval is 7 through 10. The cited construction gives a seven-gate circuit. Formalizing that circuit would justify the exact value for this witness.

The three exceptional projection masks are 8, 16, and 24. Mask 24 selects two coordinates. The introduction to `OutputProjectionLowerBounds.lean` describes all three as single-coordinate directions.

## Independent checks

Enumerating all 4,096 ordered pairs of six-bit linear forms reproduced the submitted table of 652 distinct quadratic parts, including zero. For each of the 31 four-dimensional output spaces, grouping those parts by coset and checking their spans recovered exactly three masks admitting a quadratic circuit with five gates or fewer. They were 8, 16, and 24.

The three-output case on eight or more inputs remains open in the cited source. [Prior work on the output threshold](https://github.com/my-name-is-yu/math/blob/4165e72ce83ddefaa1d7dc7d22939825cd6c6b7a/research/mul5/README.md)

All five submitted modules built with Lean 4.35.0. The compiled audit passed for all 269 reported theorems using only the allowed axioms. The submission check against `origin/main` returned zero errors and zero warnings. The separate Lake build emitted 15 module-system import warnings in two submitted files.

The root imports all five modules under the existing package. The package catalog and its count of 109 agree. With these modules imported, `#frontier` reports five settled questions and leaves `SeparationWithThreeOutputs` open. The introduction to `FewGateSeparations.lean` and the experiment notes still describe the five propositions as unproved or their lower bounds as unchecked in Lean.
