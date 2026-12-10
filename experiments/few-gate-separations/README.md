# Separations with few AND gates on six inputs

Obuchi's map needs six AND gates in an XOR–AND circuit and seven in a quadratic circuit. It has six inputs and five outputs. The proof note leaves open whether a map with three or four outputs can separate the two measures. [Section 8 of the proof note](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/PROOF.md#8-context-and-limitations)

This search looks for a separation with five or fewer AND gates on six inputs. It finds none.

## Prior work

Two repositories published before this search go further. Both were found only after the search was done.

[my-name-is-yu/math](https://github.com/my-name-is-yu/math/blob/4165e72ce83ddefaa1d7dc7d22939825cd6c6b7a/README.md) (2026-11-28, with Lean proofs for part of it) reports these results.

- A map with four outputs on six inputs needs six AND gates in general and seven when every gate has degree at most two.
- No separation occurs with fewer than six AND gates, for any number of inputs (a written proof).
- No map with three outputs separates the two measures on six or seven inputs.
- Disjoint copies of a five-output example give a difference of at least `k` for `k` copies (Lean).

[Does degree > 2 help when computing several quadratic forms over F₂?](https://github.com/xennygrimmato/math/blob/fd384d85275b5ba53c59f8884db6c746e06c2011/research/mm/quadratic-question.md) (xennygrimmato, 2026-11-28, computed and not peer-reviewed) reports a different map with four outputs, no separation on five or fewer inputs, and no separation with three outputs on six inputs.

The result below follows from the written proof in the first repository, which holds for every number of inputs. This search adds only an independent check by a different method on six inputs: it enumerates circuits gate by gate.

## Result

On six inputs, take a circuit with `T` AND gates. Let `D` be the dimension of the span of the nonquadratic parts of its gates. The quadratic outputs then span `T-D` dimensions. In every case below, a quadratic circuit with `T` AND gates computes the same outputs.

| AND gates `T` | `D` | Independent quadratic outputs | Parent spaces | Last gates tried | Output spaces checked | Separations |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 1 | 2 | 4 | 6,807 | 683 | 0 |
| 4 | 1 | 3 | 47 | 136,893 | 7,253 | 0 |
| 5 | 1 | 4 | 313,636 | 1,071,053,469 | 1,822,123 | 0 |
| 4 | 2 | 2 | 82 | 164,997 | 2,506 | 0 |
| 5 | 2 | 3 | 1,620,413 | 5,115,515,838 | 1,370,130 | 0 |

The counts depend on which representative the program keeps for each symmetry class. The number of separations does not.

Together with two known results, the table covers every circuit with at most five AND gates on six inputs. A quadratic map on six inputs that such a circuit computes has a quadratic circuit of the same size.

- Circuits whose gates are all quadratic have a quadratic circuit of the same size. [Section 6 of the proof note](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/PROOF.md#6-equivalence-of-quadratic-complexity-conventions)
- Maps with one or two outputs have no separation. Boyar and Find attribute this result to Mirwald and Schnorr. [Multiplicative Complexity of Vector Valued Boolean Functions](https://arxiv.org/abs/1407.6169)
- Three or more independent outputs from at most five gates leave `D` at most 2, and fewer outputs than `T-D` lie in an output space that the table covers.

## Scope

The C search in this directory covers these circuits directly:

- The circuit has six input variables. A circuit with five gates can use more than six independent linear forms, so the C search alone says nothing about more inputs.
- The circuit has at most five AND gates.
- The C program itself is a standalone search; the Lean library now proves the general result independently for every number of inputs and outputs (`TruthMines/MultiplicativeComplexity/FiveGateOptimality.lean`).

## How the search works

A space is the span of the gates chosen so far, modulo affine functions. The gates that can follow depend only on that space, so the program stores spaces, not circuits.

1. The first gate is `x1*x2`. Every product of two independent affine functions becomes `x1*x2` after an affine change of variables.
2. Each level multiplies every pair of functions in a space and keeps the new spaces. A space is dropped when the nonquadratic parts of its gates span more than `D` dimensions.
3. Levels 2 and 3 keep one space for each class under the affine substitutions that fix the plane of linear forms spanned by `x1` and `x2`. For `D` = 1, level 2 has 2,345 spaces in 4 classes and level 3 has 5,553,660 spaces in 47 classes. For `D` = 2, level 3 has 19,383,980 spaces in 82 classes.
4. The last level tries every last gate for every parent space. It collects the quadratic outputs `H` that the gates give for free. A separation is an `H` that lies in no space spanned by `T` products of two linear forms.

The last level skips a parent whose nonquadratic parts span fewer than `D` dimensions. A last gate with a new nonquadratic part adds no quadratic output, so the parent already gives the same outputs with `T-1` gates. That case belongs to the search with one gate fewer, or to section 6 of the proof note when all gates of the parent are quadratic.

## Reproduce

Compile with GCC and OpenMP. The arguments are `T`, the base-2 logarithm of the hash table size, and `D`. The largest run takes about 20 minutes on 8 cores and 4 GB of memory.

```sh
gcc -O2 -fopenmp -march=native -o search search.c
./search 3
./search 4
./search 5 27
./search 4 26 2
./search 5 28 2
```

Each run ends with a line such as this one.

```
T=5 D=2 parents=1620413 final=5115515838 distinct H=1370130 separations=0 (856.1s)
```

Two checks show that the program can find a separation and that its cost test is right.

- Give the program the first five gates of Obuchi's six-gate circuit. It then tries every sixth gate and reports three separations.
- `./search cost FORM...` prints the cost class of the span of the given quadratic forms. `python3 cost_crosscheck.py SEED COUNT` compares it with an independent computation on random three-dimensional spaces. The two agree on 368 spaces, 7 of which need more than five quadratic gates.

```sh
./search control < six-vs-seven-first-five-gates.txt
```

```
T=6 D=1 parents=1 final=2832 distinct H=487 separations=3 (0.0s)
```

## What follows for the output projections

[The output-projection experiment](../output-projections/README.md) finds 28 projections of Obuchi's map onto four outputs that need exactly six quadratic gates. Each of them also needs six gates in an unrestricted circuit. A circuit with five gates would either have only quadratic gates, or it would be one of the circuits that this search covers. Both cases give a quadratic circuit with five gates.

The same argument covers the projections onto fewer outputs, because a projection onto `d` outputs never needs more than `d+2` quadratic gates. The output-projection experiment has the counts.

## Lean statements

`TruthMines/MultiplicativeComplexity/FewGateSeparations.lean` states the frontier questions, and companion modules in `TruthMines/MultiplicativeComplexity/` settle five of the six in Lean:

- `FiveGateOptimality.lean` proves `noSeparationUpToFiveGatesOnSixInputs` and `not_separationWithFiveGates` (via the arbitrary-input theorem `qmcLe_of_mcLe_le_five`).
- `FourOutputSeparation.lean` proves `separationWithFourOutputs` with exact bounds `MC = 6` and `qMC = 7`.
- `OutputProjectionLowerBounds.lean` proves `otherOutputProjectionsNeedSixGates`.
- `FiveInputOptimality.lean` proves `not_separationOnFiveInputs`.

The remaining question `SeparationWithThreeOutputs` stays open.

## Next questions

Both repositories leave open whether a map with three outputs can separate the two measures on eight or more inputs.
