# Separations with few AND gates on six inputs

Obuchi's map needs six AND gates in an XOR–AND circuit and seven in a quadratic circuit. It has six inputs and five outputs. The proof note leaves open whether a map with three or four outputs can separate the two measures. [Section 8 of the proof note](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/PROOF.md#8-context-and-limitations)

This search looks for a smaller separation on six inputs. It finds none.

## Result

On six inputs, take a circuit with `T` AND gates whose quadratic outputs span `T-1` dimensions. For `T` = 3, 4, and 5, a quadratic circuit with `T` AND gates computes the same outputs.

| AND gates | Independent quadratic outputs | Parent spaces | Last gates tried | Output spaces checked | Separations |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 2 | 4 | 6,807 | 683 | 0 |
| 4 | 3 | 47 | 136,893 | 7,253 | 0 |
| 5 | 4 | 313,636 | 1,071,053,469 | 1,822,123 | 0 |

The counts depend on which representative the program keeps for each symmetry class. The number of separations does not.

## Scope

The result covers these circuits only.

- The circuit has six input variables. A circuit with five gates can use more than six independent linear forms, so the result says nothing about more inputs.
- The gates have at most one nonquadratic part in common. `T` gates then leave `T-1` independent quadratic outputs. Five gates with three independent outputs are outside the search.
- The search is a C program. Lean has not checked its result.

## How the search works

A space is the span of the gates chosen so far, modulo affine functions. The gates that can follow depend only on that space, so the program stores spaces, not circuits.

1. The first gate is `x1*x2`. Every product of two independent affine functions becomes `x1*x2` after an affine change of variables.
2. Each level multiplies every pair of functions in a space and keeps the new spaces. A space is dropped when the nonquadratic parts of its gates span more than one dimension.
3. Levels 2 and 3 keep one space for each class under the affine substitutions that fix the plane of linear forms spanned by `x1` and `x2`. Level 2 has 2,345 spaces in 4 classes. Level 3 has 5,553,660 spaces in 47 classes.
4. The last level tries every last gate for every parent space. It collects the quadratic outputs `H` that the gates give for free. A separation is an `H` that lies in no space spanned by `T` products of two linear forms.

The last level skips a parent whose gates are all quadratic. A nonquadratic last gate adds no quadratic output to such a parent, and `T-1` gates of degree two need at most `T-1` quadratic gates. [Section 6 of the proof note](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/PROOF.md#6-equivalence-of-quadratic-complexity-conventions)

## Reproduce

Compile with GCC and OpenMP. The run with five gates takes about 2.5 minutes on 8 cores and 3 GB of memory.

```sh
gcc -O2 -fopenmp -march=native -o search search.c
./search 3
./search 4
./search 5 27
```

Each run ends with a line such as this one.

```
T=5 parents=313636 final=1071053469 distinct H=1822123 separations=0 (72.0s)
```

To confirm that the program can find a separation, give it the first five gates of Obuchi's six-gate circuit. The program then tries every sixth gate and reports three separations.

```sh
./search control < six-vs-seven-first-five-gates.txt
```

```
T=6 parents=1 final=2832 distinct H=487 separations=3 (0.0s)
```

## What follows for the output projections

[The output-projection experiment](../output-projections/README.md) finds 28 projections of Obuchi's map onto four outputs that need exactly six quadratic gates. Each of them also needs six gates in an unrestricted circuit. A circuit with five gates would either have only quadratic gates, or it would be one of the circuits that this search covers. Both cases give a quadratic circuit with five gates.

No projection of Obuchi's map onto fewer outputs separates the two measures.

## Lean statements

`TruthMines/MultiplicativeComplexity/FewGateSeparations.lean` states the results as propositions and marks them as open: `NoSeparationWithFourGatesOnSixInputs`, `NoSeparationWithFiveGatesOnSixInputs`, and `OtherOutputProjectionsNeedSixGates`. The step from the search to these propositions also uses section 6 of the proof note.

## Next questions

- Five gates with three independent quadratic outputs. The nonquadratic parts of the gates then span two dimensions.
- Six gates with four outputs on six inputs.
- Seven or more inputs.
- A proof of these results that Lean checks.
