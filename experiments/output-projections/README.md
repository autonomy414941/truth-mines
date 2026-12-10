# Output projections of the quadratic-circuit counterexample

Yuki Obuchi's six-input, five-output map needs 6 AND gates in an unrestricted XOR–AND circuit. It needs 7 in a quadratic circuit, where both inputs of every AND gate are affine functions of the original variables. This experiment takes linear combinations of the five outputs and asks whether the 6-versus-7 gap survives when fewer independent outputs remain. [Original circuits and proof](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/PROOF.md)

It does not. Counted by the output space that they span, there are 31 projections onto four independent outputs. Each of the 31 projections has a quadratic circuit with at most 6 AND gates. Three of them, with normal masks 8, 16, and 24, have a quadratic circuit with 5 AND gates. The other 28 need 6.

A 5-bit coefficient vector specifies each output by selecting which of the original five outputs to XOR. For each of the 31 nonzero vectors, called the normal mask, the coefficient vectors with inner product 0 form a 4-dimensional subspace. Every proper subspace of the coefficient space lies in one of these 4-dimensional subspaces. So every linear projection onto 3 or fewer outputs also has a quadratic circuit with at most 6 AND gates.

## Quadratic gates for every projection

`python3 search.py --subspaces` finds the least number of quadratic AND gates for every subspace of outputs.

| Independent outputs | Subspaces | Least number of quadratic AND gates |
| ---: | ---: | :--- |
| 1 | 31 | 1 for 3 subspaces, 2 for 16, 3 for 12 |
| 2 | 155 | 2 for 3 subspaces, 3 for 34, 4 for 118 |
| 3 | 155 | 3 for 1 subspace, 4 for 18, 5 for 136 |
| 4 | 31 | 5 for 3 subspaces, 6 for 28 |

A subspace of dimension `d` never needs more than `d+2` quadratic gates.

## What Lean checks

`TruthMines.MultiplicativeComplexity.OutputProjections.qmcLe_six_modulo_direction` states the upper bound in the circuit model of the original Lean development. For every nonzero direction `n`, a quadratic circuit with 6 AND gates computes the five outputs up to a multiple of `n`. The outputs with inner product 0 against `n` are then exact, and they span the projection with normal mask `n`.

`TruthMines.MultiplicativeComplexity.OutputProjectionLowerBounds.otherOutputProjectionsNeedSixGates` proves the matching unrestricted five-gate lower bound in Lean for all 28 nonzero directions other than masks `8`, `16`, and `24`, combining quotient-coset functional certificates with `qmcLe_of_mcLe_le_five` from `FiveGateOptimality`.

## Reproduce

Run the search in this directory with Python 3.10 or later. It needs no extra libraries.

```sh
python3 search.py
```

The search enumerates products of two linear combinations of the inputs. It stores the quadratic part of each product as a 15-bit coefficient mask. For each projection, it looks for a smallest set of products that generates the required outputs, and it evaluates the resulting circuit on all 64 inputs.

`python3 search.py --lean` prints the circuit tables of the Lean module. From the repository root, this command checks that the module holds the same tables.

```sh
diff <(python3 experiments/output-projections/search.py --lean) \
  <(sed -n '/^-- BEGIN GENERATED$/,/^-- END GENERATED$/p' \
    TruthMines/MultiplicativeComplexity/OutputProjections.lean | sed '1d;$d')
```

Build the Lean library from the repository root with `lake exe cache get` and `lake build`.

## No projection separates the two measures

Take a subspace of `d` independent outputs that needs `q` quadratic gates. An unrestricted circuit needs `q` AND gates as well.

- A circuit with `d` gates has only quadratic gates, because its gates span the `d` outputs. Quadratic gates give a quadratic circuit of the same size, so `q` is `d`. [Section 6 of the proof note](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/PROOF.md#6-equivalence-of-quadratic-complexity-conventions)
- A circuit with `d+1` gates leaves at most one nonquadratic part. For `d` from 2 to 4, [the search for separations with few gates](../few-gate-separations/README.md) shows that `d+1` quadratic gates then suffice. For `d` = 1, a nonquadratic second gate cannot appear in a quadratic output, so the first gate alone computes the output.
- By the table, no subspace needs more than `d+2` quadratic gates.

In Lean, `TruthMines/MultiplicativeComplexity/FiveGateOptimality.lean` proves the five-gate optimality step for arbitrary input and output counts, and `TruthMines/MultiplicativeComplexity/OutputProjectionLowerBounds.lean` proves the five-gate unrestricted lower bound for all 28 non-exceptional four-output projections.
