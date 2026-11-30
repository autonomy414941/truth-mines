# Output projections of the quadratic-circuit counterexample

Yuki Obuchi's six-input, five-output map needs 6 AND gates in an unrestricted XOR–AND circuit. It needs 7 in a quadratic circuit, where both inputs of every AND gate are affine functions of the original variables. This experiment takes linear combinations of the five outputs and asks whether the 6-versus-7 gap survives when fewer independent outputs remain. [Original circuits and proof](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/PROOF.md)

It does not. Counted by the output space that they span, there are 31 projections onto four independent outputs. Each of the 31 projections has a quadratic circuit with at most 6 AND gates. Three of them, with normal masks 8, 16, and 24, have a quadratic circuit with 5 AND gates. The search finds no quadratic circuit with 5 AND gates for the other 28.

A 5-bit coefficient vector specifies each output by selecting which of the original five outputs to XOR. For each of the 31 nonzero vectors, called the normal mask, the coefficient vectors with inner product 0 form a 4-dimensional subspace. Every proper subspace of the coefficient space lies in one of these 4-dimensional subspaces. So every linear projection onto 3 or fewer outputs also has a quadratic circuit with at most 6 AND gates.

## What Lean checks

`TruthMines.MultiplicativeComplexity.OutputProjections.qmcLe_six_modulo_direction` states the upper bound in the circuit model of the original Lean development. For every nonzero direction `n`, a quadratic circuit with 6 AND gates computes the five outputs up to a multiple of `n`. The outputs with inner product 0 against `n` are then exact, and they span the projection with normal mask `n`.

Lean does not check the lower bound for the 28 projections. That bound comes from the search alone.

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

## Next question

The 28 projections need 6 quadratic gates. [The search for separations with few gates](../few-gate-separations/README.md) shows that they also need 6 gates in an unrestricted circuit, so no projection separates the two measures. Lean has not checked either lower bound.
