# Output projections of the quadratic-circuit counterexample

Yuki Obuchi's six-input, five-output map needs 6 AND gates in an unrestricted XOR–AND circuit. It needs 7 in a quadratic circuit, where both inputs of every AND gate are affine functions of the original variables. This experiment takes linear combinations of the five outputs and asks whether the 6-versus-7 gap survives when fewer independent outputs remain. [Original circuits and proof](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/ec22ac162020a7700d32292a7115a87e0177fcd1/PROOF.md)

Counted by the output space that they span, there are 31 projections onto four independent outputs. Each of the 31 projections has a quadratic circuit with at most 6 AND gates. Three of them, with normal masks 8, 16, and 24, have a quadratic circuit with 5 AND gates.

A 5-bit coefficient vector specifies each output by selecting which of the original five outputs to XOR. For each of the 31 nonzero vectors, called the normal mask, the coefficient vectors with inner product 0 form a 4-dimensional subspace. Every proper subspace of the coefficient space lies in one of these 4-dimensional subspaces. So every linear projection onto 3 or fewer outputs also has a quadratic circuit with at most 6 AND gates.

## Reproduce

Run the commands in this directory with Python 3.10 or later and Lean 4.19.0. Neither needs extra libraries.

```sh
python3 search.py
lean ProjectionCertificate.lean
```

The search enumerates products of two linear combinations of the inputs. It stores the quadratic part of each product as a 15-bit coefficient mask. For each projection, it looks for a set of products that generates the required outputs. `python3 search.py --lean` regenerates the list of AND gates in the proof file.

Lean reads both inputs of each AND gate as linear combinations of the six variables, and it evaluates the gate on all 64 inputs. A variable multiplied by itself leaves a linear term, and Lean cancels that term with XOR. `projectionCertificateIsValid` checks that each of the 16 linear combinations in each projection is an XOR of these corrected gates.

## Next question

In three projections, with normal masks 8, 16, and 24, one of the final AND gates drops out of the output formulas of the original 6-gate circuit. These three projections also have quadratic circuits with 5 gates. For the other 28 projections, the next question is whether a different unrestricted circuit uses 5 or fewer gates.
