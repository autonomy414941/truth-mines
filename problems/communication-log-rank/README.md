# The log-rank conjecture for total Boolean communication

Status: open

## Target

Show that every finite total Boolean matrix of real rank r admits a deterministic two-party communication protocol using log(2+r)^O(1) bits, or give a counterexample. A monochromatic rectangle of relative mass exp(−log(2+r)^O(1)) under every product law would suffice. See [Song and Zhang, Theorems 1.1 and 3.1](https://hexagonmath.org/pdf/2612.01226v1#page=6).

## Central gap

The December upper bound is O(r^(1/3) log⁷(2r)). A Boolean pairing in real rank r is simultaneously an integral bilinear form taking only the values zero and one. Try to exploit the high tensor powers and place-dependent subspace costs in [Euclidean and arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-385) to find a large pair of orthogonal difference spaces. The goal is to force small description cost on one margin or a large rank drop after conditioning.

## Ruled out

* Argument. The binary rank bound alone cannot imply the conjecture. Binary inner product on m bits has binary rank m and needs order m deterministic bits by the real rank of its sign matrix. It is essential to exploit the bounded integral lift.

## Next

Study the tensor estimates of Song and Zhang alongside the arithmetic filtration on evaluations of low-degree polynomials. Test higher tensorization and normalization under independent row and column restrictions.

## Branch / PR

No submission yet.
