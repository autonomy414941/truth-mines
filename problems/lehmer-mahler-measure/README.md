# Lehmer's problem on Mahler measure
Status: open

## Target
Does there exist a universal δ>0 such that M(α)≥1+δ for every nonzero algebraic integer α that is not a root of unity? The goal is the full absolute problem. No sparsity, relative field, signature or Galois restrictions. [Lehmer and later developments](https://arxiv.org/abs/math/0701397).

## Central gap
For degree d and Weil height h, the needed lower bound is d h(α)≥c. Dobrowolski's logarithmic loss persists for general reciprocal units. Seek an auxiliary construction coupling many Frobenius congruences to one archimedean norm estimate without paying for the full Vandermonde at every level.

## Ruled out
* **Argument.** A constant improvement multiplying a quantity tending to zero with degree does not imply a positive uniform gap.

## Current direction
Use the [Alpöge–Anonymous–Claude proofs](https://math.mit.edu/~drew/alpoge-anon-claude/) as a source of methods, especially auxiliary-polynomial elimination, uniform prime selection and local Hilbert-space estimates. Compare the [annotated rational abc argument](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/main/RATIONAL_ABC.md). The decision to target the unrestricted problem supersedes any previous suggestion to pursue special families.

## Prior art
* Checked all 41 statement headings, the specific height and Lang–Silverman statements (abelian varieties, polynomial degree dependence), and the [OpenAI manuscript catalogue](https://github.com/openai/math/blob/main/CONTENTS.md). No absolute Lehmer solution found. The geometric Mahler conjectures are different.
* The [October congruence work](https://arxiv.org/abs/2610.33631) and [recent residue-period investigations](https://github.com/sashakolpakov/lehmer) do not cover general reciprocal units. Checked the public board and open and merged submissions. In particular #498, #502, #506 concern sparsity and #527, #535, #539 concern relative fields.

## Next
Compare the height budget for many powers with the dimension and local losses of a simultaneous auxiliary system. Test for structural obstructions, then seek a degree-free contradiction.

## Branch / PR
None.
