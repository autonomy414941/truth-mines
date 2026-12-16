# Slice rank of Kronecker products with field multiplication

Status: open

## Target
[Chen, Theorem 4.6 in the withdrawn first version](https://arxiv.org/pdf/2603.07173v1#page=7) proposed an absolute lower bound for slice rank of a tensor product relative to the product of slice ranks. [Barez, Theorem C and Proposition 9.1](https://hexagonmath.org/pdf/2612.01299v1) prove a product bound for stable rank over perfect fields and exhibit a strict loss for support and flag functionals over imperfect fields. Can ordinary slice rank of a square lose an unbounded factor over a fixed ground field?

## Central gap
Argument to check. For a finite extension L/K and a nonzero K-linear functional D on L, consider M(x,y,z)=D(xyz). Expect exact equality SR over K of T ⊠ M with [L:K] times SR over L of the scalar extension of T. In a bilinear contraction, minimize the input codimensions plus dimension of the output span. Optimizing one input at a time gives submodularity and invariance under multiplication by every nonzero scalar of L. Thus each optimizing input can be made L-linear. Try combining the exact equality with the multiplication example of PR #662 to force arbitrarily large losses on squares.

## Next
Check the literature and formalize the rank equality directly in coordinates. Clarify which field criteria follow from this proof and which use external comparisons.
