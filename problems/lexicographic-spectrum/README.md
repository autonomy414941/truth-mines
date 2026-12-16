# Lexicographic products and the finite graph spectrum

Status: solved

## Target

[Fritz, Problem 6.10 (Roberson)](https://arxiv.org/abs/1901.01090)
and [Vrana, Proposition 4.4 and discussion](https://arxiv.org/abs/1903.01857).
In the distinguishability convention, does every homomorphism-monotone
invariant f additive for joins and multiplicative for disjunctive products,
with f(K₁)=1, satisfy f(G∘H)=f(G)f(H) for the lexicographic product?
Even f(G∘K_d)=d f(G) would imply monotonicity under Fritz's fractional
homomorphisms.

## Central gap

The OR product contains the lexicographic product, so the upper bound
is automatic. A code can delay the outer coordinate by one block to
prove equality for Shannon capacity in the complementary convention
([Kripner et al.](https://hexagonmath.org/2610.00268v1)).
Can we upgrade this to a statement about every spectral point?

## Ruled out

- **Argument.** Delaying the outer coordinate alone does not give a
  homomorphism on the entire product. Two input sequences can have a
  first difference consisting of nonadjacent distinct outer vertices,
  with the sole distinguishing inner edge one step later. That
  distinction can then be hidden by the outer difference.

- **Lean.** The proposed identity fails for some finite G and H=K₂.
  It also fails on one explicit 18-vertex outer graph D for every
  clique size d ≥ 2^144, allowing the point to depend on d.
- **Argument.** By Fritz Theorem 4.15 and the discussion immediately
  after Problem 6.10, both forms of Problem 6.1 fail. The invariants
  constructed from linear-like semiring families satisfy the identity
  and this persists in their pointwise closure.

## Proof

D is the intersection graph of the 18 context pairs in
[Cabello, Estebaranz and García-Alcaine](https://arxiv.org/abs/quant-ph/9706009).
An independent set uses disjoint pairs from nine contexts. Represent
each letter by its ray in dimension four and tensor with a separate
Fourier basis for its clones. Using all 18d-th roots as phases makes
any d rows independent by Vandermonde. At p=15/16, the largest d
fibres of any nonnegative weights on 18d letters have sum of p-th
powers at least the p-th power of the original total. Thus N distinct
tensor words have span of dimension ≥ N^p.

A homomorphism aD^k → b(D∘K_d)^k (scalar means join, power means OR)
has (18/4)^k or more images per source copy. Cross-copy images are
orthogonal, so a((18/4)^p)^k ≤ b(4d)^k. Since (18/4)^p>4.09, this
precludes a=[100(d−1)]^k and b=B·101^k for all k with B fixed.
An algebraic maximal-preorder argument, also proved in Lean, gives
a spectral point f with f(D∘K_d) ≤ (d−1)f(D). Repeated doubling
yields failure at clique size two for some outer graph.

## Next

Problem 6.8 asks separately about monotonicity under fractional
homomorphisms. The counterexample does not decide it. See the
fractional-graph-spectrum card for that question.

## Branch / PR

[PR #604](https://github.com/tomato414941/truth-mines/pull/604),
`lexicographic-spectrum`, commit `5901bb4d3d64`.
