# Lexicographic products and the finite graph spectrum

Status: open

## Target

[Fritz, Problems 6.8 and 6.10 (Roberson)](https://arxiv.org/abs/1901.01090)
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

## Next

Explore graph substitutions, fractional auxiliary graph arguments
and ordering of spectral points. A universal argument must account for
nonminimal spectral points as well.

## Branch / PR

No submission yet.
