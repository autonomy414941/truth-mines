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

An apparent counterexample to Problem 6.10 is under verification.
Use the orthogonality graph D on 18 rays in four dimensions with
nine orthogonal bases, each ray in two. Its independence number is
at most four. Represent D∘K_d by tensoring each ray with its own
basis of d clone vectors such that any d vectors among all 18d are
independent. Root-of-unity Vandermonde vectors should suffice.
For p<1 and (18d)^p ≤ d, any set of N words has span dimension at
least N^p under the product representation, by keeping the d largest
fibers. The d^n joined copies of D^n in (D∨K_d)^n each need at least
(18/4)^n image words under any homomorphism, and their spans must
be mutually orthogonal. For (18/4)^p>4 this appears to yield a
strict asymptotic separation. Plan an algebraic maximal-order proof
of the spectral implication as well. This does not yet answer 6.8.

## Branch / PR

No submission yet.
