# Fractional homomorphisms and the finite graph spectrum

Status: open

## Target

[Fritz, Problem 6.8](https://arxiv.org/abs/1901.01090). In the
distinguishability convention, does G∘K_t → H∘K_t for some t ≥ 1
imply f(G) ≤ f(H) for every finite graph spectral point f?
Here the order is homomorphism, addition is join and multiplication
is OR product.

## Central gap

[Merged PR #604](https://github.com/tomato414941/truth-mines/pull/604)
disproves the stronger lexicographic identity, removing the proposed
cancellation argument. A fractional homomorphism assigns a t-clique
of H∘K_t to each letter, with adjacent letters assigned disjoint,
completely joined cliques. Projecting one representative of each
clique back to H can lose a distinction if the projected letters
agree and only tags differed.

## Ruled out

- **Argument.** The dimension obstruction in #604 cannot refute
  fractional monotonicity, even if seeking joined copies in high
  powers. Put H=D∘K_d for the eighteen-letter graph D, d≥512^16.
  If G has a fractional homomorphism to H and aD^n→bG^k, then
  a(18/4)^(15n/16) ≤ b(4d)^k, exactly as if G mapped to H.
  Scalars denote joins and powers denote OR powers.

## Evidence

For a t-fold fractional homomorphism use the representation of
H∘K_t=D∘K_(dt) from #604. Give every input word its whole set
of t^k token words. For any nonnegative dual fractional chromatic
weight of total W on G^k, the vectors over its positive support
span at least t^k W^(15/16) dimensions. Induct on k, passing the
weights to suffixes separately for each first token. The masses
are each ≤ W with sum tW, so retaining the dt largest gives the
required exponent gain. Cancel t^k against the target dimension.
The turn log gives the proof.

## Next

Try to distinguish integral simulation from a family of token
words. For instance, at equality of fractional chromatic numbers,
preimages of large independent boxes have to be nearly optimal
on average. Study whether stability of these boxes forces an
integral map on some class. A positive proof would need to round
jointly across letters with different clique supports.

## Branch / PR

No submission for 6.8.

## Current strategy, second turn (argument in progress)

Compare A=D∘KG(2d,2) with H=D∘K_d. A has a fractional map to H,
using its two chosen tokens among 2d at each outer letter. The
ordinary chromatic cost of KG(2d,2) exceeds d, but in high OR
powers approaches d per letter. Thus any obstruction needs to show
why coding in long blocks cannot always be shared between varying
outer words. Try an outer D with both a small orthogonal rank and
a larger fractional chromatic number, as in the eighteen-ray graph.

For a putative map of A^n to subexponentially many joined copies
of H^n, sample an independent box of H^n through an output word.
At equality in the fractional chromatic bound, its preimage projects
in most coordinates to maximum independent sets of A. In particular
at each allowed outer letter all the two-subsets must contain a
common token. Study how the choices of these tokens can depend on
independent random clone labels in the output box. Different outer
words read different labels, which may restrict long-block coding.
