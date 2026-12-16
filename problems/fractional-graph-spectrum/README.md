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

## Current strategy (second turn, argument, formalization in progress)

Candidate negative answer. Use D=C5 with ±2 representing edges and
±1 representing distinct nonedges. Let A=D∘KG(2d,2), H=D∘K_d.
The two tokens of the input subset give a fractional map immediately.
Aim to exclude A^n → bH^n unless b grows exponentially, for large d.

For β=(√5−1)/2 the matrix on H with diagonal 1, entry β/d on distinct
outer nonedges and zero elsewhere is positive semidefinite. Pull
back its tensor power, putting zero across different copies, and
average over uniform independent input words. The average is at least
((1+2β)/(5d))^n / b. Write l and k for the two outer Hamming distances
in the output and input, respectively. Weighting by a^(−l) for a
just above 1 gives an upper bound ((1+2β/a)/(5d))^n by comparison
of normalized kernels with the independent-set kernel at 1/2.
Weighting by a^k gives the upper bound ((1+2βa)/(5d))^n using the
signed theta dual on outer inputs, after averaging the subset
choices for each fixed outer word. The latter average has squared
norm at most d^(−n) by partitioning the two-subsets into cliques.

At each fixed input outer word and output word, each projected
inner family is intersecting. Unless very small it is a star, and
any other family that intersects all its members also contains
its center in each member. Thus for two words with positive kernel
value, at each equal input outer letter the chosen centers agree
apart from small projections. Small projections are costly by
counting. After weighting the kernel by (d/β)^(l−k), the contribution
of different input outer letters is just β/d. The rest reduces to
choosing one of two tokens for each input pair. On oriented pairs,
the kernel testing equality of the first token plus the constant
2β/d is bounded above by a matrix on pairs with only the diagonal
and the reversal nonzero. Its diagonal can be made strictly smaller
than (2d−1)(1+2β). This gives an exponential saving since only one
orientation per pair is chosen. A small intersection penalty covers
the exceptions. Combine the three moment bounds by Hölder with
a^m=d/β and m large. The first two costs cancel to first order.

Correction to the third weight. On support the pulled kernel equals
(β/d)^l. To obtain (β/d)^k the multiplier is (d/β)^(l−k).
Its product with the m-th powers of the other two multipliers is 1.

Lean so far checks the fractional map (two orders per subset as
nonadjacent twins), signed bounds on the pentagon, the normalized
kernel comparison and tensorization. The estimates on pairs and
the separation argument are still in progress.
