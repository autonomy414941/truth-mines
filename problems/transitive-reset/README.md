# Synchronization with a transitive permutation group

Status: open

## Target

Prove an unconditional o(n³) bound for the reset threshold when the permutation letters generate a transitive group, with no restriction on the other letters. This targets [Araújo, Cameron and Steinberg, Problem 12.37](https://arxiv.org/abs/1511.03184) on the transitive case of [Černý's conjecture](https://arxiv.org/abs/2608.24245) and extends the scope of [Zhu's quadratic theorem](https://arxiv.org/abs/2407.08135), which requires every letter to have defect at most one. The older extension bounds depend on the diameter of a transitive group.

## Central gap

A reset can be built by extending small fibers and placing them to compress prescribed positive-density subsets. Uniform permutation averaging over all words gives both types of growth with no useful cost bound. Need to combine the freedom of moving one point in n steps with the constraint that several points must move together.

## Ruled out

- **Argument.** Demanding a short word taking a prescribed pair to any prescribed point of its orbit is too strong. Zhu's discussion after the graph growth results cites generators of a 2-homogeneous group with quadratic pair travel time.

## New approach to simultaneous placement

Fix a tuple of m points. Aim to approximate the uniform mean of a bounded additive cost on the tuple, using permutation words of subquadratic length. Work by contradiction with a lower bound on that cost throughout a long ball. Smooth the costs by averaging over suffixes, until every moderately short action changes them little in squared norm. Move a chosen coordinate to cost near its mean. A large increase of another term must involve an exceptional coordinate from a small set. Encode each such exception by a new penalty on the joint projection of the two terms. Eliminate terms in order of increasing support. The penalty projections have to be large orbits for this to work. Group labels with small pair suborbits first, taking a gap in suborbit sizes.

With costs the indicator of the complement of a dense set, a sufficiently large fixed tuple must be movable to have two members in that set. Combined with a fast fixed-size merger in the bounded-defect regime (see the fixed-rendezvous card), this would give a subcubic bound for every subpolynomial defect, with no restriction on the group diameter.

## Verified placement

Lean proves that for fixed r and q, for sufficiently large n, any r-set F and any S with r|S|≥2n admit a positive permutation word of length ≤n²/q sending two F points into S. The proof groups maximal subsets I of F whose orbits are small, meaning ≤an for a fixed a chosen at an empty gap in the orbit sizes. Overlap of two such sets implies their union is also small by transitivity, so the maximal ones partition F. Use a large integer multiple of the miss count on each part. Every larger support receives only sparse penalties. Smoothing each term makes the total squared jump for every word of length ≤Un bounded by a constant depending on the mass allowance Un. At each expensive position a term can move to cost near its mean in ≤Un letters. New exceptional positions are limited to a constant per starting position and placed as penalties on strictly larger supports. This eliminates the terms in finitely many stages with total error less than a single miss.

## Subpolynomial defect result

[PR #609](https://github.com/tomato414941/truth-mines/pull/609) proves m rt ≤ 3n³ for all n beyond a cutoff depending only on m with m(d+3)^(2m) ≤ n, where all letter defects are at most d. Thus rt=o(n³) whenever d+1=n^o(1). The compiled audit of all 13 Lean modules and static checks passed.

Count pairs by singular-letter budget s. The transitive action makes all row sizes equal at a given budget. If the rows fail to grow, synchronization implies they are already full. Shorten budget-respecting mergers by the number of short pairs. With s+1≤n some state has s partners reachable in ns letters and s singular steps. A fiber of r+1 states built with t singular letters has at most dt omissions. Steer to a point with s=dt+1 partners, then enlarge the fiber by one using a partner present in the image. Induction gives t=(d+3)^r and length nt. Apply placement for inverse generators to compress an arbitrary large subset.

## Next

The defect bound is used solely to build one fiber of each fixed size in subquadratic time. Try unrestricted defects using the fact that failure leaves every fiber of every short word bounded. The placement proof with a general additive cost gives approximate pointwise marginal control in total variation for a distribution on short translates of a fixed tuple, via minimax. Seek a way to turn the resulting near-preservation of maximal fibers into exact growth.

## Branch / PR

Branch `transitive-placement`, [PR #609](https://github.com/tomato414941/truth-mines/pull/609), head `1ee466db`. First turn.
