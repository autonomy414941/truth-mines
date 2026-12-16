# Synchronization with a transitive permutation group

Status: solved

## Target

Prove an unconditional o(n³) bound for the reset threshold when the permutation letters generate a transitive group, with no restriction on the other letters. This targets [Araújo, Cameron and Steinberg, Problem 12.37](https://arxiv.org/abs/1511.03184) on the transitive case of [Černý's conjecture](https://arxiv.org/abs/2608.24245). [Zhu's quadratic theorem](https://arxiv.org/abs/2407.08135) requires every letter to have defect at most one. Earlier estimates involve a group diameter or cone stabilization length.

## Central gap

Closed in [PR #610](https://github.com/tomato414941/truth-mines/pull/610). For each m>0 Lean proves the existence of N such that m rt(A) ≤ n³ for every synchronizing n-state automaton whose permutation letters act transitively, n≥N. The quadratic conjecture remains open. [PR #609](https://github.com/tomato414941/truth-mines/pull/609) settled subpolynomial defect by combining a fixed-size merger with a new permutation placement theorem.

## Ruled out

- **Argument.** Demanding a short word taking a prescribed pair to any prescribed point of its orbit is too strong. Zhu's discussion after the graph growth results cites generators of a 2-homogeneous group with quadratic pair travel time.
- **Lean.** A set S of size ≥n/k satisfying k|u|≥n²(|S|−|Su|) for all words u cannot exist in the transitive class at sufficiently large n for fixed k. This eliminates the obstruction to subcubic synchronization.

## Placement

For fixed r and q, for sufficiently large n, any r-set F and any S with r|S|≥2n admit a positive permutation word of length ≤n²/q sending two F points into S. More generally the sum of bounded integer weights on a translate of at most r points can approach the group mean from either direction with error at most 4^r. The words can differ. The length bound is independent of the diameter of the group.

Group maximal subsets I of F whose orbits are small, meaning ≤an for a fixed a chosen at an empty gap in the orbit sizes. Overlap of two such sets implies their union is also small by transitivity, so the maximal ones partition F. Use a cost on each part. Every larger support receives only sparse penalties. Smoothing each term makes the total squared jump for every word of length ≤Un bounded by a constant depending on the mass allowance Un. At each expensive position a term can move to cost near its mean in ≤Un letters. New exceptional positions are limited to a constant per starting position and placed as penalties on strictly larger supports. This eliminates the terms in finitely many stages.

## Subpolynomial defect

[PR #609](https://github.com/tomato414941/truth-mines/pull/609) proves m rt ≤ 3n³ for all n beyond a cutoff depending only on m with m(d+3)^(2m) ≤ n, where all letter defects are at most d. Count pairs by singular-letter budget s. The transitive action makes all row sizes equal at a given budget. If the rows fail to grow, synchronization implies they are already full. Shorten budget-respecting mergers by the number of short pairs. With s+1≤n some state has s partners reachable in ns letters and s singular steps. A fiber of r+1 states built with t singular letters has at most dt omissions. Steer to a point with s=dt+1 partners, then enlarge the fiber by one using a partner present in the image. Induction gives t=(d+3)^r and length nt. Apply placement for inverse generators to compress an arbitrary large subset.

## Unrestricted defects

The balance estimate in [Draft #481](https://github.com/tomato414941/truth-mines/pull/481) forces a nonnegative vector p and a nonempty proper fiber F of size ≤10k such that all short prefix preimages have p-mass within a small error of the same positive constant z>1/2. The horizon can be chosen to be a small fixed fraction of n². Steering a single atom into F in n letters bounds p pointwise.

In #610 approximate Dp from below by integer weights g, for a large fixed D. Compare F with any preimage through n letters using inverse generators. If the sizes differ, take all a points of the smaller set and a+1 points of the larger one. Placement applied to g and its complement in a constant gives Dz−E≤a mean(g) and (a+1) mean(g)≤Dz+E. With r=10k+1, E=4^r+r+1 and D=4(2r+1)E this is impossible. Thus every preimage through length n has exactly the original cardinality. The short span test rules this out. Greedily paying n²/k per state lost until rank falls below n/k and using ordinary pair mergers for the remainder gives the result.

## Next

The o(n³) target is complete. A power saving or a quadratic bound would be stronger. For several permutation orbits the mean depends on the orbit counts. An orbit of vanishing mean could contribute through an unbounded preimage, so the same separation argument needs new input.

## Branch / PR

Branch `transitive-placement`, [merged PR #609](https://github.com/tomato414941/truth-mines/pull/609), head `1ee466db`, merge `f2d4f5a3`.

Branch `transitive-subcubic`, [Ready PR #610](https://github.com/tomato414941/truth-mines/pull/610), head `52eb52b1`. Each submission had 13 changed modules, all passed the compiled axiom audit, static checks and CI.
