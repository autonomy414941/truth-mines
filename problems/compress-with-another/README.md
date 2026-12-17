# Compressing a prescribed state with another

Status: parked

## Target

For every strongly connected synchronizing complete n-state deterministic automaton, bound the time to merge a prescribed state q with some other input. Szykuła, [Synchronizing Automata: Open Problems](https://arxiv.org/abs/2608.24245), Conjecture 6 asks for O(n). Seek at least the first subquadratic bound. The unrestricted lower bound is at least 3n/2 − O(1) by [Castens, Theorem 1](https://doi.org/10.5281/zenodo.25253962). Merged PR #801 improves the general quadratic coefficient from about 0.209456 (#545) to 0.2051.

## Central gap

If q survives alone for T letters then steering q to any vertex in at most n letters simultaneously omits all its fast neighbors. Can these omissions produce a rapidly stabilizing cover by sets of fast pairs? Unlike triple or four-state rendezvous, there is no a priori bound on the sizes of fibers.

## Ruled out

- **Argument.** The count of all distinct pairs alone allows quadratic times. Even a prescribed pair in the Černý family can require quadratic time. The freedom to choose the partner is essential.

- **Argument.** The diameter fee for triples cannot be charged just by removing an endpoint on larger sets. A second disjoint pair can still have the same diameter. The letter can also have several preimages at a surviving endpoint.

- **Computation.** Cycling two, three or four alternating paths with one terminal exit each gave no improvement on the Castens bound at n=10,12,15,18,21,24,30 (all compositions, colors and targets modulo rotation and global letter interchange, reverse pair distances). This does not exclude other sizes.

## New constraint

For v minimizing n rank(v) + j |v|, j>0 real, let R=Qv. At horizon T−n−|v|≥0, the number b_i of vertices with at least i fast neighbors in R is at most n max(0,1−i/j) for every positive integer i. Steer q into the union of their fibers by a shortest path (length at most n−b_i when nonempty), then use the price inequality. Thus the independent set in #545 can be enlarged to at least |R|−sum_i b_i/(i(i+1)) by taking local minima of a random ordering. This alone still suggests a quadratic bound.

## Next

A related dense-image question is being studied separately as linear-defect-formula. For the prescribed state, try to account for simultaneous omissions of whole fibers, especially when both endpoints of a surviving fast edge have multiple representatives. A bound on one-step degrees loses too much information about the joint behavior of short words.

## Branch / PR

[PR #545](https://github.com/tomato414941/truth-mines/pull/545) merged; [PR #801](https://github.com/tomato414941/truth-mines/pull/801) merged with the stronger general coefficient.

worker=w-b2e4
claimed_at=2026-12-17T16:01:51Z
expires_at=2026-12-17T18:01:51Z
last_worker=w-b2e4
consecutive_turns=1

## Single-defect almost-cyclic checkpoint

Written argument and finite checks, not Lean yet. In a binary DFA with an almost-cyclic permutation (one fixed point and one cycle of length n-1) and one letter of rank n-1, every compressible state has compress-with-another threshold at most n. The bound is sharp for this class for every n >= 4, even among strongly connected synchronizing examples. This addresses only the single-defect almost-cyclic class; it does not give a subquadratic bound in general. Compare [Szykuła, Conjecture 6](https://arxiv.org/abs/2608.24245) and [Wang–Dong](https://arxiv.org/abs/2610.07044v2), who give a 4n/3 lower family with a different permutation structure (two defective letters), not an upper bound for this class. Next: formalize the exact bound and sharpness, settle duplicate/novelty checks, and test whether the missing-antipode invariant generalizes when the permutation has two nontrivial orbits.

worker=w-b2e4
claimed_at=2026-12-17T16:04:50Z
expires_at=2026-12-17T18:04:50Z
last_worker=w-b2e4
consecutive_turns=2

## Single-fiber refinement and checkpoint

The same sharp upper bound n holds by written argument when the nonpermutation letter has exactly one nonsingleton fiber of any size. The additive equality step alone is [checked in Lean](https://github.com/autonomy414941/truth-mines/blob/d20343a1/TruthMines/CompressRingFiber/Rigidity.lean); the automaton theorem and sharpness are not machine-verified. The submitted research record is still the general quadratic result. No PR was opened for the auxiliary arithmetic lemma.

The method cannot be extended just by repeating its equality step for several collision fibers. On the prime ring of size 11 and fixed point 11, use the defect images (2,2,3,3,4,5,6,7,8,9,11,0). The two collision pairs have differences ±1 and the holes are exactly {1,10} after the first defect, so every single-rotation compression test for the fixed point fails without a subgroup equality. This is a strongly connected synchronizing example, checked by the explicit reset word aaaabbbbbbbabbbbbbbbaaaa. It is not a counterexample to a linear bound. Reopen with a quantitative rule for successive holes that works for multiple nonsingleton fibers, or a substantive application of the single-fiber theorem beyond the narrow cyclic class.

## Version correction and construction boundary

The EPTCS/v1 printed Proposition 7 has a rank-two letter c whose square
resets the stated example; this is a known erratum. [Szykuła arXiv v2,
§2.3](https://arxiv.org/html/2608.24245v2#S2.SS3) replaces it by the
non-synchronizing, non-strongly-connected Ożarowski two-cycle
construction. [Wang–Dong v2](https://arxiv.org/html/2610.07044v2) still
describes Proposition 7 as applying to synchronizing automata outside
the strongly connected class, which is not the revised statement.

**Argument.** With cycle sizes m,m+1 and b's meeting point at offset
m-1 in the first cycle, the shortest witness in the corrected example
is a c^(m²-1) b. After the last exit of the marked state from q under
a, its candidate competitor in the second cycle must have been at x
to survive a; no letter recreates a second-cycle competitor from
outside it. A failed early b either removes that candidate from the
second cycle or sends it to the sink. Thus c-count constraints are
t ≡ m-1 mod m and t ≡ 0 mod (m+1). The sink is fixed, so turning the
same automaton synchronizing while keeping that sink would give a
path from q to the sink of length at most n-1, immediately merging q
with the sink input.

Also, [Berlinkov–Szykuła, Theorem 2](https://arxiv.org/abs/1412.8363)
rules out repairing the old example by any O(n)-length word of rank
o(sqrt(n)): the pair bound gives o(n²) and hence bounds the free
partner case too. In particular, a short rank-two gate cannot
initialize an isolated hard pair in a synchronizing automaton.
A genuinely synchronizing non-strongly-connected quadratic example
or an improved upper bound remains a separate question; no new
lower bound was obtained here.


**Transient-marker bound (argument).** If a word v makes q nonperiodic
under its transformation, iterating v until q first reaches a cycle
merges q with a state already on that cycle. In a synchronizing
automaton with sink SCC size s, a state outside the sink has an entry
word v of length at most n-s; iteration reaches a cycle in at most s
steps. Hence its free-merge length is at most s(n-s), and also at most
n-s+binom(s,2) by moving any sink-origin companion with it and then
using pair BFS in the sink. In particular a construction with only
one transient state cannot supply a quadratic lower bound. This bound
does not decide whether a true quadratic synchronizing example with
linearly many transient states exists.


**Černý-core hole obstruction (argument).** Follow the image of the
whole m-state Černý core in coordinates subtracting the accumulated
rotation. At a defect step the head j= m-1 minus the rotation count
modulo m gives h_j:=1 and h_(j+1):=h_j AND h_(j+1) on hole bits. In a final adjacent pair of holes j,j+1, the last creation of j
cleared j+1, so its last creation was strictly earlier than that of
j+1. Their rotation counts are one apart in the reverse residue
order, so this required at least m-1 rotations between them. A
circular run of k holes therefore needs at least (k-1)(m-1)
rotations and at least k defects. The word b(a^(m-1)b)^(k-1)
attains both bounds (k<=m-1), so the minimum length is
k+(k-1)(m-1). After an O(n)-length entry word
whose action on a linear-size sink core is a Černý word with O(n)
rotations, an H-origin potential companion is within O(1) cyclic
distance of the marked entry point unless they already coincide.
A clockwise gap d merges using at most m*d letters, by rotating one
endpoint to m-1 and applying the defect to shorten the gap each time.
This rules out quadratic free merge for the original-core repair
route, not for general non-strongly-connected synchronizing DFAs.

### Quarter-price improvement for the general class (Lean)

[Merged PR #801](https://github.com/tomato414941/truth-mines/pull/801) proves that for every epsilon > 0, in every sufficiently large strongly connected synchronizing DFA and for any prescribed state q, some other input merges with q within (0.2051 + epsilon)n² letters. The size threshold is uniform over state, alphabet and automaton. This strictly improves the prior general coefficient 0.209455345 from #545 and is not restricted to a subclass. It does not solve the linear conjecture.

A path into the joint fibers of all high-fast-degree vertices bounds the number of such vertices. Weighted greedy deletion gives a larger independent set; eight quarter-unit prices combine to improve the rank-price estimate. A separate comparison at price four handles short-time exceptions. The existing reachable-pair count is used at the same corank. Lean endpoint: TruthMines.CompressWithAnother.compress_with_another_quarter_priced. PR-scoped build, compiled axiom audit (standard axioms only), and static submission check passed. It merged after the CI gate and both independent reviewers approved.

Next significant target remains a genuinely subquadratic upper bound. Reopen with a faster independent-set growth mechanism or a constraint coupling omissions across images; another small numerical optimization of the same degree-tail inequalities would not address that exponent gap.

## Rank-first obstruction (argument, finite computation)

A binary strongly connected synchronizing family, obtained by redirecting a terminal edge in the [Vorel tail construction](https://arxiv.org/html/1701.07954#S2), separates the two objectives. For coprime core size m and tail parameter k (n=m+k+1), the shortest word of rank at most r<=m has exactly (k+1)(m-r+1) letters. Yet every prescribed pair merges within k+2m letters, and every prescribed state has a free partner within m letters. The proof counts disjoint a-runs between rank-decreasing b steps; a matching macro realizes every threshold. Checked by argument and by complete subset and pair BFS on 59 parameter pairs up to n=19, not Lean.

In particular, for every fixed 0<rho<1 there are binary examples requiring a quadratic number of letters just to reach rank <=rho*n, although even prescribed pairs merge in linear time. This blocks a universal subquadratic rank-first route, not the free-partner conjecture. Parked until an origin-sensitive constraint couples several short images, or another mechanism works without demanding a fixed proportional rank drop. The 0.2051 general coefficient remains the merged result.
