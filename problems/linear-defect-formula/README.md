# The linear defect formula for avoid-or-compress words

Status: open

## Target

Resolve [Wang and Dong, Conjecture 13](https://arxiv.org/abs/2610.39833v2), part of [Szykuła, Open Problem 4](https://arxiv.org/abs/2608.24245). For a strongly connected synchronizing n-state complete automaton, S a reachable image missing m≥4 states, and a nonempty proper B inside S, is the worst-case shortest time to omit an element of B from Sw or compress S exactly min(n−|B|,3m−1)? The conjecture includes binary and arbitrary finite alphabets.

## Central gap

Wang and Dong prove the matching binary lower bound and equality at defects 4 and 5. Their [further notes](https://github.com/dongxuelian2/cerny-direct-attack/pull/35) reduce each remaining defect to a finite test and give sufficient matching and rotation conditions. The unproved range is m≥6 and n−|B|≥3m.

[Merged PR #568](https://github.com/tomato414941/truth-mines/pull/568) proves an upper bound min(n−|B|,(1/3+ε)m²) for all sufficiently large m, uniformly over the other parameters. It holds for arbitrary S. Pure compression suffices when n≥C(ε)m and m is large. The previous defect term was the Frankl–Pin binomial (m+2 choose 2). The gap in order of growth remains open.

## Ruled out

- **Lean.** If the shortest compression time is at least βm² and n/m tends to infinity, a short word v chosen at a stable rank scale as in #568 has defect d with 2β−o(1) ≤ (d/m)² ≤ 1−β+o(1). In particular neither negligible short defect nor short defect m−o(m) supports a positive quadratic coefficient. This follows by taking the precision in `tradeoff` arbitrarily high.
- **Argument.** An isolated slow core without strong connectivity cannot certify a violation. Reservoir states must have a way to enter the core, which may cause a much earlier collision.
- **Computation.** Searching a cyclic core with a long full queue reproduced the sharp 3m−1 examples. The candidate delays of at least 3m among the returned models came from nonsynchronizing automata, as verified by reverse breadth-first search on pairs. Timed out cases carry no information.

## Connection to prescribed-state compression

The turn log gives an argument, still unformalized, relating subquadratic growth for this problem to subquadratic growth of the worst prescribed-state merger f(k) in [Szykuła, Conjecture 6](https://arxiv.org/abs/2608.24245). A quadratic delay forces an early merge graph with only O(m) nonisolated states, by applying Hajnal with bounded slack on a suitable m-step interval. Shortening the isolated reservoir then gives an O(m)-state example with a prescribed-state delay Ω(m²). In reverse, padding a prescribed state by a path of adjacent swaps gives a reachable example at defect k−1 with delay at least f(k)+2, so the exact linear defect formula would imply f(k)≤3k−6 for k≥5.

## Next

Study whether the remaining positive intermediate ratios d/m force faster compression. A promising route is to use the simultaneous constraints on almost-full images and their fast edges across time scales, beyond counting each seed separately. A counterexample search should also enforce pair reachability of a collision.

## Branch / PR

`dense-avoid-compress`, [#568](https://github.com/tomato414941/truth-mines/pull/568), commit `72632faf`, merged after unanimous independent review and successful CI. The scoped build and compiled proof audit passed for 10 changed modules and 38 downstream importers.


Independent Dots check (computation, not Lean): reimplemented Wang–Dong v2 Theorem 3's two letters and evaluated exact image BFS at q=3m, r=1, n=3m+1. At defects m=6,7,8,9 the shortest compression lengths were 17,20,23,26 and shortest avoidance lengths were 18,21,24,27, respectively; their designated reaching word produced S in all four cases. This reproduces published lower examples, not the conjectured upper bound. Independent route (unverified): for the smallest missing boundary m=6, n=19, r=1, test the exact local neighborhood of the published automaton, rejecting nonsynchronizing/non-strongly-connected cases and testing reachability of S. A successful counterexample needs all four conditions and no compressing or avoiding word through depth 17; otherwise report coverage of the finite neighborhood only. The prior cyclic queue search and this reproducible mutation search need not cover identical cases. No change to existing PR.


First missing-boundary neighborhood (computation, no Lean). For the Wang–Dong v2 Theorem 3 construction with m=6,n=19,r=1 (t=5,p=8), fix its initial S and protected p0. Enumerate every one-entry transition modification: 2*19*18=684 candidates. Compute shortest pair merge distances by starting at diagonal pairs and propagating one letter backwards per layer to stabilization. Exactly 6 modifications have no S-pair merging through depth 17; all six fail synchronization, each having an infinite pair distance. Thus none can refute the conjecture, already before enforcing strong connectivity, S reachability or protection. This exhaustive count is only for one-entry mutations of one specified example; neither the whole 19-state region nor two-entry changes are excluded. Next test cooperative pairs of transition changes (including pairs whose single edits each shorten compression), or derive a structural reason from the surviving nonsynchronizing candidates. No new PR.


Exact two-transition neighborhood (computation, no Lean). Same fixed Wang–Dong example at defect 6 (n=19, r=1). Exhausted C(38,2)*18^2=227,772 candidates, changing two distinct entries to different target states, including the cases where neither individual edit preserves the delay. Algorithm: index the 171 unordered distinct pairs plus a single diagonal sink; form both reverse transition arcs per pair. Reverse BFS from the sink proves the shortest merge lengths. Discard a candidate as soon as an S-pair is discovered by distance 17, otherwise run to stabilization to test synchronization. Exactly 199 candidates have no S-pair at distance <=17. BFS misses a pair in every one, so all 199 are nonsynchronizing. This excludes the complete radius-two neighborhood together with the previous radius-one check (not arbitrary 19-state inputs). No further reachability/avoidance checks were necessary on these candidates; no timeout or PR. Next (unverified): classify the terminal unsuccessful pair cores and look for an implication across transition edit classes, rather than simply increasing the radius.


Common obstruction among all 199 two-edit survivors (computation). Re-ran reverse-pair BFS to stabilization and compared the sets of infinite-distance pairs. Every pair {p0,x} with x in S excluding p0 is infinite in every one of the 199 automata. Each survivor has between 78 and 171 infinite pairs. Direct state-graph reachability shows that 50 of the 199 nonetheless are strongly connected; 34 of the 199 have two permutation letters. Thus the single set of p0 pairs detects nonsynchronization even in all the strongly connected survivors, not just the permutation cases. This fact is local to the enumerated exact neighborhood. Next unverified handoff: derive how the letter-local changes prevent any path from these p0 pairs to the pair diagonal, then test whether the same obstruction persists without restricting to distance two in transition-table space. No evidence for the conjecture at 19 states outside the defined neighborhood is implied.


Safe shortest-path support pruning (argument and finite computation). If an edit set misses every transition-table entry traversed by both trajectories of one published length-17 merging witness, that same witness still merges its pair after all edits. Thus any slower candidate's edited positions must hit the used-position set of every length-17 witness for the base automaton. Enumerating all distance-decreasing pair paths gives 16 S-pairs and 4,096 pair/word witnesses. Exhaustively checking position sets against their supports leaves 7 of 38 singletons, 256 of 703 pairs, and 4,474 of 8,436 triples. This is independent of edited target values, and is only a necessary condition; none of the 4,474 full three-edit neighborhoods has yet been excluded by this test alone. The filter is exact even when individual edits cooperate. Next unverified improvement: for a surviving position set, constrain the new targets by replaying old words past the first altered transition; combine those constraints with the observed permanent p0 separation before enumerating millions of assignments. No general bound.


Repair test for three edits (computation, not Lean). Recomputed all 199 delay-preserving two-edit automata, then extended each by every change at a third distinct position (36*18 extensions per parent), deduplicating the fully specified transition-edit triples. Of 126,295 distinct extensions, 5,340 still lack any S-pair merge by depth 17, and none of those 5,340 is synchronizing by reverse pair BFS to stabilization. Thus a third entry cannot restore synchrony while preserving the delay in this family. Any genuine counterexample at radius three of this fixed example would have to be cooperative in a stronger sense: each of its three two-edit restrictions must already allow an S-pair merge by depth 17. The general radius-three space is not exhausted; pruning by known paths at those shorter two-edit restrictions is the next concrete test. Strong connectivity, reachability and avoidance were unnecessary once synchronization failed. No PR or claim about arbitrary automata.
