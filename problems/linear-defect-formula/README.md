# The linear defect formula for avoid-or-compress words

Status: parked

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



## Independent Dots work and limits

Wang–Dong v2's two letters were checked by exact image BFS at q=3m, r=1, m=6..9: compression 17,20,23,26; avoidance 18,21,24,27; the stated reaching word gives S. At m=6,n=19,r=1 exhaustive one- and two-edit neighborhoods (684 and 227,772) give 6 and 199 delay survivors, all nonsynchronizing (50 of the 199 are strongly connected). In all 199, p0 never merges with any other state of S. The 126,295 distinct third-edit repairs of those 199 gave 5,340 delay survivors, all nonsynchronizing, not all three edits. Separate support hitting of 4,096 shortest pair witnesses leaves 4,474 of 8,436 possible triples of edited positions as necessary candidates. Computation only, no Lean. External https://github.com/dongxuelian2/cerny-direct-attack/pull/35 already credits Strugacz's 19-state binary upper bound; these narrow checks do not advance that frontier. Stop mutation radius growth.

Alphabet bridge observations (written arguments). Any letter with global rank below N-m compresses an (N-m)-set right away. In a layer simulation with whole-layer selector permutations acting strongly transitively on k>m layers, any single layer containing an apply-letter kernel is reachable from some initially full layer in at most m selector steps (reverse-ball growth). This gives compression in m+1 even with only one active layer. Exact alphabet restriction can retain permutation generators, a simple singular path on permutation-group orbits of subsets of sizes n-m through n, and two state and one pair arborescence label sets. This preserves S reachability, strong connectivity, synchronization and cannot shorten delay, but gives no defect-only alphabet bound. A cycle with a separate elementary move per arc needs all its letters for strong connectivity, even though all rank losses are one. Details and model ranges in the history.

New exact localized-move criterion (written argument, no Lean). Make a graph of elementary moves (all states except the source fixed) realizable by words of length <=k. With these moves alone, S admits compression iff two S states can reach a common vertex, equivalently a common sink SCC. Necessity follows from the merging trajectories. For sufficiency minimize the total arcs of two paths to a common vertex over distinct S starts, allowing one empty path. Repetitions and premature intersections shorten the choice; any other S vertex along a path supplies a shorter start or an S-to-S path. Thus their union has at most m+2 vertices and at most m+1 arcs. Execute one branch then the other; the second fixes the meeting vertex throughout. In particular fewer than |S| sink SCCs suffice for c(S)<=k(m+1), so k=2 suffices for the conjectured bound at m>=3. The original arbitrary automaton need not admit such short elementary moves. Unverified next step: replace 'fix all off-source states' with only a suffix-path stabilization condition, and see whether long delay forces such paths. No general result or new PR; if no bridge emerges, hand off rather than accumulating restricted variants.

### Mixed-letter orbit escape (argument; finite BFS cross-checks; not Lean-verified)

Let E be a pair orbit under the permutation letters, K a nonempty set of b pairs in E mergeable in at most j letters, and U_k the pairs in E obtainable from a pair in S in at most k arbitrary letters. When U_k is nonempty, reverse permutation BFS from K reaches it within max(0, |E| - b - |U_k| + 1) steps: until reaching U_k, each layer adds at least one pair and is disjoint from U_k. Thus the compression bound is j + k + this distance. This permits an earlier singular letter to move between orbits, including when E has no pair contained in S.

For Wang–Dong v2, Theorem 3 (arXiv:2610.39833v2), write t=m-1, K={x_t,y_t}, E_i=K a^i, and |E|=2t+1. The S-pair {p0,p1} reaches E_i for 1<=i<=t by b a^t b a^(i-1), and E_(t+1) by b a^(t-2) b a^t b. These t+1 images are all obtained within 2t+1 letters. The bound recovers the published exact compression length 3t+2 for all t>=2. This is a sharpness check of the method, not an improvement on the published bound. Independent pair BFS was also checked at t=3..9. For ambient bad set of M pairs, if u_k bad pairs can escape in k steps, the corresponding multisource bound is min(M-b+1, k+max(0,M-b-u_k+1)) when the original exploration has an escape; finite permutation tests covered 16,506 cases.

The remaining general barrier is to guarantee enough short-time pairs in a common orbit for these counts to give 3m-1 (or replace this requirement when the permutation action is too small). The known n-|B| upper bound of Szykuła and the unresolved region m>=6, n-|B|>=3m are stated in Wang–Dong Lemma 2/Section 7. The sharp binary family lacks a transitive permutation subgroup, so a proof assuming one cannot recover the unrestricted result.

### Other scoped checks (argument and finite checks, not Lean)

For letters that are individual transpositions or idempotent stars (arbitrary source set to a fixed hub), pair compression is one plus the minimum summed directed distances from two distinct S states to two distinct vertices in a star kernel. The directed graph contains both arcs of each transposition and the source-to-hub arcs. The joint avoid-or-compress value additionally takes the minimum distance from a protected state to a hole. The worst value in this local model is min(n-m-|B|+1,2m+1), attained on a transposition path plus a singleton joined to its endpoint by two opposite unitary letters. This calculation does not extend to letters that move multiple unrelated states.

For a transitive permutation subgroup with a connected cubic kernel-pair orbit of girth at least 5, cubic edge counts and cyclic edge connectivity reduce a possible delay beyond 3m-1 to the nonbipartite case with precisely one edge internal to the hole set. In that last case with n>3m, the residual configuration forces a hole-alternating odd cycle, a disjoint matched orbit of the same length, and, if the alternating cycle is not unique, an even detour between two hole vertices. For cycle length 2s-1, the detour length d must satisfy max(4,girth-s+1)<=d<=2(m-s)+2. The mixed odd/even girth condition 2*g_odd+g_even>4m+2 separately forces uniqueness by the theta-subgraph count. The known cyclic-connectivity input is Nedela–Skoviera (1995), Atoms of cyclic connectivity in cubic graphs. The low-girth nonbipartite case and arbitrary orbit degree remain open.

Reopen for a concrete lower bound on |U_k| or on short-pair occupancy by orbit, or for Lean verification of the independent finite-set BFS lemma plus an externally significant extension. No PR or claim of a general solution.
