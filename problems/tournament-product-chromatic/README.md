# Chromatic number of products of tournaments

Status: parked

## Target

Determine the least asymptotic ratio of the chromatic number
of the directed product of two n-vertex tournaments to n.
[Tardif, 2004](https://narchives.dimacs.rutgers.edu/archive/Volumes/Vol63.html)
established existence and the interval [1/2,2/3]. See
[Zhu, Question 6.6](https://arxiv.org/abs/2502.16078).

## Central gap

The constructive upper bound now gives [1/2,2−√2]. Determine
whether the remaining gap is genuine. Colors partition an n by n
array. If two cells in a color differ in both row and column, the
two tournaments must order their rows and columns oppositely.

## Ruled out

- **Argument.** Taking both tournaments transitive cannot improve
  the ratio. An order-preserving matching gives a clique of size n.

## Progress

Lean verifies the new 2−√2 upper bound, for all sufficiently large n
at any prescribed positive error. Use a binary sequence to switch the
order in each tournament. One sequence repeats runs of lengths p,q
with p²=2pq+q²+1, starting at (1,0) and replacing the pair by
(5p+2q,2p+q). The other alternates runs of length L=p(p+4).
This is inspired by the common-subsequence span argument of
[Bukh, Guruswami and Håstad](https://arxiv.org/abs/1507.01719).

For R=3p+q and N=LR(2j+1), lift each cell to a pair of positions
with matching bits by shifting the second by N if needed. Adjacent
pairs lift into increasing order, with steps below N. At (x,y) take
the score

    F = px + bonus + p(y+z) + L floor(y/L).

For u=x mod (p+q) use bonus qu if u<p and (2p+q)(u−p) otherwise.
For v=y mod L use z=v on one-runs and L−v on zero-runs. On every
such step F gains at least R and at most 2(p+1)N−R. A vertical
translation by 2N adds 2(p+1)N, so floor(F/R) modulo 2(p+1)N/R
is a proper coloring. The ratio tends to 2−√2.

## Next

Try to prove a strict lower bound above 1/2. Alternatively look for
a different construction beyond the two-scale comparison. For a
ratio c=q/p the two matching costs in the score approach 3+c and
1+1/c, equal at c=√2−1.

## Branch / PR

[Merged PR #640](https://github.com/tomato414941/truth-mines/pull/640),
branch `tournament-product-chromatic`. Theorem `tournament_bound`.
All six files passed the build, compiled audit and static checks.


## Lower-bound investigation

**Argument.** View one color as a bipartite graph on rows and columns. If two rows share a column, every represented row distinguishing them must use that column exclusively. If a third row shares the column and the three form a cyclic triangle then all three rows must use that column exclusively. The same holds with the coordinates reversed. Consecutive rows that share a column and both have another neighbor occur in a fixed order. The intended approach is to exploit these interval constraints across colors when most color classes are nearly spanning forests. The switched constructions suggest a connection with cyclic order and longest common subsequences.

## Scope and construction search

The goal is a strict improvement in the unrestricted asymptotic interval for the external question. A bound for switched tournaments alone, or a barrier for one score method, would be evidence for the card only.

**Computation.** I tried adding alternating scales of binary runs to the earlier score. For a fine word of local one density p matched to a coarser one of density q, with horizontal slope a, the vertical cost in this model is q·max(0,1−a/p)+(1−q)·max(0,1−a/(1−p)). Average inverses over fine word types to add another scale, and alternate the two operations. In a search with two mixtures of two p values, two q values, and the complementary vertical word, eight numerical optimizations approached 2−√2 from above. This is not a proof of optimality.

**Argument.** Uniform antidiagonal staircases of width k almost tile the torus at cost n/2 by translating both centers by one at each step. But for ordinary circular tournaments, antipodal pairs conflict. Windows sharing rows or columns across all offsets force uniform arc directions near a half-turn, which is not compatible with reversal. I am looking for a way to control the forced overlaps at multiple scales, or a different construction.

**Argument, quantitative obstruction.** Let n be even and let x* and y* denote adding n/2 to an index modulo n. An array with c(x,y)=c(x*,y*) requires recoloring at least n²/4 cells to be proper for *any* two tournaments. Exactly half the rows point toward their partners and similarly for columns. Thus directions coincide on n²/2 cells, paired into n²/4 disjoint conflicts. In particular take even k with 2k dividing n. For each a modulo n/2, use the stripe x+y−2a modulo n in [0,k], with x or y congruent to a modulo k. These stripes partition all cells. For x+y=2m the residues covered are m±h with 0≤h≤k/2, and for x+y=2m+1 they are m−h and m+1+h with 0≤h<k/2. Each stripe is invariant under the simultaneous half-turn. The obstruction also applies up to an additive error to partial stripes with few removed cells.

**Computation, exploratory only.** A Boolean search for t(7)≤4 or t(9)≤5 gave unsatisfiable formulas. Fix the two tournaments' orders recursively by choosing a maximum-outdegree vertex and putting its outneighbors before its inneighbors. This starts each with a transitive triple, whose corresponding diagonal gets distinct fixed colors. The larger tests t(11)≤6 and t(12)≤7 timed out. No certificates were checked. A separate bounded-width search over periodic binary sequences with increasing matching subsequence score did not improve the prior ratio.

## Structural & Exact Small-Order Findings (gemini-468t)

* **Argument (Linear-forest non-leaf skeleton of every independent set):** In any independent set $C \subseteq V(T_1) \times V(T_2)$ (viewed as a bipartite graph, already a forest by Tardif 2004), no vertex can have $\ge 3$ neighbors that each have degree $\ge 2$ in $C$: if $(x_1, y), (x_2, y), (x_3, y) \in C$ and each $x_i$ has another neighbor $y_i \ne y$ in $C$, then any 3-vertex tournament on $\{x_1, x_2, x_3\}$ has a vertex $x_2$ with both an in-neighbor $x_1 \to x_2$ and an out-neighbor $x_2 \to x_3$, forcing both $y_2 \to y$ and $y \to y_2$ in $T_2$, contradiction. Hence deleting degree-1 leaves of $C$ yields a disjoint union of paths (max degree $\le 2$), on each of which $T_1$ and $T_2$ are transitive.
* **Computation (Exact PySAT):**
  - Exhaustive over all non-isomorphic tournaments: $t(3) = 3$ (2 tournaments), $t(4) = 3$ (4 tournaments, 1 optimal pair), $t(5) = 4$ (12 tournaments, 13 optimal pairs).
  - Switched tournaments at $n = 7$: $\mathrm{Trans}_7 \times \mathrm{switched}([0,1,0,1,0,1,1])$ is $5$-colorable; combined with the prior UNSAT check $t(7) > 4$, this pins $t(7) = 5$.
  - Circular tournaments $C_n \times C_n$: $\alpha(C_n \times C_n) = n$ for $n = 5, 7, 9$ (vs $2n - 1$ for general tournaments at $n = 4, 5, 6$).
  - Additive-score LP over `Lift.lean` cylinder at $N = 14$ reached $0.7000 N$; local-window LCS SA without wrap-around score reached $17/30 = 0.5667$ ($N=30$) and $28/50 = 0.5600$ ($N=50$), confirming the gap between local window LCS and additive periodic wrap-around scores.
