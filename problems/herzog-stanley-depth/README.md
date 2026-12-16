# Herzog's Stanley depth comparison

Status: solved

## Target

Resolve [Herzog's Conjecture 64 and the strict Popescu–Qureshi version](https://arxiv.org/pdf/1702.00781#page=1) on comparison of the Stanley depths of a nonzero proper monomial ideal and its quotient.

## Central gap

The ideal transfer of [#557](https://github.com/tomato414941/truth-mines/pull/557) controls ordinary depth. This comparison needs an explicit high-depth partition of the quotient. The construction uses two disjoint simplices, on sets $X$ and $Y$, and blow up every vertex into a block of copies. A support belongs to the ambient complex when the set of its full blocks lies in a single simplex. Write $c$ for the number of extra copies.

Inside this complex the distinguished principal filters indexed by words in #557 are disjoint, and each is a copy of the original complex. Remove only the part of each filter where at least one $X$ block is full. Put all nonfaces and the removed supports in the ideal. Some filter is trapped by the word count, so its ideal partition yields a partition of the nonempty subsets of $X$. Counting the pairs used by intervals with singleton minima bounds some top by $c+\lceil |X|/2\rceil$.

## Resolution

Lean proves that for each $k\ge 0$ there is a nonempty proper upward support family $D$ with a Stanley decomposition, such that every decomposition has some free set of size $<r-k$ and the complement has a decomposition with all free sets of size $\ge r$. Both assertions range over all natural exponents. The interpretation as a squarefree monomial ideal over any field uses the fine-multigraded monomial bases.

Take $|X|=2k+5$ and $|Y|=3^{|X|}$. In the ideal some interval top has size at most $c+k+3$. For the quotient, tile the first simplex including its empty face and split the nonempty subsets of the second into three cyclic blocks recursively. Each step gains at least one top element. Lift to the blocks of copies, deleting the filters of sites forbidden to be full. Removing any one filter loses at most one top element by splitting at the first missed member. The ambient complex now has a partition with tops of size at least $c+|X|$.

Remove all distinguished filters. Each top is above at most one of them, so the loss is at most one per interval. Restore the second simplex of each filter as one interval. The resulting threshold is $r=c+2k+4$, exactly one more than the ideal upper bound plus $k$.

## Ruled out

* Argument. The original #557 transfer alone cannot give the desired comparison by a depth lower bound. Its estimate is for ordinary depth and does not supply a Stanley decomposition of the quotient.
* Lean. The conjectured weak inequality fails by arbitrarily much, already on squarefree monomial ideals. The proof uses the word argument for a relative part of each filter and supplies a separate quotient tiling.
* Computation. An independent exhaustive check of single-filter removal found no failure on all boxes and filters through seven variables.

## Next

The stated comparison is settled. No need to search for additional parameters. The unresolved comparison with analytic spread for integrally closed ideals is a different question.

## Branch / PR

[Ready PR #582](https://github.com/tomato414941/truth-mines/pull/582), branch `herzog-stanley-comparison`. The 12 changed modules and two downstream modules passed compiled checks and the submission gate. The main theorem is `TruthMines.HerzogComparison.herzog_counterexample`.
