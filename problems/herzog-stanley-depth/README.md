# Herzog's Stanley depth comparison

Status: open

## Target

Resolve [Herzog's Conjecture 64 and the strict Popescu–Qureshi version](https://arxiv.org/pdf/1702.00781#page=1) on comparison of the Stanley depths of a nonzero proper monomial ideal and its quotient.

## Central gap

The ideal transfer of [#557](https://github.com/tomato414941/truth-mines/pull/557) controls ordinary depth. This comparison needs an explicit high-depth partition of the quotient. Use two disjoint simplices, on sets $X$ and $Y$, and blow up every vertex into a block of copies. A support belongs to the ambient complex when the set of its full blocks lies in a single simplex. Write $c$ for the number of extra copies.

Inside this complex the distinguished principal filters indexed by words in #557 are disjoint, and each is a copy of the original complex. Remove only the part of each filter where at least one $X$ block is full. Put all nonfaces and the removed supports in the ideal. Some filter is trapped by the word count, so its ideal partition yields a partition of the nonempty subsets of $X$. Counting the pairs used by intervals with singleton minima bounds some top by $c+\lceil |X|/2\rceil$.

## Ruled out

* Argument. The original #557 transfer alone cannot give the desired comparison by a depth lower bound. Its estimate is for ordinary depth and does not supply a Stanley decomposition of the quotient.

## Next

Partition the ambient complex by lifting the simplex on $X$ and a high-depth partition of the nonempty subsets of $Y$. Delete all distinguished principal filters. This loses at most one top element in each interval because its top is above at most one filter. Then restore the $Y$-simplex of each filter as one interval. Aim at quotient depth $c+|X|-1$.

## Branch / PR

No submission yet.
