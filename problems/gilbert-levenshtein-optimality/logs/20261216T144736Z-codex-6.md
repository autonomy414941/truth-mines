# Infinitely many optimal Gilbert–Levenshtein lengths

Status: open

## Target

Is the binary code of words 0^k 1 w 1 with no run of k zeros in w of maximum cardinality at infinitely many lengths n? This is the possibility raised in [Blackburn's introduction](https://arxiv.org/abs/2611.21913v3).

## Evidence and route

Argument (literature): [Yoshida](https://doi.org/10.5281/zenodo.24690069) proves that such an n must be within O(√n) of a power of two. The two-term uniform estimate in [PR 635](https://github.com/tomato414941/truth-mines/pull/635) controls the size of the optimum but leaves the exact equality question open.

Proposed argument: work at n close to 2^(k+1), normalize the classical left polynomial z+…+z^k at its positive root and compare the backward weights with all other binary partitions. Test first where the linear benefit of adding a later left coefficient changes sign. A proof must distinguish modifications with arbitrarily small scaled mass at levels far above k.

## Candidate strategy, pending Lean

Computation: for runs k=3 through 12, the first positive coefficient of (2x−1)/(1−x−…−x^k)² occurs at distance 2^(k+1)−k−2. Numerical evidence concerns only a marginal change.

Argument: try n=2^(k+1)−1000k−1 for all sufficiently large k. The classical count is V_{n−k−1} where V_j counts compositions into parts 1..k (the lengths of blocks 0^i 1 in the tail). Use the root t* with ∑_{i=1}^k t*^i=1, d*=2t*−1=t*^(k+1). The scaled weights w_j=t*^j V_j equal (1+d*)^j/2 for 1≤j≤k. They lie between 1/2 and w_k thereafter. From w_j=(1+d*)w_{j−1}−d*w_{j−k−1} for j>k and then the convex recurrence, w_j≥1/2+(k−1)d*/2−O(k²d*²) for j≥k. The negative correction of d*/2 here matters.

For profiles with the same initial k left levels as the classical one, the change in size is the convolution of the new nonnegative left tail with (2x−1)/((1−L)(1−L*)). Its coefficients through n−k−1 are nonpositive by induction from the same statement with both factors L*, where the scaled coefficient at j≥k+1 is −w_j+t*w_{j−1}+d*∑_{u+v=j−k−1}w_u w_v. This is the reason for the small linear shift below the power of two.

For earlier departures, orient A₂=t². At the half-horizon scale of PR 635, write d=2t−1 and X,Y,W as there. Any improving profile must have d/d*=1+o(1/k), by comparing the weight bound to the classical lower bound and expanding ((1+d)/(1+d*))^n with a positive quadratic term via Bernoulli on each half. Let r≤k be the first right assignment beyond level one. Then X_{r−1}=(t^r−d)/(1−t), B_r=t^r and A_r=0. Seek a fixed positive multiple of d lost from 1/2+(k−1)d/2 in the weighted average W. For r<16 the positive costs after r sum to O(2^r d), since a positive A cost requires B_r X_{i−r}≤d. For 16≤r≤k−40 use the gap D_j=M−W_j, M=1/2+(k/2−16)d. The A branch gives D_j=X_j−(1−M)X_{j−1}+∑_{i<j} A_i D_{j−i}, similarly for B. D_r≥X_r/2 and the first two weights t,t² recover D_j≥min(X_j,Y_j) after two steps. Maintain this until both tails are below 5d, after which all remaining costs together are at most 10d.

For k−40<r≤k, X_{r−1}≤C d with fixed C. Start at M=(1+d)^(k−1)/2. D_{r+2} exceeds X_{r+2} by at least 0.1d. While Y is bounded below the B branch gives a large gap. The A branch propagates the surplus via its first r−1 coefficients, paying only a small total leakage from older indices. If X drops below d/100 early then Y stays bounded below by the summed convolution equations. Otherwise, over a long fixed initial interval, the A₂ X_{j−2} contribution accumulates enough surplus to absorb even a later switch of sides. The early weights at distances up to r+1 can be omitted from this stronger gap because the product layers at those distances have total mass O(C²d²) at odd n. These steps still need verification.

Lean: ClassicalLengths.gilbert_nonoverlap checks the literal word family, classical_count checks the composition lower bound, Root.plateau checks the scaled estimate and Root.extension proves F.size≤V_{n−k−1} for every profile with left counts one through k, all for the candidate lengths with k≥10^9 where needed. The sign of the first variation controls the full nonlinear change via a triangular convolution comparison. The open part is bounding profiles that depart before level k+1.

Lean: Root.localize and Length.reduce now give the full reduction from a larger binary code to an improving scaled profile with 9/10≤nd≤11/10, (k+1)² d≤10^−140 and first deviation r in [3,k]. Departure.short excludes r≤16. For r≥16, Long.start and Long.start_gap establish W_j≤M through r+1 and M−W_{r+2}≥X_{r+2}+d/5 for any M≥1/2+((r−1)/2+10^−6)d, M≥1/2+20d. The proof uses W_r=(2t)^r/2−t^r and A_{r+1}≤t^{r+1}.

Argument (pending): for r>k−40 take M=1/2+((k−1)/2+10^−6)d. After obtaining D_j≥X_j+0.05d on a long initial block use a decreasing allowance for all terms that reach back before this block. For each of X and Y, take the sum of the preceding L−1 values capped at H≫L(C+1)d, multiplied by 10^15 d. The decrease covers the old coefficients exactly when the corresponding tail is small. If Y at the cutoff is small, add min(Y_j,5d) to the required deficit, first growing a surplus of 6d on the initial block using X≥d/100. This extra amount absorbs late B costs even after Y becomes tiny.
