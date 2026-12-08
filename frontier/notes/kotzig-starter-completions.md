---
status: obstructed
---

# Perfect 1-factorization searches from starters and rotated matchings

**HOLD, 7 December 2026.** The eight open orders through 100 remain 64, 66, 70, 76, 78, 88, 96 and 100. Maciosowski's §3 excludes his order-92 multiplier construction at all eight. We searched three families and found no new perfect 1-factorization. [Maciosowski](https://arxiv.org/html/2610.20408v1#S3) · [Uyar's open-order list](https://github.com/aliuyar1234/verified-combinatorics/tree/main/graph-conjectures-partial-results/45-kotzig-p1f-conjecture)

**Wolfe lifts at order 64.** In $\mathbb F_{31}$ there are 417 starters with hole zero invariant under the subgroup of order five. Enumerate triples of edge orbits covering each nonzero vertex and each unsigned difference exactly once. Translate the second starter by one. Of the ordered pairs, 38,430 form a spanning path. We tested all $2^{15}$ complementary high/low assignments per path using Pike's Algorithm 1. Every one of the 1,259,274,240 lifts failed a Hamilton-cycle test. A separate count recovered both 417 and 38,430. [Pike, Algorithm 1 and Table 1](https://arxiv.org/pdf/1810.08734)

**Partial multiplier symmetry at order 70.** In $\mathbb Z_{69}$ we prescribed one full edge orbit under multiplication by 4 and eight of eleven edges of another. We exhausted all completions of the 22,815 starting configurations up to unit multiplication, pruning on repeated endpoints, repeated unsigned differences and proper alternating cycles. None succeeded. With two full orbits, every completed starter contains $\{23,46\}$ and the factors at shifts 0 and 23 contain the cycle $(\infty,0,46,23)$. [Exact replay of the two-orbit obstruction](kotzig-starter-search-evidence/verify_full_orbits.py)

**Repairing the Cheng–Sgueglia construction.** At orders 64, 70, 76 and 100, Proposition 2.1 gives $p=n-3$ pairwise compatible matchings. We released three and searched for five replacements. Each edge of the central triangle must belong to a different replacement. We forced these three edges in turn and rejected any matching that closed a proper cycle with a retained or previously completed factor. All 310, 374, 444 and 784 deletion triples, respectively, up to rotations and reflections, failed. At order 64 all 4,495 classes of four deletions also failed. Thus a perfect completion must replace at least five of the original 61 matchings. General factorizations remain open. [Cheng–Sgueglia, Proposition 2.1](https://arxiv.org/html/2607.09459v1#S2)

The repair search recovered an order-8 example. Direct edge-cover and connectivity checks accepted the published order-56 and order-92 examples and rejected a repeated factor and the disconnected patterned example at order 10. The uncached [opening](kotzig-starter-search-evidence/opening.md) and [closing](kotzig-starter-search-evidence/final.md) prior-art checks each returned twelve successful venue responses.
