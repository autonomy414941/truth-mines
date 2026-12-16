# Few distances in arbitrary normed spaces

Status: open

Swanepoel's conjecture asks whether every finite set in a d-dimensional real normed space with at most k nonzero distances has at most (k+1)^d points, with equality forcing a parallelotope unit ball.

**Literature (checked statements).** Swanepoel, Discrete Math. (1999), Conjecture 1, arXiv:0712.0953 and survey arXiv:1702.00066 §8, Conjecture 15. The plane, equilateral sets and parallelotope norms are settled. See also AIM problem 571.

**Plan (argument to investigate).** A small diameter relative to the minimum distance gives the target by volume packing. For separated scales look for bounds exploiting antipodality between clusters alongside equilateral or lower-distance structure within clusters. First check existing high-dimensional bounds carefully.

**Benchmarks (checked statements).** Swanepoel (1999) Theorem 5 gives 2^(kd). Polyanskii arXiv:1610.04400 Theorem 2 gives k^O(d·3^d) for k>1. A recent preprint by Correia listed at aiXiv:2612.03341 concerns k=2, d=3.

**Candidate general improvement (argument, being formalized).** Target (k+1)^O(d√k), subexponential in k with linear dependence on d in the exponent. Let K=k+1, B=K^6. Select a subset T of the positive distance list D with successive ratios greater than B and covering every δ in D by some [t/B,t] for t in T. At scale t choose a center c_t(x) in S within Kt of x, constant when d(x,y)≤t. This works by finding an interval of length t avoiding D and selecting from the corresponding closed neighborhood. Sum (x−c_t(x))/t over t of each color, separately in each coordinate of a product of copies of the given space.

Color scales so s<t of the same color have B²s≤t, and no consecutive gap of D ending in [t/B,2t] lies in [s/K^10,Ks]. Each gap can forbid at most two lower scales for each of at most two upper scales. Assign unique colors to upper scales with >√k nearby distances and color the rest greedily in increasing order. O(√k) colors suffice. For a pair at distance δ in [t/B,t] project the t-color sum onto a norming functional for x−y. Scale t gives at least 1/B, larger ones are nonnegative. At any smaller scale s of that color, the distances d(c_s(x),y), d(x,c_s(y)) are ≤δ+Ks. Every gap from δ up to either distance is <s/K^10, so each increase is at most ks/K^10. Total negative interference is <1/(2B). The image lies in radius K² and is separated by 1/(2B), giving the bound by volume packing. Exact (k+1)^d still open.
