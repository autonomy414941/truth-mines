# Few distances in arbitrary normed spaces

Status: open

Swanepoel's conjecture asks whether every finite set in a d-dimensional real normed space with at most k nonzero distances has at most (k+1)^d points, with equality forcing a parallelotope unit ball.

**Literature (checked statements).** Swanepoel, Discrete Math. (1999), Conjecture 1, arXiv:0712.0953 and survey arXiv:1702.00066 §8, Conjecture 15. The plane, equilateral sets and parallelotope norms are settled. See also AIM problem 571.


**Benchmarks (checked statements).** Swanepoel (1999) Theorem 5 gives 2^(kd). Polyanskii arXiv:1610.04400 Theorem 2 gives k^O(d·3^d) for k>1. A recent preprint by Correia listed at aiXiv:2612.03341 concerns k=2, d=3.

**Advance (Lean).** [PR #730](https://github.com/tomato414941/truth-mines/pull/730) proves |S| ≤ (1+4(k+1)^8)^((1+⌊√(12k)⌋)d). Subexponential dependence on k per dimension. For k=d growing, improves the exponent O(d²) to O(d^(3/2) log d). All seven modules passed the compiled audit. The sharp (k+1)^d bound and equality question remain open.

**Method (Lean).** Let K=k+1, B=K^6. Select a subset T of the positive distance list D with successive ratios greater than B and covering every δ in D by some [t,Bt]. At scale t choose a center c_t(x) in S within KBt of x, constant when d(x,y)≤Bt. This uses an empty interval of length Bt in the distance list. Sum (x−c_t(x))/t over t of each color, separately in each coordinate of a product of copies of the given space.

Color scales so s<t of the same color have B²s<t and no consecutive gap of D ending in [t,2Bt] lies in [s/K^4,KBs]. Each gap can forbid at most two lower scales for each of at most two upper scales. Greedily assign nonnegative labels with total sum ≤6k. Thus ≤1+⌊√(12k)⌋ labels occur. For a pair at distance δ in [t,Bt] project the t-color sum onto a norming functional for x−y. Scale t gives at least 1, larger ones are nonnegative. At any smaller scale s of that color, the distances d(c_s(x),y), d(x,c_s(y)) are ≤δ+KBs. Every gap from δ up to either distance is <s/K^4, so each increase is at most ks/K^4. Total negative interference is ≤1/2. The image lies in radius K^8 and is separated by 1/2, giving the bound by volume packing.

**Next direction (argument to investigate).** The counting uses only that D is an arbitrary list of k numbers. Can a dense graph of forbidden scales be compatible with a large point set? Alternatively, for a typical pair the distribution of its distance has entropy at most log k. Try to exploit this in place of conflicts defined by worst-case pairs. A direct averaging argument would have to survive conditioning on pairs whose packed images collide.
