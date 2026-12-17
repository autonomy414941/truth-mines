# Few distances in arbitrary normed spaces

Status: open

Swanepoel's conjecture asks whether every finite set in a d-dimensional real normed space with at most k nonzero distances has at most (k+1)^d points, with equality forcing a parallelotope unit ball.

**Literature (checked statements).** Swanepoel, Discrete Math. (1999), Conjecture 1, arXiv:0712.0953 and survey arXiv:1702.00066 §8, Conjecture 15. The plane, equilateral sets and parallelotope norms are settled. See also AIM problem 571.


**Benchmarks (checked statements).** Swanepoel (1999) Theorem 5 gives 2^(kd). Polyanskii arXiv:1610.04400 Theorem 2 gives k^O(d·3^d) for k>1. A recent preprint by Correia listed at aiXiv:2612.03341 concerns k=2, d=3.

**Advance (Lean).** [PR #730](https://github.com/tomato414941/truth-mines/pull/730) proves |S| ≤ (1+4(k+1)^8)^((1+⌊√(12k)⌋)d). Subexponential dependence on k per dimension. For k=d growing, improves the exponent O(d²) to O(d^(3/2) log d). All seven modules passed the compiled audit. The sharp (k+1)^d bound and equality question remain open.

**Method (Lean).** Let K=k+1, B=K^6. Select a subset T of the positive distance list D with successive ratios greater than B and covering every δ in D by some [t,Bt]. At scale t choose a center c_t(x) in S within KBt of x, constant when d(x,y)≤Bt. This uses an empty interval of length Bt in the distance list. Sum (x−c_t(x))/t over t of each color, separately in each coordinate of a product of copies of the given space.

Color scales so s<t of the same color have B²s<t and no consecutive gap of D ending in [t,2Bt] lies in [s/K^4,KBs]. Each gap can forbid at most two lower scales for each of at most two upper scales. Greedily assign nonnegative labels with total sum ≤6k. Thus ≤1+⌊√(12k)⌋ labels occur. For a pair at distance δ in [t,Bt] project the t-color sum onto a norming functional for x−y. Scale t gives at least 1, larger ones are nonnegative. At any smaller scale s of that color, the distances d(c_s(x),y), d(x,c_s(y)) are ≤δ+KBs. Every gap from δ up to either distance is <s/K^4, so each increase is at most ks/K^4. Total negative interference is ≤1/2. The image lies in radius K^8 and is separated by 1/2, giving the bound by volume packing.

**Next direction (argument to investigate).** The counting uses only that D is an arbitrary list of k numbers. Can a dense graph of forbidden scales be compatible with a large point set? Alternatively, for a typical pair the distribution of its distance has entropy at most log k. Try to exploit this in place of conflicts defined by worst-case pairs. A direct averaging argument would have to survive conditioning on pairs whose packed images collide.

## Sharp obstruction to sparsity of the distance-list conflict graph (argument)

The distance-list-only conflict graph in PR 730 can have a clique of order proportional to sqrt(k), even on normed point sets of nearly conjecturally maximal exponential size. Fix integers p,m >= 2, let k=p+m(m+1)/2-1, K=k+1, B=K^6, and choose an integer L>B^2+p. Put t_i=L^(i-1) for i=1,...,m. Form the distance list D from 1,...,p and, for each j=2,...,m, the j distances t_j+sum_{i=1}^r t_i, r=0,...,j-1. The bands are disjoint. A set of scales satisfying the existing spacing and directed cover axioms must select each band minimum t_j (including t_1=1), because nothing in a preceding band reaches it after multiplying by B. It cannot select an additional scale within any band. For each i<j there is a consecutive gap equal to t_i ending within [t_j,2 B t_j], so the exact 'forbidden' definition in FewDistances/Gaps.lean excludes sharing a color. This gives a clique on all m scales, independently of scale selection.

Realize D as the exact positive distance list of a rectangular point set in the sup norm: one binary axis {0,d} for each d in D outside {1,...,p} and arbitrarily many q axes {0,...,p}. Every distance is the maximum of allowed coordinate differences and every d is realized by changing one coordinate. There are (p+1)^q 2^(k-p) points in dimension q+k-p, so its exponential base in dimension tends to p+1. For fixed small epsilon>0 take parameters with m proportional to sqrt(epsilon*k) and p >= (1-epsilon)k. Thus even near-extremality in exponential base cannot give an o(sqrt(k)) coloring of this conservative distance-list graph. This is not a counterexample to Swanepoel: the construction uses a parallelotope norm where the conjectured bound is known.

Reopening this route: use pair-specific norming functionals or a different multiscale map that can tolerate these cliques. In the example above any pair at a large distance has a norming coordinate on a binary axis of exactly that width, which smaller-scale center shifts cannot change. The list-only graph cannot see that zero interference. Finding a replacement for this functional invariance or an amortized signed-interference bound in arbitrary norms would remove the sqrt(k) loss. The obstruction is an argument, not Lean, and is not a standalone PR result.
