# Stanley depth and analytic spread

Status: open

## Target

Resolve [Seyed Fakhari's Conjecture 2.6](https://arxiv.org/abs/1205.6971) for integrally closed monomial ideals in $n$ variables. Are the Stanley depths of $I$ and $S/I$ at least $n-\ell(I)+1$ and $n-\ell(I)$ respectively, where $\ell$ is analytic spread?

## Central gap

Write the Newton polyhedron as the convex hull of generators plus the positive orthant. The lower compact faces have dimension at most $d=\ell(I)-1$. For a lattice point $x$, perturb it slightly upward by a fixed generic vector. Minimize the nonnegative diagonal shift needed to dominate a point $u$ of the hull, then select a unique minimal $u$ among feasible points. Inside the ideal the shift is zero. Outside it is positive.

At most $d$ coordinate bounds should be tight in the first case, and $d+1$ in the second, by genericity. The optimum should persist upon changing slack bounds as long as they remain slack, by interpolation with any putative improvement. Thus the fibers should yield Stanley spaces with the desired free variables. Need finite disjoint coverage, uniform perturbation without changing any lattice membership, and a precise analytic spread bridge.

## Ruled out

* Argument. The comparison counterexample in [#582](https://github.com/tomato414941/truth-mines/pull/582) supplies no upper bound for analytic spread. A depth deficit alone does not contradict either target.

## Next

Prove the two bounds simultaneously through the convex optimization partition, with standard Newton polyhedron identifications made explicit. Check whether positive supporting functionals can be derived directly for every chosen optimum, or certify the spread lower bound by growth of minimal generators of powers.

## Branch / PR

Branch `analytic-spread-stanley`. No submission yet.
