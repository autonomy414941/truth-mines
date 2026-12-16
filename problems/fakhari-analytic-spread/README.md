# Stanley depth and analytic spread

Status: solved

## Target

Resolve [Seyed Fakhari's Conjecture 2.6](https://arxiv.org/abs/1205.6971) for integrally closed monomial ideals in $n$ variables. Are the Stanley depths of $I$ and $S/I$ at least $n-\ell(I)+1$ and $n-\ell(I)$ respectively, where $\ell$ is analytic spread?

## Central gap

Write the Newton polyhedron as the convex hull of generators plus the positive orthant. The lower compact faces have dimension at most $d=\ell(I)-1$. For a lattice point $x$, perturb it slightly upward by a fixed generic vector. Minimize the nonnegative diagonal shift needed to dominate a point $u$ of the hull, then minimize squared length among feasible hull points. Inside the ideal the shift is zero. Outside it is positive.

## Resolution

The compact face description of analytic spread is [Bivià-Ausina's formula, stated as Theorem 2.8 here](https://arxiv.org/pdf/2503.00671#page=3). The other external algebraic inputs are [Swanson–Huneke, Proposition 1.4.6](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf#page=25) for integral closure and the monomial bases in the fine multigrading.

Lean constructs the finite Stanley decompositions for all exponents inside and outside the Newton polyhedron of any nonempty finite lattice generating set. The optimum is coordinatewise minimal. All points from which the segment to the optimum can be extended past it in the polyhedron form a face. Its points are themselves minimal and thus lie in the generator hull. The face is the hull of the generators it contains, hence compact.

For each projected lattice polytope, an excess of tight coordinates would put the perturbation in a translate of a proper linear subspace. The quotient allows one extra diagonal direction. Baire avoids all exceptional translates simultaneously. Clamping at the largest generator coordinate reduces preservation of membership to finitely many lattice points.

Keep tight bounds fixed and allow arbitrary changes of slack coordinates that keep them slack. Any improvement after these changes would improve the original optimum on a short initial segment, using strict convexity in the case of ties. Thus the fibers give Stanley spaces on the slack variables. Bases are uniformly bounded. This proves both inequalities.

## Ruled out

* Argument. The comparison counterexample in [#582](https://github.com/tomato414941/truth-mines/pull/582) supplies no upper bound for analytic spread. A depth deficit alone does not contradict either target.
* Lean. No integrally closed counterexample exists in the Newton polyhedron model. The same proof handles the ideal and its quotient.

## Next

Both bounds are proved. The high-power question for ordinary powers of a non-normal ideal requires different analysis because the lattice points of the Newton polyhedron need not all be present.

## Branch / PR

[Ready PR #587](https://github.com/tomato414941/truth-mines/pull/587), branch `analytic-spread-stanley`. All 11 modules passed the scoped build, compiled proof audit and static submission checks. The main theorem is `TruthMines.AnalyticSpread.fakhari`.
