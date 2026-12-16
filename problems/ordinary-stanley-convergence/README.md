# Convergence of Stanley depth for arbitrary ordinary powers

Status: open

## Target

Resolve Herzog's convergence problem for ordinary powers of a nonzero proper monomial ideal. [Seyed Fakhari, Conjecture 2.7](https://arxiv.org/pdf/1906.00262#page=4) asks about $I^k$. The quotient sequence $S/I^k$ is also discussed in Section 4.1.

## Central gap

For normal ideals the lattice points of the Newton dilates give all exponents of all powers and [#594](https://github.com/tomato414941/truth-mines/pull/594) controls the limits. For a general ideal the missing exponents can encode an entire independent ideal. Their local behavior is governed by finitely many affine semigroup strata, but Stanley spaces can travel from one stratum to another.

## Ruled out

* Argument. The normal case alone does not control the general limit. In $I=(u^2,v^2,uvJ)$ a slice of each power recovers $J$ as in [#590](https://github.com/tomato414941/truth-mines/pull/590), whereas the integral closure loses that information.

* Argument. The occurrence of a fixed finite pattern of membership tests at translates of a common exponent stabilizes. Positive tests give a finite union of modules over the Rees semigroup. Negative tests persist on passing to divisors. See the accompanying log.
* Argument. Parity in the support of an anchor slice alone is insufficient. In the first split of the four edges of a complete bipartite graph, a shift by one exposes the bad radical on odd as well as even powers.

## Quotient breakthrough

A nine-variable ideal has two extra coordinate planes of standard monomials at selected even boundary slices and at most one at odd slices. The background has three free variables whose punctured orthant has Stanley depth two. Two planes compete for the origin, forcing a space of dimension at most one. A mixed generator ensures interior points have no parity defect. The log gives the power formula and an independent computation for thirteen powers.

## Ideal sequence strategy

Use two independent copies of a marker ideal $J$ whose quotient has Stanley depth at least three above its own value $r$, provided by [#582](https://github.com/tomato414941/truth-mines/pull/582). Write $N$ for the number of variables of $J$. At odd powers the two parity failures can be treated on disjoint rows with three free scalar directions each, giving depth at least $N+r+3$. At large even powers look at the two slices requiring opposite markers. Each slice must have a space with at most $r$ variables free on the active marker. Except at finitely many anchor pairs the spaces can be chosen with at most one free anchor. Meeting the odd threshold then forces all remaining variables free on both sides, an intersection contradiction.

## Next

Formalize the ideal construction and the squarefree counting step.

## Branch / PR

The quotient version is proved in [Ready PR #599](https://github.com/tomato414941/truth-mines/pull/599), branch `ordinary-stanley-oscillation`. All ten scoped modules passed the build, compiled verification and static checks.
