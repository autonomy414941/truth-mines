# Convergence of Stanley depth for arbitrary ordinary powers

Status: solved

## Target

Resolve Herzog's convergence problem for ordinary powers of a nonzero proper monomial ideal. [Seyed Fakhari, Conjecture 2.7](https://arxiv.org/pdf/1906.00262#page=4) asks about $I^k$. The quotient sequence $S/I^k$ is discussed at the start of [Section 4.1](https://arxiv.org/pdf/1906.00262#page=12).

## Central gap

For normal ideals the lattice points of the Newton dilates give all exponents of all powers and [#594](https://github.com/tomato414941/truth-mines/pull/594) controls the limits. For a general ideal the missing exponents can force global conflicts even though bounded local patterns stabilize.

## Resolution for the quotient

A nine-variable ideal has two extra coordinate planes of standard monomials at selected even boundary slices and at most one at odd slices. The background has three free variables whose punctured orthant has Stanley depth two. Two planes compete for the origin, forcing a space of dimension at most one. A mixed generator ensures interior points have no parity defect. The quotient Stanley depth is at least two exactly at the odd positive powers.

## Resolution for the ideals

Use two independent copies of a marker ideal $J$ whose quotient has Stanley depth at least three above its own value $r$, provided by [#582](https://github.com/tomato414941/truth-mines/pull/582). Write $N$ for the number of variables of $J$. At odd powers the two parity failures can be treated on disjoint rows with three free scalar directions each, giving depth at least $N+r+3$.

At large even powers look at the two slices requiring opposite markers. Each slice must have a space with at most $r$ variables free on the active marker, covering a squarefree exponent there. Since the spaces extend indefinitely, meeting the odd threshold forces one side to free both anchors. Otherwise the two spaces intersect while their common minimum fails a scalar quota. The side and its squarefree marker exponent determine the anchor pair. Consequently reaching the threshold requires $k\le 2\cdot2^N$ at even indices.

## Ruled out

* Argument. The normal case alone does not control the general limit. In $I=(u^2,v^2,uvJ)$ a slice of each power recovers $J$ as in [#590](https://github.com/tomato414941/truth-mines/pull/590), whereas the integral closure loses that information.
* Argument. Occurrence of a fixed finite pattern of membership tests at translates of a common exponent stabilizes. Positive tests give a finite union of modules over the Rees semigroup. Negative tests persist on passing to divisors. See the accompanying log.
* Computation. Direct multiplication confirmed the two power formulas for 14,965,184 and 20,785,792 bounded count tuples respectively. The second test used independent binary marker exponents.
* Lean. The threshold equivalences rule out convergence of both sequences. These are separate examples.

## Next

Both formulations have negative answers. The proof gives no smallest variable count or exact values of the large ideal depths.

## Branch / PR

* Quotient version in [merged PR #599](https://github.com/tomato414941/truth-mines/pull/599), branch `ordinary-stanley-oscillation`. Ten Lean targets.
* Ideal version in [Ready PR #602](https://github.com/tomato414941/truth-mines/pull/602), branch `ideal-stanley-oscillation`. Twenty Lean targets.

All scoped builds, compiled proof audits and static checks passed. The proofs use the fine multigraded monomial basis dictionary, checking actual exponent sums and free orthant partitions at all positive powers.
