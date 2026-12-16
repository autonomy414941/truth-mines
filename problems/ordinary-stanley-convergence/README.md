# Convergence of Stanley depth for arbitrary ordinary powers

Status: open

## Target

Resolve Herzog's convergence problem for ordinary powers of a nonzero proper monomial ideal. [Seyed Fakhari, Conjecture 2.7](https://arxiv.org/pdf/1906.00262#page=4) asks about $I^k$. The quotient sequence $S/I^k$ is also discussed in Section 4.1.

## Central gap

For normal ideals the lattice points of the Newton dilates give all exponents of all powers and [#594](https://github.com/tomato414941/truth-mines/pull/594) controls the limits. For a general ideal the missing exponents can encode an entire independent ideal. Their local behavior is governed by finitely many affine semigroup strata, but Stanley spaces can travel from one stratum to another.

## Ruled out

* Argument. The normal case alone does not control the general limit. In $I=(u^2,v^2,uvJ)$ a slice of each power recovers $J$ as in [#590](https://github.com/tomato414941/truth-mines/pull/590), whereas the integral closure loses that information.

## Next

Analyze restrictions at translated faces of the semigroup. Test whether local partitions can be glued into global partitions at all large scales. Check for genuine periodic obstructions from codimension-one strata.

## Branch / PR

No submission yet.
