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

## Next

Look for obstructions combining positive tests at infinity on different coordinate sets. For a positive proof try gluing decompositions on the distinct semigroup faces, taking care that genuine Stanley spaces extend to infinity.

## Branch / PR

No submission yet.
