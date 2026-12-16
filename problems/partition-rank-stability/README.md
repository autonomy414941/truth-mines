# Partition and Schmidt rank over imperfect fields

Status: solved

## Result and provenance

Lean. [PR #662](https://github.com/tomato414941/truth-mines/pull/662) answers [Adiprasito–Kazhdan–Ziegler Conjecture 1.7](https://arxiv.org/pdf/2102.03659#page=2) and the [Chen–Ye formulation](https://arxiv.org/pdf/2605.04859#page=3) negatively in every order d ≥ 3 and every prime characteristic p. For each infinite field of that characteristic, linear comparison to rank over the algebraic closure, allowing a constant depending on K and d, holds iff K is generated over its p-th powers by a finite list. One counterexample field per prime suffices for all orders and proposed constants, namely rational functions in countably many variables. The Lean entry points in `TruthMines.PartitionStability` are `classification`, `counterexample`, `schmidt_classification` and `akz`. All 25 modules built and 78 compiled declarations passed the audit.

Lean. Write n=d−1. For a generating list of length r the partition factor is 2^n n^(r+1). For fields without such a list, for any m the side N=p^(3m) construction has partition rank at least N over K and at most 3N(27/32)^m over the closure. The proofs use all cuts, with the factor away from a distinguished output indexed by a nonempty mask. They check Schmidt ≤ partition ≤ 2^d Schmidt for the associated multilinear polynomial, allowing arbitrary lower-degree polynomial products. Formal statements have equal-sized input coordinate sets and an independent output set. Extension to arbitrary rectangular arrays by zero padding is an argument in the README.

## Methods

Lean. For descent combine Lagrange weights up a bounded tower of simple extensions. Each partition cut gives an equation linear in its last slot. Expand in extension coordinates, solve all rows by polynomial elimination with at most one pivot per row and select a copy with few pivots. A translated tensor times the product of the scales lies in the ideal of pivot errors. Raise the multiplier to the p-th power and normalize its value. Mixed derivatives then give the desired partition terms with no factorial denominators.

Lean. For failure pair products in a purely inseparable field with a linear functional. Fewer than N cuts allow nonzero inputs in every slot by the same ordered elimination. Their product in a field has an inverse, contradicting zero contraction. Over the closure the high-degree subspace in the shifted nilpotent algebra has zero triple products. Telescoping three factors suffices regardless of the order.

Computation. Convolution and inclusion-exclusion independently agreed on the digit count and verified its tail bound for m from 0 to 14 and p in {2,3,5,7,11,23,101}. The general bound is in Lean.

## Closest prior results

[Baily–Lampert Theorem 2.3](https://arxiv.org/pdf/2410.00248v3#page=4) is effective in finite absolute transcendence degree. [Chen–Ye Theorem 4.9](https://arxiv.org/pdf/2605.04859#page=12) and [Corollary 7.4](https://arxiv.org/pdf/2611.30721v2#page=16) cover perfect fields. [Bik et al. Theorem 1.14](https://arxiv.org/pdf/2502.10007v2#page=5) gives a polynomial bound in terms of border partition rank. Earlier repository results addressed three-legged slice rank and cubic strength. The new comparison includes imperfect fields of finite imperfection degree and infinite transcendence degree and resolves every higher order.
