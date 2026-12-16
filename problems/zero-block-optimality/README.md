# Exact optimality for binary codes forbidding short overlaps

Status: open

## Target

[Blackburn, Nasr Esfahani, Kreher and Stinson](https://arxiv.org/abs/2211.10309v4), Section VII, ask whether the m-minimum and Zero Block constructions give equal bounds infinitely often. Interpret this as infinitely many distinct overlap cutoffs k, since the free middle simply multiplies sizes for n≥2k. Seek a proof of global optimality over arbitrary codes if possible. The asymptotic leading constant of the zero block construction along a subsequence (their Theorem 28) cannot decide exact equality.

## Strategy

Argument pending verification. With X the density of allowed prefixes, let a_i be the bits of 1−X, terminating at k. For m-minimum codes the complemented suffixes are strictly smaller than the corresponding initial bit string at every length. A first difference argument bounds their count by the coefficient of degree k in 1/(1−∑ a_i T^i). The zero block construction corresponds to a_i=1 through z and 0 later. Try a sharp variational comparison near k=2^(z+1). For arbitrary codes the integer profile recurrence gives the same objective with unrestricted digits subject to feasibility. The difficulty is controlling profiles that change a small coefficient before z and compensate much later.

## Current approach

Lean. The finite word comparison for Construction 15 against Construction 14 and the correspondence of positional digits with X check. Argument. Aim at k=2^(z+1)−z−5 for the exact question, by controlling the stationary renewal coefficient at the positive root of each binary polynomial. Replace missing early digits by a fractional allowance at position z+1 and retain the cost of each omission. Bernoulli on two halves of the change in scale should keep a quadratic penalty. Very late first additions require a direct convolution bound because the difference can be exponentially small.

Computation. A stronger pointwise dominance shortcut to global optimality fails. For arbitrary profiles at k=11 using left counts 1,1 at the first two levels, recursively allocating all possible shares of the convolution at levels 3 through 11 gives a pair of prefix and suffix counts (348,349). The first-difference coefficient bound for the initial interval of 348 prefixes is only 345. Concentrate on the exact published comparison.
