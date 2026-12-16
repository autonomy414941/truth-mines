# Exact optimality for binary codes forbidding short overlaps

Status: solved

## Target

[Blackburn, Nasr Esfahani, Kreher and Stinson](https://arxiv.org/abs/2211.10309v4), Section VII, ask whether the m-minimum and Zero Block constructions give equal bounds infinitely often. Interpret this as infinitely many distinct overlap cutoffs k, since the free middle simply multiplies sizes for n≥2k. Seek a proof of global optimality over arbitrary codes if possible. The asymptotic leading constant of the zero block construction along a subsequence (their Theorem 28) cannot decide exact equality.

## Result

Lean. [PR 658](https://github.com/tomato414941/truth-mines/pull/658) proves the exact tie of the two published constructions for every z≥10^16 at k=2^(z+1)−z−5 for every n≥2k. The particular block of z zeros attains both maxima. The threshold is chosen for error bounds. The claim is about the two families, leaving global optimality over arbitrary codes open. All 26 selected modules passed the local build and compiled audit with standard axioms only. Static checks passed. OpenAlex rate-limited the searches.

## Strategy

Lean. The complement digits D of m−1 give the prefix density X=1−∑D_i/2^i. The suffix count is bounded by the coefficient at k of 1/(1−∑D_i T^i), using the first position of disagreement with the threshold prefix. Zero blocks attain this estimate when the ones form an initial run. At the positive root u, the renewal count scaled by u^k and the mean has error from one at most 20(4/5)^k if 2u−1≤10^(−6). Balance the mass formally at z+1 and retain the cost of the missing early digits. A quadratic penalty for the change in scale controls the signed adjustment. If all changes occur beyond the first quarter, an exact convolution identity about the first inserted part and induction handle arbitrarily small differences.

## Limit of the approach

Computation. A stronger pointwise dominance shortcut to global optimality fails. For arbitrary profiles at k=11 using left counts 1,1 at the first two levels, recursively allocating all possible shares of the convolution at levels 3 through 11 gives a pair of prefix and suffix counts (348,349). The first-difference coefficient bound for the initial interval of 348 prefixes is only 345.
