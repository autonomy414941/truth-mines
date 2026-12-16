# Higher binary sum codes

Status: open

Upper bound the rate of binary B₄ codes, where distinct unordered four-term sums over ordinary integers must be different. See [Gu, §1.1](https://arxiv.org/abs/1809.07364) and [Sima et al., Claims 12–13 and Theorem 14](https://par.nsf.gov/servlets/purl/10573116#page=5) for the 0.471 target. Check prior bounds for binary signature codes and the distinction between repetitions and distinct subsets.

## Proposed route (argument)

A nonzero difference between two pair sums need not determine the pair sums, since (a+b)−(a+c)=(d+b)−(d+c). Split the coordinates into prefix and suffix. If many distinct prefixes remain, keep one representative per prefix. Sample two independent uniform words and resample the pair conditional on the sum of their prefixes. Different unordered realizations must be disjoint, and the difference of the two suffix sums determines them up to bounded multiplicity for the version allowing repetitions. The prefix entropy costs at most 1.5 bits per symbol. The expected squared suffix difference is at most 1 per symbol by conditional variance, hence a bound from an explicit discrete Gaussian on five symbols. If many individual prefixes coincide, use two independent pairs, each sharing a prefix, in the same suffix-difference argument. Aim for a rate around 0.43. Investigate whether the distinct-subsets model also admits this method and how to extend to higher sums.
