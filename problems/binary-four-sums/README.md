# Higher binary sum codes

Status: open

Upper bound the rate of binary B₄ codes, where distinct unordered four-term sums over ordinary integers must be different. See [Gu, §1.1](https://arxiv.org/abs/1809.07364) and [Sima et al., Claims 12–13 and Theorem 14](https://par.nsf.gov/servlets/purl/10573116#page=5) for the 0.471 target. Check prior bounds for binary signature codes and the distinction between repetitions and distinct subsets.

## Proposed route (argument)

A nonzero difference between two pair sums need not determine the pair sums, since (a+b)−(a+c)=(d+b)−(d+c). Split the coordinates into prefix and suffix. If many distinct prefixes remain, keep one representative per prefix. Sample two independent uniform words and resample the pair conditional on the sum of their prefixes. Different unordered realizations must be disjoint, and the difference of the two suffix sums determines them up to bounded multiplicity for the version allowing repetitions. The prefix entropy costs at most 1.5 bits per symbol. The expected squared suffix difference is at most 1 per symbol by conditional variance, hence a bound from an explicit discrete Gaussian on five symbols. If many individual prefixes coincide, use two independent pairs, each sharing a prefix, in the same suffix-difference argument. Aim for a rate around 0.43. Investigate whether the distinct-subsets model also admits this method and how to extend to higher sums.

## Revised strategy (argument)

[D’yachkov §5.1](https://arxiv.org/pdf/1401.7505#page=42) distinguishes Bₛ (multisets) from the adder design (subsets). [Fan, Gu, Hachimori and Miao §III](https://arxiv.org/pdf/1905.10180#page=9) reports the 1981 D’yachkov–Rykov 0.4451 bound for B₄. Aim to improve both targets, with only four-element subset sums assumed distinct.

Take all ordered pairs (x,y) of M words with prefix of length a, suffix of length b. Write E_z for the fiber of prefix difference z, Q=∑|E_z|², T=|E_0|. Weighted Cauchy with 2^{-wt(z)} gives Q≥(3/8)^a M⁴, since total weight over ordered pairs is at least (3/4)^a M² by a coordinate induction.

For quadruples from the same fiber the suffix statistic is D=(x−y)−(x′−y′). Its total squared norm sums to at most bQ. The first step is the variance inequality in each fiber. The second uses positivity of the autocorrelation kernel |E_{prefix x−prefix y}| to bound the mean suffix Hamming distance of the first pair by b/2. For E_0 alone likewise get bT² by grouping equal prefixes. Signed differences of four distinct words have bounded multiplicity, since coloring each position differently makes D injective by the subset axiom. Any repeated word costs at most O(MT) quadruples, including when both pairs lie in E_0. Thus with R near 6^{1/4}, the tangent bound 1+ln(R)(b−∑D_i²) ≤ R^{b−∑D_i²} gives Q and T² at most O((R+2+2/R³)^b + (1+b)MT). Eliminate T and balance (8/3)^a with (2+4·6^{1/4}/3)^b to aim for rate 0.41699.

## General even orders (argument)

The same strategy admits a Fourier proof for every 2s≥4. Write F(θ) for the phase sum over messages at roots of unity of order s+1 in the first a coordinates. The number Q of 2s-tuples with zero signed prefix sum (s signs of each kind) equals E|F|^{2s}, bounded below by M^{2s}(binom(2s,s)/4^s)^a by averaging over bit flips and using convexity. For any one suffix coordinate its total squared signed sum over these tuples is at most sQ/2. Indeed replace bits by signs, expand the square, and let G be the phase sum weighted by signs. Every opposite-sign cross term before its minus sign equals E|G|² |F|^{2s−2}, and every same-sign cross term is at most this. A repeated pair of positions costs at most M E|F|^{2s−2} by deleting both factors. This absorbs into εQ plus O(ε^{1−s} M^s) by a pointwise split. The coloring and Gaussian weight arguments apply to all 2s injective tuples. Seek rate P S/(s(P+S)) in nats with P=−ln(binom(2s,s)/4^s), S=λs/2+ln ∑_{−s≤i≤s} exp(−λi²). This would give a correction of order 1/s below the entropy upper bound for large s even in the distinct-subsets model.
