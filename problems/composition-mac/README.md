# Separable codes for the compositional multiple-access channel

Status: open

[D’yachkov, Polyanskii, Vorobyev and Shchukin §III.F](https://arxiv.org/pdf/1701.06085#page=5) challenge the entropy bound on the rate of h-separable q-ary codes for the B–MAC at fixed q and large h. Every h-subset of items has a different vector of histograms over q symbols. The entropy upper bound is H(Multinomial(h,uniform q))/h in nats. The paper’s general graph bound improves it for large q and fixed h, a different regime.

## Strategy (argument to check)

Take h=2s. Split the tests in a prefix and suffix. Use the Fourier moment on one-hot words as in [the binary development](https://github.com/tomato414941/truth-mines/pull/690). Translate the input letters independently on each prefix row to get a product lower bound with exponent P equal to minus the logarithm of the probability of equal histograms in two independent batches of s uniform symbols. For suffix rows work on the zero-sum sublattice of integer signed histograms. Center the one-hot coordinates at 1/q to bound the mean square per row by 2s(1−1/q) and take the Gaussian price S=2s(1−1/q)t + ln ∑ exp(−t‖d‖²) over the possible differences. Target upper rate PS/(s(P+S)) in nats.

For fixed q, t=q/(4s), the local CLT predicts P=(q−1)/2 ln(4πs/q)−(ln q)/2+o(1), S=P+(q−1)/2+o(1). This would improve the second term by (q−1)/(8s) nats per test. For s=q→∞, the weaker prefix estimate P≤q ln 4 and the Gaussian suffix give about 0.777 nats versus an entropy ceiling tending to 0.852 (computation). Check the comparisons and seek a rigorous uniform bound.
