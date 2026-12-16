# Separable codes for the compositional multiple-access channel

Status: open

[D’yachkov, Polyanskii, Vorobyev and Shchukin §III.F](https://arxiv.org/pdf/1701.06085#page=5) challenge the entropy bound on the rate of h-separable q-ary codes for the B–MAC at fixed q and large h. Every h-subset of items has a different vector of histograms over q symbols. The entropy upper bound is H(Multinomial(h,uniform q))/h in nats. The paper’s general graph bound improves it for large q and fixed h, a different regime.

## Strategy (argument to check)

Take h=2s. Split the tests in a prefix and suffix. Use the Fourier moment on one-hot words as in [the binary development](https://github.com/tomato414941/truth-mines/pull/690). Translate the input letters independently on each prefix row to get a product lower bound with exponent P equal to minus the logarithm of the probability of equal histograms in two independent batches of s uniform symbols. For suffix rows work on the zero-sum sublattice of integer signed histograms. Center the one-hot coordinates at 1/q to bound the mean square per row by 2s(1−1/q) and take the Gaussian price S=2s(1−1/q)t + ln ∑ exp(−t‖d‖²) over the possible differences. Target upper rate PS/(s(P+S)) in nats.

For fixed q, t=q/(4s), the local CLT predicts P=(q−1)/2 ln(4πs/q)−(ln q)/2+o(1), S=P+(q−1)/2+o(1). This would improve the second term by (q−1)/(8s) nats per test. For s=q→∞, the weaker prefix estimate P≤q ln 4 and the Gaussian suffix give about 0.777 nats versus an entropy ceiling tending to 0.852 (computation). Check the comparisons and seek a rigorous uniform bound.

## General formula (Lean, individual modules)

The formula at all q,s≥2 and t≥0 has compiled in Lean. Encode each letter by its q incidence bits. Translation invariance of the histograms gives P by Jensen for the Fourier moment. A general weighted version of the signed square estimate gives the sharp variance bound by summing over centered incidence functions. The packing price vanishes off the zero-sum sublattice.

## Direct comparison for h=2q (argument in progress)

Aim for a fully checked gap uniformly at q≥10000. For P retain only profiles with multiplicities 0,1,2,3 in proportions roughly (6,9,4,1)/20. Counting their fibers by factorials predicts P≤1.28q. For S take t=ln(5/4), drop the sum constraint, and use the discrete Gaussian series to get S≤q ln 6. This should give a rate below 0.747 nats. For the entropy benchmark, bound the collision probability of the 2q-draw multinomial by a product generating function at 5. The scalar sum ∑5^j/(j!)² is below 17.1. Elementary log-factorial estimates predict normalized collision entropy, hence Shannon entropy, above 0.80 nats per test.

## Results (Lean)

[PR 705](https://github.com/tomato414941/truth-mines/pull/705) proves the stated formula and checks a stronger uniform gap than targeted. For every q≥10000, at order 2q, the multinomial entropy bound exceeds 0.80 nats per test while the asymptotic code rate is at most 0.74. P≤1.272q uses the profiles above. S≤1.767q uses t=ln(9/7) and a geometric tail on the discrete Gaussian. The benchmark comparison uses the generating sum at 5 as planned. All 48 changed and downstream modules passed scoped build and compiled checks, and static checks passed.

Computation. At q=3, h=4,10,40 with t=q/(2h), the upper rates in nats are roughly 0.508442, 0.294146 and 0.108236 versus entropy 0.620281, 0.346675 and 0.121858. Computed by conditioning the collision count on the last letter multiplicity, and by summing Gaussian prices with a running total for the zero-sum constraint. The fixed-q local CLT calculation and the small examples are explanatory, outside the formal proof. The leading factor-of-two asymptotic gap for large h at fixed q remains open.
