# Hybrid zero density by reflection

[Statement](Statement.lean) and [solution](Solution.lean) for `TruthMines.Results.HybridDensity.hybridDensity`. The bound is $O(T^{d(1-\sigma)+\varepsilon})$ under a second coefficient moment, bounded local degree and the analytic assumptions in `Family.Admissible`.

For each specified primitive character $\chi$ at its conductor $q_\chi$, count all zeros of the completed function with multiplicities in $\sigma\le\Re\rho\le1$ and $q_\chi(1+|\Im\rho|)\le T$, summed over the family. The constant may depend on the fixed family, $\sigma_0>3/4$ and $\varepsilon>0$. The estimates hold uniformly for $\sigma_0\le\sigma\le1$ and $T\ge2$. No character or zero in this range is discarded.

For the full rational twist family the power beats the elementary $O(T^2\log T)$ count for fixed $\sigma>\max(3/4,1-2/d)$ with sufficiently small loss. For one function the comparison with $O(T\log T)$ needs $\sigma>\max(3/4,1-1/d)$. This covers the whole stated hybrid range through degree eight, and the individual range through degree four. The degree-one Dirichlet case is already zero-free here by the finite-order theorem.

The correlation argument uses GRH for Dirichlet characters, proved via `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main` and `Analytic.PrimeProgressions.ZeroFree` in the same hierarchy. In particular `poleFreeLFunction_ne_zero` applies to the character quotients. The target family has no zero-location hypothesis.

The [paper](../../../papers/hybrid-density/main.tex) discusses comparison with Pintz, Gu–Iskander, Cossaboom, de Faveri and Pascadi–Thorner. The main point is the simultaneous sum over twists. The reflected first moment absorbs the error without a critical-line moment assumption. The example at $\sigma=39/50$ for holomorphic twists has conductor exponent $11/25$ before losses. The classical verification for cuspidal representations over the rationals, including Maass forms and the partition at bad primes, is given on paper. The Lean result proves the analytic estimate.

See [LogFreeDensity](../LogFreeDensity/README.md) for the stronger bound at the right edge under an additional prime-power hypothesis.
