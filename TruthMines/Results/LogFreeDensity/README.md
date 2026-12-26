# Log-free hybrid zero density

[Statement](Statement.lean) and [solution](Solution.lean) for `TruthMines.Results.LogFreeDensity.logFreeDensity`. The bound is $O(T^{(d+\varepsilon)(1-\sigma)})$ under the [hybrid hypotheses](../HybridDensity/Statement.lean) and a logarithmically weighted second moment of the coefficients and inverse coefficients on prime powers.

For each specified primitive character $\chi$ at its conductor $q_\chi$, count all zeros of the completed function with multiplicities in $\sigma\le\Re\rho\le1$ and $q_\chi(1+|\Im\rho|)\le T$, summed over the family. The constant may depend on the fixed family, $\sigma_0>3/4$ and $\varepsilon>0$. The estimates hold uniformly for $\sigma_0\le\sigma\le1$ and $T\ge2$. No character or zero in this range is discarded.

For the full rational twist family the power beats the elementary $O(T^2\log T)$ count for fixed $\sigma>\max(3/4,1-2/d)$ with sufficiently small loss. For one function the comparison with $O(T\log T)$ needs $\sigma>\max(3/4,1-1/d)$. This covers the whole stated hybrid range through degree eight, and the individual range through degree four. The degree-one Dirichlet case is already zero-free here by the finite-order theorem.

The correlation argument uses GRH for Dirichlet characters, proved via `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main` and `Analytic.PrimeProgressions.ZeroFree` in the same hierarchy. In particular `poleFreeLFunction_ne_zero` applies to the character quotients. The target family has no zero-location hypothesis.

The [paper](../../../papers/log-free-density/main.tex) explains the matching of the Fourier frequencies with the multiplicative weight in the Gram estimate. It also gives the Rankin–Selberg argument verifying the extra moment for the classical cuspidal examples. The Lean proof establishes the analytic estimate, using [HybridDensity](../HybridDensity/README.md) away from one.

At $\sigma=1-H/\log T$ for bounded $H$ the total count stays bounded independently of $T$. The estimate allows isolated zeros. There is no implication of a zero-free region or central nonvanishing.
