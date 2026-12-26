# Exponential tails for clusters of zeros of twists

[Statement](Statement.lean) · [Proof](Solution.lean) ·
[Central-order check](Witness.lean) ·
[Manuscript](../../../papers/twist-clusters/main.tex)

For a fixed degree-$d$ family of primitive Dirichlet twists, let
$N_\chi(\sigma,t,h)$ count completed zeros with multiplicity in
$\sigma\le\Re\rho\le1$, $|\Im\rho-t|\le h$. Write $L=\log Q$.

The theorem `TruthMines.Results.TwistClusters.exponentialTail` fixes
$d\ge2$, $\tau\ge0$ and $0<\kappa<2-d(1+\tau)/2$.
There exist constants $c,C>0$ such that, for all sufficiently large $Q$,

$$
\#\{\chi:q_\chi\le Q,\ N_\chi(\sigma,t,\min(1,ck/L))\ge k\}
\le C Q^2 \exp(-2\kappa(\sigma-1/2)L-ck)
$$

uniformly in $|t|\le Q^\tau$, $1/2\le\sigma\le1$ and integral $k\ge1$.
In particular the coefficient $2\kappa$ can approach $2-2\tau$ in
degree two and $1-3\tau$ in degree three. The family sum of
$\exp(c\,\operatorname{ord}_{1/2}\Lambda_\chi/2)-1$ is $O(Q^2)$,
as checked separately in `Witness.centralOrders`.

The hypotheses are `Family.Admissible` and `PrimeBound` from
[HybridDensity](../HybridDensity/Statement.lean). They include a second
moment on prime powers for the coefficients and their Dirichlet inverse.
No zero-location hypothesis is used. The standard cuspidal applications,
including the finite decomposition at ramified primes, are on paper.
The result permits individual exceptional zeros.

## Proof map

* [Mean](Mean.lean) applies the primitive large sieve to frequencies
  of a smooth cutoff on the logarithmic scale. Only the reciprocal
  factor is shifted.
* [Translation](Translation.lean) uses the exponential type of that
  factor. [Average](Average.lean) and [Kernel](Kernel.lean) recover
  uniform integrability of the shifted contour by averaging the length
  in the Riesz formula.
* [Absorb](Absorb.lean) bounds the reflected term in the same Euclidean
  norm. [Control](Control.lean) interpolates to the critical line and
  to both sides of it.
* [Disk](Disk.lean) permits a different evaluation point for every twist.
  [Count](Count.lean) combines this with Jensen's formula and a geometric
  covering. [Goal](Goal.lean) fixes the window and tail constants.

## Comparisons

[Blomer et al., Theorems 1.13 and 8.5](https://arxiv.org/abs/1804.01450v2)
prove exponential decay of analytic ranks and a mollified estimate for
degree-two twists separately at each good prime modulus.
[Sun, Wang and Yu, Theorem 1.1](https://arxiv.org/abs/2505.23573)
give Selberg density for a holomorphic prime-modulus family.
This result averages over conductors up to $Q$, includes composite
conductors and non-self-dual degree three, and controls both the size
of a cluster and its horizontal distance from the critical line.
The manuscript compares spectral families, integrated critical-zero
proportions and the stronger estimates available for some fixed abscissae.
