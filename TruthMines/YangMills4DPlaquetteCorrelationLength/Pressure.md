# Uniform weak-coupling pressure of periodic four-dimensional Wilson theory

The entry point is
[`periodic_wilson_weakCoupling_pressure`](PeriodicWilsonPressureTheorem.lean).
For each fixed $N\geq 2$, let $D=N^2-1$, $n=\lfloor\beta^{1/24}\rfloor$,
and $Z_{N,L,\beta}$ be the repository's periodic Wilson partition function
with normalized link Haar probability and action
$\beta\sum_p(1-\operatorname{Re}\operatorname{Tr}(U_p)/N)$.
There are constants $\beta_0>e$, $C>0$, and $c_N>0$ independent of the side
lengths. For every $\beta\geq\beta_0$ and $L_i\geq 2n$ for all four axes,
$$
\left|\frac{\log Z_{N,L,\beta}}{|\Lambda_L|}
 +\frac{3D}{2}\log\beta
 -\left(3\log c_N+\frac{3D}{2}\log(2\pi N)-D I_4\right)\right|
 \leq C\frac{\log\beta}{n},
\quad
I_4=\int_{[0,1]^4}\log\!\left(4\sum_{i=1}^4\sin^2(\pi x_i/2)\right)\,dx .
$$
Here $c_N$ is identified by the limit of the ratio of normalized Haar
volume of the exponential image of a shrinking Euclidean ball to the
Lebesgue volume of the ball, in the existing orthonormal exponential
coordinates. There is no temporal parity condition. The estimate concerns
the whole partition function, not the probability of an ungauged
all-links-near-identity event. It does not assert a continuum limit,
correlation asymptotics, or a mass gap.

## Proof structure

- **Native axial determinant.** The open-box signed incidence maps are
  expressed as tensor products of one-dimensional forward differences.
  Their cosine and sine bases separate the physical scalar and one-form
  Hodge matrices, and the gradient and curl mixed orientation blocks
  cancel exactly. The rooted tree incidence has determinant one; removing
  the scalar constant mode leaves the exact vertex-count correction.
  [BoxAxialDispersion.lean](BoxAxialDispersion.lean) gives the determinant
  and its logarithm directly for the existing non-tree link coordinates.
- **Normalized dispersion estimate.**
  [BoxMaxwellPressureEstimate.lean](BoxMaxwellPressureEstimate.lean)
  bounds the per-site log axial Maxwell determinant by $2I_4$ with
  error at most $64(1+\log n)/n$ for $n\le m_i\le 2n$.
  The logarithmic singularity is clipped at $n^{-2}$. The error on the
  continuum cube is controlled by a one-dimensional logarithmic strip;
  every nonzero discrete sample is unchanged. The lower and upper corner
  sums differ only by frequency faces after matching interior corners.
- **Exact Haar-Gaussian factor.**
  [BoxGaussianNormalization.lean](BoxGaussianNormalization.lean) uses the
  existing axial orthonormal chart. If $K$ is the number of non-tree
  links and $Q$ is the actual Maxwell precision on them, the normalizer
  has logarithm
  $K\log c_N+(KD/2)\log(2\pi N/\beta)-(D/2)\log\det Q$.
  [SUNHaarDensityAtIdentity.lean](SUNHaarDensityAtIdentity.lean) identifies
  its $c_N$ from the existing local Haar chart.
- **From boxes to the whole periodic partition function.** The existing
  forest gauge and surface partition estimate compare the torus to the
  full product of open tile partitions. The other inequality discards
  only the nonnegative cross-tile action. The upper tile estimate bounds
  its whole partition, including the large-field complement, rather
  than replacing it by the integral on the small-field chart. The tile
  volumes sum to the torus volume, and each is at least $n^4$.
  [WilsonPressureAssembly.lean](WilsonPressureAssembly.lean) combines
  the uniform tile estimate with this surface-size error.

## Literature and scope

- [Chatterjee, *The leading term of the Yang–Mills free energy*, Theorem 2.1](https://arxiv.org/html/1602.01222v6)
  gives the weak-coupling leading free-energy term in open boxes for
  $U(N)$. The present statement uses normalized $SU(N)$ link Haar measure,
  the exact periodic Wilson action above, rectangular periodic tori,
  and a finite-volume error uniform in the specified regime.
- [Brennecke, *On the Leading Order Term of the Lattice Yang–Mills Free Energy*, Theorem 2](https://link.springer.com/article/10.1007/s10955-026-03649-4)
  evaluates the bulk axial Maxwell constant. In dimension four the
  normalized Fourier integral is $-I_4$ in the convention used there;
  the half-cube form here follows by evenness and a change of variables.
- The repository's existing
  [finite-torus covariance and correlation-length proof](README.md)
  supplies the chart, linearization and tiling inputs, but has a different
  target. The [public continuum construction](https://github.com/yang-mills-group/OpenAI-YM-20261028)
  studies normalized Wilson correlations and their continuum
  reconstruction, not this constant-term assertion for the
  unnormalized finite-volume partition function. No first-proof or
  first-formalization claim is made.
