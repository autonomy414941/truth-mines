# Uniform weak-coupling pressure of the periodic Wilson law

[`periodic_wilson_weakCoupling_pressure`](PeriodicWilsonPressureTheorem.lean)
uses the four-dimensional periodic $SU(N)$ partition function $Z$,
normalized Haar measure, and action
$\beta\sum_p(1-\operatorname{Re}\operatorname{Tr}(U_p)/N)$.
For every $N\ge2$ and fixed $0<p<1/18$, write $D=N^2-1$.
For all sufficiently large $\beta$, every integer $4\le n\le\beta^p$,
and all side lengths $L_i\ge2n$, uniformly in $n,L$,
$$
\left|\frac{\log Z}{|\Lambda|}+\frac{3D}{2}\log\beta
 - \left(3\log c_N+\frac{3D}{2}\log(2\pi N)-D I_4\right)\right|
 \le C_{N,p}\frac{\log\beta}{n},\quad
 I_4=\int_{[0,1]^4}\log\left(4\sum_i\sin^2(\pi x_i/2)\right)\,dx .
$$
Here $c_N$ is the shrinking-ball Haar density in the orthonormal
exponential chart; the existing `torusPressure` is used.

The $1/24$ cutoff is recovered by taking $n=\lfloor\beta^{1/24}\rfloor$.
The error also vanishes if $\min_i L_i/\log\beta\to\infty$.
No temporal parity restriction, continuum limit, or mass gap is claimed.

## Proof

[Axial determinants](BoxAxialDispersion.lean) use Core Hodge factorization
and a scalar zero-mode correction. [Clipped quadrature](BoxMaxwellPressureEstimate.lean)
controls the dispersion. [Assembly](WilsonPressureAssembly.lean) uses the
Haar chart, Gaussian normalization, forest gauge, and large-field bounds.
The controlling scale is $n^{18}(\log\beta)^3/\beta=o(1)$.

## Comparison

- [Chatterjee, Theorem 2.1](https://arxiv.org/pdf/1602.01222#page=3):
  $U(N)$ open cubic boxes, with a boundary term. The trace normalization
  is $g_0^2=N/\beta$; this is not the periodic $SU(N)$ conclusion.
- [Brennecke, Theorem 2, Eq. (14)](https://link.springer.com/article/10.1007/s10955-026-03649-4):
  the axial Maxwell Gaussian bulk term is $-I_4$ in dimension four
  (fold each Fourier coordinate). It does not give the Wilson pressure.
- [Faria da Veiga–O’Carroll](https://doi.org/10.1016/S0034-4877(25)00035-7):
  free and periodic $U(N)$ and $SU(N)$ stability, not this identified
  constant with a vanishing error.
- [Eriksson, Theorems 1.4–1.5](https://airr.science/papers/ARR-2026-70PXF1E9VQ9S49KY/versions/v1/ARR-2026-70PXF1E9VQ9S49KY-v1.pdf):
  $SU(2)$ infinite-volume lower bounds, not both sides or all ranks.
- [Wang, §5](https://doi.org/10.5281/zenodo.25151061): overlapping
  $SU(2)$ vacuum and relative thermal pressure on even cylinders with
  spatial lengths at least $\lfloor\beta^{1/4}\rfloor$; no rank-two
  novelty is claimed.
