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
coordinates. It is characterized by this limit, not evaluated in a
closed form by the Lean theorem. The left-hand pressure is the existing
`torusPressure` from
[WilsonPeriodicTransferSpectrum.lean](../Core/MeasureTheory/GaugeTheory/WilsonPeriodicTransferSpectrum.lean).
There is no temporal parity condition. The lower bound $L_i\geq 2n$
is needed to construct the mesoscopic tiling; a fixed torus is outside
the result. The exponent $1/24$ is inherited from the existing tile
regime and is not claimed to be optimal. The estimate concerns
the whole partition function, not the probability of an ungauged
all-links-near-identity event. It does not assert a continuum limit,
correlation asymptotics, or a mass gap.

## Proof and dependencies

1. Core [signed path modes](../Core/LinearAlgebra/DiscreteHodge/PathIncidenceModes.lean),
   [dependent products](../Core/LinearAlgebra/DiscreteHodge/RectangularModeTensor.lean), and
   [volume-one Hodge factorization](../Core/LinearAlgebra/DiscreteHodge/AxialHodgeDeterminant.lean)
   are instantiated by the actual open lattice incidence. The cosine/sine modes
   cancel the mixed orientation entries; the scalar zero mode contributes a
   vertex-count correction. See [the exact determinant](BoxAxialDispersion.lean).
2. [Clipped log quadrature](BoxDispersionIntegral.lean) leaves nonzero samples
   unchanged and controls the continuum singularity by a one-dimensional strip.
   [The determinant estimate](BoxMaxwellPressureEstimate.lean) bounds the
   per-site log determinant by $2I_4$ with error $64(1+\log n)/n$ on rectangles
   with sides in $[n,2n]$. For cubes, `tendsto_openBox_axialMaxwell_bulk4D`
   gives the limit $-I_4$ of the negative half log determinant per vertex.
3. [The Haar limit](SUNHaarDensityAtIdentity.lean) and
   [the Gaussian integral](BoxGaussianNormalization.lean) fix the exact
   normalizer in the existing axial chart.
4. [Pressure assembly](WilsonPressureAssembly.lean) combines the whole-tile
   integrals, including the large-field complement, with the existing forest
   gauge and surface comparison. The other bound discards only the nonnegative
   cross-tile action.

The Core modules use dependent rectangular products and signed incidence.
The checked axial Maxwell limit is a classical four-dimensional ingredient;
the full periodic two-sided pressure estimate is a separate result for the
existing Wilson law, not a restatement of the classical Maxwell limit.

## Literature and scope

- [Chatterjee, *The leading term of the Yang–Mills free energy*, Theorem 2.1](https://arxiv.org/pdf/1602.01222#page=3)
  gives the weak-coupling leading free-energy term in open boxes for
  $U(N)$. The present statement uses normalized $SU(N)$ link Haar measure,
  the exact periodic Wilson action above, rectangular periodic tori,
  and a finite-volume error uniform in the specified regime. The trace-action
  convention agrees after `g₀² = N / β`.
- [Brennecke, *On the Leading Order Term of the Lattice Yang–Mills Free Energy*, Theorem 2](https://link.springer.com/article/10.1007/s10955-026-03649-4)
  evaluates the bulk axial Maxwell constant in Eq. (14), not the
  periodic $SU(N)$ pressure. In dimension four its Fourier integral is
  $-I_4$: in each coordinate reflect the second half of the interval,
  then set $x_i=2u_i$ on the first half. Reversing the enumeration of the
  four axes sends the open-box tree used here to the one in Eq. (3);
  the change in orientation signs leaves the real Maxwell quadratic
  form unchanged.
- [Faria da Veiga and O’Carroll, published version](https://doi.org/10.1016/S0034-4877(25)00035-7)
  give uniform thermodynamic and ultraviolet stability for scaled
  Wilson partition functions with free and periodic boundary conditions
  and groups $U(N)$ and $SU(N)$. Their bounds do not identify this common
  weak-coupling constant with a vanishing finite-volume error.
- [Eriksson, Theorem 1.5, v1](https://airr.science/papers/ARR-2026-70PXF1E9VQ9S49KY/versions/v1/ARR-2026-70PXF1E9VQ9S49KY-v1.pdf)
  gives an infinite-volume SU(2) weak-coupling lower bound; Theorem 1.4
  gives a different all-coupling lower bound. As a normalization check,
  substituting the inverse radius-√2 sphere volume
  $c_2=1/(4\sqrt 2\,\pi^2)$ gives the same one-loop constant
  $\tfrac14\log(2/\pi)-I_4/2$ per plaquette, after removing the bare
  $\beta$ shift of the trace-only action. This substitution is a
  paper check, not a separate Lean claim.
- [Wang, §5](https://doi.org/10.5281/zenodo.25151061) discusses the SU(2)
  vacuum pressure and vacuum-subtracted thermal pressure on even cylinders
  with spatial lengths at least $\lfloor\beta^{1/4}\rfloor$. This overlaps the rank-two
  pressure analysis, not the full rank, parity and volume regime here.
- The repository's existing
  [finite-torus covariance and correlation-length proof](README.md)
  supplies the chart, linearization and tiling inputs, but has a different
  target. The [public continuum construction](https://github.com/yang-mills-group/OpenAI-YM-20261028)
  studies normalized Wilson correlations and their continuum
  reconstruction, not this constant-term assertion for the
  unnormalized finite-volume partition function. No first-proof or
  first-formalization claim is made.
