# A fixed-spacing spectral condition from lattice reflections

[Alan Sokal, 1982](https://www.numdam.org/item/AIHPA_1982__37_4_317_0/),
pp. 374–375, question 2, asks for a lower bound on the lattice
two-point energy at prescribed momentum that approaches the Euclidean
length of that momentum. This package gives such a bound under the
coordinate and diagonal reflection hypotheses. It includes two spatial
dimensions, as in that question, and three, as in Wilson theory.

## Statement

Write the nonnegative transfer parameter as $r$ and the
spatial phases as $u_i$. Put $D(r)=(1-r)^2/r$ for $r>0$ and
$v_i=|1-u_i|^2$. For $r=e^{-E}$ and $u_i=e^{ik_i}$ these are
$4\sinh^2(E/2)$ and $4\sin^2(k_i/2)$.

In [Dimensions](Dimensions.lean), `spectral_condition_le_three`
starts from a complex function $G$ of time and $d\le 3$ spatial
coordinates on the integer lattice. Test the ordinary slice $f(n,a)=G(n,a)$
and each tilted slice with
$(t,x_i)=(n+a_i,n-a_i)$, $x_j=a_j$ for $j\ne i$.
For each slice the matrices

$$
   \big[f(n+n'+\epsilon,a'-a)\big]_{(n,a),(n',a')},\qquad
   n,n'\ge 0,\quad \epsilon=0,1
$$

must be positive semidefinite on every finite set and the time ray
$f(n,0)$ must be bounded. The shift for a tilted plane corresponds to
a site mirror at the adjacent integer value of $t+x_i$. The axial
shift is the bond reflection. Pointwise sign, spatial permutation
symmetry and a scaling limit are unnecessary. Sokal lists these three
reflection geometries in item (l) of his model hypotheses, citing
Fröhlich, Israel, Lieb and Simon (reference 55). The scalar theorem
assumes the matrix tests. This package verifies the reflection inputs
for the Wilson application below.

The conclusion constructs a finite positive measure representing
$G(n,a)$ by the moments $r^n\prod_i u_i^{a_i}$ for $n\ge 0$.
Every point of its closed support satisfies

$$
   r v_i\le (1-r)^2,\qquad
   \sum_i v_i \le D(r)\big(1+D(r)/8\big)^d\quad (r>0).
$$

Thus, for $V=\sum_i v_i$, a momentum-only lower bound on $D(r)$
is $V/(1+V/8)^d$ by distinguishing $D(r)\ge V$ and $D(r)<V$.
This also bounds the infimum over a nonempty momentum fiber, without a
hypothesis on the presence of a pole or even a conditional density.
Take the maximum of this bound and the component bounds $v_i$. For
example, at $V=12$ in three dimensions each $v_i$ equals 4, whereas
$V/(1+V/8)^3$ is less than 1.

[Observables](Observables.lean), `Reflection.spectral_condition`,
works on the closed union of the supports for a family of local
observables. The inequality holds for any subset of the three
directions with the corresponding diagonal reflections. Here $d$ is the
size of the subset. If $M^2\le D$ on the finite-energy support, the
stronger conclusion is

$$
  M^2 + \sum_i v_i \le D(r)\big(1+D(r)/8\big)^d .
$$

[Scaling](Scaling.lean), `scaling_bound`, takes $r=\exp(-aE)$,
$u_i=\exp(iak_i)$ and $M=am$. Along every convergent sequence of
physical energies, momenta and mass parameters as $a\downarrow0$,
the limits satisfy $m^2+\sum_i k_i^2\le E^2$. This is a statement
about spectral points. It does not construct a limiting field.
In the same file, `scaled_two_point_spectral_condition` goes directly
from a sequence of reflected lattice kernels to measures representing
them and $|k|\le E$ for every convergent scaling of support points.

## How the components add

1. [Reconstruction](Reconstruction.lean) builds a positive contraction
   and commuting spatial unitaries for each slice. For a local test one
   may first shift by a fixed number of steps. [Padding](Padding.lean)
   accounts for this by weighting its measure by a power of $r$, which
   preserves support at every $r>0$. The other slice sees a mixed
   coefficient between two possibly different vectors.
2. [Sublattice](Sublattice.lean) identifies all mixed moments of
   $z=r u_i$ and its conjugate on the common sublattice. In the reverse
   direction the time and tangent steps are doubled.
   [Comparison](Comparison.lean) takes high powers after a continuous
   cutoff in the other momenta. If $t^2$ is the maximum time parameter
   of the tilted slice at exactly those other momenta, then every
   polynomial satisfies
   $|P(z)|^2\le\sup_{[0,t^2]}|P|\sup_{|w|\le1}|P(w)|$.
   Only the measure on the starting slice needs to be positive. The
   cutoff argument applies even to fibers of zero marginal measure.
3. [Slit](Slit.lean), `PolynomialTest.slit`, gives
   $2(1+t^2)|z|\le t|1+z|^2$. For $0<t<1$ choose $b$ with
   $2b=t^2(1+b^2)$ and set $F_b(z)=(b-z)/(1-bz)$.
   The polynomial test descends to $F_b(z)^2$ and endpoint $b^2$ by
   uniform geometric sums. Under this map the ratio
   $s=t(1+z)^2/(2(1+t^2)z)$ goes to $F_t(s)^2$.
   A violation would keep $|s|<1$ as the parameters shrink to zero.
   Eventually $|s|\ge1/5$ by the linear polynomial test, so
   $1-|s|$ grows by a factor of at least $11/10$ at each step.
4. [Planes](Planes.lean), `SlicePair.drop`, combines the two directions.
   Write $X$ for the minimum ordinary squared lattice energy with
   the other momenta fixed, $A=D(t)$ and $D=D(r)$. The two tests give
   $v_i+2A\le D$ and $2X\le A(4+A)$. Hence
   $X\le(D-v_i)(1+(D-v_i)/8)$. A minimizing point belongs to the
   ordinary support and keeps all remaining momenta unchanged.
   [Iteration](Iteration.lean) repeats the estimate at these points.

## Wilson link fields in four dimensions

[Wilson/Dispersion](Wilson/Dispersion.lean),
`Wilson.strong_coupling_dispersion`, applies to the infinite-volume
$\mathrm{SU}(N)$ Wilson law obtained from any even-time periodic limit,
for $\beta>0$ and $q=18\tanh\beta<1$. It gives the three-component
inequality with $M^2=D(q)$ on the joint spectral support of **every**
physical vector orthogonal to the vacuum. The joint calculus exists by
[`exists_wilson_joint_calculus`](../YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/SpacetimeCoefficients.lean).
The limit exists by
[`exists_evenTimePeriodicLimit`](../YangMills4DPlaquetteCorrelationLength/PeriodicInfiniteVolumeLimit.lean).

For a prescribed diagonal mirror, crossing squares split into two
length-two paths. The Wilson kernel on these paths is positive definite.
Free sets of plaquettes closed under the mirror give the finite
reflection inequalities, with no assertion about diagonal positivity on
an ordinary periodic box. Compactness gives a Gibbs state for each
mirror at every nonnegative coupling in
[Wilson/Gibbs](Wilson/Gibbs.lean). Uniqueness in the strong-coupling
region identifies these states with the same periodic limit.
[Wilson/Carrier](Wilson/Carrier.lean) uses equality of all mixed moments
and density after vacuum projection to pass to the original physical
Hilbert space.

The temporal mass input here is the
[existing strong-coupling theorem](../YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/StrongCoupling.lean).
For instance, if $q\le 4/25$, the temporal estimate gives
$D\ge M^2\ge 4.41$. Then $D((1+D/8)^3-1)\ge 12\ge\sum_i v_i$,
so the summed inequality adds no restriction in this range.
`Wilson.physical_dispersion` states the separate assumptions needed
outside this regime. No positive lower bound at zero momentum in the
weak-coupling limit or common diagonal reflection positivity of arbitrary
periodic limits at weak coupling is proved.

## Related work

Sokal reports preliminary work with Wightman using the diagonal spectral
representation and lists the 1980 manuscript on two-point inequalities
as unpublished (reference 57). A close analogue of the two-slice
comparison is the continuum planar cone argument in
[Rotation invariance from lattice symmetry and reflection positivity, §4](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment/blob/main/RP%20O%28d%29%20trick%20%28RP1%29/RPM1.tex#L1436-L1528).
[Qiu's two-point theorem](https://arxiv.org/abs/2611.35889) and
[higher-correlation theorem](https://arxiv.org/abs/2612.26587)
concern rotational invariance of scaling limits of three-dimensional
spin models. The result here concerns the joint spectral support at
fixed spacing, including the cost of every remaining spatial momentum.
