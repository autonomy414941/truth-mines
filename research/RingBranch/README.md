# Bifurcating five-dimensional vacuum rings with only one rotational Killing field

This is a proposed paper proof of a sharpness result for the **number**
of rotations in Hawking rigidity. The metrics in the construction all
have a rotation. Whether every smooth stationary rotating exterior
has one remains open here.

## Statement

Fix a rational number $h=p/q_0>1$ in lowest terms, and a length scale.
On the subextremal balanced doubly spinning Pomeransky–Sen'kov family
use Durkee's angle order and the parameters of
[RingThreshold](../RingThreshold/README.md),
$$
 \lambda=a+b,\quad \nu=ab,\quad 0<b<a<1,\qquad
 h=\frac{\Omega_\phi}{\Omega_\psi}
   =\sqrt{b/a}\,\frac{1+a^2}{a+b},\qquad
 z=1-\frac{a-b}{1-ab}(a+1/a).
$$
Use $0<z<1$ at this fixed $h$, and denote by $z_c$ the first zero of
the minimum of $g^{-1}(d\phi-h\,d\psi,d\phi-h\,d\psi)$ in orthogonal
orbit coordinates on the principal region. Thus $3/4<z_c<1$.

**Theorem.** For each sufficiently large positive integer $k$ divisible
by $q_0$, there is a local curve of exact five-dimensional stationary
asymptotically flat vacuum black holes through the background at
$$
                     z_k=z_c-t_*/k+O(k^{-3/2}),
$$
with $t_*>0$ as in [RingThreshold (2)](../RingThreshold/README.md).
The metrics have a connected nondegenerate rotating horizon with
section $S^1\times S^2$, admit a regular bifurcate extension and are
$I^+$-regular. On the punctured small curve the entire Killing algebra
of the domain of outer communications is
$$
          \mathbb R\,\partial_t\ \oplus\
          \mathbb R\,(p\partial_\phi+q_0\partial_\psi).
$$
The second generator has period $2\pi$. The generator of the horizon
has direction $T+\Omega_\psi(z)(h\partial_\phi+\partial_\psi)$,
$T=\partial_t$, with $\Omega_\psi(z)$ and surface gravity $\kappa(z)$
of the background at $z=z(\epsilon)=z_k+O(\epsilon^2)$, for small
amplitude $\epsilon$. The first derivative of the metric is a real
non-gauge perturbation in the pair of angular characters
$\pm(k,-hk)$. The two signs of the amplitude are related by a
rotation of coordinates. The curve is analytic in a fixed weighted
Sobolev chart and the metrics are real analytic in suitable local
coordinates. The smallness interval can depend on $k$ and $h$.

This gives examples arbitrarily close to the angular sign threshold
from its strictly elliptic side. In particular any proof of a second
rotation from a single rational horizon direction and a pointwise
timelike span with stationarity would need further hypotheses.

## Proof

1. [Fredholm](Fredholm.md) treats the full symmetry class including
   the zero character on the bifurcation disc and the complete end.
   Simultaneous reversal excludes the time translation from the
   limiting gauge obstruction.
2. [Mean](Mean.md) removes the zero character. It matches four
   differentiated quantities with an unbalanced comparison family,
   proves a bounded Jacobi field vanishes at fixed Weyl coordinates,
   and uses balance and fixed horizon data to eliminate the comparison
   tangent. No general linearization stability is assumed.
3. [Branch](Branch.md) uses the simple transverse zero and the higher
   harmonic exclusion from [RingThreshold](../RingThreshold/First.md).
   A real reflection subspace gives a single kernel line. The nonlinear
   Bianchi identity eliminates the added gauge, and an analytic
   implicit function argument constructs the curve.
4. [Exterior](Exterior.md) verifies asymptotic flatness, the domain of
   outer communications, and the cut condition on the future horizon.
5. [Symmetries](Symmetries.md) excludes arbitrary additional Killing
   fields using a finite set of background transport constraints
   and the non-gauge calculation of
   [RingPerturbations](../RingPerturbations/Solutions.md).
6. [Checks](Checks.md) gives the exact tests, comparison with earlier
   work and limits of the result.

The analytic and geometric proof, including the referenced spectral
argument, is not formalized in Lean. The Lean file proves auxiliary
identities and inequalities only.
