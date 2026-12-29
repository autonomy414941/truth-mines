# High angular frequencies for the linearized vacuum equation on doubly spinning rings

Use the balanced subextremal Pomeransky–Sen'kov rings, with angular order $(\phi,\psi)$ as in [Durkee](https://arxiv.org/abs/0812.0235). Put
$$
 \begin{gathered}
   0<b<a<1,\qquad \lambda=a+b,\qquad \nu=ab,\qquad
   h=\Omega_\phi/\Omega_\psi=\sqrt{b/a}\,(1+a^2)/(a+b),\\
   q=(a-b)/(1-ab),\qquad z=1-q(a+1/a),\\
   T=\partial_t,\qquad V=h\partial_\phi+\partial_\psi .
 \end{gathered}
$$
Call a parameter **negative** if the covector with components $(0,1,-h)$ along the orbits and zero base components has negative inverse squared length somewhere in the orthogonal principal coordinates. These parameters form a nonempty open set with $h>1$ and $3/4<z<1$, as in [RingSpectrum](../RingSpectrum/README.md). For fixed $h>1$, use $0<z<1$ along the curve (6) of [Crossings](../RingSpectrum/Crossings.md). The length scale may be fixed arbitrarily.

**Theorem.** Fix a rational $h>1$ and a negative parameter $z_0$ of this curve. For every sufficiently large integer $k$ with $l=-hk$ integral, there is a parameter $z_k$ on this same curve with
$$
                    |z_k-z_0|\le C/k
$$
at which there is a nonzero complex symmetric two-tensor $u$ satisfying
$$
  (D\operatorname{Ric})_g u=0,\qquad
  \mathcal L_T u=0,\qquad
  \mathcal L_{\partial_\phi}u=ik u,\qquad
  \mathcal L_{\partial_\psi}u=il u.                                \tag{1}
$$
It is smooth through both branches of the bifurcate horizon and the axes. For any prescribed finite $N$, by taking $k$ sufficiently large, one has $\partial^j u=O(\rho^{-N-j})$ for each fixed $j$ in asymptotically Cartesian coordinates. It is not a Lie derivative of $g$ by any vector field on the exterior. The same conclusions about regularity and absence of pure gauge hold for the real and imaginary parts. These tensors preserve $V$. An independent combination of the two rotations cannot even be corrected by a first-order vector field to stay Killing for a nonzero such real perturbation.

The construction uses a Hermitian stationary form and a positive adjoint to fix gauge. For $k$ large, on any compact subinterval of $3/4<z<1$, its kernels in this character are finite dimensional and all crossings of zero have strictly negative derivative on the kernel. They are isolated. On every fixed nontrivial closed subinterval with a negative point in its interior, the total of their complex dimensions is bounded above and below by positive constants times $k^2$. On a fixed compact interval on which the indicated angular inverse is strictly positive everywhere, there are no such kernels for sufficiently large $k$. This last assertion requires strict sign, and the threshold for $k$ can depend on the interval.

**Consequence and scope.** The parameters with non-gauge stationary linearized vacuum solutions as in (1) are dense in the negative region, by approximation in $(h,z)$. Thus a universal absence of linearized solutions at high angular frequency cannot be used there to promote a single rotation to two. This is a linear theorem. It does not produce a nonlinear family, imply a dynamical instability, break the horizon rotation or settle smooth Hawking rigidity.

## Proof

* [Spaces](Spaces.md) gives the horizon condition, the cylindrical end and the stationary variational form. The complex polar change on the normal plane is confined to the invariant problem with zero horizon frequency.
* [Gauge](Gauge.md) gives the uniform gauge estimate. It also gives joint ellipticity at the exceptional orbits and an estimate up to a compact error on the principal orbits.
* [Sign](Sign.md) identifies the five physical polarizations and proves a uniform operator inequality for the derivative on the **whole** Hilbert space. This step uses the pointwise derivative calculation in [RingSpectrum](../RingSpectrum/Crossings.md).
* [Crossing](Crossing.md) passes from approximate solutions to exact zero eigenvalues and proves the multiplicity statements.
* [Solutions](Solutions.md) returns to spacetime and proves smoothness, decay and the non-gauge assertion, including against changes of coordinates that need not respect the symmetries.
* [Tests](Tests.md) describes the comparison with earlier work and the scope of verification. The geometric and analytic arguments are paper proofs.
