# A simple stationary vacuum crossing before the angular sign changes

Use the subextremal doubly spinning ring and notation of [RingPerturbations](../RingPerturbations/README.md). Fix a rational slope $h>1$. Thus $V=h\partial_\phi+\partial_\psi$ and the horizon generator is $T+\Omega_\psi V$. Along this curve let $z_c$ denote the first $z$ where
$$
       p_0=g^{-1}(\zeta,\zeta),\qquad \zeta=d\phi-h\,d\psi
$$
vanishes somewhere on the principal region in orthogonal coordinates. Then $3/4<z_c<1$, the zero is on just one torus in a stationary slice, and $p_0$ has a positive definite base Hessian there. For $z<z_c$, the span of $T,V$ contains a timelike vector at every exterior point, including the axes.

**Theorem.** Fix any $z_-\in(3/4,z_c)$. For every sufficiently large $k$ with $k>0$ and $(k,-hk)$ integral, the first zero of the stationary linearized vacuum form (4) of [Spaces](../RingPerturbations/Spaces.md) in this character on $[z_-,z_c]$ is a simple transverse crossing. Its parameter is
$$
                z_k=z_c-\frac{t_*+o(1)}k,\qquad t_*>0.             \tag{1}
$$
There is no kernel at $z_k$ in any higher harmonic $(mk,-mhk)$ with integer $m\ge2$. All this holds for the actual tensor system with the regular bifurcate horizon and asymptotically decaying solutions of [RingPerturbations](../RingPerturbations/Solutions.md). Simplicity refers to complex dimension one at the indicated positive character. There are two real directions together with the conjugate character. The theorem does not make an invertibility assertion for the invariant character $(0,0)$.

Here is the coefficient in physical coordinates. At the zero take orthonormal base directions diagonalizing the Hessian of $p_0$ with respect to the physical base metric. Let its eigenvalues be $2d_1^2,2d_2^2$, $d_i>0$, and put
$$
       D=-\partial_z p_0>0,\qquad
       \omega=\sqrt{(d_1^2+d_2^2)/2},\qquad
       t_*=\frac{4\omega-d_1-d_2}{D}.                              \tag{2}
$$
This expression is independent of the length scale. The zero mode is on the **elliptic side** of the threshold for the equations invariant by $T,V$. Its existence there comes from spin. The scalar in [RingSpectrum](../RingSpectrum/README.md) has no corresponding zero on that side.

## Argument

* [Orbit](Orbit.md) identifies the critical point. The vacuum equation relates the two oscillator frequencies to the rotation rate of an invariant screen frame along the limiting null orbit.
* [Concentration](Concentration.md) treats the indefinite tensor form. It gives compactness at scale $k^{-1/2}$ in the two base variables and boundedness of $k(z_c-z)$ on the elliptic side for any sequence of kernels. A positive polynomial in a matrix symbol is used only for this estimate.
* [Oscillator](Oscillator.md) derives the limiting five-component oscillator by testing with corrected tensors. The correction enforces the positive gauge at first order without inserting a Lorentzian gauge square into the physical pairing.
* [First](First.md) proves existence, simplicity and exclusion of higher harmonics from the isolated lowest oscillator energy, the operator derivative estimate and compactness.
* [Checks](Checks.md) gives comparisons, model tests and the scope of verification.

This result concerns stationary solutions of the **linearized** equations preserving one rotation. A nonlinear bifurcation would require a separate argument. The first rotation demanded by smooth Hawking rigidity is preserved throughout this linear problem.
