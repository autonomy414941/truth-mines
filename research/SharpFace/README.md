# Sharp one-direction continuation and errors smaller than every power

Consider the local continuation step through an adverse timelike interface in the smooth stationary problem. There is a sharp obstacle to proving this step by general estimates on the **size** of a nonlinear error. It persists for variational systems with a fixed smooth nonlinearity. We give the construction and an application to the linearized Ricci equation. The metric of this construction is flat. There is **no example of two different vacuum solutions** here.

## Results

Take the five-dimensional slab with $|s|<\epsilon$, $t$ real and $\theta,x,y$ of period $2\pi$, and put $r=1+s$,
$$
 g=dr^2+r^2 dx^2-d\theta^2+(dt+2d\theta)^2+dy^2,\qquad T=\partial_t .
$$
This is flat with $dt$ temporal, $T$ spacelike and $B=\partial_\theta-2\partial_t$ timelike. Everything below is invariant by $T$ and independent of $y$ except when explicitly indicated. In particular $B$ acts as $\partial_\theta$ on scalar components. Use
$$
   P=\Box_g=\partial_s^2+r^{-1}\partial_s+
                   r^{-2}\partial_x^2-\partial_\theta^2
$$
on those functions. The face $s=0$ has spacelike normal, and the projection of the null tangent ray in direction $B+\partial_x$ goes into $s>0$ in both directions. All the examples are local, and can also be read directly in ordinary Minkowski space using polar coordinates and unwrapping the time.

Let $A:[1,\infty)\to[1,\infty)$ be nondecreasing and satisfy
$$
                 \int_2^\infty\frac{dv}{v A(v)^{2/3}}<\infty.       \tag{1}
$$
Use the bounds
$$
 \|B^n f\|_\infty\le C^{n+1} n!\,A(n)^n,\qquad n\ge1 .            \tag{2}
$$
In fact the same bounds hold with arbitrary mixtures of the angular derivatives.

**Autonomous system.** There is a smooth bounded function $\Phi:\mathbb R^{12}\to\mathbb R$ flat at zero and a smooth real field $U$ with twelve components satisfying
$$
                   P U=\nabla\Phi(U).
$$
It vanishes on $s\le0$ and is nonzero on each sufficiently small positive slice. Both $U$ and $P U$ satisfy (2). The fixed nonlinearity is a gradient in the Euclidean target metric and has no dependence on the base coordinates or derivatives of $U$. In particular $|P U|\le C_N|U|^N$ for **every** $N\ge1$ simultaneously. There is also a version with wave maps into a smooth Riemannian target giving the same failure of uniqueness from the open side.

**Real scalar and tensor.** There are a smooth real function $u$ and smooth real potential $V$, both satisfying (2), with
$$
            P u+V u=0,\qquad u=V=0\text{ on }s\le0 .
$$
The function $u$ is nonzero arbitrarily close to the face. For
$$
              W(s)=\|u\|_{L^2((0,s)\times\mathbb T^2_{\theta,x})}
$$
the potential satisfies $\|V\|_{C^k((0,s)\times\mathbb T^2)}\le C_{k,N} W(s)^N$ for every fixed $k,N$. A stronger bound on its support is given in [Scalar](Scalar.md). There is a stationary trace-free divergence-free perturbation $h$ in Gaussian normal gauge satisfying
$$
               (D\operatorname{Ric})_g h=\tfrac12 V h
$$
with nonvanishing linearized curvature arbitrarily close on the positive side. This last residual cannot simply be set to zero.

**Sharpness.** The proof of [the directional estimate](../LogarithmicContinuation/Estimate.md) gives uniqueness with (2) for a divergent integral in (1), even without the auxiliary growth bound there, as detailed in [Regularity](Regularity.md). Thus for general wave inequalities and for the smooth autonomous gradient systems above the integral gives an exact threshold for the one-direction hypothesis. In particular every logarithmic power $\beta>3/2$ gives examples with $A(n)=\log(e+n)^\beta$. If $\int_2^\infty dv/(v\sqrt{A(v)})<\infty$ the examples admit (2) **in all derivatives** for $U,PU,u,V$. The latter statement concerns the fields on the base, with no such bound on $\Phi$ as a function on the target. We do not assert optimal joint regularity.

## Proof and context

1. [Modes](Modes.md) constructs the real harmonic pairs. At each switch, the error has size smaller than every fixed power of the dominant amplitude. This uses increasing ratios between successive logarithms of amplitudes and a turning point strictly inside the gap, very close to the center of the mode.
2. [Autonomous](Autonomous.md) builds a scalar potential on the target. A three-component complex mode records both base angles and the radius where an error is present. To separate those values from later oscillations we include the raised angular mode from spatial translation. Two alternating copies suffice.
3. [Scalar](Scalar.md) uses the real gauge correction of [Liao–Lü–Zhang–Zheng, Lemma 3.4 and §4](https://arxiv.org/abs/2610.25327) and verifies the tensor example.
4. [Regularity](Regularity.md) proves the derivative bounds and the divergent case. [Checks](Checks.md) describes the verification and comparison with prior work.

The results use the circular mode construction of [Filippas–Laurent–Léautaud](https://arxiv.org/abs/2401.14820) and its real version cited above. Compare [Hörmander's logarithmic example](https://doi.org/10.4310/MRL.2000.v7.n5.a7) and the analyticity propagation results of [Laurent–Loyola](https://arxiv.org/abs/2407.02866). For vacuum continuation the [weighted defect identities](../FlatDefect/README.md) use the actual Einstein interaction symbol. The present examples explain why retaining information of that kind, or other specific information on the equations, matters. They do not answer the analytic nonlinear wave question or disprove the local Killing extension property (L) of [Globalization](../Flight/README.md).
