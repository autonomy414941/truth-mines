# Sharp trapping interval and a comparison with base pressure

## 1. The reference rays

Use [the turning family](../TurningPocket/Region.md), at ring parameters $\nu=1/9,\lambda=667/1000$, and the closed rectangle
$$
        I_x\times I_y=[-.39,-.29]\times[-2.31,-2.11].
$$
Keep the scale one. Write the angular covector as $(\xi_\phi,\xi_\psi)=m(1,-a)$, treating $m=0$ separately by homogenization. The two separated potentials of the linked computation are $X(x,a),Y(y,a)$, with $q=X+Y$. In [ring.py](ring.py) these are called $qx,qy$. Put
$$
       z_1=\int^x\frac{dx}{(1-\nu)\sqrt{G(x)}},\qquad
       z_2=\int^y\frac{dy}{(1-\nu)\sqrt{-G(y)}} ,
$$
where $G(s)=(1-s^2)(1+\lambda s+\nu s^2)$, and denote the conjugate base momenta by $\eta$. Then
$$
       p=A\left(|\eta|^2+m^2 q\right),\qquad
                       A=(x-y)^2/H(x,y)>0                       \tag{18}
$$
at $\xi_t=0$. This is the metric calculation in [the coordinate proof](../TimelikeTubes/Rings.md). On the null set one may divide by $A$ to study the unparametrized flow. The angular momenta are constant before projective normalization, and cannot both vanish. On a trapped ray the base momenta remain bounded by (18) for fixed angular momenta. Thus the divided Hamiltonian has a trajectory defined for all real parameter values in these variables whenever its normalized ray stays in the rectangle. The orbit angles can be taken modulo periods and the stationary coordinate discarded.

Here are the exact inequalities used below. The supplied script checks them by clearing denominators with their signs and using positive tensor Bernstein coefficients on the indicated closed boxes. The rule converting powers to Bernstein coefficients is in [the earlier check](../TurningPocket/Region.md#1-signs).

* The quadratic $\partial_y Y$ in $a$ has positive leading coefficient and signs $+,-,-,+$ at $1.3,1.4,1.6,1.645$, respectively, for every $y\in I_y$. On $1.3\le a\le1.4$, $q>0$ on the rectangle.
* On $1.6\le a\le1.645$ one has $q_a<-3$, $X_{xx}>1$ and $Y_{yy}>1/3$.
* On $1.632\le a\le1.634$, both first derivatives are negative at their left endpoints and positive at their right endpoints. For $X$ the smaller boundary value is at $x_+=-.29$, and for $Y$ it is at $y_-=-2.31$.

The closure of a trapped trajectory in the reduced $(z,\eta)$ variables is compact and invariant. At extrema of each base coordinate there the corresponding momentum vanishes. Also the $y$ force must vanish somewhere in the $y$ interval. Otherwise $\dot\eta_2$ has a strict uniform sign. In particular the positive leading coefficient in the first test excludes the direction $m=0$ (the potential coefficient of $\xi_\psi^2$). The two roots and the forbidden interval then put the slope in $(1.6,1.645)$.

## 2. The endpoints

Let $a_*$ be the unique zero of $\min_{x,y} q(x,y,a)$ in this last interval, and $a^*$ the zero of $q(x_+,y_-,a)$ there. Strict decrease gives uniqueness, and the following bounds are certified by small rational evaluations:
$$
\begin{aligned}
      1.63201085309950 &<a_*<1.63201085309951,\\
      1.63339283067011 &<a^*<1.63339283067012.
\end{aligned}                                                     \tag{19}
$$
For the first lower endpoint, evaluate at $(-.3403201653,-2.2101619937)$ and subtract $3|\nabla q|^2/2$ at the same point. The result is positive, so the lower Hessian bound $I/3$ gives positivity everywhere by completing the square. For the first upper endpoint the value at that point is negative. For the second pair use direct substitution at the corner. This proves existence, including strict interior minima for the relevant slopes.

Each separated energy
$$
                  e_1=(\eta_1/m)^2+X,\qquad
                  e_2=(\eta_2/m)^2+Y
$$
is constant along the divided flow, and $e_1+e_2=0$. Necessarily $\min q\le0$, so $a\ge a_*$. By strict convexity in $x$ and $y$, the energy in each coordinate cannot exceed **either** endpoint value of its potential for a trapped trajectory. Indeed the two extrema of that coordinate on the compact trajectory closure give turning values on the two sides of its minimum. If the extrema coincide it is stationary there at a critical point. The same reasoning excludes a monotone potential with no critical point in the interval. Thus $q(x_+,y_-,a)\ge0$ and $a\le a^*$.

Conversely for any slope in $[a_*,a^*]$ the ranges
$$
               [\min X,X(x_+,a)],\qquad [\min Y,Y(y_-,a)]
$$
permit a choice with sum zero. The two one-dimensional motions at those energies are confined, including the stationary cases and turns right at the endpoints. They give a trapped null ray. The only constant-base rays have $a=a_*$ with the base the unique minimum there, since both derivatives must vanish. This proves sharpness for rays in the closed rectangle.

## 3. Pressure and slopes of transported measures

For a nonzero measure (1) supported over this rectangle, all slopes above are in $[a_*,a^*]$. For the chosen time orientation
$$
                 \xi^t m>0,\qquad \xi^t m\asymp m^2.
$$
Indeed with $m>0$ the covector is negative on the future timelike field $T+c(\frac8{15}\partial_\phi+\frac5{12}\partial_\psi)$ with $c=\lambda\sqrt{2((1+\nu)^2-\lambda^2)}$, by the [verified norm](../LocalCharges/Ring.md) and (19). Its dual is then future null. The ratio is bounded above and below by compactness, since $\xi^t$ cannot vanish for a nonzero null covector and $m$ stays away from zero on unit directions in this slope range. Define
$$
     I_\phi=2\int \xi^t m\,d\mu,\qquad
     I_\psi=2\int a\,\xi^t m\,d\mu,\qquad
     P_{\rm base}=2\int A|\eta|^2\,d\mu .
$$
They are the normalized limits of $-F_\phi,F_\psi,\operatorname{tr} C$ respectively, by (15) and (16). In particular $I_\phi,I_\psi$ are positive and $I_\psi/I_\phi$ is a weighted mean slope. Moreover there are fixed constants $0<c_1<C_1$ such that
$$
         c_1(I_\psi-a_*I_\phi)\le P_{\rm base}
                              \le C_1(I_\psi-a_*I_\phi).         \tag{20}
$$

To see this, let $z_0(a)$ correspond to the minimum of $q$ in the rectangle, smooth by the Hessian and derivative bounds. Test (1) with $b=(z-z_0(a))\cdot\eta$, cut off smoothly outside a neighborhood of the supported phase points. It is homogeneous of degree one, and $a$ is conserved. By (18)
$$
          2\int A|\eta|^2\,d\mu
                  =\int A m^2(z-z_0)\cdot\partial_z q\,d\mu .
$$
The last factor $(z-z_0)\cdot\partial_z q$ is comparable to $q-q_{\min}(a)$ by the separate convexity in $x,y$ and upper and positive lower bounds for each one-dimensional coordinate change and its inverse at the derivative level. This includes equality to zero. Since
$$
       |\eta|^2+m^2(q-q_{\min})=-m^2 q_{\min}(a),\qquad
                           -q_{\min}(a)\asymp a-a_* ,
$$
by strict slope decrease and bounded derivatives, (20) follows. A vanishing $P_{\rm base}$ leaves only the ray direction at the bottom. Equation (16) then determines the normalized matrix
$$
       \lim \frac{C^B{}_A}{-F_\phi}
          =-\frac{(G_{\rm orb}^{-1}p_*)^B (p_*)_A}
                         {(G_{\rm orb}^{-1}p_*)^t},
                   \qquad p_*=(0,1,-a_*) ,                      \tag{21}
$$
where $G_{\rm orb}$ is the reference orbit metric at that minimum. The formula is independent of the mass of the measure.

## 4. Passing to the closed rectangle

In applying this to actual metrics, specify a fixed open neighborhood of the closed rectangle times both angles with smallness as in the theorem. Assume both torus generators are Killing there outside the rectangle. Periods are measured on a surrounding invariant boundary in this neighborhood. Suppose the action fails to extend across the rectangle for each member of a sequence. For clarity one must allow the compact support in (1) to be inside a *larger* smooth domain, since the coordinate construction uses collars.

Apply (1) separately for any of a nested family of slightly larger smooth discs shrinking to the rectangle. The period matrix and angular fluxes of a given metric do not depend on the enclosing disc. Failure is independent of the disc since the actions agree on the outer collar and continuation on the symmetric annulus is unique. On any one sufficiently small enlargement the sign $\xi^t m>0$ and the uniform upper and lower bounds for $|m|$ on unit trapped covectors persist. Otherwise a sequence of trapped directions in shrinking discs would converge, after a subsequence, to a trapped direction in the closed rectangle by continuous dependence of the normalized Hamiltonian flow on each bounded time interval. This would contradict §3.

Consequently $F_\phi<0<F_\psi$ eventually, and $C/(-F_\phi)$ is bounded, by (16) applied first on one such disc and the uniform bounds on the unit directions. For any subsequential limit of this matrix, choose successively the enclosing discs and a further subsequence of metrics on each, with a limiting measure as in (1). Rescale each measure by its own $I_\phi$ to fix $I_\phi=1$. The measures have bounded mass bounded away from zero on a fixed compact cosphere. A weak limit as discs shrink is supported over the closed rectangle, satisfies (1) for the transport equation and yields the same limiting matrix. For the transport tests on the fixed neighborhood one can cut off equal to one near each individual measure's support. Thus (19)–(21) apply to the limits of the observed ratios. In particular under $\operatorname{tr}C\le0$ one obtains convergence in (21) for the entire sequence.
