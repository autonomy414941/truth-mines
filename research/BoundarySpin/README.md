# Angular momentum and continuation of a torus action at small Hölder distance

## Result

Work in a stationary product $\mathbb R_t\times U$ with $T=\partial_t$, a smooth vacuum reference $g_0$, and $dt$ temporal. Choose time orientation by increasing $t$. A compact torus acts smoothly on the spatial manifold $U$ by reference isometries, with $t$ fixed. The action may have exceptional orbits or axes. Fix a torus generator $X$ and a torus invariant, stationary, smooth function $\alpha$ such that
$$
                         X+\alpha T\ \text{is future timelike}
                                                               \tag{1}
$$
near the closure of a connected invariant smooth domain $D\Subset U$ with nonempty connected boundary. Assume $\partial D\to\overline D$ is surjective on fundamental groups. One may instead use the product condition in [the linear argument](../LocalCharges/Linear.md) if the analytic vacuum reference is defined on that product. Fix an invariant compact set $K\subset D$.

Take smooth stationary **vacuum** metrics $g$ for which the same torus acts by isometries on a neighborhood of $\overline D\setminus K$. Put $\gamma=g|_{t=0}$, let $n$ be the future unit normal to this slice, $k=\frac12(\mathcal L_n g)|_{t=0}$ and $\nu$ the outward spatial unit normal to $\partial D$. We use the following angular momentum convention, with no gravitational constant:
$$
            F_X=2\int_{\partial D} k(\nu,X)\,dA_\gamma .          \tag{2}
$$
The flux is unchanged on moving $\partial D$ inward in its symmetric collar. Indeed the momentum constraint is $\operatorname{div}_\gamma(k-\operatorname{tr}_\gamma(k)\gamma)=0$ and $X$ is tangent to the invariant boundaries. This is a Komar period up to convention. With $X^\flat$ formed using $g$, $dX^\flat(n,\nu)=-2k(\nu,X)$ since $X$ is Killing and $g(X,n)=0$ on the collar.

**Theorem.** Fix any $0<\beta<1$. For $\|g-g_0\|_{C^{0,\beta}(\overline D)}$ sufficiently small, there is a stationary diffeomorphism $\Psi$ equal to the identity outside a compact subset of $D$, tending to the identity in $C^1$, such that
$$
       c\|(1-P)\Psi^*g\|_{H^1(D)}^2
              \ \le\ F_X\ \le\ C\|(1-P)\Psi^*g\|_{H^1(D)}^2 ,    \tag{3}
$$
where $P$ averages pullbacks by the torus with normalized Haar measure. Norms are stationary spatial norms with any fixed smooth positive background. The constants are positive and independent of all derivative bounds of $g$.

In particular $F_X\le0$ forces $F_X=0$ and extension of the **whole** torus by isometries across the region, commuting with $T$. The action is unchanged near $\partial D$. In the other direction, an extension by isometries preserving the time slice gives zero flux immediately. More generally, an extension by Killing fields with the same collar values gives zero by the Komar identity and Stokes' theorem. No commensurability of $X$ is needed. The conclusion in (3) compares only the noninvariant part, allowing the entire invariant exterior to change.

## Application

Take the physical rectangle and the open enlargement in [the ring computation](../LocalCharges/Ring.md), with $K=[-.39,-.29]\times[-2.31,-2.11]\times\mathbb T^2$ and $D$ a slightly larger smooth disc times the two circles. Use $g_0$ of the doubly spinning Pomeransky–Sen'kov ring at $\nu_{\rm ring}=1/9,\lambda=667/1000$. On $K$ one may take
$$
  X=\lambda\sqrt{2((1+\nu_{\rm ring})^2-\lambda^2)}
            \left(\tfrac8{15}\partial_\phi+\tfrac5{12}\partial_\psi\right),
        \qquad \alpha=1 .
$$
In fact $(X+T)^2<-1/500$ in the reference metric by the exact Bernstein test there. Thus for a small change preserving both rotations outside the rectangle, a nonpositive value of (2) ensures both continue through the rectangle. For a whole exterior with such an exterior action the extended action is global. For positive flux (3) gives a quantitative estimate only. Neither black-hole regularity nor the stationary vacuum assumption has been shown here to force a nonpositive period.

## Proof guide

1. [Gauge](Gauge.md) builds linear first-order conditions on the metric using a timelike field in the symmetry algebra pointwise. The reflecting time direction used to split the components need not be hypersurface orthogonal. The stationary coordinate equations are elliptic and can be solved in divergence form. [Collar](Collar.md) deals with the angular average near the boundary and keeping the diffeomorphism compactly supported.
2. [Average](Average.md) controls the mean derivative *multiplied by the noninvariant difference*, with no a priori $C^1$ smallness. A weighted test of the averaged equations suffices. The equations in the complementary sector give a transverse trace-free tensor at leading order. A compactness argument uses only the analytic reference for linearized uniqueness.
3. [Flux](Flux.md) identifies the exact boundary integral to leading order and proves positivity with no trapping restriction. [Checks](Checks.md) includes comparisons, limitations and parts checked separately.

These are paper results. They address the distinction between a compact change of metric in [local charges](../LocalCharges/README.md) and a compact change of symmetry.
