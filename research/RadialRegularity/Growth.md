# A delayed lower bound that is incompatible with infinite support

Suppose $y$ has support arbitrarily far out. Use $F_0,m,V,G$ from [Cylinder](Cylinder.md), and
$$
                  Q(t)=\frac{F_0(t)-F_0(0)}{t}.
$$
Then $Q\to\infty$, $Q'=G/t^2\ge0$ and $m(t)=Q(t)+G(t)/t$. For large $t$ satisfying (8), [Tidal §1](Tidal.md) gives
$$
                        Q(t/2)\le\log A(t^4)+C .                  \tag{16}
$$
On $t/2\le\tau\le t$, (7) of Cylinder and (15) of Tidal give
$$
 G'(\tau)\left[1+\left(1+e^{-2m(\tau)} A(t^4)^2\right)
                                     G(\tau)^2/\tau^2\right]\ge c_0>0 .
$$
This follows directly if $V\le1/\tau$. Otherwise $G'=2\tau V>2$. Thus no assumption on the width is needed.

Use monotonicity of $G$ and $m(\tau)\ge Q(t/2)$. Integrating on the interval and dividing by $t$ yields, with $h=G(t)/t$,
$$
          h+4(1+e^{-2Q(t/2)} A(t^4)^2) h^3\ge c_1 .
$$
Put $D_0=e^{-Q(t/2)} A(t^4)$, bounded below by a positive constant by (16). If $h\ge c_1/2$ there is already a positive lower bound on $\min(1,h)D_0^{2/3}$. Otherwise use the cubic term and $1+D_0^2\le C D_0^2$ for the same conclusion. In either case
$$
             A(t^4)^{-2/3}\le C e^{-2Q(t/2)/3}\min(1,G(t)/t).       \tag{17}
$$
The small radius on the right is essential. An upper bound on $Q$ alone need not give the contradiction at the endpoint.

Set $x=\log t$, $q(x)=Q(e^x)$ and $a=\log 2$. Thus $q'(x)=G(t)/t$ and $q$ is nondecreasing, eventually nonnegative and unbounded. The right side of (17) is integrable in $dx$. For a direct proof put $b_0=2/3$ and $w(x)=\exp(-b_0 q(x))$. Then
$$
     w(x-a)\min(1,q'(x))
                 \le w(x)q'(x)+w(x-a)-w(x).
$$
Use $w(x-a)\ge w(x)$, splitting off the difference with the estimate $\min(1,q')\le1$. The first term integrates from $R$ to $X$ to at most $w(R)/b_0$. The difference integrates to at most $\int_{R-a}^R w$ by translation. This argument works even with very large increments of $q$ over a fixed log interval.

The scales excluded by (8) satisfy $A(t^4)^{-2/3}<t^{-1/6}$, which is integrable in $dt/t$ there. Hence (17) gives a finite integral of $A(t^4)^{-2/3}$ in $dt/t$ over a whole tail, contrary to (1) by $u=t^4$. The field $y$ must therefore vanish identically on a tail. As proved in Cylinder §1, all of $\mathcal U$ then vanishes on a smaller collar. Stationarity $\partial_u=-\mathcal L_S$ on components makes the metric independent of $u$ there. This proves both symmetry conclusions, and one can saturate the collar by the stationary flow as in [Degenerate collar](../DegenerateCollar/README.md).
