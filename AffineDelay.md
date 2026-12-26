# An almost monotone affine delay in rough vacuum geometry

**Paper theorem.** Consider a null hypersurface ruled by affinely parametrized generators. Near the hypersurface a future causal path on the inner side can approach it in a chosen observer's proper-time coordinate. We control this approach using a normalization by the affine generator. In four-dimensional vacuum the relative error per unit length on a unit geometry box is $O(h^\delta)$ at distance $h$, for any $\delta<1/7$ and sufficiently large finite $p$ in a $W^{1,p}$ metric bound. This is a **uniform** result for smooth metrics with no bound on curvature or on pointwise Christoffel symbols. The normalization matters even in Minkowski space.

This note gives the local estimate used in ExteriorDelay.md for the affine-length test of [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). The computation uses the vanishing Ricci tensor twice. A trace in two transverse variables makes the *line integral* of a metric coefficient nearly harmonic on small disks. A different trace then trades two derivatives transverse to the null sheet for two derivatives in those disk variables. The argument is for actual vacuum metrics in the open spacetime.

## 1. Statement and normalization

All local estimates are in four spacetime dimensions with signature $(-+++)$. Take $0<\delta<1/7$. Fix $0<e<10^{-3}$ so small that
$$
              \delta<1/7-20e,\qquad \gamma=1-e,\quad p=4/e .
$$
On a coordinate ball of fixed radius assume a smooth vacuum metric $g$ with $g,g^{-1}$ bounded and $\|\partial g\|_{L^p}$ bounded. Thus $g$ has a bounded $C^{0,\gamma}$ norm on smaller balls. A smooth unit future timelike field $T$ is bounded there in $C^{0,\gamma}$. The Euclidean metric and $G=g+2T^\flat\otimes T^\flat$ are uniformly comparable. Constants may depend on these bounds, the following uniform local geometric bounds and $\delta$. All arguments take place with a fixed margin inside the ball.

Let $\mathcal N$ be a smooth achronal null hypersurface, given locally by a graph in a uniformly timelike coordinate direction, with a fixed graph neighborhood and Lipschitz bound. A future null normal $V$ on $\mathcal N$ satisfies
$$
        \nabla_V V=0,\qquad c_0\le -g(V,T)\le C_0,\qquad
        \|V\|_{C^{0,\gamma}(\mathcal N)}\le C_0.                      \tag{1}
$$
The last bound is for coordinate components on the graph. It implies the graph is uniformly $C^{1,\gamma}$ by the formula for its conormal. Define the positive side by moving from $\mathcal N$ to the future along $T$. At a point $P$ sufficiently near the graph write $Q$ for the crossing of its $T$ line and $h_T$ for signed proper time along it, zero at $Q$. The affine delay is
$$
                   H(P)= h_T\,[-g(T,V)](Q) .                        \tag{2}
$$
All these constructions are local, with the crossing unique in the chart. Transversality with a uniform margin and integrating along the field give the crossing through a fixed sufficiently small neighborhood, since the derivative of the signed graph function on $T$ is uniformly positive there. We will use the formula
$$
      H(P)=-g_{\gamma_*}(V(\gamma_*),P-\gamma_*)
                                    +O(|P-\gamma_*|^{1+\gamma})     \tag{3}
$$
for any nearby $\gamma_*\in\mathcal N$. Indeed $|h_T|+|Q-\gamma_*|\le C|P-\gamma_*|$ by transversality, $P-Q=h_T T(Q)+O(|h_T|^{1+\gamma})$ by integration, and the normal covector at $\gamma_*$ annihilates $Q-\gamma_*$ up to the indicated error by graph regularity.

**Proposition 1.** Start at $P_0$ with $h=H(P_0)>0$ sufficiently small. Use a local affine linear coordinate frame based on the graph as specified in §4 below. Measure progress of any future causal path by the increase in the coordinate time, reparametrized to be affine on the reference generator. The progress and $G$-length are comparable with uniform constants. On a full step of size $d=h^{4/7}$ in this parameter, with endpoint $P_1$,
$$
              H(P_1)\ \ge\ H(P_0)- C d h^{1+\delta}.                \tag{4}
$$
For every partial step of size at most $d$,
$$
              H(P_1)\ \ge\ H(P_0)- C h^{1+\delta}.                  \tag{5}
$$
In particular the constants are independent of the chosen causal path and of high derivatives. The estimates are valid with any step comparable to $h^{4/7}$ within fixed positive factors. One can restart them with new frames at every step. When lengths are divided by $L$ on a physical box, use $h=H_{\rm physical}(P_0)/L$ here and multiply both conclusions by $L$.

## 2. Line integrals in a constant null frame at one point

The key estimate is a second-difference bound. In this section identify four constant coordinate directions $P,U,E_1,E_2$ with derivatives in coordinates $v,u,x^1,x^2$ respectively. Their values at the center $0$ have products in $m=g(0)$
$$
 P^2=0,\quad U^2=1,\quad m(P,U)=-1,\quad
      m(E_i,E_j)=\delta_{ij},\qquad E_i\perp_m P,U .
$$
We use frames with uniformly bounded change and inverse. Thus $P+U$ is unit timelike at the center. Let $0<b\ll1$ and $d_b=b^{4/7}$. For $0<l\le C d_b$ we claim
$$
 \left|\int_0^l
 [g_{vv}(v,2b,0)-2g_{vv}(v,b,0)+g_{vv}(v,0,0)]\,dv\right|
                  \le C b^{12/7-10e}.                              \tag{6}
$$
The same statement holds when $P$ is a bounded positive multiple of the above vector, bounded below away from zero, by changing $v$ and the fixed length factor. The estimate is independent of any hypersurface in this box.

Use an ordinary compactly supported smooth mollifier in all four coordinates at radius $\rho=b^{8/7}$ and put $\bar g=g*\eta_\rho$. All estimates below hold for $|v|+|u|+|x|\le C'd_b$ on an interior subball. Morrey and convolution give
$$
 |g-\bar g|\le C\rho^\gamma,\quad
 |\partial\bar g|\le C\rho^{-e},\quad
 |\partial^2\bar g|\le C\rho^{-1-e}.
$$
Let $R^{\rm lin}$ be the all-lower curvature obtained from the ordinary second derivatives of $\bar g$ by the flat linearized formula. Use the signs
$$
 R^{\rm lin}_{ivjv}=\tfrac12\left(
    \partial_i\partial_v\bar g_{vj}+\partial_j\partial_v\bar g_{iv}
    -\partial_i\partial_j\bar g_{vv}-\partial_v^2\bar g_{ij}\right).
$$
The same four-derivative pattern applies with general slots. The Ricci contraction of this linearized tensor using $m$ is $O(E)$ with
$$
             E=d_b^\gamma\rho^{-1-e}+\rho^{-2e}.                   \tag{7}
$$
To see this, the actual all-lower curvature is its linear second derivative formula plus terms bounded by $C|\partial g|^2$. Contract in the vacuum equation, convolve and subtract the fixed contraction. In each term with $g^{-1}-m^{-1}$ multiplying a second derivative, integrate once by parts, putting one derivative on the mollifier or on the coefficient. The coefficient is $O(d_b^\gamma)$ and its derivative is $O(|\partial g|)$. The resulting bounds are precisely (7) by Hölder, since $\|\partial g\|_p$ is controlled. This step would fail if one just bounded the original second derivatives before convolution.

Two traces of the resulting algebraic curvature tensor give
$$
       \sum_{A=1}^2 R^{\rm lin}_{AvAv}=O(E),\qquad
       R^{\rm lin}_{uvuv}=-R^{\rm lin}_{1212}+O(E),                 \tag{8}
$$
where $1,2$ denote the $x$ directions. The first uses $m^{uu}=0$ and the skew symmetries. For the second, in the orthonormal frame with time direction $P+U$ and space directions $U,E_1,E_2$, the spatial curvature tensor has Ricci trace equal to the time-time tidal form up to $O(E)$. That form has trace $O(E)$, giving the spatial sectional curvature of the $12$ plane as minus the tidal entry of $U$, up to the error. The latter entry is $R^{\rm lin}_{uvuv}$.

For each $u$ put $F(u,x)=\int_0^l\bar g_{vv}(v,u,x)\,dv$. The first equality of (8) yields
$$
       |\Delta_x F|\le C(\rho^{-e}+d_b E).                          \tag{9}
$$
All terms with a $v$ derivative have been integrated to the two ends, leaving first derivatives. To evaluate at $x=0$, replace $F$ by its mean against a smooth radial probability density on the disk $|x|\le r=b^{6/7}$, a fixed bump rescaled by $r$. The error is at most $C r^2(\rho^{-e}+d_b E)$ by the elementary disk mean-value formula with source. Indeed differentiate the circle mean and use the divergence theorem, then average the resulting estimate over radii.

For this disk average use the **second** identity in (8) to calculate two $u$ derivatives. The $v$ derivatives in $R^{\rm lin}_{uvuv}$ again give only endpoint terms, bounded by $C\rho^{-e}$. The term $R^{\rm lin}_{1212}$ contains only two $x$ derivatives. After two integrations by parts its disk mean is bounded by $C r^{-2+\gamma}$, subtracting the value of each metric coefficient at the disk center. Hence for the disk average $F_r$,
$$
                 |F_r''|\le C(\rho^{-e}+d_b E+d_b r^{-2+\gamma}).
$$
The second difference of $F_r$ costs $b^2$ times this bound. Including the errors, the left side of (6) is at most
$$
 C\big[d_b\rho^\gamma+(r^2+b^2)(\rho^{-e}+d_b E)
                              +b^2 d_b r^{-2+\gamma}\big].
$$
The three powers when $e=0$ are all $12/7$, using $d_b^2=\rho$. The stated weaker bound in (6) follows. No estimate of a pointwise null curvature integral was used.


## 3. Passing to the tangent covector on the actual sheet

Let $\Gamma$ be the actual affine generator with $\dot\Gamma=V(\Gamma)$, and $U$ any **constant coordinate vector** uniformly bounded, spacelike with squared norm bounded below, with $-g(V,U)$ between fixed positive constants along a segment. Write $V(v)$ for its velocity. Consider
$$
      I_l(b)=\int_0^l g_{\Gamma(v)+bU}(V(v),V(v))\,dv .
$$
Thus $I_l(0)=0$. For $l\le C b^{4/7}$ we obtain
$$
   |I_l(b)-2I_l(b/2)|\le C b^{12/7-10e}.                            \tag{10}
$$
In fact replace $\Gamma(v)$ by $\Gamma(0)+vV(0)$ in the second difference and $V(v)$ by $V(0)$. The first error is $O(d_b^{1+\gamma(1+\gamma)})$ since $\Gamma$ has a $C^{1,\gamma}$ bound. For the second error use the $O(b^\gamma)$ bound on the second difference of the coefficients multiplying the change of the velocities, giving $O(d_b^{1+\gamma}b^\gamma)$. Both are bounded by the right side of (10). At the starting point scale $U$ to unit length and rescale $V(0)$ to make their product $-1$, and choose two spacelike orthonormal directions in their common orthogonal plane. These are uniformly controlled changes, with the shifts and lengths in (6) changed by bounded factors. This proves (10) on any such short segment, regardless of its starting point.

Suppose now $d=h^{4/7}$, $l\le C d$, and $a$ is comparable to $h$. For $b=a2^{-j}$ partition $[0,l]$ into at most $C d b^{-4/7}$ subintervals of length at most $b^{4/7}$. Apply (10) on each, keeping $U$ constant in the original chart throughout. The difference of $I_l(b)/b$ and $I_l(b/2)/(b/2)$ is thus $O(d b^{1/7-10e})$. Sum in $j$. The metric is smooth for each individual application, so the limiting derivative is identified by differentiation on the curve, without requiring a uniform estimate for that derivative. We have proved
$$
 \begin{split}
 I_l(a)
   &=a\int_0^l(\partial_U g)_{\Gamma(v)}(V(v),V(v))\,dv+
                        O(d h^{1+\delta})\\
   &=2a\,[\,g_{\Gamma(v)}(V(v),U)\,]_0^l+O(d h^{1+\delta}).           \tag{11}
 \end{split}
$$
The second line is the affine geodesic equation in covariant momentum coordinates, using the constant components of $U$. It is essential here that the small-scale partition is along the **same curve**. Differentiating a short straight line approximation in the final limit would give an uncontrolled error.

## 4. Comparison with an arbitrary causal curve

At the crossing $Q_0$ of the starting observer line choose the coordinate time axis $T(Q_0)$ and the unit spatial direction $U$ such that $V(Q_0)$ is a positive multiple of $T(Q_0)-U$. Complete by spatial unit vectors $E_1,E_2$ perpendicular to $U$ in this orthonormal frame. Keep these coordinate directions constant. These choices are uniformly conditioned. The time coordinate is temporal with uniform margin on a smaller ball. Project $P_0$ onto $\mathcal N$ **along $U$**, getting $\Gamma(0)$ with
$$
        P_0=\Gamma(0)+aU,\qquad a\asymp h>0 .
$$
Indeed at $Q_0$ the graph is transverse to $U$, with a uniform $C^{1,\gamma}$ bound in the chosen coordinates. Equation (3), or this graph representation and transversality, gives the sign and comparison for small $h$. In particular $|\Gamma(0)-Q_0|=O(h)$.

Set $\dot\Gamma=V$ as in §3. Parametrize a future causal path $P(v)$ by using the same coordinate time as $\Gamma(v)$. All causal speeds in this parametrization are uniformly bounded since the time component of $V$ is bounded above and below. Up to $l\le C d$ the path stays in the chart by first exit. Locally Lipschitz paths suffice and the estimates hold almost everywhere. Write
$$
 P(v)=\Gamma(v)+u(v)U+X^A(v)E_A,\qquad
    u(0)=a,\quad X(0)=0,\qquad
    J=\int_0^l(|u'|^2+|X'|^2)\,dv .
$$
We have $\sup (|u-a|+|X|)\le C\sqrt{dJ}$. Put $b_i=-g_{\Gamma(i)}(V(i),U)$ for $i=0,l$. Both are positive and bounded away from zero. In the causal inequality for $P$ the pure spatial quadratic term controls $cJ$ on integration. The cross term equals $-2 b_0(u(l)-a)$ up to $C d^\gamma\sqrt{dJ}$, since the initial $E_A$ products vanish at $Q_0$, and all coefficients differ from their initial values by at most $C d^\gamma$. Replacing $g_P(V,V)$ by the integrand of $I_l(a)$ costs at most $C d(dJ)^{\gamma/2}$. It follows that
$$
 2 b_0 (u(l)-a)\ge I_l(a)+cJ-
             C\big[d^\gamma\sqrt{dJ}+d(dJ)^{\gamma/2}\big].           \tag{12}
$$
The errors are bounded by an arbitrarily small fixed multiple of $J$ plus
$$
       C\big(d^{1+2\gamma}+d^{(2+\gamma)/(2-\gamma)}\big)
                               \le C d h^{1+\delta}.
$$
This is the reason for the power $4/7$ in the step length. Inserting (11) now gives
$$
             b_0(u(l)-a)+a(b_l-b_0)\ge c' J-C d h^{1+\delta}.
$$
Replacing the left side by $b_l u(l)-b_0a$ costs at most $C d^\gamma\sqrt{dJ}$ and is absorbed in the same way.

Finally (3) at the two ends yields
$$
 H(P(l))-H(P_0)= b_lu(l)-b_0a+
      O\big(d^\gamma\sqrt{dJ}+h^{1+\gamma}+(dJ)^{(1+\gamma)/2}\big).
$$
Here the first error uses $g_{\Gamma(l)}(V(l),E_A)=O(d^\gamma)$. The last power is bounded by an arbitrarily small multiple of $J$ plus $C d^{(1+\gamma)/(1-\gamma)}$, and $h^{1+\gamma}\le d h^{1+\delta}$. This proves (4) in fact for **every** $0\le l\le C d$ with the same right side using $d$, hence also (5). For a full step $l=d$ the length in $G$ is between $c d$ and $C d$ by the coordinate time comparison.

**Checks.** Smoothness was used to identify the dyadic limit in (11). The estimate is uniform under the displayed lower-order bounds and makes no assertion about defining geodesics in a limiting nonsmooth metric. The proof uses no comparison between two curvature fluxes or a bound on connection coefficients on the causal curve. Without vacuum, (8) need not have controlled errors. Without affine normalization, the second line of (11) would have an additional term involving the inaffinity and (4) need not hold.
