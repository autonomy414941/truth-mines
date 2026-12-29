# The cubic condition and coordinate changes

## 1. Normalization and the hypothesis

Use the construction and notation of [Comparison](../MeanStress/Comparison.md). In the full gauge on $D_*$ there are a torus-invariant smooth comparison $m_*\to g_0$ smoothly, a mean $m$ not known to converge smoothly, the noninvariant part $r$, and
$$
          g_1=m_*+v,\qquad v=w+r,\qquad w=m-m_*,
          \quad E=\|r\|_{H^1}\to0,\quad E>0.
$$
The comparison estimates and gauge give
$$
 \|w\|_{H^1}=o(E),\quad |\langle w,\varphi\rangle|
            \le CE^2\|\varphi\|_{C^2},\quad
 \|v\|_{2}=o(E),\quad \|v\|_{H^1}=O(E),\quad
                           \|v\|_{C^{0,\beta}}=o(1).             \tag{2}
$$
Here $0<\beta<1$ is fixed. For the transport proof it suffices, in addition to the assumptions of mean stress, that on each fixed relatively compact part of $D_*$
$$
                       \int |\partial v|^3=o(E^2).               \tag{3}
$$
Take derivatives in fixed smooth charts. Undifferentiated factors of $v$ satisfy the same cubic estimate by (2). No comparison between second derivatives and amplitudes is required.

Use an atlas extending slightly across $\overline D$. By the BMO hypothesis in [the theorem](README.md) we mean that the first derivatives of $g-g_0$ in fixed stationary product charts tend to zero in local BMO on a fixed spatial neighborhood of $\overline D$, including $L^1$ control on fixed compact subcharts, and $g-g_0\to0$ locally uniformly there. One could instead work inside the original $D$ by trimming in advance within the invariant collar. For functions on Euclidean space the BMO seminorm is the supremum over cubes $Q$ of
$$
                    |Q|^{-1}\int_Q |f-f_Q| ,
$$
where $f_Q$ is the mean. Use component norms. Throughout a localized norm may be taken by smooth cutoff on a larger chart with a bound for the mean on its fixed support. These conventions are equivalent on smaller charts.

By the John–Nirenberg inequality the first derivatives converge in every fixed local finite $L^p$, so the required $C^{0,\beta}$ convergence follows by Sobolev for large fixed $p$. In particular the construction of (2) is applicable. We verify that the hypothesis also implies (3).

## 2. Passing through the gauges

We use three elementary boundedness facts.

1. Pullback of a scalar BMO function by uniformly bi-Lipschitz changes with Jacobians uniformly bounded above and below preserves local BMO bounds on smaller charts. Compare the image of a cube with a cube of comparable volume containing it and use the constant given by the latter mean.
2. Multiplication by $C^{0,\beta}$ coefficients is bounded in localized BMO. For oscillation on a cube of side $\ell<1$, the error from multiplying its mean is bounded by $C\ell^\beta(1+|\log\ell|)$ times the localized norm, since nested doubling bounds the mean by $C(1+|\log\ell|)$ times that norm. The other term uses just the coefficient supremum. This also proves the cutoff statement and chart independence.
3. For a fixed smooth elliptic second-order system $L$ arising from (6) of [Gauge](../BoundarySpin/Gauge.md), on a sufficiently small chart and a compactly supported smooth displacement $Z$ there is an estimate
$$
   \|\partial^2 Z\|_{\rm BMO,loc}
           \le C\big(\|L Z\|_{\rm BMO,loc}+\|Z\|_{C^1}\big) .     \tag{4}
$$
Here the norms are for cut-off functions extended by zero, including a fixed local $L^1$ term. For the constant-coefficient principal system, the second derivatives are smooth order-zero homogeneous Fourier multipliers of the output, by ellipticity. They are bounded on BMO. For example split the input after subtracting the mean on twice a testing cube. For the near part use $L^2$ boundedness and John–Nirenberg, and for the far part subtract the value of the convolution at the center and sum the kernel-difference estimates $C(j+1)2^{-j}$ over doubled annuli. A constant summand of the multiplier acts as the identity. The fixed local mean can also be bounded by $L^2$ for the supported data. Freeze coefficients on a small fixed ball. The coefficient differences on that ball extend by cutoff with arbitrarily small $C^{0,\beta}$ norm since they are smooth and vanish at its center. Absorb by fact 2. Lower terms of the fixed operator cost $C\|Z\|_{C^1}$. These arguments apply with fixed charts and fixed cutoffs, independent of the sequence.

In the source description of the coordinate equations [Gauge §2](../BoundarySpin/Gauge.md), expand the divergence by the chain rule for the smooth inputs. For the forward displacement $Z=o(1)$ in $C^{1,\beta}$ the system has the form
$$
       L Z=B(x)\partial^2 Z+H(x)\partial(g-g_0)+f(x) ,
$$
where $L$ is the fixed linearized principal system up to smooth identifications, $B=o(1)$ in $C^{0,\beta}$, $H$ bounded in that norm and $f=o(1)$ uniformly. Indeed coefficients are smooth functions of $x,Z,\partial Z,g$ and the finite-rank pairings. Terms without second derivatives of $Z$ or first derivatives of the change vanish at the original data after subtracting the reference equation. Multiply by a fixed cutoff and commute it through, at a cost $o(1)$ in supremum norm. Estimate by (4) and absorb the small principal term. This gives $\partial^2 Z=o(1)$ in local BMO. There is no boundary estimate here. For the preliminary collar change use a cutoff inside the annulus where its equation holds, as in [Collar](../BoundarySpin/Collar.md), and for the full gauge work only in compact interiors of $D_*$. Taking inverses and then metric pullbacks preserves the resulting small BMO bound on the metric derivatives by facts 1 and 2 and the chain rule. In subtracting the reference, its coefficients and derivatives are smooth and the maps converge in $C^{1,\beta}$.

Thus $\partial v=o(1)$ in local BMO, since $m_*$ converges smoothly. For a cut-off component $f$ of this derivative use
$$
                        \|f\|_3^3\le C\|f\|_{\rm BMO}\|f\|_2^2 ,
$$
the usual interpolation inequality, for example [Theorem 2.5 here](https://arxiv.org/abs/2303.01981) with $p=2,q=3$. This proves (3). The argument uses BMO for interpolation, not as a general replacement for $L^\infty$ in a Lipschitz commutator estimate.

## 3. The smooth residual

The Einstein tensor density
$$
                  \mathcal E(g)^{ab}=\sqrt{|\det g|}
                                      \operatorname{Ein}(g)^{ab}
$$
of the comparison satisfies, locally,
$$
               \|\mathcal E(m_*)\|_{C^0}=o(E).                   \tag{5}
$$
Indeed as a distribution on fixed compact interiors it is $O(E^2)$ against $C^k$ tests for a fixed finite $k$. For $m$ this follows from the curvature expansion in [Comparison §1](../MeanStress/Comparison.md), also with algebraic mean-metric factors. In detail, average a fixed test first. In the Taylor remainder of $\mathcal E(m+r)$ about $m$, one derivative of the test suffices and the bound follows from (8) in Comparison. The linear term averages to zero. The difference from $m_*$ costs $O(E^2)$ in finite distribution order by the two bounds of (7) there. The first variation transfers its derivatives to the test, and the nonlinear remainder is estimated in divergence form. For instance $k=4$ suffices. The comparison has uniform smooth bounds of every fixed order. To see (5), smooth this residual at radius $E^\theta$ with a compactly supported kernel of integral one cancelling moments through an arbitrarily large fixed order $M$. The smoothed part costs $O(E^{2-(4+k)\theta})$, and the error is $O(E^{(M+1)\theta})$. Choose $0<\theta<1/(4+k)$ and then $(M+1)\theta>1$.
