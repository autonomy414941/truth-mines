# Rigidity of small stationary changes supported inside a trapped region

**Result on a physical black ring.** In the exterior of the Pomeransky–Sen'kov vacuum ring $g_0$ with $\nu=1/9$, $\lambda=667/1000$ and scale $R=1$ in [Durkee's convention](https://arxiv.org/abs/0812.0235), fix the closed base rectangle
$$
               [-.39,-.29]\times[-2.31,-2.11].
$$
Let $g$ be any smooth stationary Lorentzian metric with the same stationary vector $T=\partial_t$, equal to $g_0$ off the preimage of that rectangle. If $g$ is sufficiently close in $C^{0,\beta}$ for any one fixed $0<\beta<1$ and its Einstein tensor satisfies the dominant energy condition, then $g$ is isometric to $g_0$ by a stationary diffeomorphism equal to the identity outside a slightly larger region. In particular both circle fields extend, with their periods. This includes vacuum. There is no hypothesis on the block structure, volume, other symmetries, or size of any derivatives of $g$. The smallness threshold can depend on $\beta$ and the containing region.

This is the [trapped pocket](../TurningPocket/Region.md) in which there are stationary metrics arbitrarily close in $C^\infty$ with **no** global rotational symmetry commuting with $T$ and with nonzero compactly supported stationary scalar waves. Thus those metrics necessarily violate the dominant energy condition. The argument here also removes the block hypotheses of [Angular constraints](../BlockConstraints/README.md) for small changes with compact support as above.

## General theorem

Let the smooth stationary vacuum reference $g_0$ be given on $\mathbb R_t\times I_s\times M$, with $I$ an open interval and $M$ a manifold without boundary. Let $D\Subset I\times M$ be a connected smooth domain with compact closure and nonempty **connected** boundary, and $K\subset D$ compact. All spatial integrals are per unit of $t$ when spacetime densities occur. Assume

1. $T=\partial_t$ is Killing and $dt$ is temporal. The slices of $t$ are maximal on a neighborhood of $\overline D$.
2. $g_0$ is locally analytic in suitable charts, and $g_0^{-1}(ds,ds)>0$ on the product. The $s$-coordinate need only be smooth.
3. There is a stationary Killing field $Y$ of $g_0$ near $\overline D$ and a smooth stationary scalar $\alpha$ such that $Y+\alpha T$ is future timelike there. The future normal $n$ to the reference time slice has $dt(n)>0$.

Fix a positive background norm and the reference spatial volume $d\mu_0$ on $\overline D$, and a number $c>0$. For any smooth stationary $g$ equal to $g_0$ outside $K$, write
$$
   B=\operatorname{Ein}(g),\qquad
   J=\int_D |B|\,d\mu_0,\qquad
   D_c=\left(cJ-\int_D 2B(n,Y)\,d\mu_0\right)_+.                 \tag{1}
$$
The positive part is taken after integration. There are constants $\epsilon,C>0$ such that for $\|g-g_0\|_{C^{0,\beta}}<\epsilon$ a smooth stationary diffeomorphism $\Psi$ equal to the identity off a compact subset of $D$ satisfies
$$
                 \|\Psi^*g-g_0\|_{H^1(D)}^2+J\le C D_c .         \tag{2}
$$
The gauges constructed below tend to the identity in $C^1$ as the assumed norm tends to zero. In particular the first term is estimated **modulo** stationary diffeomorphisms. An arbitrary diffeomorphism of this kind applied to $g_0$ illustrates why a bound on the components in the original coordinates would be false.

For vacuum, $J=D_c=0$. When $Y$ **itself** is future timelike on $K$, one can take $c$ small so that $D_c=0$ under the dominant energy condition. Indeed $n,Y$ then remain uniformly future timelike there for $g$. On the cone of symmetric tensors nonnegative on pairs of future timelike vectors, evaluation on any fixed such pair is strictly positive except at zero. If it vanishes, perturb each argument separately and then both, with either sign, to see that every component vanishes. Compactness gives a uniform strict lower bound on unit tensors. This argument uses no field equation for matter.

## Proof

* [Gauge](Gauge.md) obtains a maximal slicing and a spatial divergence condition using two divergence-form equations. Hölder smallness of the coefficients suffices. A buffer estimate allows the change of coordinates to be cut off without a loss at high frequencies.
* [Constraint energy](Energy.md) proves a coercive estimate up to a compact error. It uses the vanishing first variation of the integrated constraints against a Killing field. Stationarity makes the quadratic contribution of **any smooth multiple** of $T$ negligible, even though such a multiple need not be Killing. This permits the variable pencil in assumption 3.
* [Elimination of the compact error](Linear.md) uses a distributional linearized vacuum limit. Analyticity is used only on the reference. A transport and local Holmgren argument treats the diffeomorphism kernel without assuming a hyperbolic gauge for the limit.
* [Extensions](Extensions.md) removes the maximality assumption and gives an alternative to the product sweep using a compact action on the spatial domain.
* [Application and checks](Ring.md) verifies all hypotheses in the rectangle, discusses prior work and gives tests.

There is no nontrapping assumption. The compact support here is a condition on the **entire change of metric**, including its invariant part. Vanishing of just a change in angular symmetry near the boundary would leave an additional boundary charge. We do not deduce that compact support from black-hole regularity or asymptotic flatness. These are conditional paper results for the five-dimensional problem. The proof also works in other spacetime dimensions at least three.
