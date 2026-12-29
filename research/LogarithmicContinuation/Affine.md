# Preservation of regularity at an affine cut

**Corollary.** In the compact smooth rotating mean-zero horizon situation of [Degenerate collar](../DegenerateCollar/README.md), retain the non-gradient condition and drop the strict angular inequality. Suppose the spacetime metric is locally of [class $\mathcal C_\beta$](Regularity.md) along the horizon for some $0\le\beta<3/2$. Then the affine generator is Killing on a collar and the closure torus of the projected stationary flow acts there. In particular a nontrivial circle commuting with the stationary field exists on the collar. There is no arithmetic hypothesis.

The assumption concerns the metric. The original smooth cuts need not be of the same class. We give the details because loss of regularity in the choice of cuts or the transverse scale could invalidate an application of [the cylinder theorem](Cylinder.md).

## 1. The horizon and the two fields

Increase $\beta$ if necessary so $1<\beta<3/2$. Use the operations of [Regularity §1](Regularity.md). The horizon $\mathcal H$ is totally geodesic by vanishing of its null second fundamental form. Thus about each point it is the image of its tangent hyperplane under the spacetime exponential map restricted to a small neighborhood of zero, and is of class $\mathcal C_\beta$. The induced torsion-free connection on it, defined by ambient covariant differentiation of tangent fields, is also of that class. Its exponential map is locally the restriction of the ambient one.

Use first a *smooth* affine cut and affine generator $U$ from [Preparation](../DegenerateCollar/Preparation.md), with smooth stationary time $u$ there. Thus $T u=Uu=1$, $[T,U]=0$, and $S=T-U$ acts on each cut as the same isometric flow in the identification with a fixed compact Riemannian cut. The ambient extension of $U$ in smooth Gaussian null coordinates is Killing to all orders along $\mathcal H$. In particular the first jet obeys Killing transport along tangent directions on $\mathcal H$. This follows by differentiating the Killing equation and its cyclic permutations, since the equation and its first derivatives vanish there. Thus the restrictions of $T,U,S$ are of class $\mathcal C_\beta$ by solving the jet ODE along coordinate segments of $\mathcal H$. This uses the smooth infinite-jet result only.

## 2. A regular affine cut

First obtain a time function $u_0$ on $\mathcal H$ of class $\mathcal C_\beta$ with $Tu_0=1$. The smooth stationary product makes the orbit map a trivial principal $\mathbb R$-bundle over a compact quotient. Small local sections of the indicated class exist by the flow box construction. They give charts of that class on the quotient, since the transition times are found locally using the flow and implicit function theorem, with the relevant finite times covered by finitely many flow boxes. Each section defines a local stationary time on its saturation. Combine them by an invariant partition of unity pulled back from the quotient. Such a partition is obtained by finitely many products of [the one-variable cutoffs](Regularity.md#3-a-genuine-nonanalytic-class-and-the-role-of-the-normal) followed by division by the positive sum.

The closure torus of the $S$ flow acts smoothly on $\mathcal H$ by its action on the smooth compact cut and the identity on $u$. This action commutes with $T$ and preserves the connection of §1. Indeed $\mathcal L_S g$ and its first derivatives vanish along $\mathcal H$, so the Lie derivative of the ambient connection vanishes there by the connection variation formula. Restrict to tangent directions and then take the smooth closure. This argument does not require an isometric action on any spacetime neighborhood.

The pullbacks of $u_0$ by the torus satisfy (1) of [Regularity](Regularity.md) locally with **uniform** constants. To see this, near any center $p$ each group element $a$ acts by
$$
 a(q)=\exp^{\mathcal H}_{a(p)}\big( da_p\,(\exp^{\mathcal H}_p)^{-1}(q)\big).
$$
The center images range over a compact set, the differentials are uniformly bounded, and the exponential map is of the indicated class jointly in base point and velocity. Use finitely many charts and a uniform small ball of velocities. The composition estimates apply uniformly on these compact subboxes. Integrate over the torus to get a time $\widehat u$ of the class with $T\widehat u=1$ and $S\widehat u=0$. Hence $U\widehat u=1$. The zero slice is a compact spacelike cut, transverse to the stationary flow and to the null generators. It is a bounded graph over the original affine slice, since $\widehat u-u$ is constant on those generators and smooth on their compact space.

Changing the affine slice in this way does not change the non-gradient condition. On $\mathcal H$, $\nabla_V U=\omega(V)U$ for tangent $V$, with $\omega(U)=0$. This form is invariant along $U$ because $U$ preserves the induced connection and itself. Hence it pulls back from the generator space, and $X=-2\omega$ on the new cut gives the same one-form there. The cut metric is likewise unchanged under identification along generators.

## 3. Gaussian null coordinates and the rescaling

Use the new cut, its $T$-translates and the flow of $U$ on the horizon. The null initial vector at each point normal to the cut with $g(U,\partial_r)=1$ is determined by nonsingular algebraic operations in these data. The geodesic construction gives coordinates of the class and thus metric coefficients of the class, uniformly on compact subboxes. In these coordinates the same smooth jet induction of [Preparation](../DegenerateCollar/Preparation.md) applies because the cuts are stationary and $U$ remains affine. In particular the $u$ derivative of the new metric is flat at $r=0$.

The intrinsic field $K$ on the section given by [Dunajski–Lucietti](https://arxiv.org/abs/2306.17512) is Killing, therefore of the class in the new charts. Its positive scale $\Gamma$ satisfies $d\Gamma=K^\flat-\Gamma X$, so solve this ODE on coordinate segments to see that $\Gamma$ has the same regularity. We have avoided estimates for high derivatives of solutions of the elliptic equations used to produce the original affine time and scale.

Now $r=\Gamma\rho$ preserves the class. Parallel transport from zero does also. All apparent divisions by powers of $\rho$ in the [rescaled frame and curvature](../DegenerateCollar/Curvature.md) are smooth divisions by that coordinate, as verified there. For example curvature components can be computed first in the ordinary parallel frame and multiplied by integer powers of $\rho$. Smoothness of the rescaled components implies the required vanishing of the ordinary components before any division. Thus $W$ is of the class through zero and flat there. By Taylor's formula on a finite cover,
$$
 |W|\le C\left(C|\rho|\log(e+j)^\beta\right)^j\qquad(j\ge1).
$$
Take $j=\lfloor\exp(c_1|\rho|^{-1/\beta})\rfloor$ with $c_1>0$ sufficiently small. This gives the first bound of [Cylinder (1)](Cylinder.md). For the other bound pull $W$ back by the time-$t$ flow of $K/c$ on the section, keeping $\rho$ fixed. The flow, its first differential and its inverse are of the class jointly for small $t$ and section coordinates. Differentiate in $t$ at zero, with uniform constants on the finite cover. This gives exactly the $Z^j$ bound there, including the actions on all cut indices.

The cylinder theorem proves that the affine generator extends as a Killing field. Stationarity then makes $S$ Killing, and continuity gives the whole rotation closure acting on the collar. The construction works on either side of the horizon. Standard stationary saturation gives a uniform exterior collar when the cut is embedded in the stationary quotient as in the smooth compact theorem.
