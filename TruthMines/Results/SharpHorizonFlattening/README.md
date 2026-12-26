# The sharp flattening constant from rotational horizon stability

Gabach Clément and Reiris, [*On the shape of rotating black-holes*](https://arxiv.org/pdf/1306.1019),
Theorem 2 (18) and the question immediately after it, ask for the sharp upper bound
on $R/(2L)$ obtainable from their stability inequality (6). Here $L$ is the
pole-to-pole meridian length and $R$ the greatest circumference of a rotation orbit.

**Answer.** The supremum is $\pi/\sqrt[3]{2}$ (approximately 2.49348).
The bound applies even after dropping the rotation term. It remains optimal
when witnesses must carry smooth nonzero rotational data. This improves the
previous $\sqrt{2\pi}$ and determines precisely what this stability test alone
can say about the conjectured extremal Kerr flattening. No assertion is made
that the examples embed in a stationary or vacuum spacetime, or that a
multi-horizon solution exists.

## Dictionary for the statement

In meridional coordinate $x$ the metric is $h^2 dx^2+r^2 d\phi^2$,
$ds=h\,dx$, $p=dr/ds$, with $\phi$ of period $2\pi$.
Positive speed, smoothness, odd polar germs and unit inward slopes ensure a
regular sphere. One may always take arclength, so the global extension
condition on $h$ imposes no restriction. The area measure is $hr\,dx\,d\phi$
and the Gaussian curvature is $-p'/(hr)$ with prime denoting $d/dx$.
For $S=j r^2 d\phi$, equations (3)–(4) of the source give the stability form

$$
Q[u]=\int \big[(r/h)u'^2-(p'+h r^3 j^2)u^2\big]dx\ge0,
\qquad J=\tfrac14\int j h r^3 dx .
$$

Equivalently, use the axial twist potential with derivative $2h r^3 j$
up to orientation. In the witnesses $j$ vanishes near both poles and is
nonnegative and positive somewhere inside. The tests in `Stable` include
every smooth axisymmetric probe. Conversely the continuous piecewise
$C^1$ tests are Lipschitz on the sphere, hence admissible by smooth
approximation in $H^1$ and averaging over rotations. The dictionary
and density explanation are external to Lean. The formal statement
uses the one-dimensional quadratic form itself.

## Proof

Fix a parallel at distances $D_-,D_+$ from the poles. On the two sides
use $u=t^{2/3}$ with $t=1+3|s-s_*|/D_\pm$. Since
$u_s^2+2uu_{ss}=0$ on each side, the integrand at $j=0$ is precisely
the derivative of $-pu^2+2ruu_s$. The pole terms and the derivative jump give

$$
4r_* (1/D_-+1/D_+)\le 2\cdot4^{4/3}.
$$

This proves the bound since $D_-+D_+=L$.

For sharpness put $a=\sqrt[3]4$, take small $e>0$, and set
$A=a/(1+2e)$, $y=1+\sqrt{x^2+e^2}$. Use the symmetric interval with
$y=a$ at both endpoints. Put
$r=A(4-y^3)/y$, $h=3y^2/B$, $v=y'B$. The smooth factor $B\ge1$
is one near the center. On the positive half interpolate $v$ from
$y'$ to $T=3y^4/[A(4+2y^3)]$ with increasing cutoff from $T=1$ to
$T=1+e$, then extend oddly. Both branches increase and the new one
dominates on the transition, so $v'\ge0$. Since $p=-v/T$, the caps are flat.

For $z=2v/(3y^3)$ direct differentiation gives

$$
(p+rz)' + h r z^2 = -\frac{4A(y^3-1)}{3y^4}v'.
$$

The right side is strictly negative at zero. Thus a small nonnegative
smooth bump $j$ there preserves the inequality even after adding $hr^3j^2$.
The ground-state square $(r/h)(u'-hzu)^2$ proves stability, with the
boundary terms $rzu^2$ cancelling at every join and vanishing at the poles.
Finally $r(0)\to 3a$ and $h\le3(1+|x|+e)^2$ gives $\limsup L\le6$.
The formal proof uses the corresponding finite inequalities for every
proposed smaller constant.
