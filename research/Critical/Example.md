# The sign in a vacuum string

## 1. Gram test

Here assume $S$ never vanishes. Denote the coordinate field $\partial_u$ by $U$ whether or not it is already Killing. Let $G$ denote the $2$ by $2$ matrix of $g$ on $(U,S)$. Since $S\Gamma=0$,
$$
 \rho^{-2}\det G=\Gamma^2 F |S|_\gamma^2-B(S)^2,\qquad
 1-\frac{|B^\sharp_{\perp S}|^2}{c\Gamma d}
       =\frac{-\rho^{-2}\det G}{c\Gamma d\,|S|_\gamma^2}. \tag{1}
$$
The first identity is direct, and the second uses $c\Gamma d=|B|^2-\Gamma^2 F$. On annihilating covectors $q$ is a positive multiple of the inverse cut metric with the rank-one term from $B^\sharp_{\perp S}$ subtracted. Relative to that positive multiple its eigenvalues are one on the orthogonal complement and the left side of (1) on the distinguished line, when that line is nonzero. At equality the line is nonzero. Differentiating on this line at zero gives the sign of the derivative of $q$ on the kernel, since the form kills that line there. Thus (1) of the [theorem](README.md) is equivalent here to a nonpositive limiting scaled Gram determinant with strictly negative first $\rho$ derivative where the limit vanishes.

## 2. A periodic stationary flow on the section

Take mass-one extremal four-dimensional Kerr times a flat circle with coordinate $z$ of period $4\pi/\sqrt3$. This is vacuum, smooth across the future horizon in ingoing coordinates, with a compact $S^2\times S^1$ cut. For the product construction compare [Kunduri–Lucietti–Reall, around (52)](https://arxiv.org/abs/0705.4214). In Boyer–Lindquist notation with axial angle $\varphi$ of period $2\pi$, use
$$
 U=\partial_t+\tfrac12\partial_\varphi,\qquad
 S=-\tfrac12\partial_\varphi+\tfrac1{\sqrt3}\partial_z,\qquad
 T=U+S .
$$
The stationary field is timelike near the end. The generator $U$ has zero surface gravity and $S$ acts with period $4\pi$ and no fixed points. The end is Kaluza–Klein. It does **not** satisfy ordinary five-dimensional asymptotic flatness. The horizon form is non-gradient, for instance by the nonzero intrinsic rotation of the unboosted Kerr string in [(52)–(53) of the same reference](https://arxiv.org/abs/0705.4214).

Write $R$ for Boyer–Lindquist radius, $x=\cos^2\theta$ and $\Sigma=R^2+x$. The nontrivial Killing block entries are
$$
 g_{tt}=-1+2R/\Sigma,\quad
 g_{t\varphi}=-2R(1-x)/\Sigma,\quad
 g_{\varphi\varphi}=(1-x)(R^2+1+2R(1-x)/\Sigma).
$$
Taking the determinant on $(T,S)$, equal to the one on $(U,S)$, gives
$$
   \frac{\det G}{(R-1)^2}
    =\frac{R^2(x-1)+R(1-x)+x^2-3x}{6(R^2+x)} . \tag{2}
$$
At $R=1$ this is $x(x-3)/(6(1+x))$. It is nonpositive everywhere and vanishes exactly at the equator. At the equator its derivative in $R$ is $-1/6$.

To compare coordinates, start with a rotation-invariant cut and use the actual $U$ for Gaussian null coordinates. The constant-trace recutting preserves both axial and circle translations by uniqueness. The Killing fields $U,S$ therefore agree with the coordinate extensions in the theorem. On the horizon $g^{-1}dR=2U/(1+x)$, by inversion in ingoing coordinates. Thus $\partial_r R=2/(1+x)>0$ since $g(\partial_r,U)=1$. Replacing $R-1$ in the denominator by $\rho$ multiplies (2) by a smooth strictly positive function. At equality its derivative does not contribute. Neither does the angular change, since $d(\cos^2\theta)$ vanishes at the equator. Consequently the first derivative in (1) has the required sign on the exterior side. It reverses on going to the other side.

The example verifies consistency of the hypotheses with the full vacuum equations. It already has the symmetries. The theorem also applies to any smooth stationary vacuum horizon with these normalized data through first order, without imposing those symmetries on any open collar. The case of the physical asymptotically flat extremal doubly spinning ring has a strictly larger transverse ratio at some points and is not covered by this sign test.
