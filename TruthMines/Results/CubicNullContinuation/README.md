# Unique continuation at a null-ruled torus with cubic bending

This package proves a one-sided unique continuation theorem for smooth systems in $2+1$ dimensions. The timelike initial torus can itself be foliated by null geodesics. The sign that gives continuation is imposed on the **far side** and can vanish to third order at the torus. No coefficient needs to be analytic or translation invariant.

## Statement

Write $s=(x,y)$ for the coordinates of the unit two-torus and $r$ for the transverse coordinate. Use any smooth real symmetric two-by-two matrix $M$, smooth $d$ and a smooth two-vector $V$, all periodic in $s$. Set

$$
P=\partial_r^2+\operatorname{div}_s(M\nabla_s),\qquad
L=\partial_r+V\cdot\nabla_s,\qquad Q=\partial_r M-dM .
$$

For a smooth finite array $u$ of wave unknowns and an independently sized smooth finite array $z$ of transport unknowns suppose both vanish for $r\le 0$. On $0<r\le R$, suppose $Q\ge\delta r^3 I$ and

$$
r^4 |Pu|^2+r^6 |Lz|^2 \le C\left(
|u|^2+r^2|\partial_r u|^2+
r^3\sum_i Q(\nabla_s u_i,\nabla_s u_i)+r^4|z|^2\right)
$$

for some $\delta,C,R>0$. Then $u=z=0$ for $r\le\varepsilon$ for some $\varepsilon>0$. This is exactly `Claim.continuation`. All fields are represented on the cover using smooth periodic functions. The argument is local in $r$ and arbitrary smooth extensions past a smaller working interval suffice.

For instance the hypotheses include errors bounded by

$$
|Pu|\le C_1(|u|+|\partial_r u|+r|\nabla_s u|+|z|),\qquad
|Lz|\le C_1(|u|+|\partial_r u|+|\nabla_s u|+|z|)
$$

on a sufficiently small collar. In the linearly bending case $Q\ge\delta r I$, even unweighted tangential derivative errors in the wave equation are allowed. The inequalities are pointwise. The actual conclusion concerns the fields, with no assumed Carleman, integration, well-posedness or unique continuation input.

## Why this case matters

Take $M$ Lorentzian. On a tangential null covector the multiple $dM$ disappears. Conversely if $\partial_r M$ has the indicated lower bound just on null covectors, one can take $d=\frac12\operatorname{tr}(M^{-1}\partial_r M)$ after adjusting the bound by a uniform frame constant. In a Lorentz-orthonormal coframe $Q$ has equal diagonal entries, and its two eigenvalues are half its values on $(1,\pm1)$. The Lean statement uses the full quadratic bound, so also covers matrices of other signatures.

A model is $M=\operatorname{diag}(1+r^4,-1+r^4)$, $d=0$, checked in `Solution.lean`. The torus at zero has two null rulings, a strictly negative second fundamental form on null tangents from the advancing side first appears at order three, and its second normal metric jet is zero. Arbitrary smooth periodic $O(r^5)$ perturbations preserve the hypothesis after shrinking. The latter observation allows dependence on **both** tangential coordinates.

* [Laurent and Léautaud, arXiv:2307.02155](https://arxiv.org/abs/2307.02155), Theorem 2.2, reviews strong pseudoconvexity. For a hypersurface containing null geodesics a local first-contact support on the requisite side cannot be strictly pseudoconvex. The partial analyticity results in their §3 require different coefficient hypotheses.
* [Chatzikaleas and Shao, arXiv:2201.06010](https://arxiv.org/abs/2201.06010), Theorem 1.8 and (1.10), use a generalized null convexity condition involving the **second** normal jet at conformal infinity. See also [Holzegel and Shao, arXiv:2207.14217](https://arxiv.org/abs/2207.14217), for the Einstein problem. In the flat boundary model above the second jet vanishes. The required strict null Hessian of a positive boundary defining weight would then fail at its maximum. These theorems use a different geometric setting. The advance here is a higher order sign criterion on a whole compact torus, with the corresponding anisotropic derivative control and transport coupling.
* In stationary vacuum rigidity, [Radu, arXiv:2609.23872v3](https://arxiv.org/abs/2609.23872v3), Proposition 4.2, obtains a smooth photon surface in the quotient by the spacelike stationary field at the interior boundary of a maximal extension. His §5 uses a nontrapping hypothesis. The estimate here is designed for compact components of such a boundary. It does not cover an arbitrary open piece of a timelike hypersurface.

## Proof

Use the average over the **whole** torus. For an integer $t$ large, put $p=r\partial_r u_i$, $a=rd$, $\ell=2t+1-a$. The radial wave flux for a scalar field $U=u_i$ is

$$
F_t(U)=2(p^2-\ell U p-r^2 M(\nabla_s U,\nabla_s U))+2t(2t-a)U^2 .
$$

Let $H_t(r)$ be the average of $t\sum_i F_t(u_i)+r^4|z|^2$. Completing squares with wave multiplier $t(2p-\ell U)$ and transport multiplier $r^2 z_j$ yields

$$
r H_t'(r) \le (2t+3)H_t(r).
$$

In detail, `Flux.lean` proves the pointwise identities including the angular divergences. The error from the angular derivatives of $d$ is bounded by a multiple of $r^3 |U||\nabla_s U|$. The available $r^3 Q$ absorbs it against a value square even for $Q$ of order $r^3$. `Bounds.lean` and `System.lean` give the common interval and parameter range. `Average.lean` differentiates the slice integral and cancels both angular divergences by periodicity. Smooth vanishing from the left forces $H_t(r)/r^{2t+3}$ to tend to zero at the origin for each fixed $t$, so $H_t\le 0$. Yet its cubic coefficient in $t$ is $4\int |u|^2$. Thus the wave field vanishes throughout a fixed collar. This leaves the nonnegative transport flux, forcing $z=0$ as well.

## Geometric scope

Here is the motivation for the cubic order. In a circular spacelike-Killing reduction $h=G-H^2 d\phi^2$, take the normal parallels to a closed geodesic of $G/H^2$. With $\nu$ their $G$-unit normal, $v$ the unit tangent, $\kappa$ the signed curvature and $p=\kappa+\nu\log H$, the optical Riccati equation is

$$
\partial_r(H^2p)=H^2(|v\Phi|^2+p^2),
$$

where $\Phi$ comprises the norm and twist potentials with the hyperbolic target metric. If both potentials are constant along the curve, $v\Phi$ can start at order one. Bending then starts at order three. In normal coordinates $h=N^2dr^2+g_{AB}\,ds^A ds^B$, the tangential matrix is $M=N^2(g_{AB})^{-1}$. A fixed smooth positive tangential density in the divergence can be removed by conjugation by its square root, producing only a smooth potential.

This application requires separate geometric arguments giving a uniform sign, the system of errors, and global periodic coordinates. Those arguments, continuation of a spacetime Killing field, and classification of the possible fronts are outside the formal theorem.
