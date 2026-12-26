# Relative closedness of Killing prehorizons in smooth stationary vacuum

**Theorem** (`local_prehorizon_closed`). Let $T$ be a Killing field on a smooth four-dimensional Lorentzian vacuum spacetime. In the open region where $T$ does not vanish, the set covered by local Killing prehorizons of $T$ is relatively closed. The formal statement is in arbitrary local coordinates adapted to $T$. It allows the surface gravity to vary between patches, including through zero.

## Relation to the literature

Chruściel and Galloway, [*Uniqueness of static black-holes without analyticity*, arXiv:1004.0513](https://arxiv.org/abs/1004.0513), Theorem 1.1, exclude prehorizons **whose union is closed** in an $I^+$-regular stationary domain of outer communications under the null energy condition. The paragraph after Definition 2.2 and Proposition 2.4 supply closedness for static and stationary axisymmetric vacuum in four dimensions. The result here proves that closedness using a single Killing field and the smooth vacuum equations. It does not require global hypotheses on the spacetime.

This addresses one obstruction to smooth black hole uniqueness. See Chruściel, Costa and Heusler, [arXiv:1205.6112](https://arxiv.org/abs/1205.6112), Conjecture 3.4. A prehorizon is an entire local null hypersurface tangent to the Killing field. An individual null orbit need not lie on such a hypersurface. The theorem does not imply a spacelike gradient at every zero of the Killing norm. Compare Radu, [arXiv:2609.23872](https://arxiv.org/abs/2609.23872), Lemma 2.2, and Alexakis, [arXiv:2612.32747](https://arxiv.org/abs/2612.32747), condition (E). The subsequent causal exclusion, symmetry extension and Kerr classification are outside the formal claim.

## Exact statement

[Statement.lean](Statement.lean) imports only the existing smooth metric, curvature and Killing vocabulary from [SmoothExtremalKerrUniqueness/Statement.lean](../SmoothExtremalKerrUniqueness/Statement.lean). In particular the hypotheses use the coordinate Ricci tensor, with a genuine Lorentzian signature condition and the Killing equation on an arbitrary open set $U$ in $\mathbb R^4$. No black hole structure or symmetry extension predicate from that package occurs in the claim.

Straighten the nonvanishing field as $T=\partial_t$. Write $X=g(T,T)$ and $\alpha=g(T,\cdot)$. At a limit of points on prehorizons, $X=0$ by continuity. Nondegeneracy lets us label and orient a transverse spatial coordinate $z$ so $c=\alpha_z>0$. This is the coordinate choice $g_{03}>0$ at the limiting point in the Lean statement. The slice $t=\mathrm{const}$ need not be spacelike.

A null hypersurface with $T$ tangent and null has normal $T^\flat$. Each immersed patch through the point is locally embedded and is the time saturation of a graph $z=h(x,y)$ in the slice. The three equations in `PrehorizonAt` are precisely

$$
X=0,\qquad \alpha_x+c h_x=0,\qquad \alpha_y+c h_y=0.
$$

Conversely these equations give a null hypersurface by local time translation, since $\mathcal L_T g=0$. A sufficiently small connected patch suffices for Definition 2.2. Even a $C^1$ graph satisfying the equations is smooth by iterating $h_i=-\alpha_i/c$ along the graph. All of the local requirements hold on a neighborhood in the plane. No common size of the initial patches is assumed.

For example $2\,dt\,dz+dx^2+dy^2$ has degenerate prehorizons $z=\mathrm{const}$ through every point. The flat metric $2\,dt\,dz-2\kappa z\,dt^2+dx^2+dy^2$ for $\kappa\ne0$ instead has just $z=0$ as its null locus for this $T$. Both examples meet the transversality condition. There is no assumption that the union has empty interior.

## Proof

**Horizontal system.** Put $H_i=\partial_i+A_i\partial_z$ for $i=x,y$, with $A_i=-\alpha_i/c$. The screen matrix $G_{ij}=g(H_i,H_j)$ is positive definite at the null point, hence nearby. Let

$$
s=-G_{12}/G_{22},\qquad d=\sqrt{\det G}/G_{22},\qquad L=H_x+(s+i d)H_y.
$$

Write $\omega$ for the twist one-form with the orientation in [TwistContraction.lean](TwistContraction.lean). For a frozen real parameter $k$ put

$$
Y_k=\left(X,\ \big(\partial_jX+k\alpha_j+i\omega_j\big)_{j=x,y,z}\right).
$$

[StationaryFrame.lean](StationaryFrame.lean) reuses the vacuum twist closure identity and the Lorentzian null-screen inequality. [Vekua.lean](Vekua.lean) proves $(dX+i\omega)(L)=bX$ for a smooth complex coefficient $b$. In the formula for $b$, the determinant difference is rationalized with the strictly positive denominator $\sqrt{-\det g}+c\sqrt{\det G}$. No division by $X$ occurs.

Differentiating the equation, using $d\omega=0$, produces terms proportional to $k$. [Discrepancy.lean](Discrepancy.lean) controls their coefficients by $X$, its horizontal derivatives and $d\alpha(H_x,H_y)$. The last quantity is controlled by the same derivatives and $\omega_z$. Keeping the transverse component of $Y_k$ is essential. [LocalBounds.lean](LocalBounds.lean) and [VectorSystem.lean](VectorSystem.lean) give, uniformly for nearby points and parameters,

$$
|LY_k|+|H_xA_y-H_yA_x|\ \le C|Y_k|.
$$

**Zero on a patch.** On a prehorizon graph the two horizontal derivatives of $X$ and the horizontal curl vanish. The twist formulas give $\omega=0$ there. Thus $Y_k$ vanishes pointwise with $k=-\partial_zX/c$, twice the usual surface gravity. The last component of $LY_k=0$ with $k$ frozen at the point, compared with differentiating the variable-parameter identity along the graph, gives $cLk=0$. As $k$ is real and $d>0$, it is locally constant. See [Gravity.lean](Gravity.lean).

**Radial lift.** Starting at a center $q$, lift every straight ray in the displacement plane $w=(w_1,w_2)$ horizontally. The resulting height $Z(q,w)$ is jointly smooth by a scalar local flow with rescaled velocity. Let $u$ be the restriction of $Y_k$ to the graph and let $v=(Z_1-A_x)+i(Z_2-A_y)$, evaluating coefficients on that graph. By ODE uniqueness this lift agrees with any given prehorizon germ at $q$. Hence $u=v=0$ near $w=0$ for such a center and its own value of $k$.

The radial identity $w_1\Re v+w_2\Im v=0$, differentiated in the two directions, converts the curl bound into a radial transport bound. [Pullback.lean](Pullback.lean) through [DiskBounds.lean](DiskBounds.lean) yield

$$
|\partial_1u+s\partial_2u+i d\partial_2u|\le C(|u|+|v|),\qquad
|D_wv[w]+v|\le C|w|(|u|+|v|).
$$

**Uniform propagation.** Use $w=r(\cos\theta,s_0\cos\theta+d_0\sin\theta)$ with $r=e^t$ and the coefficients frozen at the center in this change of variables. The code shifts the angular origin by $\pi$. The residuals in cylinder coordinates satisfy

$$
|a u_t+b_1 u_\theta+i u_\theta|^2\le a C r^2(|u|^2+|v|^2),\qquad
|v_t+v|^2\le C r^2(|u|^2+|v|^2).
$$

The real coefficients satisfy $a\ge1/2$ and $a_t+\partial_\theta b_1\le Cr$. Indeed $a=1$ and $b_1=0$ at signed radius zero. Compactness of one circle controls the indicated derivatives uniformly in the parameters, including the mixed derivative used to bound $\partial_\theta b_1$. See [PolarEquation.lean](PolarEquation.lean), [Uniform.lean](Uniform.lean) and [CylinderBounds.lean](CylinderBounds.lean).

In [HorizontalDisk.lean](HorizontalDisk.lean) take $B=2(C+1)$, $Br\le1/2$, $r\le1$, $\tau\ge2C$ and $m=\tau(1-Br)$. With the real inner product define

$$
F=\langle u,i u_\theta\rangle+ma|u|^2+|v|^2,\qquad
S=-\langle u,i u_t\rangle+mb_1|u|^2.
$$

Expanding the residual squares gives $\partial_t F+\partial_\theta S\le 2m F$. The mixed derivatives cancel. Thus $e^{2\tau(-t+Br)}\int F\,d\theta$ is nonincreasing, and zero sufficiently far to the left for any individual zero germ. At every fixed circle $\int F\,d\theta\le0$ for arbitrarily large $\tau$. Its coefficient of $\tau$ is at least $\frac14\int|u|^2\,d\theta$, so $u=0$ and the same inequality gives $v=0$. This requires no exchange of limits.

**Passage to the limit.** [Propagation.lean](Propagation.lean) gives a uniform neighborhood in the original displacement plane. The size depends on bounds on coefficients, not on the size of the given germs. [Limit.lean](Limit.lean) uses the continuity of $-\partial_zX/c$ and of the lifted fields to obtain $u=v=0$ on the limiting graph. Its height is the required witness. [Solution.lean](Solution.lean) exports the single claim.
