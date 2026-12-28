# One-horizon rod rigidity from the five-dimensional vacuum Einstein equation

Use doubled Weyl coordinates $(y,x)=(2\rho,2z)$ on $y>0$. There is one horizon $[0,h]$, with $h=0$ denoting an extremal end. There can be arbitrarily many, but finitely many, axis intervals on each side. Use $2\pi$-periodic angles, a time coordinate normalized at infinity and the indicated primitive representatives in the rotation lattice. Put a side with a corner on the left if possible. When both sides have corners, put the one with the larger lapse at its outermost corner on the left. This is a choice of orientation of the harmonic conjugate. Now take the left and right asymptotic generators as $e_2=(0,1)$ and $e_1=(1,0)$.

## Result and its scope

The only possible lists in increasing $x$ are
$$
 e_2,\ H,\ e_1 \qquad\text{and}\qquad e_2,\ e_1,\ H,\ e_1 .
$$
The absolute determinant across the horizon is therefore 1 or 0. The statement permits either spin or both to be zero. In particular there is **no** $L(p,q)$ horizon for $p\ge2$ in this class.

There is a stronger obstruction at the level of the selected Gram-slope tests. Under the product-cone models of §7 and the proper radial metric with the conformal factor normalized at infinity, the Gram-slope obstruction says that **an angle greater than $2\pi$ is necessary** for any other diagram. The excess must occur on one of at most three finite axes, the first two from left infinity and the first from right infinity in the stated orientation. This is not a claim about a fixed orientation chosen independently of the lapse condition. In particular a positive deficit on the finite axis of a four-rod lens cannot balance it; the single-disc nondegenerate sign consequence of the prior balance polynomial is not claimed as a new result.

The [Lean theorem](Solution.lean) concerns the metric boundary value problem in [Statement.lean](Statement.lean) and its three vocabulary modules. It gives the above upper bound and a solution with the first list in each regime separately. It makes no existence assertion for the second list. The last step uses the angle-dependent version of [Rods.Admissible.cases](../VacuumLens/Rigidity.lean). Its specialization at unit angles is the upper bound used in the earlier spectral classification [rodDiagrams](../VacuumLens/Solution.lean). We derive the spectral hypotheses from the metric. In particular the field equations in the statement are all 25 components of the ordinary coordinate Ricci tensor of
$$
 A(dy^2+dx^2)+g_{ij}d\phi^i d\phi^j,\qquad \phi^0=T,\qquad \det g=-y^2/4 .
$$
There are no spectral data, twist potentials, prescribed mass coefficients, ansatz for a soliton or assumptions on rationality in the boundary problem. The exclusion uses the Killing block of the full Ricci equation (Reduction.lean); the two metric witnesses check all 25 components, including the base and mixed components.

The application to spacetime uses the standard geometric reduction on paper. Take the regular asymptotically flat stationary biaxisymmetric vacuum exterior of [Lucietti–Tomlinson](https://arxiv.org/abs/2008.12761v2) (LT, §§2–3, 5 and Appendix B), with the punctured orbit space of [Figueras–Lucietti](https://arxiv.org/abs/0906.5565v4) (FL, §§2.1–2.2) for a degenerate horizon. We use a globally hyperbolic domain of outer communications, a complete stationary field commuting with the two axial fields, a spacelike section with the flat end and a single connected smooth Killing horizon with compact non-toroidal section of positive finite area. The regular orbit space has no exceptional orbits. Use the differentiated asymptotic falloff of LT (199)–(200) with smooth polar factors. Smooth axes and corners have the standard periods and adjacent axis vectors form an integral basis. The existence of the global circular Weyl chart, the derivation of its boundary conditions from smooth spacetime geometry in §3 and §7 and the identification of the horizon topology are outside the Lean theorem. The formal proof starts at those chart conditions. For topology, attach the two solid tori at the ends of the horizon orbit interval. Their meridians are the adjacent primitive directions. The three possibilities are $S^3$, $S^1\times S^2$ and a lens, as given by [Hollands–Yazadjiev](https://arxiv.org/abs/0707.2775v2) (HY), Proposition 2. This applies also to the two ends of the compact section represented by a puncture.

## Prior work and the exact formal delta

[Lucietti–Tomlinson](https://arxiv.org/abs/2012.00381v2) treated one finite axis, giving analytic obstructions in two singly spinning configurations and numerical evidence for the general doubly spinning case. The [IRSI algebraic proof of 26 October 2026](https://irsi.ai/notes/physics-black-lens/proof.html) excludes the positive-length four-rod necessary system at balance equality for real $n\ge2$, with the negative integer windings obtained by angular reflection. Its published scope is algebraic rather than a kernel proof of the geometric reduction. [Medrov, PC-3473, d6d3a1d1](https://github.com/Medrov/PC-3473/tree/d6d3a1d137201604637eaf5cded299fe4549a944) reports a checked formal proof for the nondegenerate $n=1$ capped four-rod system, starting with real boundary data; the supplemental result dispenses with the left residue sign. [James Brofos, 5d-vacuum-black-holes, 4c665cd4](https://github.com/JamesBrofos/5d-vacuum-black-holes/tree/4c665cd4dcad3f48fccb4186841bcd5d05996775) reports a checked classification for arbitrary finite signed/balanced nondegenerate rod data, excluding lens horizons and extra axes, and bare strict positivity of the Lucietti–Tomlinson balance polynomial for all nonzero integer windings. Those results predate the repository's spectral classification [#1769](https://github.com/tomato414941/truth-mines/pull/1769); neither nondegenerate classification nor bare balance-polynomial positivity is claimed as new here. Brofos also gives isometry statements from published geometric inputs and a real-transport entrance whose input includes two characteristic solutions, cut determinant behavior, infinity pairing, divided limits and smooth-corner slopes; the general verification of those transport inputs is on paper, with a checked physical Tangherlini transport instance. The two external Lean repositories are cited for their stated theorems and verification reports; their builds have not been independently replayed here. [Sakamoto–Tomizawa, arXiv:2612.14969v2](https://arxiv.org/abs/2612.14969v2), §§IV.2, IV.4, V and VII, gives an ordered rank-one endpoint reconstruction for the Breitenlohner–Maison system and a congruence to Lucietti–Tomlinson boundary data. Their derivation requires endpoint convergence and reference-axis analytic continuation and explicitly leaves coincident endpoints and extremal horizons outside its scope. The present theorem starts with the specified differential and weighted-boundary hypotheses in the Weyl chart, proves the two real transports and their limiting data, including the corrected puncture jump and rational reconstruction (CorrectedFlow.lean and Transmission.lean), and handles the angle obstruction. No priority claim is made for the endpoint-factor formula in isolation.

[Armas, arXiv:2612.22142v1](https://arxiv.org/html/2612.22142v1#S7.SS1), Appendix S7.1 (the discussion of the scope of the vacuum obstruction), already extends the four-rod vacuum argument conditionally to a punctured horizon. The argument obtains its limiting auxiliary-system transport by a semicircle integration under uniform near-horizon derivative control, assumes that the published reconstruction applies on the open axes, requires positive finite mass and horizon area, and considers just one finite axis. Its investigations of further axis lists are non-exhaustive. This theorem allows arbitrary finite lists, derives the limiting transport and reconstruction from its own explicit chart and weighted current conditions, and proves the needed mass inequality instead of assuming a positive mass coefficient; the derivation of those chart conditions from general spacetime geometry remains outside the formal theorem.

The present formal delta is the derivation under the **full five-dimensional coordinate Ricci equation** hypothesis in the stated Weyl-chart boundary problem (using its Killing block for the exclusion) to the spectral classification, rather than requiring boundary transports, spectral matrices, signed residues or balance polynomials as input. The earlier #1769 already classified both horizon regimes at spectral level; the novelty of the puncture here is its analytic treatment in the metric-to-spectral implication. It includes the horizon puncture (zero segment length) with the arbitrary continuous angular profile and bounded remainder specified in Weyl.PolarBounds, and the obstruction under the selected opening inequalities in §7–§8: nonpositive angle excess on at most three named finite axes, not smoothness imposed on every axis. The proof also checks the full metric hypotheses, including all Ricci components, for the Tangherlini solution in the nondegenerate regime and the extremal equal-spin Myers–Perry solution in the punctured regime. These are spherical-diagram witnesses; a metric ring witness and isometry classification are not asserted. The companion [VacuumLens](../VacuumLens/Proof.md) keeps the mathematical unit-angle closed theorem and generalizes the algebraic step used here: the added angle arguments take Angles.smooth by default, so the expanded proposition specializes to the former one by simplifying the unit factors. The passage from an arbitrary regular spacetime to the formal chart and its explicit boundary hypotheses remains the paper reduction described above. See also [Armas](https://arxiv.org/abs/2612.22142v1), §S7.1, for the vacuum question alongside the charged minimal-supergravity construction.

The assumed mathematical data and their geometric sources are summarized below. All these inputs are part of the Lean chart theorem; their derivation from an arbitrary smooth spacetime is not asserted by it.

| Formal input | Geometric role and source |
| --- | --- |
| Weyl.Chart and Weyl.Vacuum | Circular doubled Weyl metric, area determinant and differentiable currents; the Ricci equation is the actual coordinate equation (§1; LT §§2–3). |
| Weyl.Asymptotic, TimeSlices | Differentiated flat-end Gram and current falloff, temporal condition and angular positivity, upper lapse bounds (§2–§3; LT (199)–(200), HY §§2–3). |
| SimpleKernel, AxialEnd | Constant primitive rod kernels, finite-rank regularized determinant, torus fixed points and unimodular junctions (§3, §4 and §7; HY Proposition 2, LT §§2–3). |
| PolarBounds | Rank-one singular term with continuous angular profile and a remainder uniformly bounded through both poles; the smooth Gaussian-null interpretation is the paper calculation in §3 (FL §§2.1–2.2). |
| orientation, period | Left/right convention and selected one-sided Gram slopes; physical openings require the extra normalized product-cone interpretation in §7. |

We give the argument in the same order as the mathematical dependencies.

## 1. Two identities of right currents

Define
$$
 q=g^{-1},\qquad F_y=U=y g_y q,\qquad F_x=V=y g_x q,\qquad D=U_y+V_x.
$$
Then $\operatorname{tr}U=2$, $\operatorname{tr}V=0$ by the area coordinate. For base indices $a,b,c$ and symmetry indices $i,j$, the possibly nonzero Christoffel families are, with $\alpha_a=A_a/(2A)$,
$$
 \Gamma^a_{bc}=\delta^a_b\alpha_c+\delta^a_c\alpha_b-\delta_{bc}\alpha_a,\quad
 \Gamma^a_{ij}=-g_{ij,a}/(2A),\quad
 \Gamma^i_{aj}=\Gamma^i_{ja}=(F_a)_{ji}/(2y).
$$
Consequently $\Gamma^\lambda_{\lambda a}=2\alpha_a+\delta_{ay}/y$. Direct contraction yields
$$
 2Ay\,\mathrm{Ric}_{ij}=-(Dg)_{ji},\qquad
 \mathrm{Ric}_{ai}=\mathrm{Ric}_{ia}=0,\qquad
 \mathrm{Ric}_{ab}=-\delta_{ab}\operatorname{div}\alpha+
 \frac{\delta_{ay}\delta_{by}}{y^2}+\frac{\Gamma^y_{ab}}y-
 \frac{\operatorname{tr}(F_a F_b)}{4y^2}.
$$
The cyclic block gives $D=0$ by vacuum and invertibility. Differentiating the two first-order metric identities and commuting mixed partials gives $y(V_y-U_x)=V+[U,V]$. This latter equality also holds with matter.

## 2. A scalar Mazur identity and a strict mass barrier

The angular metric in the interior of a regular spacetime is positive definite. A timelike direction would give a timelike rational direction and hence a closed timelike curve. A null direction in a nonnegative angular plane would generate either a closed null curve or an inextendible causal curve imprisoned on a compact torus, inconsistent with strong causality. This includes irrational slopes. Thus $q_{00}<0$ and $s=-1/q_{00}$ is the squared lapse. The stationary Killing field itself can be spacelike.

For a symmetric matrix $L$ and the unit time column $e$, put $z=Le+s L_{00}qe$. Then $z_0=0$, so
$$
 0\le z^tg z=(LgL)_{00}+s L_{00}^2 .
$$
Use $L=I$ to get $g_{00}+s\ge0$. The matrices $qF_a$ are symmetric since $yq_a=-qF_a$. With $v_a=(qF_a)_{00}$,
$$
 B_a=y s_a=-s^2v_a,\qquad
 \operatorname{div} B=s^2\left\{\frac1y\sum_a
  \big[(qF_a^2)_{00}+2s v_a^2\big]-(qD)_{00}\right\}.
$$
The projection with $L=qF_a$ gives nonnegativity even with the factor 2 replaced by 1. In vacuum $\operatorname{div}B\ge0$.

This is the scalar part of the $SL(3,\mathbb R)/SO(3)$ harmonic-map argument. With angular block $H$, $f=\det H$ and axial twists $\chi$, the positive determinant-one matrix is
$$
 \Phi=\begin{pmatrix} f^{-1}&-\chi^t/f\\-\chi/f&H+\chi\chi^t/f\end{pmatrix}.
$$
HY (45)–(50) imply $\operatorname{div}(y\nabla\Phi)=y\sum_a\Phi_a\Phi^{-1}\Phi_a$. Project onto entry 00 in the constant-comparison Mazur identity, take its logarithmic derivative and add $2\log(y/2)$. This gives $\operatorname{div}(y\nabla\log s)=(y/f)\sum_a\chi_a^t H^{-1}\chi_a\ge0$. The direct calculation above dispenses with any primitive for $\chi$.

Use $y=r b,\ x=h/2+rt,\ b=\sqrt{1-t^2}$ on $r>0,-1<t<1$ and write $S$ for $s$ in these variables. Then
$$
 \partial_r(r^2 S_r)+\partial_t(b^2 S_t)=\frac r b\operatorname{div}B\ge0 .
$$
Choose $a>0$ with $S\le1/2$ for $r<2a$. The function equal to $(\max(S+a/(2r)-1,0))^3$ on $r>a$ and zero otherwise vanishes on $a<r<2a$. It is twice differentiable and subharmonic by convexity. It is bounded above on every truncated strip and its uniform limit at infinity is zero. Apply the logarithmic cutoff comparison `Ernst.Prolate.comparison_at_infinity` in Core. It vanishes identically. In particular $s\le1-a/(2r)$ for $r>a$. This works without flux data at the axes or at a puncture. By continuity of $g$ at regular axis points, $g_{00}(0,h-X)+1\ge a/(2X-h)$ for large $X$. Thus any limiting coefficient of $1/X$ in that entry is strictly positive. We prove existence below.

## 3. From regular orbits to the boundary hypotheses

This section explains the input to the formal problem. A regular axis or a nondegenerate horizon interval has a constant primitive direction or horizon generator $n$ in the kernel and a nonsingular surviving block. Locally put that vector last. The row and column of $g$ on the vanishing line are divisible by $y^2$ with smooth even quotients, with the last diagonal quotient nonzero. Thus $U,V$ extend differentiably to the interval. At an ordinary turn use the two independent vanishing directions last, one possibly a corotating horizon generator. In smooth polar variables $R_1,R_2$ (Rindler radius for a nondegenerate horizon), the two corresponding columns of $g$ carry factors $R_1^2,R_2^2$ respectively. The mixed entry carries both. Division leaves an invertible smooth matrix in the squared radii. The current is a sum of a bounded regular term and conjugated logarithmic derivatives of these factors, multiplied by $y$.

Indeed $y$ is $R_1R_2$ times a positive smooth factor. In the two squared radii the height differs from its corner value to leading order by a nonzero constant times $R_2^2-R_1^2$ after normalizing the radial units. This follows by harmonic conjugacy on the two-dimensional base, as in LT (28)–(30). The determinant of the change from $(R_1,R_2)$ to $(y,x)$ is comparable in absolute value to $R_1^2+R_2^2$. For example, $\partial_{R_2}x=O(R_2)$ and $\partial_{R_2}y=O(R_1)$ by parity. Hence both $y\partial_y\log R_1$ and $y\partial_x\log R_1$ are bounded, and likewise for $R_2$. This proves the current bounds at the ordinary turns. At a fixed point of the torus its two rotation planes are spacelike and the nonvanishing stationary direction is timelike. The axis limit of $g$ there is $-r^2 e e^t$, where $r>0$. The exact slopes used there are given in §7.

For the puncture use FL (14)–(21), setting $C^2\sigma_0=1$ by choice of radial scale. Write $T$ for the matrix with columns the horizon generator $n$ and the two rotations, $r$ for the horizon radius variable of FL, $\theta$ for its angle. In the corotating frame,
$$
 G=T^t g T=
 \begin{pmatrix}r^2(-A_*+b^t\gamma b)&r b^t\gamma\\r\gamma b&\gamma\end{pmatrix},
 \qquad A_*=A_0(\cos\theta)+O(r),\quad A_0=\Gamma C^2>0,\quad b=k_*+O(r).
$$
Here $k_*$ is constant. The coefficients are smooth through the poles in $r,\cos\theta$. To form $b$ at a pole, divide the collapsing row of $\gamma$ and the corresponding entry of $G_{i0}/r$ by the same squared polar distance. The resulting matrix is invertible and the quotient extends by rotational invariance. The time column of $G^{-1}$ is $(-1/(r^2 A_*), b/(r A_*))^t$. Thus
$$
 [(rG_r)G^{-1}]_{i0}=-[\gamma(b+rb_r)]_i/(r A_*),\qquad
 [G_\theta G^{-1}]_{i0}=-[\gamma b_\theta]_i/(r A_*) \quad(i=1,2).
$$
The second expression is bounded since $k_*$ is constant. All remaining entries for the operators $r\partial_r,\sin\theta\,\partial_\theta$ are bounded by the same polar division.

Write $R=\sqrt{x^2+y^2}$ and $\theta_W=\arccos(x/R)$. Harmonic conjugacy gives $R=2r(1+O(r))$, $\theta_W=\theta+O(r\sin\theta)$ with smooth error factors, as detailed in [Part III](../VacuumLens/Proof.md). To make the endpoint uniformity explicit, near each angular pole divide the collapsing rotation column by its squared polar factor; the divided angular matrix is smooth and invertible, since the complementary rotation has positive length and the diagonal normalized collapsing coefficient is nonzero. For a factor $\sin^2\theta$ its weighted logarithmic derivative $\sin\theta\,\partial_\theta\log(\sin^2\theta)=2\cos\theta$ is bounded. The smooth change of radius has the form $R=2r(1+r f(r,\cos\theta))$ and the cosine difference has the factor $r(1-\cos^2\theta)$ with a smooth bounded coefficient. In the frames $r\partial_r,\sin\theta\,\partial_\theta$ and $R\partial_R,\sin\theta_W\,\partial_{\theta_W}$ the corresponding Jacobian is therefore the identity plus an $O(r)$ matrix, with the same uniform estimate at both poles. Multiplying the possibly $1/r$ current by this error leaves a bounded term, and the smooth angular coefficient changes by $O(r)$ under the coordinate change. This is the smooth-geometric calculation; the formal theorem only consumes the continuous K and uniform remainder in PolarBounds, not smoothness of K. With $t=x/R$ one obtains
$$
 K(t)=T^{-t}\binom{0}{-\gamma(0,t)k_*/A_0(t)},\quad n^tK(t)=0,\qquad
 U=\frac{2y^2}{R^3}K(t)n^t+O(1),\quad
 V=\frac{2xy}{R^3}K(t)n^t+O(1).
$$
Indeed $y\partial_y=(1-t^2)R\partial_R+t\sin\theta_W\,\partial_{\theta_W}$ and $y\partial_x=t\sin\theta_W\,R\partial_R-\sin^2\theta_W\,\partial_{\theta_W}$. The bounds are uniform up to both axes. Their traces of $g$ have finite one-sided limits which can differ. Extend $K$ constantly beyond the two endpoints. For $h>0$ take $K=0$. Values of the two currents at a cut can be assigned arbitrarily, for example zero.

The squared lapse is the negative Schur complement of the angular block. The same divisions show local boundedness up to all turns, and vanishing at a horizon interior point or at the puncture ($s=r^2 A_*$ there). Its limit at infinity is one. More explicitly, for $(y,x)/R\to(u,v)$ on the closed unit semicircle as $R\to\infty$, the Gram matrix with angular diagonals divided by $R$ tends to $\operatorname{diag}(-1,(1-v)/2,(1+v)/2)$. The current limits are $\operatorname{diag}(0,1+v,1-v)$ and $\operatorname{diag}(0,-u,u)$. Off-diagonal entries in angular columns tend to zero even after multiplication by $R$. These follow from LT (199)–(200) with differentiated falloff. In particular each angular column of $g$ carries its own polar factor $1\mp x/R$, with off-diagonal coefficients $O(R^{-1})$ after division and diagonal coefficient $R/2+O(1)$. Multiplication by $y$ bounds the logarithmic derivatives of the polar factors. Equivalently divide the two angular columns by $R(1\mp x/R)$ before inversion. The divided matrix has a uniformly invertible limit and its off-diagonal angular columns are $O(R^{-2})$, also after the weighted derivatives. This verifies the stated rates including at the axes.

## 4. The regular rod and the real Belinski–Zakharov transport

From here on the calculations only use the stated boundary problem. At any open point of a rod write $G=g(0,x)$, $c=n/(n^tn)$, $P=cn^t$ and $U_0,V_0$ for the traces. Differentiating $y g(y,x+ay)$ and comparing the limiting derivative with the secant gives $(U_0+aV_0)G=0$ for all real $a$. Since $G+cc^t$ is invertible, $U_0P=U_0,\ V_0P=V_0$. The traces give $PU_0=2P,\ PV_0=0$. The commutator equation at $y=0$ gives $V_0=0$. Hence $V_x=U_y=0$ there. Dividing the commutator equation by $y$ and passing to the limit gives $-U_x=[U_0,V_y]$, whence $PV_y(I-P)=0$ by $U_xP=U_x$.

Let $D(P,z)=I+(z-1)P$. The derivative of $t^2 P g(1/t,x)$ is $-t P(U(1/t,x)-U_0)g(1/t,x)$ and tends to zero. Thus $P g(y,x)/y\to0$. In $D(P,1/y)g D(P,1/y)^t$ only the $cc^t$ term remains to be determined. The determinant is $-1/4$, affine in that coefficient with limiting slope $\det(G+cc^t)\ne0$. Consequently
$$
 D(P,1/y)g(y,x)D(P,1/y)^t \longrightarrow G+(\lambda/4)cc^t,\qquad
 \lambda=-1/\det(G+cc^t).
$$
Since $U$ is bounded along compact axis segments, set $I(x)=\int_0^x U(0,z)\,dz$. On each rod define
$$
 b(x)=c-(1-P)(T_0+I(x)/2)c,\qquad
 X(x,k)=-I_3+(b(x)+(k-x)c)n^t .
$$
Here $T_0$ is a constant matrix chosen below. Then $n^tb=1$, $U_0=2(c-b')n^t$, $\det X=k-x$, and $b$ has finite limits at both ends of each finite interval. These constructions include the horizon interval.

Fix $k$ off all cuts. In each of the two directions $\sigma=\pm1$ use $0\le s\le1,\ u=1-s,\ t=u^2,\ D=1+t^2$ and half-arcs of radius $r>0$,
$$
 (y,x)=(2rt/D,\ k+\sigma r(1-t^2)/D).
$$
The real spectral root is $-2\sigma r/D$ in doubled units. The angular and radial coefficients are
$$
 a=\frac{2u}{D}(tU+\sigma V),\qquad b_r^*=\frac{U-\sigma t V}{2r}.
$$
Direct differentiation gives
$$
 \partial_s b_r^*-\partial_r a-[a,b_r^*]
 =\frac{\sigma u}{r}(V+[U,V]-y(V_y-U_x))-\frac{2u}{D}(U_y+V_x)=0 .
$$
Pair the two connections on matrices by $\mathcal A(Z)=a_- Z+Z a_+^t$ and similarly $\mathcal B$. Solve $Z_s=\mathcal A(Z)$ with $Z(r,0)=g(r,k)$. The initial data satisfy $Z_r=\mathcal B(Z)$ by symmetry. On any compact interval of radii whose tips avoid the cuts, the radial equation holds through $s=1$. For instance subtract $\mathcal B(Z)$ from the radial difference quotient of $Z$. Its initial value tends to zero and flatness cancels the limiting forcing term uniformly in $s$, by continuity of the first derivatives. The linear Gronwall estimate gives the asserted derivative at the tip.

### Transfer at all exceptional radii

To control a possible puncture, put
$$
 W=\left(\int_{-1}^{x/R} K(t)\,dt\right)n^t,\qquad
 N=\left(\int_{-1}^1 K(t)\,dt\right)n^t .
$$
Set $W(0,0)=0$. Then $W^2=W_xW=W_yW=0$ and $U-2W_x,V+2W_y,yW_x,xW_y$ are bounded on compact boxes. The axis values of $W$ are $0,N$ in increasing order. Use $P_k=I_3-W/k,\ Q_k=P_k^{-1}=I_3+W/k$. There is no division by zero since zero is a cut. On either arc one has
$$
 a-\partial_s P_k=\frac{2u}{D}
 \left[t(U-2W_x)+\sigma(V+2W_y)
 +(D/r+2\sigma/k)yW_x-(2\sigma/k)xW_y\right].
$$
Thus the coefficient $Q_k(a-\partial_sP_k)P_k$ extends continuously by zero at $s=1$, jointly with every finite positive radius, including exceptional radii. Solve the corrected paired equation with the initial left and right factors $Q_k$ and $Q_k^t$. Multiplication by the two $P_k$ factors restores the original solution off the puncture. Continuous dependence gives a continuous corrected terminal pairing for all radii. This needs no radial derivative through an exceptional tip.

At a regular tip the radial equation has frame $X(k+\sigma r,k)$, as one checks using $b'$. Its corrected version is $Q_k(0,k+\sigma r)X(k+\sigma r,k)$. Hence the change from one interval to the next at $i$ is
$$
 X_{\rm before}(i,k)^{-1}\,C_i(k)\, X_{\rm after}(i,k).
$$
Here $C_i=I_3$ except at a puncture, where it is $I_3+N/k$ in increasing order and $I_3-N/k$ in reverse order. All changes have determinant one. Starting from either infinity, multiply the current frame on the right by the inverse ordered product of changes so far. The resulting corrected frame matches at each cut by cancellation. It is invertible at every tip with $r>0$. Continuity therefore propagates the same constant pairing across the entire finite list of exceptional radii, even if both tips meet cuts simultaneously.

## 5. Fixing the two normalizations

Let $P_-,P_+$ denote the coordinate projections onto the two asymptotically collapsing circles. In the paired solution multiply on the left by $D(P_-,1/r)$ and on the right by $D(P_+,1/r)^t$. The conjugated current limits are unchanged by §3, including the terms amplified by $r$. With the corresponding free-circle projection $P_{\rm free}$ the limiting angular coefficient is
$$
 \frac{4u^3}{1+u^4}P_{\rm free}.
$$
Its integral is $(\log 2)P_{\rm free}$, so the limiting transport is $I_3+P_{\rm free}$. The rescaled initial metric tends to $\operatorname{diag}(-1,1/2,1/2)$. The terminal value therefore tends to $\operatorname{diag}(-1,1,1)$ by continuous dependence. Here and below the joint limits with $s$ varying over the closed arc give uniform convergence by compactness.

At a regular tip the exact formula
$$
 D(P,1/r)X(k+\sigma r,k)=-I_3+(b(k+\sigma r)-\sigma c)n^t
$$
cancels the growing or vanishing direction. For large $r$ the uncorrected pairing at the tips is $X_- C X_+^t$ for a constant $C$. The preceding calculation says that
$$
 \begin{pmatrix}-1&0&p\\0&-1&f\\0&0&1\end{pmatrix}
 C
 \begin{pmatrix}-1&q&0\\0&-1&0\\0&g_*&-1\end{pmatrix}^t
 \longrightarrow \operatorname{diag}(-1,1,1).
$$
These are the scaled frames, with the time and free components of each $b$ denoted by $(p,f)$ and $(q,g_*)$. Reading first entry $(2,1)$ in zero-based indices, then $(2,0),(0,1)$, then the diagonal, gives
$$
 C=\begin{pmatrix}-1&0&c'\\d'&1&e'\\0&0&-1\end{pmatrix},
 \qquad p\to-c',\quad q\to d',\quad f-g_*\to-e'.
$$
The derivatives of the four potentials tend to zero by the axial current limits. Fixed translations of $k$ thus preserve the three limits. The two columns of $T_0$ on the two asymptotic axes allow independent translations of the two pairs of components. Choose them to annul the three limits, which makes $C=J=\operatorname{diag}(-1,1,-1)$ for every $k$. Individual convergence of the two free components has yet to be proved.

At small radius use $P=cn^t$ from the rod containing $k$ on both sides. The scaled currents converge to $2P,0$. Indeed $PU_0(I-P)=0$ along the rod and its normal derivative is zero. For $V$ use $V_0=0$ and $PV_y(I-P)=0$. These are precisely the terms amplified by $1/r$ in the conjugation. All other entries follow from $U_0P=U_0$, $PU_0=2P$ and continuity. Now the limiting transport on each side is $I_3+P$, by the same integral with $P$ replacing $P_{\rm free}$. By §4 the scaled terminal value is therefore $G+\lambda cc^t$.

Let $Y_-,Y_+$ be the products of changes from left and right infinity to the rod containing $k$, respectively, and $W_*=Y_-Y_+^{-1}$. The two limiting frames $L_\sigma=-I_3+(b(k)-\sigma c)n^t$ are invertible. Since $L_\sigma b=-\sigma c$ and $Gn=0$,
$$
 L_-(G-\lambda bb^t)L_+^t=G+\lambda cc^t.
$$
Cancellation gives
$$
 F_I=-Y_-^{-1}J(Y_+^{-1})^t=-G+\lambda bb^t,\qquad
 F=-W_*J=Y_- F_I Y_-^t,\quad F'= -W_*^{-1}J=Y_+ F_I Y_+^t .
$$
For the second and third identities use symmetry of the first. They hold for every real parameter off the cuts. In particular $F,F'$ are symmetric of determinant $-1$ and $F'=JF^{-1}J$. The construction needs neither complex continuation of a fundamental solution nor sufficiency of any algebraic moduli equations.

## 6. Recovering the end data

Each change has only a simple denominator $k-i$ from $X_{\rm before}^{-1}$. At a puncture the middle factor adds one more copy of $k$. The two lists entering $F_I$ are disjoint. Consequently every entry is rational with denominator dividing the product of the cut factors, counting the puncture twice. On each interval
$$
 \lambda=n^t F_I n,\qquad b=F_I n/\lambda,\qquad G=\lambda bb^t-F_I .
$$
In particular the metric and potentials on a rod are rational, and any entry with a finite endpoint limit differs from its limit by $O(|k-i|)$.

Use outward height $X=h-k$ on the left and $X=k$ on the right. On each side the matrix in the local order time, free, collapsing will be called $M$. The first moments at infinity can be obtained without integrating a twist to infinity. By §3, $X\lambda\to1$ and $b'=o(1)$, hence $b=o(X)$. Thus the last column $\lambda b$ tends to zero. Rationality gives a finite limit for $X\lambda b$, so $b$ has a finite limit and its time entry tends to zero in the chosen gauge. The same argument applied to $M_{01}$ and $M_{00}-1$ gives finite first moments $J_{\rm free},-\mu$, since both functions tend to zero. In particular $X(g_{00}+1)\to\mu$ and §2 proves $\mu>0$ on the left. The free diagonal has polynomial part $-X+\mathrm{constant}$.

The inverse relation identifies the two masses and recovers the transverse second moment. For clarity write $\widehat M$ for the opposite matrix in its own local order, evaluated at $h-X$. The time entry of $M J\widehat M_{\rm common} J=I_3$ has off-diagonal products $o(X^{-1})$, so reflection gives equal masses. The cofactor between time and the opposite free direction contains $M_{01}M_{12}-M_{02}M_{11}$, with $M_{12}=O(1/X)$ and $M_{11}/X\to-1$. Restoring the signs of $J$ and the reflection gives $X^2 M_{02}\to J_{\rm opposite\ free}$ on the left and its negative on the right. This fixes all the asymptotic coefficients used in the spectral theorem.

## 7. Strict pole signs and the few required angle tests

For an open axis $n^t g(y,x)n\ge0$ by the time-slice condition, so §4 gives $\lambda>0$. At a pole $i\ne0$ in the outward coordinate approach from $X>i$. The adjacent rod is an axis. At a fixed point the limiting metric has rank one. At a horizon endpoint for $h>0$ it has rank at most one by continuity, since the adjacent kernels are independent. Thus $-\det(G+cc^t)=1/\lambda$ tends to zero. There is at most a simple pole, so the coefficient of $(X-i)^{-1}$ in $\lambda$ is strictly positive. The regular preceding factors in the product are invertible at $i$. By §5 the leading matrix is a positive nonzero dyad after congruence, since $n^t b=1$.

For the remaining pole at $X=0$, approach from the right again. If $X\lambda$ has a finite nonnegative limit, the finite one-sided limits of $G,b$ and invertibility of the preceding factors give a nonnegative simple coefficient in $M_{00}$ and no double coefficient. This is impossible. The sum of the simple coefficients of $M_{00}$ is $-\mu<0$ by §6, and all the other simple coefficients are nonnegative. Thus at $h>0$ the simple pole has strictly negative leading trace. At $h=0$ the adjacent axis has $\lambda>0$, forcing a genuine double pole with positive leading trace. This proves all signs without assigning a vanishing rate to the metric at a puncture.

At a corner of lapse $r$ the finite inverse time entry is $1/r^2$. Here is a way to see it using no slope condition. Passage through axes takes $e$ to itself since $X e=-e$ there. Thus the determinant of $M-r^2ee^t$ is $r^2(M^{-1})_{00}-1$. In the adjacent rod frame the corresponding matrix is the sum of a dyad with at most a simple pole and a matrix vanishing at least linearly by rationality. Its determinant tends to zero, since every term has at least two vanishing columns after expansion. On an outermost corner the regular limits of the tested time and angular rows also follow directly from §5. The rows $(-1,0,p)$ and $(0,-1,f)$ annihilate the limiting $b$, so the dyad contributes $O(|X-i|)$ to their pairings.

### Periods

Allow product cones at the turns. Write $a,b>0$ for the opening fractions in units of $2\pi$ on the rod in question and the adjacent rod, respectively. For smooth axes $a=b=1$. In the two polar planes at the turn the leading spatial metric is
$$
 dR_1^2+a^2 R_1^2d\phi_1^2+dR_2^2+b^2 R_2^2d\phi_2^2 .
$$
The leading doubled area and signed height difference are $2rabR_1R_2$ and $rab(R_2^2-R_1^2)$ with the sign chosen toward the first rod. Take an integral complement $v$ of its generator $n$ in the torus lattice. On that rod $R_1=0$, so
$$
 \frac{g(v,v)}{|X-i|}\longrightarrow \frac b{ar},\qquad
 \frac{1}{\lambda}=g(e,v)^2-g(e,e)g(v,v),\qquad
 |X-i|\lambda\longrightarrow\frac a{br}.
$$
The determinant formula follows by using $(e,v,n)$ as basis. Rationality and $g(e,v)\to0$ give $g(e,v)=O(|X-i|)$. Indeed the proper circumference-to-radius limits of the collapsing circles in these local planes are $2\pi a$ and $2\pi b$. This identifies $a,b$ as literal opening fractions only after the proper radial units are fixed by the conformal factor, normalized so that the asymptotic axes have their standard $2\pi$ periods. Rescaling A by a positive constant changes proper radii and absolute openings together while leaving the Gram slopes (and the ratio $b/a$) unchanged. The existential A in Weyl.Vacuum is not fixed by such a normalization in Lean. Thus the formal theorem is a statement about the specified slope data and angle fractions assigned to them; its interpretation as a statement about absolute physical opening angles uses the normalized product-cone model and the smooth asymptotic axes. The angle of a regular conical axis is constant along it, by the axis equation for the conformal factor (LT, §2). Equivalently, for the conical application assume these local product models with the same angle on the two ends of each tested rod. No assumption about distributional vacuum on a cone is made.

Only four one-sided slopes can be used. In order from left infinity take the first two finite axis opening fractions $\omega,\omega_2$ and from right infinity the first $\nu$. Ignore missing axes. At the leftmost corner $L$ use $(a,b)=(1,\omega)$ outward and $(\omega,1)$ inward. At the rightmost corner $R$ use $(1,\nu)$ outward. If the next endpoint $I$ after $L$ is another corner, use $(\omega,\omega_2)$ toward $L$. These are exactly the period tests in [Exterior.lean](Statement/Exterior.lean). They do not constrain the angles at further rods. At $L$ the adjacent primitive vector is $(1,n)$ for some integer $n$. Transport it across the first cut as in [Part V](../VacuumLens/Proof.md). In the original height variable $k$, the tested quadratic form is
$$
 (-e_1+(f+n(k-L))e_2)^t F(k)(-e_1+(f+n(k-L))e_2).
$$
Here $e_i$ are lifted to the angular plane. This equals $(k-L)^2\lambda$ on the finite axis. This explains the two tests on the same form, dividing by $k-L$ near $L$ and multiplying by $I-k$ near $I$. The limits follow from just the corresponding side of each corner. Rationality makes the required limits two-sided.

### Scale

Put $m=\sqrt\mu$. Divide all sites and $h$ by $\mu$, and use $D_0 M(\mu X)D_0$ with $D_0=\operatorname{diag}(1,1/m,m)$ in each local order. In the common order these two diagonal factors are reciprocal, so the inverse relation is preserved. The first mass coefficient becomes $-1$, the two spins are divided by $m^3$ and the two potentials at a corner become $p/m,f/\mu$. The leading dyads keep their signs and the neighbour form is divided by $\mu$. Thus all the slopes are preserved with their opening factors. Neither axis list changes. This proves the inputs to the generalized spectral classification directly from the chart.

## 8. Why deficits cannot balance an extra rod

We give the modification of [Parts V–VI of the spectral proof](../VacuumLens/Proof.md), using their notation in this section. In particular $\alpha,\beta$ are the time rows, $\xi,\eta$ the collapsing rows, $r,s$ the outer lapses, $P=p^2,Q=q^2$, $u=P-1+r$, $v=Q-1+s$. Parentheses are the signed inner products from the partial fractions. All ordinary corners give one positive coordinate each. The single negative coordinate comes from the horizon. At $h=0$ the two central slots have metric $\operatorname{diag}(1,-1)$ and position operator
$$
 Z=\begin{pmatrix}1&-1\\1&-1\end{pmatrix}.
$$
Thus $Z^2=0$ and $(a,Za)$ is a square. This is the resolvent representation of the double pole, including its simple part. It is important to keep the central square in every time moment. In particular the shifted right time sum at the leftmost corner $L$ includes the right central square divided by $X=h-L$.

Suppose all tested angles are at most one. With both sides occupied write $x=-L$, $y=R-h$, $Y=R$, $D=R-L$. With only the left occupied take $y=0,Y=h,D=X$ and omit terms referring to the right corner. At $L$ the residues and the inverse cofactor give
$$
 \xi_L^2=\frac1{\omega r},\qquad \eta_L^2=\frac r\omega,\qquad
 L_0=X\alpha_L^2=\frac{XP}{\omega r}.
$$
At $R$ the corresponding squares are $1/(\nu s),s/\nu$. Thus all four squares are as large as in the smooth argument. In the projection (1) of Part VI the available norm after deleting the opposite poles is at least $1/(P+\omega r)$, by testing the coordinate at $L$. The upper bound for the sum of the deleted squares is therefore at most $u/(1+u)$. The opposite bound follows likewise. Equations (2)–(4) still apply. Indeed the bound on the retained norm at the other end is now $1-r/\omega\le1-r$ in the estimate for the weighted sum. In particular $P<1$, also with only one side occupied by the time value at $L$.

In the basis $(e_2,(1,n))$ the angular derivative at $L$ has diagonal $-1/(\omega r),\omega/r$ and determinant $-1/r^2$ by the junction determinant. Hence its mixed term vanishes. In the original basis the 11 entry is $(\omega-n^2/\omega)/r$, and the inverse angular residue is
$$
 (r/\omega)(1,n)^t(1,n)-\omega r e_2e_2^t .
$$
Subtracting the 22 component of this residue in the inverse moment calculation of Part V yields
$$
 0\le (d-p\beta,d-p\beta)'=P-1+(\omega-n^2/\omega)r .
$$
The inequality uses orthogonality to $\beta$. Since $P<1$ and $0<\omega\le1$, integrality forces $n=0$. This already rules out a lens with one finite axis, for both spins without restrictions.

Put $u_*=P-1+\omega r$. Then $0\le u_*\le\omega u$. With both sides occupied the same projection at $R$ now gives
$$
 [B_0-pq(1+1/D)]^2\le u_*(Q+\nu s)\le u(Q+s).
$$
Thus (5) holds. In the projection for the spin $K$ the squared norm of the second test direction is $Q-1+\nu s\le v$. Equivalently use $(q(T+Y)-K)^2\le v[T(T+Y)-K^2]$, which also works for a vanishing test direction. The other projection uses $1-r/\omega\le1-r$. Hence (6)–(7) remain valid, including $Y/s<|K|\le T$. The time budget is $L_0+E+T=1-h$ with $E$ the actual remaining left energy. In (11) the only cost estimates needed are $L_0\ge PX/r$ and $T\ge YQ/s$, both preserved. In particular all bounds of (11)–(12) are unchanged.

### The correlated estimate at a second left corner

Delete the outer coordinates in the left signed space as in Part VI, §5. Denote the remaining squared norm of the angular test by $m$ and the reciprocal of the absolute time norm by $w_*$. Then
$$
 w_*=\frac{\omega r}{P+\omega r}\le w_0=\frac r{P+r},\qquad
 m=\frac\omega r-1-\frac s\nu B_0^2\le \omega N-(1-\omega),\quad
 N=1/r-1-sB_0^2.
$$
Omit both $B_0$ terms in the one-sided case. If the next endpoint is the horizon, $K^2\le m E(h+w_* E)$ is at least as strong as (8). With an occupied right side the contradiction in Part VI, §7 applies. With an empty right side the remaining configuration is the ring.

Otherwise the next left corner $I$ has lapse $\rho_*>0$. Now
$$
 k_I^2=\frac{\omega}{\omega_2\rho_*},\qquad
 d_I^2=\frac{\omega\rho_*}{\omega_2}\le u_* .
$$
The first formula is the inner slope from §7 and the second follows by the opposite cofactor and projection. Thus $\rho_*\le u$. Put $t=h-I$, $\Delta=t/\rho_*$ and $H_*=t+w_* E$. Using $t k_I^2\ge\omega\Delta$, the test at $I$ and its correlated version in (8)–(10) give
$$
 K^2\le m E H_*,\qquad \omega\Delta\le m H_*,\qquad
 (\omega\Delta-m t)H_*\le w_* K^2.
$$
In particular $m>0$. The factor $\omega$ on the left needs to be accounted for. Put $n_*=m/\omega$. The exact comparison is
$$
 \frac{\omega(1/n_*-u)}{w_*}
 =\frac{(P+\omega r)(1/n_*-u)}r
 \ \ge\ \frac{(P+r)(1/N-u)}r\ \ge\ d,\qquad d=D/r .
$$
Indeed $N-n_*\ge(1-\omega)/\omega$, $P+\omega r\ge1$, $r n_*\le r N\le1$ and $u\ge0$. These imply
$(P+\omega r)(1/n_*-1/N)\ge(1-\omega)r(1/N-u)$.
The last inequality in the display is (12), or its one-sided version in Part VI, §8.

Using $\Delta/n_*\le H_*\le u\Delta+w_*E$ and the correlated projection now gives
$$
 K^2\ge \frac{\omega(1/n_*-u)}{w_*}\Delta^2\ge d\Delta^2,\qquad
 K^2\le\frac{\omega w_*}{1/n_*-u}E^2\le E^2/d .
$$
For a single occupied side the lapse equations give $\Delta^2>T$ and $T+h\le d$, contradicting $K^2\le(1-r)T(T+h)$. With two sides the unchanged lapse equations give $\Delta^2\ge T(1-K^2/E)$ as in Part VI, §7. Use $Z_*=|K|/\sqrt d$ there. We have $dZ_*\le E$, $Z_*^2\ge T(1-Z_*)$, $dZ_*^2\le T^2$, $T\le d^2$. Thus $1\le T^{3/4}+\sqrt T$ and $T>(3/4)^4$, which implies $Z_*>2/5$. But then
$$
 1\ge T+L_0+E\ge T+T/d+dZ_*>T+2\sqrt{2T/5}>1 .
$$
This proves the classification for any two finite lists. The Lean proof uses the same strengthened inequalities in [Second.lean](../VacuumLens/Second.lean), with the final reduction in [FromMetric.lean](FromMetric.lean).

### Sign of the four-rod imbalance

Reflect the diagram to put its single finite axis $D$ on the right as in [Lucietti–Tomlinson](https://arxiv.org/abs/2012.00381v2), §2.2. For a lens, the result forces $\omega>1$ under the stated product-cone hypothesis. In the undoubled $z$ coordinate their (31) gives $c_D=1/\omega$. At $z_3$ the surviving block determinants have derivatives $h_D'=2r/\omega$ and $h_R'=-2r\omega$ from §7. Thus their residues are $r_D^+=-\omega/(2r)$ and $r_R^-=1/(2r\omega)$. In particular the quantity $C$ in (36)–(37) is strictly positive. This is a consequence for physical nondegenerate exteriors obeying the other regularity conditions. It asserts no sufficiency or global regularity for a solution of the finite algebraic system alone.

## 9. Existence checks and independent metric tests

There are two full metric witnesses in the Lean proof. For the segment take Tangherlini with $h=1$. Write $R_i=\sqrt{y^2+(x-i)^2}$, $H=1+R_0+R_1$. Then
$$
 A=\frac{H}{8R_0R_1},\qquad
 g=\operatorname{diag}\left(-\frac{H-2}H,\frac{R_1-x+1}2,\frac{R_0+x}2\right).
$$
For the puncture take the equal-spin extremal Myers–Perry metric with $(\mu,a,b)=(4,1,1)$ in the sign convention of [Myers](https://arxiv.org/abs/1111.1903), (1.66)–(1.68). Put $R=R_0$, $t=x/R$ and $v=(2,1-t,1+t)^t$. Then
$$
 A=\frac{R+2}{4R^2},\qquad g=\operatorname{diag}\left(-1,\frac{R+2}2(1-t),\frac{R+2}2(1+t)\right)+\frac{vv^t}{R+2}.
$$
Here $R$ equals the usual squared radial coordinate minus one. The generator is $(1,-1/2,-1/2)^t$, the polar profile is $(2,2(1-t),2(1+t))^t$, and $s=R^2/(R^2+4R+8)$. In both cases the proof checks all components of the Ricci tensor, the derivative identities, the time-slice conditions and the entire boundary data. See [StaticExterior.lean](StaticExterior.lean) and [RotationExterior.lean](RotationExterior.lean).

### Controls independent of the proof

From this directory run the following with assertions enabled. The reference versions are SymPy 1.14 and mpmath 1.3; these check suites also passed with SymPy 1.12 during the harvest.

~~~sh
python3 -B checks/check.py
python3 -B ../VacuumLens/checks/check.py
~~~

### Scope of the metric witnesses and angle checks

The two full spherical metric witnesses establish nonemptiness in their respective regimes, but their finite-axis hypotheses hold vacuously. No full corner-bearing VacuumExterior is constructed. The symbolic ring-face calculations in the checks below use the actual angular Gram restrictions of the singly rotating Emparan–Reall metric. In doubled height the two slopes are $a/r$ and $1/(ar)$, with $r^2=(1-\lambda)/(1+\lambda)$ and $a=r(1+\nu)/(1-\nu)$. The inward slope includes the stationary shift term. The spectral second limit uses the inverse surviving-block slope and the squared distance between the corners (AxisTest.lean, Rods.Balance.next). The local angle checks are not full metric exterior witnesses.

The [metric tests](checks/check.py) use second derivatives in native coordinates. Write $b$ for the diagonal base metric in these coordinates, $J_*=y\sqrt{\det b}$, $w_a=J_*/b_{aa}$, $f_a=g_a q$ and $D_*=\sum_a\partial_a(w_a f_a)$. The directly contracted five-dimensional Ricci tensor is tested against $2J_*\,\mathrm{Ric}_{ij}=-(D_*g)_{ji}$. The source missing from the vacuum lapse equation is
$$
 \sum_a\partial_a(w_a s_a)
 -s^2\sum_a w_a\left[(q f_a^2)_{00}+2s(q f_a)_{00}^2\right]
 =-s^2(qD_*)_{00}=2J_* s^2(q\,\mathrm{Ric}_{\rm Killing}\,q)_{00}.
$$

* Six Myers–Perry and four [Pomeransky–Sen'kov](https://arxiv.org/abs/hep-th/0612005) evaluations cover both sides of the ergosurface in both regimes. All 25 Ricci components, the current divergence and the lapse source vanish exactly. The Weyl Jacobian, commutator sign and positivity tests are independent. At two extremal horizons [polar.py](checks/polar.py) checks the entire closed latitude interval symbolically. The integrals of the polar profiles are $(9,9,-18)$ and $(64/9,-704/45,-512/135)$, agreeing with the mass and angular momenta in the respective conventions.
* For [Emparan–Reall](https://arxiv.org/abs/hep-th/0608012), (14)–(17), (23), [cones.py](checks/cones.py) checks the two metric slopes and the signed residue sum for symbolic parameters. At opening fractions $2/3,1,6/5$ it also compares with independent transfer products, including the inverse angular residue. Reversing the angle ratio fails in both unbalanced cases. There are six further exact Ricci tests and 66 rational tests of the comparison in §8.
* Optional diagnostic, not a claim or an input to the proof: [charged.py](checks/charged.py) uses the actual reference $L(2,1)$ metric and gauge field of [Armas](https://arxiv.org/abs/2612.22142v1), (2)–(4), (S1.20), (S1.26)–(S1.31). The antisymmetries and (S2.3) are checked through second order before imposing the soliton parameters. A numerical root estimate only locates the bracket for the charging cubic. Rational sign tests and outward-rounded intervals then give, at $(u,v)=(-2,-1/2)$,
$$
 0.00010981<\mathrm{Ric}_{TT}<0.00010982,\quad
 54.19<(D_*)_{00}<54.20,\quad
 0.0014205<-s^2(qD_*)_{00}<0.0014206.
$$
The time component of $\partial_\mu(\sqrt{-\det g_5}\,F^{\mu i})$ lies strictly between $-325$ and $-324$. The same four signs hold at $(-2001/2000,-1999/2000)$ outside the ergoregion. The independent Einstein–Maxwell and Maxwell–Chern–Simons residuals in (S2.21) enclose zero with widths below $10^{-48}$ at both points. These intervals test consistency at the two points. Maxwell stress contributes to the metric source. The Chern–Simons term balances a nonzero electromagnetic divergence and carries no separate metric stress. In particular the sign of the lapse divergence alone would not distinguish the theories.

The [spectral tests](../VacuumLens/checks/check.py) independently check the end identities and spin bounds on the two allowed types. For the charged lens the normalized squared spin exceeds $0.34059$ while the putative vacuum upper bound is below $0.000174$. None of the numerical tests is an input to the Lean proof.
