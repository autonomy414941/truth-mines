# Rod diagrams of paired vacuum monodromy matrices

For a positive-length horizon rod and separately for a horizon puncture, the exact set of normalized axis lists in the two-end spectral problem is
$$
 e_2,\ H,\ e_1 \qquad\text{or}\qquad e_2,\ e_1,\ H,\ e_1 .
$$
Here $e_1=(1,0)$, $e_2=(0,1)$. List axes in increasing Weyl height, put a side with a corner on the left when possible, and take the first nonzero component of each primitive direction positive. With two occupied sides put the larger outer lapse on the left. Choose the angular basis at infinity after this orientation. The absolute horizon determinants are 1 and 0. The classification concerns directions and order. It makes no assertion about which lengths occur.

**Formal scope.** The theorem rodDiagrams in Solution.lean is a set equality for two symmetric real rational matrix functions. The definitions in Statement.lean and Statement/Monodromy.lean test the endpoint divisor, signs of leading traces, determinant and inverse relation, asymptotics, corner limits and rotation lattice. The proof derives the rank-one factorizations and bounds and supplies four exact witnesses. The reduction from smooth spacetime geometry to these conditions is given on paper below.

**Geometric application.** Consider the five-dimensional setting of [Lucietti and Tomlinson, *Moduli space of stationary vacuum black holes from integrability*](https://arxiv.org/abs/2008.12761v2) (LT, especially §§2–3, 5 and Appendix B). Assume pure vacuum, asymptotic flatness, a complete stationary field, two commuting axial symmetries commuting with it, a globally hyperbolic domain of outer communications and a spacelike slice with the asymptotically flat end meeting the horizon in a compact section. Use the regular Weyl half-plane with finitely many rods, no exceptional orbits, smooth axes of period $2\pi$ and unimodular axis junctions. There is one connected smooth Killing horizon of finite positive area and non-toroidal compact section. In the nondegenerate case use the regular exterior of LT. In the degenerate case use the regular punctured Weyl exterior of [Figueras and Lucietti](https://arxiv.org/abs/0906.5565v4) (FL), §§2.1–2.2. Use the differentiated falloff of LT (199)–(204), with smooth polar factors.

**Geometric conclusion by the paper reduction in Parts I–IV.** The absolute determinant of the primitive axis vectors adjacent to the horizon is zero or one. In particular no horizon of lens type $L(p,q)$ with $p\ge2$ occurs. Indeed, crossing the horizon section gives a torus over an interval with the two primitive cycles collapsed at opposite ends. Attaching the two solid tori gives $S^1\times S^2$, $S^3$ or a lens according as the absolute determinant is zero, one or larger. See [Hollands and Yazadjiev](https://arxiv.org/abs/0707.2775v2) (HY), Proposition 2 and the discussion of rod structure.

**Prior work and companion extension.** [Lucietti and Tomlinson](https://arxiv.org/abs/2012.00381v2) considered one finite axis, proving two singly spinning cases and giving numerical evidence for the general doubly spinning case. The [IRSI argument of 26 October 2026](https://irsi.ai/notes/physics-black-lens/proof.html) proves the algebraic balance-equality obstruction for the nondegenerate four-rod system at both spins for $n\ge2$ (and $n\le-2$ by angular reflection). [Medrov, PC-3473, d6d3a1d1](https://github.com/Medrov/PC-3473/tree/d6d3a1d137201604637eaf5cded299fe4549a944) reports a checked boundary-data theorem for the nondegenerate $n=1$ diagram, with a supplemental two-residue-sign obstruction. [James Brofos, 5d-vacuum-black-holes, 4c665cd4](https://github.com/JamesBrofos/5d-vacuum-black-holes/tree/4c665cd4dcad3f48fccb4186841bcd5d05996775) reports a machine-checked nondegenerate classification of arbitrary finite signed balanced rod lists and strict positivity of the Lucietti–Tomlinson balance polynomial at every nonzero winding. The author also reports a geometric isometry implication with specified inputs and a real-transport route requiring transport data and analytic estimates in the general case, with a checked Tangherlini transport instance. These earlier results are not independently rebuilt here. [Sakamoto–Tomizawa, arXiv:2612.14969v2](https://arxiv.org/abs/2612.14969v2), §§IV.2, IV.4, V and VII, reconstructs monodromy from rank-one endpoint factors under endpoint-convergence and continuation assumptions, compares with the Lucietti–Tomlinson matrices, and explicitly leaves coincident endpoints and extremal horizons outside its analysis. The companion chart theorem supplies its own metric-to-spectral deduction and the puncture data under the stated chart hypotheses, rather than claiming the endpoint-product formula as a novelty. In particular the nondegenerate classification and the bare polynomial positivity are prior work, not novelties of [#1769](https://github.com/tomato414941/truth-mines/pull/1769) or this extension. [Armas](https://arxiv.org/abs/2612.22142v1), §S7.1 and reference [46], discusses extremal matching and tests more complicated diagrams numerically.

The existing closed claim Claim.rodDiagrams remains the same mathematical unit-angle specialization with both of its horizon regimes and four spectral witnesses. Its expanded definition changes syntactically because the added default arguments are Angles.smooth; simplification of unit angle factors, for example $1/(1r)=1/r$, recovers the previous period limits and balance equations. The generalized Angles, Rods.Admissible and Rods.Admissible.cases now allow the specified first/second opening fractions in $(0,1]$; the companion [WeylBlackLens](../WeylBlackLens/Proof.md) derives the needed spectral data from all 25 components of the coordinate five-dimensional vacuum Ricci equation, with no assumed transports or spectral data, handles the degenerate puncture with its general continuous angular profile, and uses the generalized obstruction on at most three selected finite axes. Its full metric witnesses are Tangherlini and extremal equal-spin Myers–Perry; only a spherical diagram is proved to occur at the metric level in either regime. The spacetime-to-chart reduction, including the normalization of the conformal factor at infinity and the product-cone interpretation of the selected Gram-slope ratios as absolute physical openings, is not part of that kernel theorem. No priority is claimed for the single-disc nondegenerate sign consequence of the prior balance inequality. This spectral angle generalization is an input to the companion metric theorem, not a separate priority claim. Only necessary equations enter; neither the converse to LT reconstruction nor the conjectures about redundancy of the moduli equations are used.

The time rows of the two matrices become timelike unit vectors in auxiliary spaces of index one. Removing a coordinate fixed by the outer period leaves less norm available for an angular momentum. A second corner would demand a larger spin by a correlated projection. With corners on both sides the inverse relation provides an additional cost at the far corner.

## I. Mass and scale

Write $g$ for the three-by-three Killing Gram matrix, with time first, and $H$ for its angular block. In the interior $\det g=-\rho^2$. The angular metric is positive definite. A timelike angular direction would give a timelike rational direction and hence a closed timelike curve. A null direction in a nonnegative angular metric gives a causal orbit imprisoned in a compact torus, incompatible with strong causality, including the case of an irrational direction. The same argument applies to the surviving circle on an open axis. The absence of angular causal curves does not require the stationary vector to stay timelike in the interior.

Set $f=\det H$ and let $\chi$ be the vacuum axial twists. The positive determinant-one matrix
$$
 \Phi=\begin{pmatrix}
 1/f & -\chi^t/f\\
 -\chi/f & H+\chi\chi^t/f
 \end{pmatrix}
$$
is the $SL(3,\mathbb R)/SO(3)$ harmonic map, distinct from $g$. By HY (45)–(50), $\operatorname{div}(\rho\Phi^{-1}\nabla\Phi)=0$. Use the Mazur identity with a constant comparison map. In matrix form this gives
$$
 \operatorname{div}(\rho\nabla\Phi)
 = \rho\sum_{d=\rho,z}(\partial_d\Phi)\Phi^{-1}(\partial_d\Phi).
$$
Equivalently, to project the trace identity onto the first entry, use constant inverse comparisons $\operatorname{diag}(t^2,1/t,1/t)$, divide by $t^2$ and let $t$ increase to infinity at a fixed interior point. Taking the logarithm of the first entry by the chain rule cancels the square involving $\nabla f$. Adding $2\log\rho$ gives
$$
 \operatorname{div}(\rho\nabla\log N^2)
 =\frac{\rho}{f}\sum_{d=\rho,z}(\partial_d\chi)^t H^{-1}(\partial_d\chi)\ge0,
 \qquad N^2=\rho^2/f .
$$

Write $\mu=8M/(3\pi)$ in units $G_5=1$. At infinity LT (199) gives $\log N^2=-\mu/(2R)+O(R^{-2})$ with the differentiated falloff, $R=\sqrt{\rho^2+z^2}$. Indeed $N^2=-g_{00}+g_{0i}H^{ij}g_{j0}$, and the angular factors cancel the apparent singularities at the two ends of the semicircle. The flux there tends to $\mu$. Smooth even extension on an open axis gives zero flux there. On the horizon $f$ has a positive finite limit in the open interval. The outward flux is $-2$ per unit $z$. Small arcs around the endpoints contribute zero in the limit. To see this in regular quadrant coordinates, the orbit conformal factor cancels between unit normal and line element. At an axis corner $\rho$ is a smooth positive multiple of the product of the two polar radii and $N^2$ extends positively and smoothly. At a horizon end take the square root $x$ of a regular horizon defining coordinate and the polar radius $y$ of the collapsing rotation. Smooth nondegeneracy and the elementary flatness expansion give $f=y^2 B$, $N^2=x^2 A$ with $A,B$ smooth and positive and the orbit metric uniformly comparable to the quadrant metric. These factorizations follow by extracting the squared angular radius from the collapsing row and column of the Gram determinant and using the simple zero of the corotating lapse. Thus $\rho\,|d\log N^2|=O(y)$ there. One can first approach the rods away from the excised arcs, then shrink the arcs. The nonnegative divergence therefore gives $\mu\ge2\ell_H>0$ where $\ell_H$ is the Weyl horizon length.

Rescale lengths to $\mu=1$. Use $w=2k$ for the spectral parameter and double every rod position. Translate the horizon to $[0,h]$, $h=2\ell_H$. Set $J_i=4J_i^{\rm ADM}/\pi$, let $\Omega$ be the angular velocity column and put $e=(1,0,0)^t$. For a puncture set $h=0$ and use the positive-mass argument in Part III. Relative to original units the normalized spins are $4J_i^{\rm ADM}/(\pi\mu^{3/2})$ and doubled Weyl lengths are divided by $\mu$. Choose the left asymptotic axis to be $e_2$ and the right one $e_1$.

## II. Boundary reconstruction with a real spectral parameter

Here $z,k$ are **undoubled** and $w=2k$. All matrices of fields are in the standard Killing basis unless tildes denote the adapted basis of LT (42)–(45).

### 1. Two solutions at a fixed real number

Choose $k$ strictly inside any open rod $I$. On $\rho>0$ put
$$
 \mu_\pm=k-z\pm\sqrt{(k-z)^2+\rho^2},\qquad
 U=\rho\,g_\rho g^{-1},\qquad V=\rho\,g_z g^{-1}.
$$
Use the real Belinski–Zakharov equations
$$
 d\Psi_\pm=\mathcal A(\mu_\pm)\Psi_\pm,\qquad
 \mathcal A(\mu)=\frac{(\rho U+\mu V)\,d\rho+(\rho V-\mu U)\,dz}{\mu^2+\rho^2}.
$$
They are flat by LT (4), (5), (61)–(63). This is the elementary compatibility calculation for $\partial_\rho U+\partial_z V=0$, using $\partial_\rho\mu=2\rho\mu/(\mu^2+\rho^2)$ and $\partial_z\mu=-2\mu^2/(\mu^2+\rho^2)$. Smooth invertible fundamental matrices exist on the simply connected open half-plane by path-independent parallel transport. They can be chosen independently up to right constant factors. Since $\mu_+\mu_-=-\rho^2$,
$$
 \mathcal A(\mu_+)+\mathcal A(\mu_-)=dg\,g^{-1},\qquad
 \mathcal A(\mu_-)^t g^{-1}=g^{-1}\mathcal A(\mu_-).
$$
Consequently $\Psi_-^t g^{-1}\Psi_+$ is constant. We determine it twice.

Use $\Psi_+$ on boundary intervals $z<k$ and $\Psi_-$ for $z>k$. On each such interval the corresponding $\mu$ tends to $2(k-z)\ne0$. In an open rod frame, the surviving block of $\widetilde g$ is $H(z)+O(\rho^2)$, the mixed entries are $O(\rho^2)$ and the last entry is $\lambda(z)\rho^2+O(\rho^4)$, with $\lambda=-1/\det H$ by $\det g=-\rho^2$. The expansions are smooth in $\rho^2,z$ by the regular axis or nondegenerate horizon expansion. LT (47), (52) in this frame give $\widetilde U_{a3}=-\partial_z b_a$ for the two surviving indices $a$, writing $3$ for the last index and $b$ for the axis potentials or horizon twists. In particular
$$
 \widetilde U\longrightarrow
 \begin{pmatrix}0&-b'(z)\\0&2\end{pmatrix},
 \qquad \widetilde V\longrightarrow0 .
$$
The connection extends regularly to these open intervals, so the boundary solution on rod $J$ has the form
$$
 \Psi_+(0,z)=X_J(z,k)A_J,\qquad
 \Psi_-(0,z)=X_J(z,k)B_J,\qquad
 X_J(z,k)=L_J\begin{pmatrix}-I_2&b(z)\\0&2(k-z)\end{pmatrix}L_J^{-1}
$$
on the respective portions where each is being used. Indeed $\partial_z X_J=-U X_J/[2(k-z)]$ there. Normalize $A_{\rm left}=I_3$ and $B_{\rm right}=I_3$, fixing the two exterior potentials to vanish at their respective infinities. On an open interval this prescription is legitimate also for a solution initially defined in the interior. Transport to a regular boundary point has an invertible limit, and the limiting tangential equation follows by continuity.

### 2. Crossing endpoints away from $k$

For clarity, we justify continuity for transport across a boundary endpoint at $z_0\ne k$. Use quadrant coordinates $u,v$ on the orbit space so the two successive degenerating Killing generators have squared norms of orders $u^2,v^2$. In a constant basis consisting of the remaining generator and these two generators,
$$
 g=C(u,v)\operatorname{diag}(1,u^2,v^2),\qquad
 \rho=uv\,c(u,v).
$$
The factors are smooth up to the corner, $C$ is invertible and $c$ is positive nearby. The orbit metric is uniformly comparable with $du^2+dv^2$. These local statements follow in the two charts below.

* At an axis corner take the two elementary polar radii in the normal space of the fixed time line. Smooth invariance gives a factor of the squared radius for a Gram entry involving a collapsing generator, and the product of both squared radii for the mixed rotational entry. Elementary flatness gives positive leading coefficients. The time vector is timelike at the corner. In fact the fixed line is timelike and if the stationary vector vanished, its derivative would commute with the two rotations and hence be a combination of them. Subtracting this combination gives a Killing field with vanishing first jet, which is impossible for the normalized time translation. The metric on radial directions, after subtraction of the Killing components by the Schur complement, tends to the positive normal radial metric.
* At a horizon end take invariant Gaussian null coordinates with corotating field $\partial_\tau$ and outward defining function $r=u^2$. The metric has terms $2\,d\tau\,dr+r F\,d\tau^2+2r h_a\,d\tau\,dx^a+\gamma_{ab}\,dx^a dx^b$, with $F|_{r=0}=-2\kappa<0$. The section coordinates are a polar radius $v$, its angle $\phi$, and a complementary angle $\psi$. Then $\gamma_{\phi\phi}/v^2$ and $\gamma_{\psi\psi}$ have positive limits, while $h_\phi,\gamma_{\phi\psi}=O(v^2)$ by smooth rotation invariance. The mixed entry of the two degenerating directions is $O(u^2v^2)$. The inverse Gram entry for $\partial_\tau$ is $-1/(2\kappa u^2)+O(1)$ and the off-diagonal inverse entries are bounded. In the Schur complement the radial $uu$ coefficient therefore tends to $2/\kappa$ from the $2u\,d u$ pairing with $\partial_\tau$. The $vv$ coefficient tends to the positive radial norm on the section and the $uv$ entry tends to zero. Here $h_v,\gamma_{v\psi}=O(v)$ and $\gamma_{v\phi}=O(v^3)$ in smooth polar coordinates.

In either case $dz=*d\rho$ up to orientation, with $*$ the orbit Hodge star on one-forms. The distance $|z-z_0|$ on an edge is a positive constant times the square of its nonvanishing radius to leading order. This follows by restricting $*d(uvc)$ to that edge. In particular all Gram and potential boundary values used at an endpoint exist, with changes $O(|z-z_0|)$ along either edge. For the potentials this also follows from the next estimate and LT (47), (52).

Set $\mathcal J=\rho\,dg\,g^{-1}$. The factorization above gives $\|\mathcal J\|=O(u+v)$ in quadrant coordinates since $\rho/u$ and $\rho/v$ are bounded by a constant times $u+v$. The same bound holds for $*\mathcal J$ by the metric comparison. With $*d\rho=dz$, the connection is $(\rho\mathcal J-\mu *\mathcal J)/(\mu^2+\rho^2)$. On the chosen sheet $\mu$ stays away from zero near this endpoint. Thus the integral of the norm of the connection along a shrinking quadrant arc tends to zero and its transport tends to the identity. This proves continuity without setting the Weyl coordinate derivatives to be bounded at the corner.

At each junction $z_0$ between $J$ and $J'$ in increasing order use
$$
 P=X_J(z_0,k)^{-1}X_{J'}(z_0,k).
$$
For $z_0<k$ this gives $A_{J'}=P^{-1}A_J$ and for $z_0>k$ it gives $B_J=P B_{J'}$. Each $P$ and $P^{-1}$ is rational in $w$ with determinant one and a possible simple pole only at $2z_0$. In particular the two factors $A_I,B_I$ are now specified by products from opposite ends of the diagram.

### 3. The conserved pairing at infinity

On a large semicircle $\rho=R\sin\theta$, $z=R\cos\theta$, transport the plus solution from $\pi$ to $\pi/2$ and the minus solution from $0$ to $\pi/2$. With $\mu^0_\pm=R(\pm1-\cos\theta)$, we have $\mu_\pm=\mu^0_\pm+O(1)$ uniformly on the respective halves, and $|\mu^0_\pm|\ge R$ there. For $\mu^0_\pm$, evaluation of the connection on $\partial_\theta$ gives $\rho U/(2\mu^0_\pm)-V/2$. Replacing $\mu^0_\pm$ by $\mu_\pm$ changes the scalar multipliers by $O(1/R)$.

In flat space $U_0=\operatorname{diag}(0,1+\cos\theta,1-\cos\theta)$ and $V_0=\operatorname{diag}(0,-\sin\theta,\sin\theta)$. The leading angular matrices are thus
$$
 D_+=\operatorname{diag}(0,\cot(\theta/2),0),\qquad
 D_-=\operatorname{diag}(0,0,-\tan(\theta/2)).
$$
The perturbations of $D_\pm$ on their respective half arcs have entrywise orders
$$
 \begin{pmatrix}
 O(R^{-1})&O(R^{-2})&O(R^{-2})\\
 O(R^{-1})&O(R^{-1})&O(R^{-2})\\
 O(R^{-1})&O(R^{-2})&O(R^{-1})
 \end{pmatrix}.
$$
Indeed LT (199)–(200) give these bounds for $U-U_0,V-V_0$, since $U,V$ are bounded scalar combinations of $R g_R g^{-1},\sin\theta\,g_\theta g^{-1}$ with coefficients depending only on $\theta$. It suffices here that the two time-column errors in the angular rows be $O(R^{-1})$.

Initially the large diagonal entries are $2R+O(1)$ for the last column on the left and $-2R+O(1)$ for the middle column on the right. Both other diagonal entries equal $-1$ and off-diagonal entries are $O(R^{-1})$ by LT (203)–(204). The leading transports are diagonal, multiplying one small entry by $1/2$ each. In each bounded column Gronwall gives error $O(R^{-1})$ on the entire half arc. In the large column the solution first has bound $O(R)$, then its other two components have bound $O(R^{-1})$ by their two-dimensional inhomogeneous equation. The forcing there has size $O(R^{-2})O(R)$. Hence at the equator
$$
 \Psi_+=\operatorname{diag}(-1,-1/2,2R+O(1))+O(R^{-1}),\qquad
 \Psi_-=\operatorname{diag}(-1,-2R+O(1),-1/2)+O(R^{-1}).
$$
There the inverse Gram has diagonal entries $-1+O(R^{-1}),R^{-1}+O(R^{-2}),R^{-1}+O(R^{-2})$, time-angular entries $O(R^{-2})$ and mixed angular entry $O(R^{-3})$. The last bound controls the product of the two large columns. Passing to the limit determines the conserved pairing exactly,
$$
 \Psi_-^t g^{-1}\Psi_+=S=\operatorname{diag}(-1,1,-1).
$$

### 4. The conserved pairing at the point of the rod

Center a small semicircle at $z=k$, with $\rho=d\sin\theta$ and $z=k+d\cos\theta$. The two $\mu_\pm=d(\pm1-\cos\theta)$ are now exact, and the angular equation uses $\rho U/(2\mu_\pm)-V/2$. Use the same two half arcs as before. On either of them $\rho/\mu_\pm$ is uniformly bounded. Work in the adapted frame with $H=H(k)$, $\lambda=\lambda(k)$ and $b=b(k)$. The open rod expansion from §1 gives
$$
 \widetilde U=\begin{pmatrix}O(\rho^2)&O(1)\\ O(\rho^2)&2+O(\rho^2)\end{pmatrix},
 \qquad
 \widetilde V=\begin{pmatrix}O(\rho)&O(\rho)\\ O(\rho^3)&O(\rho)\end{pmatrix}.
$$
Rescale the last row by considering $D_d^{-1}L_I^{-1}\Psi_\pm$ with $D_d=\operatorname{diag}(1,1,d)$. Its angular matrix converges uniformly to $\operatorname{diag}(0,0,\rho/\mu_\pm)$ where the ratio depends only on $\theta$. Initially the rescaled last diagonal entry of the boundary factor is $+2$ or $-2$ respectively. The limiting last-row transport to $\pi/2$ is multiplication by $1/2$ on either half arc. Continuous dependence for linear systems gives at that point
$$
 D_d^{-1}L_I^{-1}\Psi_+\longrightarrow
 \begin{pmatrix}-I_2&b\\0&1\end{pmatrix}L_I^{-1} A_I,\qquad
 D_d^{-1}L_I^{-1}\Psi_-\longrightarrow
 \begin{pmatrix}-I_2&b\\0&-1\end{pmatrix}L_I^{-1} B_I .
$$
Also $D_d\,\widetilde g^{-1}D_d\to\operatorname{diag}(H^{-1},1/\lambda)$. Substitution yields
$$
 S=B_I^t L_I^{-t}
 \begin{pmatrix}
 H^{-1}&-H^{-1}b\\ -b^tH^{-1}&b^tH^{-1}b-1/\lambda
 \end{pmatrix} L_I^{-1}A_I
 = -B_I^t F_I^{-1} A_I ,
$$
$$
 F_I=L_I\big[-\operatorname{diag}(H,0)+
        \lambda (b,1)(b,1)^t\big]L_I^t=-A_I S B_I^t .
$$

The left description gives symmetry and determinant $-1$ at every point of the open rod. The right one depends rationally on $w$ with each endpoint appearing exactly once in the products. This proves symmetry as a rational identity and gives at most simple poles for distinct endpoints. Across a junction the products in §2 give $F_J=P F_{J'}P^t$ as rational functions. In particular for the product $P_{\rm all}$ in increasing order we have $F_{\rm left}=-S P_{\rm all}^t=-P_{\rm all} S$ and $F_{\rm right}=-P_{\rm all}^{-1}S=S F_{\rm left}^{-1} S$. These are all the reconstruction identities used in the obstruction. No limit to a spectral endpoint was needed to normalize either fundamental solution.

## III. The puncture and the double pole

The exterior has the regular Weyl orbit space of Figueras and Lucietti (FL), arXiv:0906.5565v4, §§2.1–2.2. The other boundary components are axes as before. The horizon section is compact and non-toroidal, with an interval as the orbit space. The horizon point separates the two axis chains. Armas arXiv:2612.22142v1 §S7.1 already identifies the horizon jump and the double pole for a disc, subject to control near the poles. Here we only need the shape of that jump, not its normalization by the twist.

### 1. Uniform control

Use a smooth invariant Gaussian null collar of the degenerate horizon. Take the generator first in the Killing frame, followed by the two rotations. Take the radial variable $R$ and angular variable $\theta\in[0,\pi]$ of the near-horizon normalization FL (14)–(21). Here $R$ is a positive smooth multiple of the Gaussian null defining function. Extend the angular data along the transverse null geodesics. Work with $y=\log R$. In the coframe $R\,dv,dy,d\theta,d\phi^i$ the metric coefficients are smooth in $R$ up to zero with limiting values given by (14), since the original $vv$ coefficient is divisible by $R^2$ and the $vi$ coefficients by $R$. At each pole use a constant integral basis with the collapsing angle last and take the usual polar chart on the section. In particular all assertions about smooth coefficients there use that chart with the elementary polar factors extracted.

Write $D=\mathrm{diag}(R,1,1)$ and let $g=D C D$ be the Killing block. In either polar patch, the last column and row of $C$ are divisible by $\sin^2\theta$. Its last diagonal quotient is positive, and dividing the last column alone by that factor gives an invertible smooth matrix down to the pole. Indeed in the limit the angular block is the section metric on the orbits, and the negative time Schur complement is $\Gamma C_0^2>0$ with $C_0$ the constant in FL (14). These are the conclusions of the vacuum near-horizon symmetry result used by FL. Smoothness and compactness give uniform bounds. The full orbit metric in $dy,d\theta$ is
$$
 \frac{\Gamma}{C_0^2}(dy^2+d\theta^2)+O(R).
$$
This follows by taking the Schur complement of $C$ in the rescaled frame. Terms involving the inverse squared polar radius are multiplied by entries vanishing to second order in that radius. The remainder and its first derivatives in $y,\theta$ have the same bound. In the FL scale
$$
 \rho=R\sin\theta\,(1+O(R)),\qquad z=R\cos\theta+O(R^2)
$$
up to orientation and translation. The first formula follows from the determinant and the second by integrating $dz=*d\rho$ with the appropriate orientation. In fact its $y,\theta$ derivatives agree with those of the leading term to $O(R^2)$, so the integration constant is independent of $\theta$. In particular $z$ is comparable in absolute value to $R$ along either axis.

For $\mathcal J=\rho\,dg\,g^{-1}$ in $dy,d\theta$ put $E=\mathrm{diag}(1,0,0)$. Then
$$
 \mathcal J=\rho D\left[dC\,C^{-1}+(E+C E C^{-1})dy\right]D^{-1}.
$$
All entries of $\sin\theta$ times the bracket are uniformly bounded. Only the collapsing column can acquire a polar denominator on right multiplication by $C^{-1}$, in the following precise sense. Write $C=\widehat C\,\mathrm{diag}(1,1,\sin^2\theta)$. The angular derivative term is $d\widehat C\,\widehat C^{-1}$ plus $2\cot\theta\,\widehat C E_{33}\widehat C^{-1}\,d\theta$, with indices starting at one. The latter matrix factor has zero time column at the pole since the last row of $\widehat C$ is then supported on its last entry. The terms without angular differentiation are regular. Hence the time column of the bracket multiplied by $\sin\theta$ vanishes at both poles, uniformly in $R$. Moreover these products have uniform expansions in $R$ with remainder $O(R)$. This gives two uniform bounds.

* $\mathcal J$ and $*\mathcal J$ have bounded coefficients and their order-zero terms have support only below the first entry in the first column.
* On either axis the coefficients of $\mathcal J$ and $*\mathcal J$ are $O(R)$. In particular the BZ transport integral from a small positive $R$ to the end of that axis is convergent, with tail $O(R)$, at fixed real $k\ne0$ on the sheet with $\mu\to 2k$. The open-axis formula for $\Psi$ now gives finite endpoint potentials with changes $O(R)$.

### 2. Reconstruction

As in Part II use fixed $k$ in an open axis, and the nonvanishing sheet at the horizon point. Along $R=\epsilon$ the tangential connection tends uniformly to a matrix in the indicated lower time column divided by $2k$. All products of two such matrices vanish. By continuous dependence, the transfer in the fixed frame is $I+N/(2k)$ with $N^2=0$ independent of $k$, up to inversion for the other orientation. This justifies the convergence including both ends of the arc. The transfer is unimodular. At this junction replace the usual transfer by
$$
 X_-(0,w)^{-1}(I+N/w)X_+(0,w),
$$
absorbing the direction of crossing into $N$. Both the transfer and its inverse have at most a double pole at zero and no other finite pole. The two pairing calculations in Part II are unchanged at infinity and at a fixed point of an open axis. Thus the exterior matrices are symmetric rational matrices of determinant $-1$ with the same inverse relation, with simple poles at corners and at most a double pole at the puncture. All ordinary corners use only regular invertible transfers to propagate their dyads.

The sign of the double pole comes from either axis adjacent to zero. In its frame the finite metric block $H$ satisfies $-\det H\sim c R^2$ for $c>0$ by the same time Schur complement and the finite positive complementary circle. Its metric and potential entries have finite limits with changes $O(R)$. Thus $w^2 F$ has a nonzero positive rank-one limit $uu^t$ at that end. Moreover for any column orthogonal to $u$, its quadratic form in $F$ is bounded there, by the product formula $-\mathrm{diag}(H,0)-(b,1)(b,1)^t/\det H$. Transport to the corresponding outer end uses congruences analytic and invertible at zero and preserves both properties. Consequently the simple term in the Laurent expansion vanishes on $u^\perp\times u^\perp$, by polarization. In the outward variable the central terms therefore have the form
$$
 uu^t/X^2+(uv^t+vu^t)/X .
$$
The sign change of $X$ on the left is absorbed into $v$.

For the mass normalization, the flux of $\rho\,d\log N^2$ on this new end tends to zero since $N^2=R^2$ times a smooth strictly positive function and the orbit metric is comparable with the cylinder metric. Thus the Mazur projection still gives $\mu\ge0$. If $\mu=0$, nonnegative divergence implies that $\log N^2$ is an axisymmetric harmonic function on Euclidean three-space away from the origin. It extends across open axes by even smoothness. At an ordinary axis corner it is bounded and hence removable. At the puncture it grows only logarithmically, so is again removable in dimension three, contradicting its divergence there. Therefore $\mu>0$.

## IV. The two asymptotic ends and the junction at a pole

First consider distinct endpoints. Write $F_I$ for LT (116) on a rod $I$, $F$ and $G$ for the left and right semi-infinite rods, and $S=\operatorname{diag}(-1,1,-1)$. The Belinski–Zakharov system here uses $\operatorname{div}(\rho(\nabla g)g^{-1})=0$ and the vacuum twist equations. LT (98), (100), (105)–(120), (202) give
$$
 F_I^t=F_I,\qquad \det F_I=-1,\qquad G=S F^{-1} S .
$$
In fact, if $P$ is the ordered product of the junction transfers, $F=-P S$ by symmetry and $G=-P^{-1}S$. In the adapted frame, with the collapsing or horizon generator last, the endpoint matrix has the form
$$
 \widetilde X_I(i,w)=
 \begin{pmatrix}-I_2 & b_I(i)\\ 0 & w-i\end{pmatrix}.
$$
Use the endpoint twist column in place of $b_I$ on the horizon. If $L_I$ is LT (43) or (44), then $X_I=L_I\widetilde X_I L_I^{-1}$ and $F_I=L_I\widetilde F_I L_I^t$. The factor at the junction $i$ of $I$ and $I'$ is $X_I(i,w)^{-1}X_{I'}(i,w)$. Consequently
$$
 M_i=X_I(i,w)F_I(w)X_I(i,w)^t
    =X_{I'}(i,w)F_{I'}(w)X_{I'}(i,w)^t,\qquad
 \det M_i=-(w-i)^2.
$$
The rational matrices $F_I$ have no possible finite poles other than the endpoints, each at most simple by the product (119), where each endpoint occurs only once. For a puncture use Part III. All junction formulas below refer to ordinary endpoints.

On a rod, LT (124)–(131) are equivalent to
$$
 \widetilde F_I=-\operatorname{diag}(H_I,0)
   + \lambda_I (b_I,1)(b_I,1)^t,\qquad \lambda_I=-1/\det H_I .
$$
Here $H_I$ is the surviving two-by-two metric, Lorentzian on an axis and positive on a horizon. For this formula the argument of the rod functions is the point $z=w/2$. The inverse has upper block $-H_I^{-1}$. At an ordinary endpoint the rod functions have regular limits and the determinant vanishes simply. Hence the residue is a real rank-one dyad with the sign of the residue of $\lambda_I$. Multiplication by $\widetilde X_I(i,w)$ kills the endpoint column $(b_I(i),1)^t$ at $w=i$. The transformed dyad is $O(w-i)$, so $M_i$ is regular there with $M_i(i)=-g(i)$. At any other pole the transfers used to transport the residue are analytic and invertible. This proves the following sign rules using the limits from the left for $F$, and from the right for $G$.
$$
 \operatorname{Res}_i F=-\epsilon_i (\alpha_i,z_i,\xi_i)(\alpha_i,z_i,\xi_i)^t,\quad
 \epsilon_i=1\ \text{except }\epsilon_h=-1,
$$
$$
 \operatorname{Res}_i G=\epsilon'_i (\beta_i,\eta_i,z'_i)(\beta_i,\eta_i,z'_i)^t,\quad
 \epsilon'_i=1\ \text{except }\epsilon'_0=-1.
$$
Dyad factors in formulas are columns. Their overall signs are immaterial.

At an axis junction $i$ let the two directions in order be $v_-,v_+$, write $\bar v=(0,v)^t$ and put $r_i=\sqrt{-g_{00}(i)}>0$. The surviving stationary direction is timelike by regularity at a fixed point. Since $\bar v^t X_I=(w-i)\bar v^t$ on an axis of direction $v$, the derivative of $\bar v^t M_i\bar v$ there is the residue of $\lambda_I$. LT (28)–(30) with $dw=2\,dz$ give $|(\det H_I)'|=r_i$ in $w$ units. The angular derivatives in the basis $v_-,v_+$ are thus $-1/r_i,+1/r_i$ on the diagonal. The determinant of this basis has absolute value one. As $M_i(i)=r_i^2 ee^t$, comparison of the coefficient of $(w-i)^2$ in the determinant forces the angular mixed derivative to vanish. Taking the Schur complement gives
$$
 \operatorname{Res}_i M_i^{-1}
  =r_i(\bar v_+\bar v_+^t-\bar v_-\bar v_-^t),\qquad
 (M_i^{-1})_{00}(i)=1/r_i^2 .
$$
The latter is the finite value of the time entry. The off-diagonal time block of $M_i$ vanishes to order at least one.

For every axis $X_I e=-e$. Thus transport through a chain of axes leaves the inverse time entry unchanged. At left corners it is $G_{00}=(F^{-1})_{00}$, at right corners $F_{00}=(G^{-1})_{00}$. We obtain
$$
 \beta_i=0,\quad \eta_i^2=r_i^2\xi_i^2\quad(i<0),\qquad
 \alpha_i=0,\quad \xi_i^2=r_i^2\eta_i^2\quad(i>h).
$$
For instance the first equality on the left follows from finiteness, which by rank one also makes $G_{01}$ finite. Now use $F_{22}=-G_{00}G_{11}+G_{01}^2$ and compare residues. The second pair follows by the same cofactor calculation with $G_{11}$. More generally, for $a,b\in\mathbb R$, let $c=(0,a,b)^t$ and $c'=(0,b,a)^t$. Then
$$
 c^t F c=-G_{00}(c'^t G c')+(e^t G c')^2,\qquad
 c^t G c=-F_{00}(c'^t F c')+(e^t F c')^2
$$
by the cofactor identity and the signs of $S$. In particular for $i<0$,
$$
 (a z_i+b\xi_i)^2=(a z'_i+b\eta_i)^2/r_i^2.
$$
The analogous relation at $i>h$ interchanges the ends.

The ADM terms of LT (203)–(204) and the reconstruction above give the following expansions as rational functions at infinity.
$$
 F=\begin{pmatrix}
 1+1/w+O(w^{-2})&-J_1/w+O(w^{-2})&J_2/w^2+O(w^{-3})\\
 *&w+O(1)&O(w^{-2})\\
 *&*&-1/w+O(w^{-2})
 \end{pmatrix},
$$
$$
 G=\begin{pmatrix}
 1-1/w+O(w^{-2})&-J_1/w^2+O(w^{-3})&J_2/w+O(w^{-2})\\
 *&1/w+O(w^{-2})&O(w^{-2})\\
 *&*&-w+O(1)
 \end{pmatrix}.
$$
All coefficients used below come from these expansions, the junction formula and regular endpoints.

### Comparison with the formal hypotheses

Use $X=h-w$ on the left and $X=w$ on the right. For the right matrix exchange the two angular indices after evaluating $G$. The poles in left coordinates are the left distances $h-i$ and the reflected right distances $h-j$. A union counts the puncture once, so the extra factor $X$ in Clears restores multiplicity two when $h=0$. In outward coordinates the trace residues are positive except for the negative simple pole at zero if $h>0$. The double coefficient at a puncture has positive trace by Part III. Indeed each leading term is a nonzero signed dyad transported by invertible congruence. The affine part in either local order is $\operatorname{diag}(1,b-X,0)$ with a free constant $b$. The formulas above give exactly the mass and spin limits in EndData. The spins are $(J_1,J_2)$ and $(J_2,-J_1)$ in free and collapsing positions. The inverse relation gives toInverse. The inverse time limit is the other frame's lapse test. The two constant rows of the outer junction matrix are $(-1,0,p),(0,-1,f_0)$. Their pairings give the regular limits. The external period is the collapsing scalar residue. Rationality makes the finite limits two-sided even when derived on one open rod.

The weaker formal conditions also imply the dyad decomposition. After subtraction of the affine part, partial fraction division leaves a polynomial remainder which vanishes by decay. Each two by two minor has at most the original pole order since it is a signed entry of the opposite matrix. At a pole of order $m$ multiply each minor by the local coordinate to power $2m$. The limit vanishes. Thus the leading matrix has rank one by the trace condition. At a double pole, with leading matrix $D=uu^t$ and simple part $R$, the coefficient of order three in each minor also vanishes. For $u_k\ne0$ this gives
$$
 R_{ij}D_{kk}+D_{ij}R_{kk}=R_{ik}D_{kj}+D_{ik}R_{kj}.
$$
Thus $R=uv^t+vu^t$ with $v_i=R_{ik}/u_k-u_iR_{kk}/(2u_k^2)$. The finite opposite time limit forces the corresponding residue time component to vanish. These are the steps from Fractions.lean through Match.lean.

## V. Exterior constraints

First use distinct endpoints. If both sides have corners write $L<0<h<R$ for the extreme ones. For a single occupied side put it on the left and omit the other corner, its potentials, periods and residue. Then use $R=h$ solely for distances. With two occupied sides reflect if necessary so $r=r_L\ge s=r_R$. On reversing the height interchange the labels of the two angular generators to restore the end convention. Reversing one angular sign and reselecting the primitive representatives changes $n$ to $-n$ and the corresponding spin sign, with the same absolute determinants. The axes adjacent to $L$ are $e_2,(1,n)$ in order, for an integer $n$, by unimodularity and the freedom to change sign. At $L$ write $(p,f_0)$ for the potentials of the semi-infinite rod. If $R$ is a corner use $(q,g_0)$ in its adapted frame. In particular,
$$
 X_L=\begin{pmatrix}-1&0&p\\0&-1&f_0\\0&0&w-L\end{pmatrix},
 \qquad X_R=\begin{pmatrix}-1&q&0\\0&w-R&0\\0&g_0&-1\end{pmatrix}.
$$
Use parentheses for the pole scalar product with signs $\epsilon$, and primes for the one with $\epsilon'$. Comparing the coefficients from Part IV gives
$$
 (\alpha,\alpha)=(\beta,\beta)'=-1,\quad
 (\xi,\xi)=(\eta,\eta)'=1,\quad
 (\alpha,\xi)=(\beta,\eta)'=0.
$$
The ADM spin $K=-J_1$ occurs in two ways. Define the two time moments using distances $X_i=h-i,\ Y_j=j$.
$$
 l=\sum_{i\le0}X_i\alpha_i^2,\qquad T=\sum_{j\ge h}Y_j\beta_j^2,\qquad
 K=-(z,\alpha)=\sum_{j\ge h}Y_j\beta_j\eta_j .
$$
Indeed the two spin formulas compare the $1/w$ entry of $F_{01}$ and the $1/w^2$ entry of $G_{01}$. Also
$$
 F_{00}=1+1/w+(h+l)/w^2+O(w^{-3}),\qquad G_{00}=1-1/w+T/w^2+O(w^{-3}).
$$
In $F S G S=I$ the off-diagonal products in the time entry are $O(w^{-3})$, so $h+l+T=1$. The finite inverse time values in Part IV give, at any left corner $i$ and right corner $j$,
$$
 (-i)(1/r_i^2-1)=1+\sum_{j\ge h}\frac{Y_j\beta_j^2}{j-i},
 \qquad
 (j-h)(1/r_j^2-1)=1+\sum_{i\le0}\frac{X_i\alpha_i^2}{j-i}.
$$

At $L$ the endpoint dyad of the semi-infinite axis gives
$$
 \xi_L^2=1/r,\qquad\alpha_L=p\xi_L,\qquad z_L=f_0\xi_L .
$$
Therefore $\eta_L^2=r$ and $z'_L=f_0\eta_L$ by the general cofactor with $a=1,b=-f_0$. If there is a right corner the right calculation gives
$$
 \eta_R^2=1/s,\quad\beta_R=q\eta_R,\quad z'_R=g_0\eta_R,\quad
 \xi_R^2=s,\quad z_R=g_0\xi_R .
$$

The remaining equations come from a single cut at $L$. Set $k_L=d_L=0$ and, at the other sites,
$$
 k_i=(z_i-f_0\xi_i)/(i-L),\qquad
 d_i=(f_0\eta_i-z'_i-p\beta_i)/(i-L).
$$
Evaluate the 00 and 01 entries of $M_L=X_L F X_L^t$ at $L$.
$$
 r^2=1+\sum_{i\ne L}\frac{\epsilon_i(\alpha_i-p\xi_i)^2}{i-L},\qquad
 (\alpha-p\xi,k)=0 .
$$
The angular derivative in the original basis is
$$
 B=\begin{pmatrix}1+(k,k)&-(\xi,k)\\-(\xi,k)&-1/r\end{pmatrix},
 \qquad -\det B=1/r^2,\qquad (1,n)B(1,n)^t=1/r .
$$
Indeed the 11 entry of $M_L$ has polynomial part $w+\text{constant}$. The 12 entry is $(w-L)(-F_{12}+f_0 F_{22})$, whose derivative follows by evaluating the factor in parentheses at $L$. The angular normalization is from Part IV. For the inverse, the first and third columns of $S X_L^{-1}$ are $e$ and $(-p,f_0,-1)^t/(w-L)$. The 02 and 22 coefficients at infinity are $-p,-1$ at order $1/w$. Subtracting the local residue at $L$, which contributes $0,r(n^2-1)$, leaves
$$
 (\beta,d)'=-p,\qquad (d,d)'=-1+(1-n^2)r.
$$

Equivalently, the two numerators $e^t G(-p,f_0,-1)^t$ and $(-p,f_0,-1)G(-p,f_0,-1)^t$ are regular at $L$ by $\beta_L=0$ and $z'_L=f_0\eta_L$. The first has value zero, and the second has value zero and derivative $(n^2-1)r$ by the order and residue of $M_L^{-1}$.

Suppose the next endpoint $I$ after $L$ is another corner. Let $v_*=(0,1,n)^t$. Then $v_*^t M_L v_* /(w-L)^2$ is the collapsing scalar on the intervening finite rod, because $v_*^t X_{\rm finite}(L,w)=(w-L)v_*^t$. Its residue at $I$ is $-1/r_I$. Evaluating the same residue from $F$ using $v_*^t X_L=(0,-1,f_0+n(w-L))$ gives
$$
 [-z_I+(f_0+n(I-L))\xi_I]^2=(I-L)^2/r_I .
$$
In particular when $n=0$ we get $k_I^2=1/r_I$ and then $d_I^2=r_I$ by the general cofactor with $a=1,b=-f_0$, since $\beta_I=0$.

The two flatness tests in Rods.Balance use the tested angular form divided by $w-L$ at $L$ and multiplied by $I-w$ at $I$. These two factors are $X_L-X$ and $X-X_I$ in the outward variable.

### Unified signed space

Set $h=0$. Keep the two slots at the horizon, one positive and one negative. Use the rows of the two factor columns $v+u/2,v-u/2$ at these slots. Their signed Gram is exactly the simple term and their difference is $u$. Use the signed product with diagonal $(1,-1)$ on these two coordinates. On the central pair use the self-adjoint operator
$$
 Z=\begin{pmatrix}1&-1\\1&-1\end{pmatrix},\qquad Z^2=0.
$$
The bilinear form $(a,Zb)$ is the product of the two coordinate differences. For $h>0$ instead use $Z=\mathrm{diag}(h,0)$ on the pair and the original factor columns. On every other slot $Z$ is the outward position of that pole. Then on either end the entire polar term tested on two columns is $(a,(X-Z)^{-1}b)$. In particular the first moment is $(a,Zb)$. The corner and inverse calculations apply to this resolvent, with the pole under test omitted. The ordinary corner signs are unchanged. No estimate requires diagonalizability of $Z$.

Explicitly the left time energy now includes the square of the time difference at the pair, and the spin includes the product of the time and axis differences, and likewise at the right. Write $E_0$ for the extra nonnegative time square, or zero for $h>0$. In the lapse identity its contribution to the shifted sum is $E_0/x$ for opposite distance $x$. In the mixed estimate use $m=Z\alpha$ on the retained slots. The central term of $(m,m)$ is zero at $h=0$ so $(m,m)\le tE$ still holds, also for $t=0$. The signed projection permits an arbitrary test column, including a nonzero negative coordinate. In the time-value inequality $X(X-Z)^{-1}-I$ contributes a nonnegative square from the central block. In $k=(X-Z)^{-1}(z-f_0\xi)$ the extra central term adds the same number to both slots. The inverse calculation uses $(X+Z')^{-1}$ and the opposite sign of its nilpotent term. Every single-coordinate test for a specific corner is away from the central pair.

In particular at $h=0$ read the moments as $l=(\alpha,Z\alpha)$, $T=(\beta,Z'\beta)'$, $K=(Z'\beta,\eta)'$. Use $k=(X-Z)^{-1}(z-f_0\xi)$ and $d=(X+Z')^{-1}(f_0\eta-z'-p\beta)$ with slot $L$ omitted in both resolvents. Here $X=h-L$. Differentiating the resolvent gives the negative of its square and self-adjointness gives the squared norms in the derivatives. These conventions apply throughout the rest of the proof.

## VI. Projections and the obstruction

### 1. A signed projection and the outer periods

Assume that there are corners on both sides and orient the ends as in the reduction. Set
$$
 x=-L,\quad y=R-h,\quad X=h-L,\quad Y=R,\quad D=R-L=X+y,\quad
 P=p^2,\quad Q=q^2,\quad u=P-1+r,\quad v=Q-1+s .
$$
Here $x,y>0$ and $h\ge0$. The one-sided specialization is given below. The two lapse equations give $0<s\le r<1$. The maximum lapse on each side is at its extreme corner. Indeed as a left corner moves inwards the positive distance $-i$ decreases and every summand on the right side of its lapse equation increases. Hence $1/r_i^2$ increases. The same comparison holds on the right.

Here is the elementary estimate used throughout. In a scalar product with one negative coordinate, suppose $(a,a)=-1/w_0<0$, $(a,k)=0$, $(k,k)\le N$. For any column $f$,
$$
 (f,k)^2\le N\big[(f,f)+w_0(f,a)^2\big].                         \tag{1}
$$
Indeed $a^\perp$ is positive definite and $f+w_0(f,a)a$ is the orthogonal projection onto it. In particular $N\ge0$. One can drop any positive coordinates on which $a$ vanishes, reducing the available squared norm by the squares of the corresponding entries of $k$.

Apply (1) to $(\alpha,\xi)$ after removing all $i>h$, and take the coordinate at $L$. Its square is $1/r$, and $\alpha_L^2=P/r$. This gives
$$
 \sum_{i>h}\xi_i^2\le1-\frac1{P+r}=\frac{u}{1+u}.
$$
The other end gives $\sum_{i<0}\eta_i^2\le v/(1+v)$. Using the opposite periods $\xi_R^2=s$, $\eta_L^2=r$,
$$
 (1-s)u\ge s,\quad (1-r)v\ge r,\quad u,v>0,\quad PQ\ge1.      \tag{2}
$$
For the product, $(1-s)P\ge1-r+rs$ and $(1-r)Q\ge1-s+rs$. Also $r\ge s$ gives $(1-s)(Q-1)\ge s^2$ and in particular $Q>1$.

### 2. The time potential and the direction at the first corner

Define $\lambda_j=(j-h)/(j-L)$ on the right and $O=\sum_{j>h}\lambda_j\xi_j^2$. We have
$$
 O\le\frac{y}{D}\frac{u}{1+u}<1,\qquad O<X(1-r^2).             \tag{3}
$$
For the second bound, (1) applied to $(\beta,\eta)$ with test entries $\lambda_j\eta_j$ gives
$\sum\lambda_j\eta_j^2\le1+\sum\lambda_j\beta_j^2$.
Indeed, if the left sum is $m$, then $(f,f)'\le m$ and $(f,\beta)'^2\le m\sum\lambda_j\beta_j^2$. Set $b=\sum\lambda_j\beta_j^2$. Remove the left corner coordinates before projecting. The remaining squared norm of $\eta$ is at most $1-r$, so $m^2\le(1-r)m(1+b)$ and $m<1+b$ even for $m=0$. Let $E_{0,R}$ be the central square of the right time row at a puncture and zero for $h>0$. Since $\xi_j^2=r_j^2\eta_j^2$ and $r_j\le r$,
$$
 O< r^2\left(1+\sum_{j\ge h}\frac{Y_j\beta_j^2}{j-L}+\frac{E_{0,R}}{X}\right)
   =x(1-r^2)\le X(1-r^2).
$$

Multiply the time value at $L$ by $X$. For $L<i\le0$ the factor $X/(i-L)$ is at least one, at $h$ it is one, and at $j>h$ it equals $1-\lambda_j$. With $(\alpha-p\xi,\alpha-p\xi)=P-1$ and $\alpha_L-p\xi_L=0$, we get
$$
 P(1-O)\le1-X(1-r^2).
$$
Thus $P<1$, and retaining the first bound of (3) gives
$$
 P\left(1-\frac yD\frac{u}{1+u}\right)\le1-X(1-r^2).          \tag{4}
$$

The inverse moment identities give $(\beta,d-p\beta)'=0$ and
$$
 (d-p\beta,d-p\beta)'=u-n^2r .
$$
Since $u<r$, positivity implies $n=0$ by integrality. If the next endpoint is a corner $I$, the normalization $d_I^2=r_I$ and $\beta_I=0$ now imply $r_I\le u$ by (1).

### 3. The other extreme

There is also a cost at the other extreme. Write $B_0=(f_0-g_0)/D$. We have
$$
 (d-p\beta)_R=\eta_R\,[B_0-pq(1+1/D)].
$$
Using (1) at $R$ gives $[B_0-pq(1+1/D)]^2\le u(Q+s)\le PQ$. The last inequality follows from $us<rs<(1-r)Q$ by (2). The reverse triangle inequality therefore gives
$$
 B_0^2D^2\ge PQ\ge1.                                             \tag{5}
$$


### 4. A spin with a strict lower bound

Let $C=T+Y$. In the primed space define the column $b_*=(Y_j\beta_j)_{j\ge h}+T\beta$ with the weighted part extended by zero outside the right sites. Then
$$
 (b_*,\beta)'=0,\quad (b_*,b_*)'=\sum Y_j^2\beta_j^2+T^2\le TC,
 \quad (b_*,\eta)'=K .
$$
At a puncture use $b_*=Z'\beta+T\beta$ with null central contribution to $(Z'\beta,Z'\beta)'$. Here we have used the two expressions for $K=-J_1$ in Part V. Since $b_*$ vanishes at $L$ and $\eta_L^2=r$, projection off that coordinate in $\beta^\perp$ gives $K^2\le(1-r)TC$. Also the projection of $e_R/\eta_R$ off $\beta$ and $\eta$ is $e_R/\eta_R+q\beta-\eta$, with squared norm $v$. Projection of $b_*$ onto $\eta$ and this second vector gives
$$
 K^2+(qC-K)^2/v\le TC.                                         \tag{6}
$$

We claim
$$
 0< Y/s < |K|\le T.                                             \tag{7}
$$
In fact $T\ge YQ/s$ by the time term at $R$. Thus $K^2\le(1-r)T^2(1+s/Q)\le T^2$ since $Q>1$ and $s\le r$. Write $b_1=Y/s$, $q_1=\sqrt Q>1$ and $d_1=T-Q b_1\ge0$. If $|K|\le b_1$, replacing $q,K$ by $q_1,|K|$ can only reduce the left side of (6). The function $t^2+(q_1 C-t)^2/v$ decreases on $[0,b_1]$, since its minimum is at $q_1 C/(Q+s)\ge q_1 b_1>b_1$. But at $b_1$ the excess over $TC$, multiplied by $v$, is
$$
 (Q+s)(q_1-1)^2 b_1^2+(1-s)d_1^2+
 \big[(1-s)(Q-1)-s^2+(q_1-1)^2\big] b_1 d_1>0 .
$$
This uses (2) and contradicts (6).

### 5. The next endpoint and a correlated projection

Now $n=0$, so $B_{11}=1/r$ and $B_{12}=0$ by the determinant and primitive slope equations for the angular derivative $B$. Thus
$$
 (k,\alpha)=(k,\xi)=0,\qquad (k,k)=1/r-1,\qquad k_R^2=s B_0^2,\qquad
 \sum_{i\le0} X_i\alpha_i k_i=K .
$$
For the last identity use $z_i=f_0\xi_i+(i-L)k_i$, $i-L=X-X_i$ and $(z,\alpha)=-K$. For distinct endpoints the negative pole at $h$ has $X_h=0$. With a puncture use $(Z\alpha,k)=K$ directly from the resolvent identity. Define
$$
 L_0=XP/r,\quad E=l-L_0,\quad
 N=1/r-1-sB_0^2,\quad w_0=r/(1+u).
$$
Delete both extreme coordinates $L,R$ in the unprimed space. The restricted $\alpha$ has squared norm $-1-P/r=-1/w_0$ and remains orthogonal to the restricted $k$, of squared norm $N$. Let $t$ be the largest $X_i$ for $L<i\le0$, so $t=h$ if the next endpoint is the horizon. Set $H=t+w_0 E$ and $m_i=X_i\alpha_i$ for $L<i\le0$, zero otherwise. At a puncture the central part of $m$ is that of $Z\alpha$ as in Part V. Then $(m,\alpha)=E$, $(m,m)\le tE$, $(m,k)=K$. By (1)
$$
 K^2\le N E H.                                                   \tag{8}
$$
In particular $N,E>0$.

If the next endpoint is a corner $I$, write $\rho_*=r_I$, $t=h-I$. We have $k_I^2=1/\rho_*$ by the endpoint formula and $\rho_*\le u$ by §2. Taking the test column $e_I$ in (1) and using $t\alpha_I^2\le E$ gives
$$
 t/\rho_*\le N H.                                                \tag{9}
$$
The following stronger inequality retains the correlation with the spin,
$$
 (1/\rho_*-N)t H\le w_0 K^2.                                    \tag{10}
$$
To prove it take $a=\alpha_I$ and use the test $H e_I-w_0 a m$. Its pairing with $\alpha$ equals $ta$, and its squared norm after projection is bounded by
$$
 H^2-2H w_0 a^2 t + w_0^2 a^2 tE + w_0 t^2a^2=H^2-w_0 tH a^2.
$$
Hence with $D_*=H k_I-w_0 aK$ the slack $S_*=N(H^2-w_0 tH a^2)-D_*^2$ is nonnegative. Expanding the two sides gives
$$
 N H^2\big[w_0 K^2-(k_I^2-N)tH\big]
 =(NtH+w_0 K^2)S_*+w_0(K D_*-NtH a)^2 .
$$
This proves (10) also when equality holds in a projection.


### 6. Comparing the scales

Set
$$
 A_0=X/r,\quad d=D/r,\quad b_0=y/s,\quad \tau=s/r,\quad
 \theta=(1-r^2)A_0,\quad U_0=u/r .
$$
Then $d=A_0+\tau b_0$ and $L_0+E+T=1-h$. We collect the estimates
$$
 d\le1/(1-r),\quad T\le d(\theta-r),\quad r<\theta\le1,\quad
 b_0\le T/Q,\quad L_0\ge T/d,\quad T\le1/(2-r),\quad T\le A_0,\quad T\le d^2. \tag{11}
$$
First $b_0\le T/Q$ by the term at $R$. Together with $L_0=P A_0\ge(1-r)A_0$ and $\tau\le1$, this gives $(1-r)d\le L_0+T\le1$. In the lapse equation at $L$ replace each denominator on the right by the largest one $D$, and $x$ on the left by $X$. This gives $1+T/D\le X(1/r^2-1)=\theta/r$. Rewriting (4) gives
$$
 \theta\le1-U_0\left[1-\frac{y}{D}\frac{P}{1+u}\right]\le1.
$$
Thus $T\le d$ and $T\le d^2$ from $\theta\le A_0\le d$. Also
$$
 L_0\ge(1-r)A_0=\theta/(1+r)\ge (r+T/d)/(1+r)\ge T/d.
$$
So $1\ge L_0+T\ge(2-r)T$. Finally $\theta-r\le(1-r)\theta$ gives $T\le d(1-r)\theta\le\theta\le A_0$.

The crucial comparison is
$$
 c=\frac{1-Nu}{N w_0}\ \ge\ d.                                  \tag{12}
$$
Indeed (5) gives $0<rN=1-r-rs B_0^2\le1-r-\tau/d^2$. Therefore
$$
 \frac1{rN}\ge\frac1{1-r}+\frac{\tau}{d^2(1-r)^2}
 \ge\frac1{1-r}+\tau .
$$
As $P\le1+u$, the preceding bound on $\theta$ yields $U_0\le(1-\theta)d/A_0$. Subtracting gives
$$
 \frac{c}{1+u}=\frac1{rN}-U_0
 \ge\frac r{1-r}+\theta+\tau\left[1-\frac{b_0(1-\theta)}{A_0}\right]
 \ge\frac r{1-r}+(1-r^2)d\ge d .
$$
For the middle bound use $b_0\le A_0$ in (11), which gives $1-b_0(1-\theta)/A_0\ge b_0\theta/A_0$. The last step uses $d\le1/(1-r)$. In particular $Nu<1$.

### 7. Exhausting the two possibilities

If the next endpoint after $L$ is the horizon, $E=h\alpha_0^2$ for positive length and $E$ is the central time square at zero length. In the lapse equation at $R$ its contribution is $E/Y$. Thus $E<Y y/s^2\le(Y/s)^2<K^2$. By (8) with $t=h$,
$$
 1<N h+N w_0 E\le(1-r)(T+T^2)<1 .
$$
Indeed $h\le Y\le s T/Q$, $N\le(1-r)/r$, $N w_0\le1-r$ and $E<K^2\le T^2$. The final strict bound follows from $T\le1/(2-r)$ and $(2-r)^2-(1-r)(3-r)=1$.

Otherwise use (9)–(10) with $\Delta=t/\rho_*$. Since $t\le u\Delta$ and $\Delta\le NH$, we have $H\le w_0 E/(1-Nu)$ and $c\Delta\le E$. By (8) and (10),
$$
 K^2\le E^2/c,\qquad K^2\ge(\Delta-Nt)H/w_0\ge c\Delta^2 .
$$
For the last step use $H\ge\Delta/N$. At the inner corner $I$ the lapse equation gives
$$
 \Delta^2\ge t T/(t+y),
$$
since $-I\le t$ and all opposite denominators are at most $t+y$. The inner left terms in the lapse equation at $R$ contribute at least $E/(t+y)$, so $E y/(t+y)\le y^2/s^2<K^2$. Consequently $\Delta^2\ge T(1-K^2/E)$.

With $Z=|K|/\sqrt c$ these bounds give
$$
 cZ\le E,\quad Z^2\ge\Delta^2\ge T(1-Z),\quad c Z^2\le T^2,\quad
 c\ge d,\quad T\le d^2 .
$$
Hence $Z\le T^{3/4}$ and $1\le Z+Z^2/T\le T^{3/4}+\sqrt T$. This forces $T>(3/4)^4$ as $(3/4)^3+(3/4)^2=63/64$. It also forces $Z>2/5$, since $Z\le2/5$ would imply $T\le4/15$ by $T(1-Z)\le Z^2$. But then
$$
 1\ge T+L_0+E\ge T+T/d+c Z>T+T/d+2d/5\ge T+2\sqrt{2T/5}>1 .
$$
The last inequality already holds at $5/16<(3/4)^4$.
This excludes a corner on each side for any finite number of sites.

### 8. A single occupied side

Take $Y=h$, $y=0$, $D=X$ with no right corner. Delete terms involving $s,q,g_0$ and the right outer period. Here $T=h\beta_h^2$ for positive length and $T$ is the right central time square for a puncture. We have
$$
 x(1/r^2-1)=1+T/X,\quad 0<r<1,\quad u\ge0,\quad P\le1-X(1-r^2).
$$
Indeed (1) at $L$ yields $u\ge0$, and $O=0$ in the time value argument. Hence $u<r$, so the inverse norm again forces $n=0$. The first upper projection of Part VI, §4 gives $K^2\le(1-r)T(T+h)$. It uses only the coordinate at $L$ and the upper bound $Y=h$ on the right support. It holds also at $T=0$.

Suppose the next endpoint after $L$ is a corner $I$ with $t=h-I$ and $\rho_*=r_I$. The local slopes and inverse norm still give $k_I^2=1/\rho_*$ and $\rho_*\le u$. Use (9) and (10) with $N=1/r-1>0$, $\Delta=t/\rho_*$, $d=X/r$, and the same $w_0,E,H,c,\theta$. Neither projection requires $E>0$. Since $u/r\le1-\theta$ and $0\le\theta\le1$,
$$
 c/(1+u)=1/(1-r)-u/r\ge r/(1-r)+\theta\ge d .
$$
The last step uses $d\le 1/(1-r^2)$. Thus $Nu<1$. From $t\le u\Delta$ and $H\ge\Delta/N$, $K^2\ge(1-Nu)\Delta H/w_0\ge c\Delta^2$. The lapse equation at $I$ gives $\Delta^2=t^2+t(t+T)/(t-h)>T$. At $L$ it gives $T+h=x(\theta/r-1)\le d$. Consequently
$$
 K^2\ge c\Delta^2>dT\ge (1-r)T(T+h)\ge K^2 .
$$
This contradiction eliminates a second corner.

## VII. Conclusion and checks

With no corners the two directions are the asymptotic basis. With one corner the first finite axis has direction $(1,0)$ by $n=0$ and primitivity. The two lists in the result follow. The argument never divides by an angular momentum or an angular velocity. Rigidity.lean proves this exclusion for the spectral problem. Conversely the four sets of rational data in the example modules satisfy all the conditions, including the determinant and inverse identities off the complete pole sets. They represent the static sphere, a balanced singly spinning ring, the extremal sphere with normalized spins $(9/25,16/25)$ and the extremal ring with spins $(-3/20,-59/60)$ in the reflected frame. See LT (243), (262), (266)–(270).

The independent symbolic tests use the LT transfer matrices and check Myers–Perry and balanced Pomeransky–Sen'kov data in both regimes. They detect a wrong reflection sign and reject a two-sided static example with conical defects. For the reference charged $L(2,1)$ solution of Armas, take the frame with the disc on the left and use (S7.9) for doubled normalized length $x$ and that of the horizon $h$. Let $r^2=-g_{TT}$ at the nut. In vacuum $T_*=(x+h)[x(1/r^2-1)-1]$ must equal $T$. Direct interval evaluation of the charged metric and charges gives
$$
 0.0001<(1-r)T_*(T_*+h)<0.0002,\qquad
 0.340<16(J_\Psi^{\rm ADM}/\pi)^2/\mu^3<0.341.
$$
The second quantity is $K^2$. Thus the same one-sided spin bound fails by a strict margin. Maxwell stress changes the vacuum Einstein equation used for the Belinski–Zakharov connection. The Chern–Simons term modifies the flux law through nonzero $F\wedge F$ and has no separate metric stress. The charged calculation is independent of the proof.

Run `python3 -B checks/check.py` here with SymPy 1.14 and mpmath 1.3 to reproduce the tests.
