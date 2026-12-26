# Generic generation of outgoing twist in small vacuum self-similar directions

**Paper theorem.** Consider [Question 1 of Shlapentokh-Rothman, §1.3](https://arxiv.org/abs/2205.11715). Does a small regular incoming Fefferman–Graham geometry necessarily give an outgoing Fefferman–Graham geometry? We show that outgoing twist occurs in an open dense set of **directions of the incoming data at flat space**. In fact every affine line in these directions parallel to an axial quadrupole has at most three exceptional points. The statement concerns the self-similar exterior with the given homothety. The genericity here is in an angular space on a null cone. Future null infinity of generic complete asymptotically flat Cauchy data is a different problem and remains open.

The proof uses the actual boundary and coordinate argument of OutgoingTwist.md §§1–4 and the four lemmas in CurvatureObstruction.md. It is independent of the high-order persistence theorem of PR #787. The rational adjoints and the choice of mode originate in [that unmerged archive](https://github.com/tomato414941/truth-mines/pull/787). Their direct verification is given in CurvatureObstruction.md §4 with AxialCheck.py. No result about differentiability of a scattering map in the data is assumed.

## 1. Precise statement

Fix the unit round metric $\sigma$ on $S^2$, and take a sufficiently large finite integer $N$. Write
$$
       \mathcal D=H^N(S^2;\operatorname{Sym}^2 T^*S^2)
            \oplus H^N(S^2;\operatorname{Sym}_0^2 T^*S^2),
$$
using round trace in the second summand. In a neighborhood of zero let $p=(a,b)$ represent the following normalized incoming data at $u=-1,v=0$:
$$
 \gamma_0=\sigma+a,\qquad
 (\partial_v\gamma)^{\rm tf_{\gamma_0}}\big|_{(-1,0)}
          =b-\frac{\operatorname{tr}_{\gamma_0} b}
                           {\operatorname{tr}_{\gamma_0}\sigma}\sigma . \tag{1}
$$
The second component $b$ in this display is an input tensor, unrelated to the double-null shift. The inverse coordinate on such Neumann tensors is just round trace-free part. The incoming lapse is one and the shift on that cone is zero. Use the smooth data in this chart and the exterior evolution constructed in HomogeneousEntrance.md and HomogeneousEnergy.md, with the initializations in OutgoingTwist.md §2. The corresponding literature results are [Rodnianski–Shlapentokh-Rothman, Theorem 1.3](https://arxiv.org/abs/1705.09674) and [Shlapentokh-Rothman, Theorem 6.3 and Corollary 6.1](https://arxiv.org/abs/2205.11715). The estimates here use the direct proofs to fix the orders, smallness and common charts.

Call such a sufficiently small datum **exceptional** if the homothety $K$ is null everywhere on the outgoing cone, equivalently if the limiting outgoing shift is identically zero. This includes any datum with outgoing FG geometry for $K$. Define
$$
 \mathcal T=\left\{p\in\mathcal D:\
    \exists\,p_i\ \text{smooth exceptional},\
           \rho_i>0,\quad \rho_i\to0,\quad p_i/\rho_i\to p
                       \text{ in }\mathcal D\right\}.                \tag{2}
$$
For a unit axis $\xi\in\mathbb R^3$ put $z(n)=\xi\cdot n$, $R(n)=\xi\times n$ on the unit sphere, and
$$
             d_\xi=(0,6(dz\otimes R^\flat+R^\flat\otimes dz)).
$$
The second component is trace-free because $Rz=0$.

**Theorem.** For every $p\in\mathcal D$ and every unit axis $\xi$,
$$
               \#\{ t\in\mathbb R:p+t d_\xi\in\mathcal T\}\le 3 .     \tag{3}
$$
In particular $\mathcal D\setminus\mathcal T$ is open and dense, also after restriction to smooth directions with their smooth topology. For each direction $p$ in that complement there exist $\epsilon_p>0,\rho_p>0$ such that every smooth datum $\rho p'$ with
$$
           \|p'-p\|_{\mathcal D}<\epsilon_p,\qquad 0<\rho<\rho_p
$$
produces $K$ spacelike on an open part of the outgoing cone. Thus this applies to smooth curves of data with that initial tangent, even when their higher-order terms are arbitrary. Each nonzero multiple of $d_\xi$ belongs to the complement.

Indeed $\mathcal T$ is a closed positive cone containing zero, by diagonal selection in (2). Along each line in (3) all but finitely many points are in its complement. Perturbing a smooth direction by $t d_\xi$ gives density in the smooth topology as well. If a nonzero multiple of $d_\xi$ were in $\mathcal T$ there would be infinitely many points on its line by scaling. The assertion on neighborhoods is the negation of the sequential condition (2). A nonzero limiting shift gives an open part with $g(K,K)>0$ as in OutgoingTwist.md §1.

This result permits even the union of all limiting directions of exceptional sequences, with no relation required between the sequences at the different points of a line. We prove (3) by comparing four possible limits.

## 2. A bound linear in the data on the exceptional set

Use the Cartesian notation of CurvatureObstruction.md. For sufficiently small exceptional data, the genuine metric can be written as $g=m+F$ in the common gauge with shift in $dv$ on the closed wedge, with $F$ degree zero in its Cartesian coefficients. Indeed apply Lemma 2 of OutgoingTwist.md at each cone and use its §4. The proof there uses only the zero shift at each face, the weighted exterior estimates and $\Omega=1$ on the incoming face, up to the point where particular shear data are prescribed. It therefore applies to (1). Specifically the entrance theorem for (1) uses $h=\sigma+a$, $p$ there equal to the projected tensor in (1), and gives a common positive collar from finite-order smallness. Work at the fixed section $v=-u$, transport its angles as in OutgoingTwist.md §2, and use the same optical pair reversed on the other half. Take $k=280$, $m=285$ and angular budget $N_{\rm loc}=1500>5m+20$ in that note. Use (3) of HomogeneousEnergy.md with at least $N_{\rm loc}+20$ output orders and preliminary fixed loss smaller than $d/4$ for the fixed exponent $0<d<1/10$ in the endpoint argument. For the regular intervening band and the entrance theorem take the resulting required finite orders plus the chart losses, then choose the input Sobolev order $N$ once for those outputs. Choose the fixed small bound in (10) of OutgoingTwist.md before shrinking the data ball. The two angular relabeling and pullback losses there leave at least $m-2$ derivatives. This gives a sufficiently small fixed $C^{280}$ upper bound for $F$ on all exceptional data in that ball. The large orders merely give slack for finite losses. Neither analyticity nor smallness in infinitely many orders is required.

Write $B=\|F\|_{C^{110}}$ and $Y=\|F\|_{C^{40}}$. We claim
$$
                                  Y\le C\|p\|_{\mathcal D}.           \tag{4}
$$
In the gauge in question $F_{--}=F_{-A}=0$. Also $F_{++}$ is the squared norm of the one-form $F_{+A}$ in the *actual* angular block, by the exact shift form. Thus $\|F_{++}\|_{C^{108}}\le C B^2$. Since $g$ is vacuum, $\|LF\|_{C^{108}}\le C B^2$ by the local rational Ricci formula differentiated in the compact annulus.

At $y=0$ only the angular change $a$ remains. In particular $F_{+A}=0$ there because the first transverse jet of the incoming angular coordinate change is zero (OutgoingTwist.md (13)). On $u=-1,v=0$ the transverse derivative of the angular frame components is
$$
                  \partial_y F_{AB}=(\partial_v\gamma)_{AB}
                                            -2(\gamma_0)_{AB},
$$
using $r^{-2}\gamma$ for the Cartesian screen block. Its round trace-free part is
$$
                    b+
         \big(\tfrac12\operatorname{tr}_{\gamma_0}\partial_v\gamma-2\big)
                                      a^{\rm tf_\sigma}.              \tag{5}
$$
This follows directly from (1). At the entrance $q=1$, $C=-I$ and $\mathcal K=0$ in (5), (9) of OutgoingTwist.md, or equivalently use the initial shape in (3) of HomogeneousEntrance.md. Thus $\tfrac12\operatorname{tr}_{\gamma_0}\partial_v\gamma=2K_{\gamma_0}$. The parenthesis in (5) is $2(K_{\gamma_0}-1)$, bounded in $C^{108}$ by $C\|a\|_{C^{110}}$. The last product there is therefore quadratic in the data. In particular the entrance terms in Lemma 2 of CurvatureObstruction.md are bounded by $C\|p\|_{\mathcal D}$ through order 108 by Sobolev embedding.

Apply that lemma with $q=40$ and $M=108$. It gives $Y\le C(\|p\|_{\mathcal D}+B^2)$. Ordinary interpolation on the compact slice gives
$$
 B\le C Y^{17/24}\|F\|_{C^{280}}^{7/24}.
$$
For example use the Taylor-polynomial bound on one-sided boxes as in (19) of OutgoingTwist.md, applied to derivatives through order 40 with the $L^\infty$ norm in place of $L^2$. Thus $Y\le C\|p\|_{\mathcal D}+C'Y^{17/12}$. Fix the high-order upper bound sufficiently small before restricting the data, and absorb the last term to obtain (4).

## 3. The first-order limits on an affine line

For $p\in\mathcal T$, choose any sequence in (2). The corresponding $F_i/\rho_i$ have a convergent subsequence in $C^{39}$ by (4). Call the limit $U$. It has
$$
 \begin{gathered}
         LU=0,\qquad U_{--}=U_{-A}=U_{++}=0,\qquad
              U(K,V)=0\quad\text{on both faces for all tangent }V,\\
         U|_{y=0}=a\ \text{in its angular slots and zero otherwise},
             \qquad (\partial_y U_{AB})^{\rm tf}|_{y=0}=b .          \tag{6}
 \end{gathered}
$$
For the linearized equation one may now use (4) in $C^2$ directly. The gauge conditions follow by the same quadratic bound for the $++$ slot. Normality on both cones follows for the actual metrics from the limiting shifts and is preserved in the limit. The last assertion uses (5) and convergence of the input directions. The limit is unique by Lemma 2 of CurvatureObstruction.md applied to a difference with $q=0$ (which needs only $C^{30}$). This uniqueness applies irrespective of whether limits for general directions exist.

Take $\xi$ the third axis by rotation. Suppose four distinct $\tau_0,\ldots,\tau_3$ satisfy $p+\tau_j d_\xi\in\mathcal T$. Passing to subsequences separately for each $j$, let $U_j$ be the four limits. Put
$$
       Z=\Phi R_x,\qquad
       \Phi=\tfrac12(1+s)(5-2s-s^2)z,\qquad
       R_x=(0,-x_2,x_1,0),\qquad h_{\rm v}=h_0+\mathcal L_Zm .
$$
Here $h_0$ is (11) of CurvatureObstruction.md, $z=x_3/r$, and $s=t/r$. The field $Z$ has components homogeneous of degree one and is tangent to both faces. We verify that $h_{\rm v}$ solves (6) for the direction $d_\xi$. The linearized equation is (13) there and naturality. The only mixed radial or time entries are paired with the rotation covector. In the $-$ slot the angular coefficient of $h_0$ is canceled by the coefficient from $Z$, since
$$
    \tfrac32(s^3+3s^2+s-1)
            +(1+s)\tfrac{d}{ds}\big[(1+s)(5-2s-s^2)/2\big]=0 .
$$
The $++$ entry vanishes. At $s=-1$ the coefficient in the $+$ slot is $-6z$ from $h_0$ and $6z$ from $\Phi$ (in unit angular slots). The angular restriction vanishes there and its $y$ derivative gives the indicated tensor in $d_\xi$, since $\partial_y\Phi|_{y=0}=6z$. At $s=1$ the $+$ slot paired with the screen vanishes, since $s(s^2+1)-(3s^2-1)=0$ there and $D_+\Phi=(1-s)\partial_s\Phi/r$. This proves the claim.

By taking differences and using uniqueness, there is a common $U_*$ such that
$$
                             U_j=U_*+\tau_j h_{\rm v}.              \tag{7}
$$
No sequence for the offset $p$ itself is required.

## 4. A bounded second-order limit in only one parity

Use a superscript $+$ or $-$ on a tensor for its part even or odd under simultaneous inversion, respectively. Fix $j$ temporarily, writing $\rho=\rho_i$ along its own sequence. First pull back the exact metric by the time-one flow of $-\rho\tau_j Z$. The new difference $V_i$ from flat is $O(\rho)$ in $C^{38}$, with
$$
                     V_i/\rho \longrightarrow U_*+\tau_j h_0
                                               \quad\text{in } C^{37}.
$$
These diffeomorphisms preserve the wedge and the homothety. The flow exists globally for the required time by homogeneity, compactness of the slice and tangency to the faces. Its radial growth is at most exponential in the flow time. Consequently $V_i$ satisfies (9) of CurvatureObstruction.md even though we no longer use a double-null gauge.

Since the inversion is a flat isometry, $L$ commutes with even projection. Thus $\|LV_i^+\|_{C^{32}}\le C\rho^2$ from the exact vacuum equation. Apply Lemma 3 there with $k=6$. It gives a homogeneous tangent field $X_i$ with
$$
               \|X_i\|_{C^7}\le C\rho,\qquad
            \|V_i^+-\mathcal L_{X_i}m\|_{C^6}\le C\rho^2.
$$
Pull back once more, now by the time-one flow of $-X_i$. For the $C^7$ flow statement extend the unit-slice components across each end with a bounded $C^7$ operator, for example by a linear combination of reflected values at eight distinct multiples of the distance with moments matching jets through order seven. Homogenize in a slightly larger wedge. Uniqueness and tangency preserve both faces and the closed wedge under the flow and its inverse, and the bounded angular components and at most exponential radial growth give existence. Denote the new difference from flat by $W_i$. It satisfies
$$
 W_i=V_i-\mathcal L_{X_i}m+O_{C^5}(\rho^2),\qquad
 \|W_i^+\|_{C^5}\le C\rho^2,\qquad
 W_i^-/\rho\ \longrightarrow H_j=H+\tau_j h_0
                                          \quad\text{in } C^5,      \tag{8}
$$
where $H=U_*^-$. Indeed integrate the Lie derivative along the flow for the error from $V_i$, and integrate twice for the flat term, using $\|\mathcal L_{X_i}^2m\|_{C^5}\lesssim\rho^2$. The subtracted Lie derivative is even and $h_0$ odd. The metric $m+W_i$ is still exactly vacuum, with both cones normal to $K$.

Take a further subsequence so $W_i^+/\rho^2\to J_j$ in $C^4$. Each $J_j$ is even, homogeneous in components of degree zero and satisfies (9) of CurvatureObstruction.md. The even part of the exact Ricci equation divided by $\rho^2$ gives
$$
                             L J_j=-Q(H_j,H_j).                     \tag{9}
$$
Here $Q$ commutes with the isometry acting in both its arguments, and the even part of $Q(W_i,W_i)$ is the sum of the two equal-parity terms. We do not need to know the limit of $(W_i-\rho H_j)/\rho^2$.

Apply $\Lambda$ to the full Ricci equation. The linear term vanishes identically, and every even term is killed. Hence after division by $\rho^3$ we obtain
$$
         0=\Lambda\{2Q(H_j,J_j)+T(H_j,H_j,H_j)\}.                   \tag{10}
$$
In detail, the only relevant quadratic term pairs $W_i^-$ with $W_i^+$, so that (8) suffices without a rate of convergence in the odd part. All cubic terms containing the even part are $O(\rho^4)$ in the original equation. The Taylor remainder obeys the same bound. These are estimates on the whole compact unit slice, including the boundary traces in $\Lambda$.

## 5. A third divided difference

Let $\lambda_j=\prod_{k\ne j}(\tau_j-\tau_k)^{-1}$. Then $\sum_j\lambda_j f(\tau_j)$ extracts the cubic coefficient of polynomials of degree at most three. By (9) the tensor $J=\sum_j\lambda_j J_j$ is an even solution of $LJ=0$, since $Q(H_j,H_j)$ is quadratic in $\tau_j$. It satisfies the normality condition. The exact case of Lemma 3 gives $J=\mathcal L_Xm$ for a homogeneous $C^5$ field tangent to the faces, so $\mathcal L_X H$ is at least $C^4$ and in particular fits the $C^2$ adjoint identity.

As $LH=0$, naturality of Ricci gives
$$
     2Q(H,\mathcal L_Xm)+L(\mathcal L_X H)=\mathcal L_X(LH)=0 .
$$
This follows by taking the mixed derivative in the metric parameter of $m+\delta H$ and the flow parameter of $X$. All tensors have the finite regularity required for these derivatives and the resulting adjoint pairing. In particular $\Lambda(2Q(H,J))=0$ by (13) of CurvatureObstruction.md. For the terms with $h_0$ the other adjoint gives
$$
            \Lambda(2Q(h_0,J_j))=\mathcal M L J_j
                                      =-\mathcal M Q(H_j,H_j).
$$
Summing (10) with the divided-difference weights now gives
$$
 \begin{aligned}
          0
          &=\Lambda(2Q(H,J))
            -\mathcal M\sum_j\lambda_j\tau_j Q(H_j,H_j)
             +\Lambda\sum_j\lambda_j T(H_j,H_j,H_j)\\
          &=-\mathcal M Q(h_0,h_0)+\Lambda T(h_0,h_0,h_0)
            =16/33 .
 \end{aligned}
$$
This contradiction proves (3). It also shows why only one even second-order limit was needed from each sequence. Their ambiguity contributes only an infinitesimal change of coordinates in the divided difference.

## 6. Interpretation

* In the chosen initial chart even a freely varying Dirichlet tensor is allowed. Axisymmetry is a property of the test direction. The solutions and the other directions on the line can be fully nonsymmetric.
* In (3) the affine line is in the **tangent space at flat data**. The estimate does not count exceptional amplitudes on a fixed affine line of finite data. No smoothness, or even existence, of a third derivative of the forward scattering map enters the proof.
* For example along any path $\rho d_\xi+o(\rho)$, $0<\rho\to0$, the exit is necessarily twisted for all sufficiently small parameters. In fact the complement contains an open cone of such directions, with uniform smallness threshold on a neighborhood of $d_\xi$. At the vertex itself the flat solution has two regular FG cones.
* This phenomenon rules out persistence of a second FG boundary under typical infinitesimal changes of the first in this model. It does not assert that any of these homogeneous solutions arises as a blow-up limit of a naked singularity in a smooth one-ended development. No trapped surface or loss of differentiability in every possible gauge follows just from this twist criterion.
