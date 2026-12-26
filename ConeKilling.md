# Localized gluing and Killing obstructions at an incoming similarity cone

**Paper theorem.** Prescribe smooth Fefferman–Graham vacuum data $(h,N)$ on the two-sphere. Here $N$ is the $h$-trace-free part of the transverse metric derivative, in the normalization of HomogeneousEntrance.md (1). In every fixed-$h$ fiber an open dense set of $N$ admits **no** Killing initial data on a sufficiently large compact subannulus of **each** arbitrarily thin open exterior band of the form
$$
    t=-1,\qquad 1<r<1+\eta,\qquad t=u+v,\qquad r=v-u .             \tag{1}
$$
Take $\eta>0$ within the available smooth germ and spacelike slice. The subannulus may depend on $\eta$ and the datum. We actually exclude a nonzero Killing field on the whole one-sided spacetime neighborhood of any full section. The exclusions below use tests at just four angular points, with a uniform finite bound on exceptional points along a suitable perturbation line through each datum. The topology can be smooth or relative to any sufficiently high finite Sobolev norm. The tests are also open for varying $h$.

We use only the smooth incoming germ, regardless of the ultimate regularity of its outgoing cone. Small data are sufficient for all the applications. Compare [Beig–Chruściel–Schoen, *KIDs are non-generic*](https://arxiv.org/abs/gr-qc/0403042). Genericity among unconstrained spacelike geometries would not imply this result inside the restricted family of exact homogeneous solutions or with $h$ fixed.

## 1. Necessary boundary equations

Write the metric in the $du$-shift gauge of OutgoingTwist.md. On $v=0$ we have
$$
 \begin{split}
 q=1,\quad q_v=0,\quad b=b_v=0,\quad
 \gamma=u^2h,\qquad
                 \gamma_v=-u(2K_h h+N).
 \end{split}                                                        \tag{2}
$$
These are the entrance equations in FiniteTwist.md §2, from (6)–(9) of OutgoingTwist.md. For example $C=-I,\eta=\psi=0$ at the unit section, $C'=A$ forces $\mathcal K=0$ in (9), hence $\operatorname{tr} A=2K_h$. Also $\psi'=0$ implies $f'=0$ there.

A spacetime Killing field $X$ on the open one-sided neighborhood of a full section extends smoothly to an interval of the face. Indeed $(X,\mathbf\nabla X)$ is parallel for the Killing transport connection obtained by differentiating the Killing equation and commuting derivatives. This is a linear system with smooth coefficients up to the face. Solve its ordinary differential equation along the transverse coordinate lines from a fixed positive $v$ locally, using smooth dependence. All equations at the face, including the differentiated ones, follow by continuity. It suffices here to work on a product with a nonempty open $u$ interval, the whole sphere and $0<v<v_0$.

Write $X=U\partial_u+F\partial_v+Y^A\partial_A$ on the face. Denote the connection and Laplacian of $h$ by $\nabla$ and $\Delta=\operatorname{tr}\nabla^2$. The $uu,uA,AB$ components of $\mathcal L_X\mathbf g=0$ give
$$
  F_u=0,\qquad u^2h(Y_u,\cdot)=2dF,\qquad
       u^2\mathcal L_Yh+2uU h-uF(2K_h h+N)=0 .
$$
Consequently, with $V$ independent of $u$ and $\theta=\operatorname{div}_h V$,
$$
 \begin{split}
 Y&=V-\tfrac2u\nabla F,\qquad U=-u\theta/2+\Delta F+K_hF,\\
 \mathcal L_V h&=\theta h,\qquad
                (\nabla^2 F)^{\rm tf}=-FN/4 .
 \end{split}                                                        \tag{3}
$$
These identities follow by separating the two powers of $u$ in the trace-free equation and then taking the trace.

If $F=0$, the $vv,uv,vA$ equations at the face give
$$
                   U_v=0,\qquad F_v=\theta/2,\qquad
                   Y_v=-u^{-1}\nabla\theta ,
$$
where these derivatives refer to the ambient components before restriction. Differentiate the angular equation once in $v$ before restricting. The two scale terms from $U\partial_u\gamma_v$ and $F_v\gamma_v$ cancel, and the two mixed-slot terms vanish by (2). This leaves
$$
        \mathcal L_V(2K_hh+N)+2\nabla^2\theta=0,\qquad
               \mathcal L_VN+2(\nabla^2\theta)^{\rm tf}=0 .           \tag{4}
$$
For the second equation use conformality of $V$, which also makes $\mathcal L_V N$ trace-free. If $F=V=0$ the field and its whole first jet vanish on the section, hence it vanishes by transport.

## 2. A four-dimensional prolongation and a finite jet test

Set $G=dF$, $P=\Delta F/2$, $D=\operatorname{div}_h N$ and $K=K_h$. Divergence of the Hessian equation of (3), using $\operatorname{Ric}_h=Kh$, gives
$$
 \nabla F=G,\qquad
 \nabla G=P h-FN/4,\qquad
 dP=-K G-(N(G^\sharp,\cdot)+F D)/4 .                                 \tag{5}
$$
In particular vanishing of this four-dimensional state at one point suffices. Apply $d$ to the last line. In any positively oriented orthonormal frame the scalar equation after multiplication by $-4$ is
$$
 \begin{split}
 0&=aF+B^iG_i,\qquad a=\nabla_1D_2-\nabla_2D_1,\\
 B&=2(D_2,-D_1)+4(-\nabla_2K,\nabla_1 K).
 \end{split}                                                        \tag{6}
$$
Indeed the derivative of $N$ in the curl of $NG$ contributes $D_2G_1-D_1G_2$ by trace-freeness, the derivative of $G$ there contributes zero since its Hessian commutes with $N$, and $dF\wedge D$ repeats the first term.

At one fixed point $p$, take (6), its two first derivatives and its Laplacian, evaluating all derivatives of $F,G,P$ by (5). Let $D_1(N)$ hereafter denote the determinant of these four rows on the state, with $h,p$ fixed. The entries are polynomial in the four-jet of $N$. The row degrees are at most $1,2,2,2$, respectively. For the Laplacian use $\nabla^2G=dP\otimes h-(G\otimes N+F\nabla N)/4$ with the appropriate index ordering. Hence the determinant degree is at most seven.

To see it is nonzero as a polynomial, use oriented normal coordinates $(x,y)$ and prescribe zero value and gradient for $N$ and the quadratic jet
$$
      N_{11}=N_{22}=0,\qquad N_{12}=N_{21}=L(x^2-y^2)/2 .
$$
Take higher terms by multiplying a cutoff of this polynomial by a smooth trace-free projection using $h$. The leading terms from $N$ are $D=L(-y,x)$, $a=2L$, $B=2L(x,y)$ to the indicated orders. In all four rows there are no products of order $L^2$ at $p$ since $N,\nabla N,D$ vanish there. The coefficients of $L$ in the rows are triangular in the order $F,G_1,G_2,P$. The diagonal entries are $2,4,4,12$. For the last, $a\Delta F$ contributes $4LP$ and $2\nabla_i B^j\nabla_i G_j$ contributes $8LP$. All pure curvature contributions involving $K$ are of order one in $L$. Thus the determinant is nonzero for some jet. If $D_1(N)\ne0$, then $F=0$ by (5).

## 3. Eliminating the conformal component and passing to annuli

The conformal vector fields on $(S^2,h)$ form a real six-dimensional space. A member vanishing at three distinct points is zero, by uniformization and the infinitesimal Möbius action. Fix three such points away from $p$. Evaluate the left side of the second equation of (4) there, a linear map from this six-dimensional space to the three trace-free fibers of total dimension six. Write $D_2(N)$ for its determinant in fixed bases. This is a polynomial of degree at most six in the first jets. Prescribe $N=0$ and $\nabla N$ an isomorphism from each tangent space to its trace-free fiber at each point, and multiply all three first jets by $L$. Its leading determinant is nonzero by the three-point assertion. Thus $D_1D_2$ is a nonzero polynomial of degree at most thirteen on the joint jet space. The jets may be realized independently by smooth sections supported on disjoint small disks. These two determinant names do not denote components of the divergence in (6).

Through any initial $N$ draw a line to a section having both determinants nonzero. The bad set on this entire line contains at most thirteen points, where the bad set means failure of the **sufficient test**. An arbitrarily small step works, so the simultaneous test gives open density for every fixed metric. Openness under variation of $h$ follows, for instance, by the continuous dependence of a normalized uniformizing map. Locally this dependence also follows by solving for a conformal factor and diffeomorphism, fixing three points. The linearized trace-free map is the conformal Killing operator on the sphere, surjective because its cokernel consists of holomorphic quadratic differentials, zero in genus zero. Its kernel is removed by the three evaluations. Equivalently use the elliptic spectral projection onto the constant-dimensional kernel of the squared conformal Killing operator. With sufficiently many finite derivatives these arguments also prove the indicated Sobolev openness.

A vacuum Killing initial datum on the open annulus (1) gives a spacetime Killing field on its domain of dependence by the KID development theorem, equivalently by solving the Killing wave equation and propagating the zero Cauchy data for the deformation tensor. For the local statement here even a past subdomain suffices. On $t=-1$ the optical coordinates range over $0<v<\eta/2$, $u=-1-v$. Choose $-1-\eta/2<u<-1$ with a fixed positive margin at both ends. All points with these $u$ and sufficiently small positive $v$ lie in the past domain of the annulus. Both coordinates are nondecreasing on future causal curves and at $t=-1$ necessarily $0<v\le-1-u<\eta/2$. The intervening compact subdiamonds for each starting point are in the smooth germ, taking $\eta$ sufficiently small. The time $t$ is temporal, so a future curve cannot stop short while confined there. Thus (2)–(6) exclude the field on a spacetime open set, hence everywhere in the connected development by transport.

Finally exhaust the open annulus by increasing compact subannuli with smooth boundary and common interior point. The spaces of KIDs on the interiors inject by their spacetime value and skew derivative at the point into one ten-dimensional vector space, and restrict injectively by Killing transport. Their images decrease. If all were nonzero a common nonzero jet would give compatible KIDs and hence a KID on the union. This contradiction gives the required compact subannulus. For a larger available $\eta$ use the result inside a smaller one. The exterior can therefore be kept fixed beyond an arbitrarily thin transition band in the nonsymmetric case.

These arguments do not assert absence of KIDs on every partial angular patch or for the particular axially symmetric polarizations. The latter have at least the axial KID and are outside the two-determinant test.
