# Homogeneous vacuum curvature on two cones and the cubic obstruction

**Independent paper derivation.** This supplies the estimates used in GenericTwist.md. It also permits verification of the obstruction used in OutgoingTwist.md without relying on a large imported codebase. We credit the axial quadrupole, the specific adjoint weights and the value $16/33$ to [Truth Mines #787, commit 413afa7b1c00d5370b3dd0f4befcf77daa537d10](https://github.com/tomato414941/truth-mines/tree/413afa7b1c00d5370b3dd0f4befcf77daa537d10/TruthMines/SelfSimilarVacuumTwist). Our proofs of the estimates use a different method. In particular the parity statement for unrestricted gauges will give an obstruction on whole lines of directions, beyond the single-mode calculation.

## 1. Conventions and the curvature inverse

Use $\mathcal W=\{r=|x|>0,\ -r\le t\le r\}$ in $\mathbb R^{1+3}$ with flat metric $m=-dt^2+dx^2$ and dilation $K=t\partial_t+x\cdot\partial_x$. Write $s=t/r$, $a=x/r\in S^2$, and $y=(1+s)/2=v/r$ with $u=(t-r)/2$, $v=(t+r)/2$. Coefficient norms $C^k$ include all time and space derivatives on $r=1$ in Cartesian components up to order $k$, including continuous one-sided jets on the faces. For fixed homogeneity they are equivalent to $C^k([-1,1]\times S^2)$ norms on the coefficients by scaling. Even and odd refer to the simultaneous inversion $(t,x)\mapsto(-t,-x)$ in Cartesian metric or curvature components, i.e. the usual pullback on these even-rank tensors. This interchanges the two faces.

Write $L=D\operatorname{Ric}_m$, $\mathscr R=D\operatorname{Rm}_m$, with
$$
  2(\mathscr R F)_{abcd}=F_{ad,bc}+F_{bc,ad}-F_{ac,bd}-F_{bd,ac},
  \qquad (LF)_{bd}=m^{ac}(\mathscr R F)_{abcd}.
$$
For metric coefficients of degree zero, curvature has degree $-2$. Commuting Cartesian derivatives gives
$$
                         \Box_m\mathscr R F=-2\mathscr R(LF),         \tag{1}
$$
since $-2LF$ is $\Box_m F$ plus a symmetrized gradient. No gauge is needed for this identity.

**Lemma 1 (sphere lift).** If $W$ is a scalar of degree $-2$,
$$
  \|W\|_{C^q}\le C_q\left(\|W(-1,\cdot)\|_{C^{2q+4}(S^2)}
                          +\|\Box_m W\|_{C^{2q+7}}\right).           \tag{2}
$$
If $W$ is even, the entrance value may be omitted. The estimates hold for all integer $q\ge0$ with sufficient finite regularity, say $C^{2q+9}$. In particular every smooth degree $-2$ free wave on the closed wedge is odd.

Indeed write $W=r^{-2}w(s,a)$. Then
$$
 r^4\Box_m W=(s^2-1)\partial_s^2w+4s\partial_s w+(2+\Delta_{S^2})w .
$$
Regard $s$ as a height on the round $S^4$. The operator on the lifted function is
$$
                           -\Delta_{S^4}+\Delta_{S^2}+2 .
$$
Use Laplacians nonpositive on a compact sphere. The eigenvalues on the product with harmonic degrees $n,l$ are
$$
                 (n+1)(n+2)-l(l+1)=(n+1-l)(n+2+l).
$$
Thus away from the kernel its absolute value is at least one. Every kernel summand has $l=n+1$ and is odd under simultaneous antipodes. This gives the bound for the orthogonal complement in any product $H^p$ norm by the same Sobolev norm of the source.

For the kernel, the function is zonal in the first variable. In each degree the invariant space about the pole is one-dimensional. Its normalized zonal harmonic $Z_n$ has $|Z_n(-1)|^2=\dim(\mathcal H_n(S^4))/|S^4|$, by the addition formula or by evaluating the projection kernel at the pole. In particular these absolute values are uniformly bounded below. Since different $n$ correspond to different $l$, the $H^p$ norm of the kernel part on the product is controlled by the $H^p$ norm of its restriction to the south pole times $S^2$. Subtract there the orthogonal complement, using the trace theorem with a loss of three derivatives (codimension four). This proves
$$
  \|w\|_{H^p(S^4\times S^2)}\lesssim
       \|w(-1,\cdot)\|_{H^p(S^2)}
       +\|r^4\Box_m W\|_{H^{p+3}(S^4\times S^2)} .
$$
In the even case the kernel part vanishes directly.

Take $p=2q+4$ and use Sobolev embedding in dimension six. To descend at either pole, in a regular meridian variable $x_1$ we have $s=\pm\sqrt{1-x_1^2}$. For an even differentiable function $h$ the operation $h'(x_1)/x_1$ is $\int_0^1 h''(\tau x_1)d\tau$ when twice differentiable. Thus a derivative in $s$ costs at most two meridian derivatives with bounded coefficients near each pole. This also holds with angular derivatives in the other variable. Lifting in the opposite direction costs no derivatives. This proves (2).

## 2. A linear inverse including the incoming characteristic data

Put $L_\pm=(1,\pm a)$ and use unit tangent vectors to the round sphere as spatial vectors. Write $+$ and $-$ for slots along $L_+,L_-$, and capital Latin indices for screen slots in this moving frame, parallel on each radial line. Use $\nabla^\circ$ or a subscript $|A$ for the sphere connection. Let $F$ be symmetric of degree zero with
$$
                             F_{--}=F_{-A}=0 .                      \tag{3}
$$
Norms of angular components in this section are ordinary sphere tensor norms. Define
$$
 \mathcal E_M(F)=
 \|LF\|_{C^M}+\|F_{++}\|_{C^M}
       +\|F|_{y=0}\|_{C^M(S^2)}
       +\|(\partial_y F_{AB})^{\rm tf}|_{y=0}\|_{C^M(S^2)} .
$$
All components on the right are restricted to $r=1$ and the trace-free projection is round. The $\partial_y$ derivative uses the unit-slice coefficients. For a homogeneous degree-zero field it equals the derivative along $L_+$ at $y=0,r=1$.

**Lemma 2.** For any integer $q\ge0$, take $M=2q+28$. We have
$$
                     \|F\|_{C^q}\le C_q\mathcal E_M(F)               \tag{4}
$$
for $C^{M+2}$ fields. There is no condition on the data at $y=1$ beyond the stated regularity.

We give the proof with the derivative margins explicit. Denote $\mathcal E_M(F)$ by $\delta$. Subtract $F_{++}\,dv^2$ and then the remaining value at $y=0$ extended constantly in $y$ at fixed $a$ in Cartesian components. These subtractions preserve (3), since $dv(L_-)=dv(e_A)=0$ and the radial frame depends only on $a$. Each costs at most $C\delta$ through order $M$. Henceforth $F_{++}=0$, $F(0)=0$, the trace-free first transverse jet is controlled, and $LF=O(\delta)$ through order $M-2$.

### The two entrance jets

At $y=0,r=1$ put
$$
     \alpha=(\partial_y F)_{-+},\quad
     \beta_A=(\partial_y F)_{+A},\quad
     U_{AB}=(\partial_y F)_{AB},\quad \tau=\tfrac12\operatorname{tr}U .
$$
Direct differentiation gives
$$
 \begin{aligned}
     2(LF)_{-+}&=\alpha,\qquad 2(LF)_{AB}=-\tau\sigma_{AB},\\
     2(LF)_{+A}&=\beta_A+\tfrac12\alpha_{|A}
                         +(\operatorname{div} U)_A-2\tau_{|A}.
 \end{aligned}                                                       \tag{5}
$$
To check this, write $F=vV$ with $V$ homogeneous of degree $-1$, so on the entrance $V$ is the indicated first jet at unit radius. In Cartesian second derivatives use
$$
 F_{ij,kl}=v_{,kl}V_{ij}+v_{,k}V_{ij,l}+v_{,l}V_{ij,k}.
$$
Here $dv$ is one on $L_+$ and zero on the other frame directions. The only nonzero Hessian is $v_{,AB}=\sigma_{AB}/2$. The minus derivative of $V$ at the entrance is $V$. For a sphere frame normal at the label, the Euclidean frame derivatives are
$$
          D_A L_\pm=\pm e_A,\qquad
          D_A e_B=-\tfrac12\sigma_{AB}(L_+-L_-) .
$$
In particular $(D_A V)_{-B}=U_{AB}+\sigma_{AB}\alpha/2$, $(D_A V)_{-+}=\alpha_{|A}+\beta_A$, and $\sum_B(D_B V)_{BA}=(\operatorname{div} U)_A+3\beta_A/2$. Substitution gives (5). The unused $+$ derivatives of the slots with a minus and another minus or screen index vanish by (3).

Consequently the full first jet is $O(\delta)$ through $M-3$ angular derivatives. Subtract $y$ times this jet extended constantly on the slice. We retain (3) and $F_{++}=0$, while $F$ and its first jet vanish at the entrance. Now $LF=O(\delta)$ in $C^{M-5}$.

Write this new field as $v^2 V/2$ near the entrance with $V$ of degree $-2$, and denote $V_{AB}$ there at unit radius by $U^2_{AB}$ (a second jet, not a matrix square). Then
$$
      2(LF)_{++}=-\operatorname{tr}U^2,\qquad
      2(D_+ LF)_{AB}=(U^2)^{\rm tf}_{AB}.                          \tag{6}
$$
For the first identity only two $dv$ factors occur. For the second use the same Hessian formula as above in third derivatives with one $+$ derivative. In each angular divergence term one gets $-V_{-+}\sigma_{AB}/4$ as in (5). The differentiated trace term contributes $(V_{-+}-\operatorname{tr}U^2)\sigma_{AB}/2$. This time $D_+\Box_m F_{AB}=-U^2_{AB}$ since the minus derivative of $V$ equals $2V$ at the unit entrance. This gives (6). In the linearized curvature all nonzero second derivatives on the entrance are of the form $dv\otimes dv$ times a component of $V$. By antisymmetry of both curvature pairs and (3) only $V_{AB}$ contributes. Thus the entrance value of $\mathscr R F$ is controlled by $C\delta$ through $M-6$ angular derivatives.

Apply (1)–(2) to every Cartesian curvature component with output order $q+5$. This gives
$$
                            \|\mathscr R F\|_{C^{q+5}}\le C_q\delta. \tag{7}
$$
Indeed $\Box_m\mathscr R F$ is controlled through $M-7$ derivatives and $2(q+5)+7\le M-7$. All derivatives used exist after the subtractions.

### Recovery in the double-null gauge

Write $A=F_{-+}$, $B_A=F_{+A}$, $D_{AB}=F_{AB}$, and $W=\mathscr R F$. Primes below are $y$ derivatives. One has on $r=1$
$$
 \begin{aligned}
       [y(1-y) A']' &= W_{-+-+},\\
         y^2 D''_{AB} &= y A'\sigma_{AB}-2W_{-A-B},\\
       [y^3(B_A/y)']' &= (A+yA')_{|A}-2 W_{-+-A}.
 \end{aligned}                                                       \tag{8}
$$
The free index on the last line denotes an angular derivative of the scalar $A$. For a check, a homogeneous component $h$ of degree zero has $D_- h=yh'/r$, $D_+ h=(1-y)h'/r$ and $r^2 D_-^2h=y^2 h''+2yh'$ along a fixed direction. The mixed derivative $r^2D_-D_+h=[y(1-y)h']'$. Also
$$
 \begin{aligned}
     r(D_A F)_{-B}&=D_{AB}+\tfrac12 A\sigma_{AB},\\
     r(D_A F)_{-+}&=A_{|A}+B_A,\qquad (D_A F)_{--}=0,\\
     r^2(D^2_{AB}F)_{--}&=2D_{AB}+A\sigma_{AB}.
 \end{aligned}
$$
These follow from the derivatives of the moving frame used in (5), with an extra factor $1/r$. Insert the Cartesian Hessians into the definition of $\mathscr R$. For clarity the mixed equation, with free angular index $i$, reads
$$
 \begin{aligned}
   2r^2 W_{-+-i}
     &=r^2\big(F_{-i,+-}+F_{+-, -i}-F_{--,+i}-F_{+i,--}\big)\\
     &= (1+y\partial_y)(A_{|i}+B_i)-y^2 B_i''-2y B_i'.
 \end{aligned}
$$
The first term on the first line is zero by radial parallelism and (3). For the second differentiate $r^{-1}(A_{|i}+B_i)$ along $L_-$, keeping the angular frame parallel along this radial direction. For the third differentiate the identically vanishing $(D_i F)_{--}$ along $L_+$. This accounts for all Hessian corrections because the arguments in these first derivatives are parallel along the second, radial differentiation. This yields the last line of (8), since $[y^3(B/y)']'=y^2 B''+yB'-B$.

Integrate the first equation from 0 to $y$ for $y\le1/2$, and from 1 for $y\ge1/2$. At both ends $y(1-y)A'$ vanishes by regularity. Division therefore bounds $A'$ through $q+5$ derivatives by (7), using the integral of the source at rescaled arguments near each end. The other two right sides vanish to order two at zero by their left sides and smoothness. Division by $y^2$ costs at most two derivatives by Taylor's integral formula. Thus $D''$ is bounded as needed, and if $R_A$ is the last right side in (8),
$$
                  (B_A/y)'=\int_0^1 t^2 (R_A/y^2)(ty)\,dt .
$$
For the last equation the potential $1/y$ homogeneous mode is excluded by regularity, and the remaining homogeneous contribution $b_i(a)y$ has coefficient zero by the first entrance jet. All constants of integration are fixed by the vanishing value and first jet at zero. To track losses, (7) uses $2(q+5)+7$ source derivatives and $2(q+5)+4$ entrance derivatives. It gives $A$ through $q+6$. The angular derivative of $yA'$ leaves $q+4$ for the mixed source before division, hence $q+2$ after division and $q+3$ for $B_i$. The $D$ equation leaves $q+3$ after division and $q+5$ after integration twice. This proves (4) on adding back the subtracted fields.

EntranceCheck.py separately tests (5) and (6) on a finite collection of axisymmetric profiles by computing the spherical-coordinate Ricci tensor. The moving-frame derivation above applies to general profiles.

## 3. The even part is pure gauge to linear order

In this section do not assume any coordinate gauge. We impose only that $K$ be normal to both cones to first order, in the following exactly linear sense:
$$
            F(K,V)=0\qquad\text{on each face for all tangent }V.     \tag{9}
$$
For a perturbation $g-m$ this is precisely normality there for $g$.

**Lemma 3.** Let $F$ be even, symmetric and of degree zero in Cartesian components, satisfying (9). There is a linear choice $X=X(F)$ of a homogeneous degree-one vector field in components, tangent to both faces and odd in its components, such that
$$
 \|X\|_{C^{k+1}}\le C_k\|F\|_{C^{k+6}},\qquad
 \|F-\mathcal L_Xm\|_{C^k}\le C_k\|LF\|_{C^{2k+20}} .              \tag{10}
$$
It suffices to take $F$ of class $C^{2k+22}$. In particular an even linearized vacuum perturbation satisfying (9) is an infinitesimal homogeneous change of coordinates preserving the faces.

Here are quantitative details. Work on the fixed compact band $1/2\le r\le2$ of the wedge. From (1) and the even case of (2) we have
$$
            \|\mathscr R F\|_{C^{k+3}}\le C_k\|LF\|_{C^{2k+20}}=:b .
$$
All norms extend to the band with constant factors by homogeneity. For scalar one-forms there is a linear choice of primitive $P$ there satisfying
$$
      \|P\omega\|_{C^j}\lesssim\|\omega\|_{C^j},\qquad
      \|\omega-dP\omega\|_{C^j}\lesssim\|d\omega\|_{C^j}.
$$
For example use two slightly enlarged hemispherical disks in $S^2$, times the intervals in $(r,s)$. Take nested disks so their smaller closed versions still cover, and use stereographic coordinates on each. The straight-line homotopy formula on each convex coordinate product gives the inequalities there. Adjust the difference of the primitives by a constant at one fixed overlap point. Their remaining difference on a closed equatorial overlap band is bounded by the derivative bound and paths of bounded length in the overlap. Use a partition with transition in this band. This proves both estimates, including all stated finite derivative orders. The construction uses only fixed coordinate choices.

Apply $P$ to each linearized connection one-form $\Gamma^i{}_{jk}(F)dx^k$. Its exterior derivative is the linearized curvature with one index raised, up to an immaterial sign convention. The resulting $U^i_j$ satisfy $\partial_k U^i_j=\Gamma^i{}_{jk}+O_{C^{k+3}}(b)$ (the coordinate index $k$ here is independent of the norm order). Symmetry in the lower slots gives a curl bound for $U^i_jdx^j$. Apply $P$ again to obtain a vector field $X_1$ with $\partial_j X_1^i=U^i_j+O_{C^{k+3}}(b)$. Thus the linearized connection of $F-\mathcal L_{X_1}m$ is $O_{C^{k+2}}(b)$. By linearized metric compatibility all its first derivatives as a metric difference have that bound. Add a linear vector field to $X_1$ to absorb its constant symmetric value at one fixed point. We obtain
$$
                    \|F-\mathcal L_{X_1}m\|_{C^{k+3}}\lesssim b .
$$
All choices are linear, with $\|X_1\|_{C^{k+4}}\lesssim\|F\|_{C^{k+6}}$.

We have not yet ensured that $X_1$ is homogeneous. Put $Y=[K,X_1]$. Commuting the Lie derivatives and using $\mathcal L_K F=2F$ gives $\mathcal L_Ym=O_{C^{k+2}}(b)$. Since $\partial^2Y=\Gamma(\mathcal L_Ym)$ in Cartesian coordinates, $Y$ is close in $C^{k+2}$ to a translation plus $Bx$, where $B$ is Lorentz-skew and here $x$ denotes the full spacetime point. In fact the second derivative is controlled in $C^{k+1}$, sufficient through $C^{k+3}$ after two integrations. This follows by taking its affine jet at one point, projecting the linear part to the skew part relative to $m$ and integrating the second derivative on bounded paths. Add a constant to $X_1$ to cancel the translation in $Y$.

The Lorentz part matters, since otherwise homogenizing could generate an uncontrolled logarithm in the scale. On the faces $D_K X_1=X_1+Y$, hence (9) with $V=K$ gives $m(X_1,K)=O_{C^{k+2}}(b)$ there, using $m(Bx,x)=0$. For any angular tangent $V$ on the same faces,
$$
       (\mathcal L_{X_1}m)(K,V)=m(Y,V)+V(m(X_1,K)).
$$
It follows that the angular projection of $B(\pm1,a)$ is $O(b)$ for every unit $a$. The spatial part has the form $\pm c+Ra$ with $c$ the boost and $R$ an ordinary skew matrix. Taking the two signs gives $Ra=O(b)$ and $c-(c\cdot a)a=O(b)$ for every $a$. Thus $B=O(b)$ and $Y=O_{C^{k+2}}(b)$.

Replace $X_1$ by $rX_1(s,a)$ using the values on $r=1$. The difference is $O_{C^{k+1}}(b)$ on the band by integrating $\partial_r(X_1/r)=Y/r^2$ at fixed $s,a$. To correct the remaining normal components on the faces, add a homogeneous multiple of $\partial_t$ matching the required correction on $s=\pm1$. Its two unit-slice values are $m(X_1,K)/s$ there, interpolated linearly in $s$. Here the expression is evaluated at $r=1$, where the original and homogenized $X_1$ agree. Finally take the odd part of the Cartesian components of this field. Its metric Lie derivative is the even part of the preceding one. This preserves the estimates and tangencies because both faces were treated. This proves (10).

The exact kernel assertion holds already for $C^4$ perturbations. Indeed when $LF=0$, the lifted continuous even curvature is a weak solution of the homogeneous lifted equation by (1), classically $C^2$ on the product. Its harmonic coefficients vanish by evenness and the eigenvalue formula. In the primitive construction the forms are then closed and their primitives gain a derivative. The affine correction and elimination of $B$ are exact, giving $F=\mathcal L_Xm$ with $X$ of class $C^5$. Indeed the connection one-form is $C^3$ and the two successive closed-form primitives are $C^4$ and $C^5$. All exact affine, homogeneous and parity operations preserve the latter regularity.

## 4. The two rational adjoints

We supply an exact finite verification by spherical components. In a neighborhood of $m$ write the Taylor expansion on the unit slice
$$
 \operatorname{Ric}(m+h)=Lh+Q(h,h)+T(h,h,h)+O_{C^0}(\|h\|_{C^2}^4),
$$
where $Q,T$ are symmetric multilinear differential operators, including the Taylor denominators. This estimate is uniform by the inverse matrix formula on a fixed neighborhood of $m$. Use $z=a_3$, longitude $\phi$ and $p=1-z^2$. The axial field $h_0$ is the first two terms of (15) in OutgoingTwist.md. In the coframe $dt,dr,r\,dz,r\,d\phi$ in that order its only nonzero components up to symmetry are
$$
          (h_0)_{03}=\tfrac32 zp\,s(s^2+1),\qquad
          (h_0)_{13}=-\tfrac32 zp\,(3s^2-1).                       \tag{11}
$$
This uses $r\,p\,d\phi$ pulled back from the rotation one-form. The tensor is odd under simultaneous inversion.

For a tensor $U$ take its components in the same coframe at $r=1$ and average in $\phi$ with mass one, still writing $U_{ij}$. For any two scalar expressions $a,b$ use the bracket
$$
  [a,b]=\int_{-1}^1\int_{-1}^1 a(s,z)\,dz\,ds+
                  \int_{-1}^1(b(1,z)-b(-1,z))\,dz .
$$
Set $P_2(x)=(3x^2-1)/2$, $P_4(x)=(35x^4-30x^2+3)/8$. The first functional is
$$
 \Lambda U=
 \left[-\tfrac54 zP_2(s) U_{13}
       +\tfrac{3s^2+1}{2}\tfrac5{16}p U_{23},
                     -\tfrac5{16}s p U_{23}\right].               \tag{12}
$$
It kills every even tensor. In fact under $(s,z,\phi)\mapsto(-s,-z,\phi+\pi)$ the radial and longitudinal basis vectors push forward to the corresponding vectors, whereas $\partial_z$ changes sign. Thus the bulk density for even $U$ changes sign and the two boundary integrals agree.

Here are the coefficients of the second functional $\mathcal M$. Use $Y=s^2$ and put
$$
  A=U_{00},\quad B=U_{01},\quad C=U_{11},\qquad
  D=pU_{22}+U_{33}/p,\quad E=p^2 U_{22}-U_{33}.
$$
Let $E_2=-3E/2$ and $E_4=-15(7z^2-1)E/4$, and write $P_j=P_j(z)$ when no argument is shown. Put $\mathcal M U=[M_0+M_2+M_4,N]$ with
$$
 \begin{aligned}
 M_0={}&\tfrac{5-3Y}{16}A+\tfrac{s(3Y^2-8Y+11)}8B
          +\tfrac{13-3Y}{16}C+\tfrac{3(4Y^2-3Y+1)}{16}D,\\
 M_2={}&P_2\Big[-\tfrac{5(3Y-1)(5Y+4)}{84}A-\tfrac{5s(5Y-1)}7B\\
       &\qquad-\tfrac{5(45Y^2+16Y-17)}{168}C
                 +\tfrac{5(99Y^2-78Y-17)}{336}D\Big]
            +\tfrac{5(9Y^2-Y+6)}{168}E_2,\\
 M_4={}&P_4\Big[\tfrac{10Y^2+63Y-89}{560}A+\tfrac{s(5Y+6)}{70}B\\
       &\qquad-\tfrac{80Y^2-75Y-24}{280}C
                  -\tfrac{3(65Y^2-72Y+8)}{560}D\Big]
            +\tfrac{60Y^2-51Y-2}{560}E_4,\\
 N={}&\tfrac{5s}{21}D P_2-\tfrac{5s}{42}E_2
             -\tfrac{33s}{560}D P_4+\tfrac{11s}{1680}E_4 .
 \end{aligned}
$$
All contractions in (12) and in $\mathcal M$ are bounded on the closed spheres in Cartesian component norm. For instance $D$ is an angular trace, while $E$ uses the difference of contractions with $p\partial_z$ and $\partial_\phi$, both smooth. This gives bounded functionals on $C^0$.

**Lemma 4 (adjoints from #787).** For any symmetric degree-zero perturbation $F$ smooth up to both faces, no gauge prescribed,
$$
 \begin{aligned}
 L h_0&=0,\qquad \Lambda LF=0,\qquad
       \mathcal M LF=\Lambda(2Q(h_0,F)),\\
 \Lambda T(h_0,h_0,h_0)-\mathcal M Q(h_0,h_0)&=16/33 .
 \end{aligned}                                                        \tag{13}
$$
These identities extend to $C^2$ by continuity.

### A short exact verification of (13)

Here is a reproducible coefficient proof, also implemented in AxialCheck.py. Since $h_0$ is rotation invariant about the axis, averaging the linear arguments reduces to axisymmetric tensors. One may first approximate the Cartesian components of $F$ on the compact slice by polynomial restrictions in $(s,a)$ in $C^2$, by smooth extension and polynomial approximation with derivatives on a containing box, and average the resulting tensors. The angular and mixed parts of the averaged polynomials are generated over polynomials in $(s,z)$ by $dz$, $p\,d\phi$, their symmetric products and the round metric. To see this, decompose horizontal Cartesian indices into weights $+1,-1$ of planar rotation using $a_1\pm i a_2$. Matched opposite weights give polynomials in $p$, the planar metric, or the area form. Each leftover horizontal slot is paired with the radial or rotated horizontal position. On angular displacements these give $-z\,dz$ and $p\,d\phi$ respectively. The planar metric restricts to $\sigma-dz^2$ and the antisymmetric form vanishes on symmetric slots. Also $dz^2+(p\,d\phi)^2=p\sigma$. Thus in the above coframe the following ten probes suffice, with $f(s,z)$ polynomial:
$$
 \begin{array}{c|c}
  \text{single independent entry} &\text{value}\\ \hline
  00,01,11,02,12 & f\\
  03,13,23 & p f
 \end{array}
 \qquad
 (F_{22},F_{33})=(f/p,pf)\quad\text{or}\quad(f,-p^2 f).
$$
An off-diagonal entry includes its transpose. In fact the calculation tests arbitrary smooth scalar functions on the closed square.

Use the coordinate matrix of $m+\epsilon h_0+dF$, with the two parameters formal. Work at $r=1$ with coefficients in the displayed coframe and keep the power $w_i+w_j$ of $r$ for coordinate entry $ij$, where $w=(0,0,1,1)$. Differentiating a term $r^\nu A(s,z)$ in the four coordinate directions gives new powers $\nu-1+w_i$ and coefficients
$$
              \partial_s A,\quad \nu A-s\partial_s A,\quad
              \partial_z A,\quad 0
$$
respectively. The starting matrix for the inverse is $\operatorname{diag}(-1,1,p,1/p)$. For each higher bidegree $a$ use
$$
             G^{-1}_a=-G^{-1}_0
              \left(h_0\,G^{-1}_{a-(1,0)}+F\,G^{-1}_{a-(0,1)}\right)
$$
with negative indices zero. Multiply by the ordinary first derivatives to obtain $\Gamma^k_{ij}$ of degree $w_i+w_j-1-w_k$ in $r$, and take
$$
 \partial_k\Gamma^k_{ij}-\partial_j\Gamma^k_{ik}
     +\Gamma^k_{ij}\Gamma^l_{kl}-\Gamma^k_{il}\Gamma^l_{jk}.
$$
The pure coefficients of degrees zero and one vanish. Denote the bidegree coefficients of Ricci by $R_{ij}$ here, with subscripts now powers of $\epsilon,d$. For the two linear identities take, respectively, the density pairs in $\Lambda R_{01}$ and $\mathcal M R_{01}-\Lambda R_{11}$. For each pair the check is as follows.

1. Write each density as $\sum_{i+j\le2}c_{ij}\partial_s^i\partial_z^j f$. All $c_{ij}$ are polynomials after cancellation. For each $i$ both $c_{i2}$ and $c_{i1}-\partial_z c_{i2}$ vanish at $z=\pm1$, taking absent coefficients zero. Replace the density by its three coefficients $c_{i0}-\partial_z c_{i1}+\partial_z^2c_{i2}$.
2. Calling the resulting bulk and edge triples $a_i,b_i$, the residuals are
$$
  a_0-\partial_s a_1+\partial_s^2 a_2=0,\qquad
  (a_1-\partial_s a_2+b_0,\ a_2+b_1,\ b_2)|_{s=\pm1}=(0,0,0).
$$
These are precisely integration by parts, including the free jets at the cones. For the three probes with a single longitude slot the second pair is zero before integration by parts, and for the seven other probes the first pair is zero before integration by parts. The code checks the polynomial coefficients of all these equalities separately.
3. The pure quadratic axial density vanishes. For the remaining pure terms integrate each polynomial monomial in each variable using $0$ for odd degree and $2/(j+1)$ for even degree $j$. The rational pairs (bulk, edge) are
$$
             \Lambda R_{30}:\ (-948/2695,0),\qquad
             \mathcal M R_{20}:\ (-16264/40425,-76/175).
$$
Subtracting the sums gives $16/33$. This proves (13). No numerical quadrature, approximation of an axial solution by sampled values or extrapolation of a formal series is needed.
