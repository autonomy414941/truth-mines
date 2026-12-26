# Lipschitz obstruction at individual generators of a vacuum similarity horizon

**Main paper result.** We produce arbitrarily small smooth incoming angular data whose actual four-dimensional vacuum similarity exteriors have an outgoing weak null singularity which does not admit a locally Lipschitz metric extension reaching even a specified transverse ray. The existence of obstructed rays persists in open neighborhoods of these data without imposing axisymmetry. This strengthens the whole-face $C^{1,\alpha}$ obstruction in GenericConeSingularity.md in a different direction from genericity. The calculation also gives an independent check of the magnetic cubic coefficient in CubicScattering.md, without using the two rational adjoints.

We continue the question on the outgoing similarity cone in [Shlapentokh-Rothman, arXiv:2205.11715v2, §1.3](https://arxiv.org/abs/2205.11715v2). Compare [Sbierski, arXiv:2409.18838](https://arxiv.org/abs/2409.18838) on Lipschitz inextendibility at weak null singularities. Here the mechanism uses the direction of a limiting angular flow and a signed difference of two second forms. For one sign the obstruction holds even at a pole where the transverse tidal tensor itself vanishes by symmetry.

## 1. The data and theorem

Use the smooth Fefferman–Graham data, characteristic solution and affine marking of ConeScattering.md, obtained in HomogeneousEntrance.md and HomogeneousEnergy.md. Let $z$ be the third coordinate on the unit sphere $(S^2,\sigma)$, $\phi$ longitude and $p=1-z^2$. Consider the real electric quadrupole
$$
     E=2dz\otimes dz-p\sigma,\qquad
                 d(e)=(0,6e E).                                    \tag{1}
$$
Thus the metric on the incoming section is round and the transverse derivative has trace-free part $6e E$. The affine parameter $r$ at original scale $v=1$ is the positive transverse distance from the outgoing face. We use its orientation from the face toward the open wedge, exactly as in AffineConeExit.md. Angular labels are those transported from the entrance. In particular they remain well defined independently of any extension. Define the mixed shape and tidal tensor by
$$
             A=\tfrac12\gamma^{-1}\partial_r\gamma,\qquad
             \mathcal R=A'+A^2 .
$$

**Theorem 1.** For every sufficiently small $e\ne0$ the following hold.

* If $e<0$, no isometric extension with locally Lipschitz nondegenerate Lorentz metric gives an endpoint to **any one** of the equatorial transverse rays $z=0$. In fact on every such ray, with constants depending on the input and $0<\lambda<1$ fixed suitably,
$$
       |\mathcal R(r)|\ge c\,r^{-1-\kappa},\qquad
            |A(r)-A(\lambda r)|\ge c\,r^{-\kappa}                    \tag{2}
$$
for all sufficiently small $r>0$, with
$\kappa=(736/715)|e|^3+O(e^4)>0$.
* If $e>0$, no such extension gives an endpoint to **either pole**. In every neighborhood of either pole there are ray labels depending on $r$ for which (2) holds at all sufficiently small $r$, for some $\kappa>0$. The claim is about the endpoint on the exact axis, even though (2) does not hold on that ray itself.
* For either sign, in a sufficiently small relative $H^N$ neighborhood of the input, every smooth datum, without any symmetry restriction, has at least one transverse ray admitting no such endpoint. These assertions apply at every fixed positive original scale and are local. For the positive sign there is an obstructed ray in each of two disjoint caps. The neighborhoods can depend on $e$.
* On the other hand, for every prescribed $0<\alpha<1$ and finite $q\ge1$, by restricting to sufficiently small data the affine metric admits a nondegenerate extension of class $C^{0,\alpha}\cap W^{1,q}_{\rm loc}$ locally across the whole outgoing face away from the vertex. No field equation is imposed on the added side.

Throughout, an extension has a smooth isometric embedding of the open spacetime as an open subset, in a smooth manifold with the indicated metric regularity. We use no boundary regularity of the embedding. Nothing here shows that a smooth asymptotically flat vacuum Cauchy development produces these exterior geometries. In particular one should not infer the failure of weak cosmic censorship from the statement.

## 2. The electric and magnetic cubic profiles

Let $\mathcal Y$ be the mixed coefficient of (1) in ConeScattering.md and $Y_3$ its cubic Taylor term on a specified direction, including the factorial. We first prove
$$
 \begin{split}
 (\sigma Y_3)_{zz}\big|_{(0,6E)}
       &=\frac{84}{143}(1-z^2)(z^2-3),\\
 (\sigma Y_3)_{z\phi}\big|_{(0,6H)}
       &=-\frac{84}{143}(1-z^2)^2(z^2-3),
      \qquad H=p(dz\otimes d\phi+d\phi\otimes dz).
 \end{split}                                                        \tag{3}
$$
In the electric case the other independent off-diagonal entry is zero by reflection. In the magnetic case the diagonal entries vanish since reflection of longitude changes the sign of the input and the term is cubic. Both tensors are symmetric and trace-free. These are full unprojected profiles. The second one gives the moment $256/165$ of CubicScattering.md as a check.

Write $R=|x|$, $s=t/R$, $u=(t-R)/2$, $v=(t+R)/2$ and use the coframe $dt,dR,R\,dz,R\,d\phi$ on the unit wedge, with index order $0,1,2,3$. Use the Cartesian flat linearizations $L,\mathscr R$ of Ricci and Riemann and the higher Taylor terms $Q_{\rm Ric},T_{\rm Ric}$ of CubicScattering.md. The first two derivatives of $\mathcal Y$ vanish by §§2–4 there. That proof uses no adjoints. The first metric variation in the electric case can be put by a smooth homogeneous change in the form $h$ with the only independent entries
$$
  h_{00}=h_{11}=s(s^2+3)P_2(z),\quad
  h_{01}=-(3s^2+1)P_2(z),\quad
  p h_{22}=h_{33}/p=s(s^2-3)P_2(z).                                \tag{4}
$$
We verify the entrance normalization. Direct substitution gives $Lh=0$. In null slots $h_{uu}=2(s+1)^3 P_2(z)$, $h_{vv}=2(s-1)^3 P_2(z)$ and $h_{uv}=0$. With $P=P_2(z)$ define on an entrance collar a vector $Z$ by
$$
 \begin{split}
 Z^u&=-uP+\tfrac14\int_0^v h_{vv}(u,v')\,dv',\\
 Z^v&=vP+\tfrac14\int_{-\infty}^u h_{uu}(u',v)\,du',\\
 Z^A&=\int_{-\infty}^u\frac{2}{(v-u')^2}\nabla_\sigma^A Z^v(u',v)\,du'.
 \end{split}
$$
The integrals converge smoothly by the factors of $(1+s)$ and the indicated radial powers, and $[K,Z]=0$ for $K=u\partial_u+v\partial_v$. The field $h+\mathcal L_Z m$ has $uu,vv,uA$ slots zero. At $u=-1,v=0$ its full value vanishes. Indeed $\partial_v Z^v=P$, $\partial_u Z^u=-P$, $\partial_v Z^A=2\nabla_\sigma^A P$ there. The angular radius change from $Z^u$ cancels the $2P\sigma$ in (4), and the $vA$ slot cancels by $\partial_v Z^A$. The trace-free angular derivative is $4\operatorname{Hess}^{\rm tf}_\sigma P=6E$. This is the normalization in (1).

Therefore its linearized curvature agrees at the entrance with the actual one by the entrance jet calculation in CurvatureObstruction.md (5)–(6), first restoring the $vv$ gauge of the actual variation near the entrance as in CubicScattering.md §6. Gauge invariance at flat and the regular homogeneous free-wave uniqueness of that note show equality of linearized curvatures throughout. The full first-order difference from (4) is a smooth pure Lie derivative. Its gauge vector can be taken homogeneous and tangent to both faces. Indeed the possible Lorentz defect of §3 of CubicScattering.md is the constant two-form $d((h_1-h)(K,\cdot))$ which vanishes at the entrance by the just constructed homogeneous gauge and the common entrance first jet. Also $h(K,K)=R^2s(s^2-1)^2P$, zero at both faces, as for the actual variation. This proves the asserted gauge choice. Average the vector over the compact symmetries of (1) to retain them in this choice. For magnetic data use exactly the axial mode $h_0$ and §6 of CubicScattering.md. In both cases the first variation is odd under simultaneous inversion of time and position.

### The second coefficient used in the source

Use the following explicit homogeneous even symmetric tensor $J$ in the same coframe. Its only independent entries are $J_{00},J_{01},J_{11},pJ_{22}=J_{33}/p$. To specify the four polynomials $80(J_{00},J_{01}/s,J_{11},pJ_{22})$ give their matrices of coefficients in $s^{2i}z^{2j}$, with indices starting at zero, rows $i$ first. In the electric case these are
$$
 \begin{gathered}
 \begin{pmatrix}37&-210&165\\-216&1080&-960\\-45&270&-195\\-10&60&-90\end{pmatrix},
 \quad
 \begin{pmatrix}-48&0&60\\208&-1200&960\\-12&0&60\\0&0&0\end{pmatrix},\\
 \begin{pmatrix}65&-90&45\\-12&720&-600\\-159&630&-555\\50&-60&30\end{pmatrix},
 \quad
 \begin{pmatrix}-50&180&-50\\147&-1350&1515\\-72&720&-840\\-1&-30&55\end{pmatrix}.
 \end{gathered}                                                       \tag{5}
$$
In the magnetic case they are
$$
 \begin{gathered}
 \begin{pmatrix}-53&150&15\\144&-720&-600\\-45&-90&255\\10&-60&90\end{pmatrix},
 \quad
 \begin{pmatrix}78&0&-150\\-396&720&780\\78&0&-390\\0&0&0\end{pmatrix},\\
 \begin{pmatrix}25&150&-135\\-18&-720&690\\477&-90&-1275\\-100&-60&480\end{pmatrix},
 \quad
 \begin{pmatrix}10&0&-50\\-27&-90&285\\-84&540&-480\\29&-210&205\end{pmatrix}.
 \end{gathered}                                                       \tag{6}
$$
For each case calling the first mode $h$, substitution in the coordinate Ricci formula gives
$$
                         LJ+Q_{\rm Ric}(h,h)=0 .
$$
The exact operations checking this identity and the moments below are recorded in PolarCheck.py. They use the homogeneous differentiation rules of CurvatureObstruction.md §4 and plain rational arithmetic. We give the remaining analytic details because $J$ need not itself be the actual second Taylor coefficient.

Let $J_{\rm true}$ be that coefficient in the gauge just chosen. Both are regular to the required orders. Their difference is in the kernel of $L$. Its odd part contributes to $2Q_{\rm Ric}(h,J_{\rm true}-J)$ only an even source. By (6) of CubicScattering.md this makes no contribution to the outgoing degree-$l$ curvature moments for $l\ge1$. Its even part is a pure gauge by the free-curvature parity and two integrations of closed forms there. The gauge vector can be taken homogeneous. Indeed both second-order fields are invariant under the axial rotations and the two reflections $z\mapsto-z$ and $\phi\mapsto-\phi$. For the magnetic case each reflection changes the sign of the first direction. One chooses its first-order gauge vector by averaging with these signs, so the second-order coefficient is still invariant. The Lorentz defect would give an invariant constant two-form, which is zero since the rotations leave only the longitudinal electric and magnetic two-forms and the two reflections kill them. Remove the translation in the commutator as before. For a smooth homogeneous gauge vector $V$, naturality and $Lh=0$ give
$$
                  2Q_{\rm Ric}(h,\mathcal L_V m)=-L(\mathcal L_V h).
$$
The right side is a linearized Ricci of a regular homogeneous tensor, so its curvature moments also contribute zero. This last assertion follows directly from the vanishing endpoint terms in the Green calculation for every such regular tensor. Thus $J$ in (5) or (6) suffices to compute **all** the desired nonconstant curvature moments.


### The scalar wave calculation

Let $T=2Q_{\rm Ric}(h,J)+T_{\rm Ric}(h,h,h)$. At the third order $D$ of the metric, $LD=-T$ modulo the zero contributions just identified. Thus use $2\mathscr R T$ as the source of $\Box_m\mathscr R D$. We use a single Cartesian component in each case. The rule for a derivative in the third Cartesian spatial direction on coefficients of degree $k$ is
$$
               d_3(A,k)=z(kA-s\partial_s A)+p\partial_z A .
$$
It lowers the degree by one. The sources below are given at $R=1$.

For the electric case use the time-axis-time-axis component, where the axis slot is the **Cartesian** third spatial direction. Set
$$
 a=T_{00},\quad b=z T_{01}+p T_{02},\qquad
 c=z^2 T_{11}+2zp T_{12}+p^2 T_{22}.
$$
These are the Cartesian slots at the indicated radius. Hence the scalar source is
$$
    F=2\partial_s d_3(b,-2)-d_3(d_3(a,-2),-3)-\partial_s^2 c .        \tag{7}
$$
For the magnetic case use time-axis-time-second Cartesian direction at $\phi=0$. The angular dependence in longitude is $\cos\phi$. The tensor $T$ has only entries with a single longitude slot, by reflection. The time-axis slot vanishes identically, and the time-second and axis-second entries at this meridian are $T_{03}/\sqrt p$ and $(zT_{13}+pT_{23})/\sqrt p$. Divide the source by $\sqrt p\cos\phi$ to obtain the polynomial
$$
       F=\partial_s\big(d_3(a,-2)-za\big)
                      -\partial_s^2\big((zT_{13}+pT_{23})/p\big),
                  \qquad a=T_{03}/p .                               \tag{8}
$$
Use scalar harmonics $P_l(z)$ in (7) and $\sqrt p\cos\phi\,P_l'(z)$ in (8). For $l\ge1$ the coefficient $f_l(s)$ of the actual source used for the moment is therefore
$$
 \frac{2l+1}{2}\int_{-1}^1 FP_l\,dz\quad\text{or}\quad
 \frac{2l+1}{2l(l+1)}\int_{-1}^1 FpP_l'\,dz ,
$$
respectively, with $F$ as defined above. By the Green identity in CubicScattering.md (6) the coefficient of the limit of $(1-s)\mathscr R D$ is
$$
 c_l=-\frac{1}{2l(l+1)}
              \int_{-1}^1 (1-s^2)P_l'(s)f_l(s)\,ds .                 \tag{9}
$$
Here is the full list of nonzero moments, computed over the rationals:
$$
 \begin{array}{c|rrrr}
 l\text{ (electric)}&2&4&6&8\\\hline
 c_l&-3136/4719&36288/102245&-1984/23595&1792/306735\\[2pt]
 l\text{ (magnetic)}&1&3&5&7\\\hline
 c_l&-32/55&3808/23595&-160/5577&32/20449 .
 \end{array}
$$
For a finite check of the table, insert (4) or CubicScattering.md's $h_0$ with (5) or (6) in $m+e h+dJ$. Expand the inverse through bidegrees $(3,0),(1,1)$ by left multiplication by $-m^{-1}h$ and $-m^{-1}J$ on the two preceding coefficients and addition. Compute the Christoffel and Ricci coefficients as in that note's companion CurvatureObstruction.md §4, adding the two indicated bidegrees to get $T$. The polynomials (7), (8) have degrees in $z$ at most 8 and 6 respectively. For (9) each monomial $s^i z^j$ integrates to zero if either exponent is odd, and to $4/((i+1)(j+1))$ otherwise. This is also the procedure implemented in PolarCheck.py with the displayed matrices, in addition to checking the vanishing linear and combined quadratic Ricci terms.

In (7) the constant term of the curvature limit is fixed by its vanishing at the pole, since the limit has angular tidal slots only. In (8) there is no constant harmonic. By the time-angular-time-angular entry $-B_{AB}/2$ in the proof of (5) of CubicScattering.md, the scalar limits before dividing the second source by its angular factor are respectively $-p^2(\sigma Y_3)_{zz}/2$ and $-\sqrt p\cos\phi\,(\sigma Y_3)_{z\phi}/2$. Thus the desired two entries are
$$
        -\frac{2}{p^2}\sum_{l\ge1}c_l(P_l(z)-1),
             \qquad -2\sum_{l\ge1}c_l P_l'(z).
$$
Substitution gives (3). In particular the magnetic result has the same projected sign as (12) of CubicScattering.md.

## 3. The limiting shift for the electric input

From now on use the reversed affine chart
$$
    g=-4\,du\,dr+4c\,du^2+
                       \gamma_{AB}(d\theta^A-B^Adu)(d\theta^B-B^Bdu)
$$
of AffineConeExit.md (6), with $u=-1$ corresponding to original $v=1$. Denote limiting values by a subscript 0, set $h=\gamma_0$, $X=B_0$, and use $h$ and its connection for angular operations in this section. Write
$$
  M=\tfrac12 h^{-1}\mathcal L_X h,\quad d=\operatorname{tr}M,\quad
                \alpha=\frac{|M^{\rm tf}|^2}{2-d},\quad a=1+c'_0 .
$$
The exact entrance-of-chart identities at this end are
$$
 \begin{split}
 c'_0&=\frac d2-\alpha-\frac{X(d)}{2-d},\\
 \mathcal L_X\eta_0&=d_\theta c'_0-\operatorname{div} M+
                         d_\theta d+(2-d)\eta_0 .                    \tag{10}
 \end{split}
$$
In fact take the traces in (7) of OutgoingTwist.md in its $du$-shift coordinates. At this face the old $C$ has limit $-I+M$, the limits of the old $\eta,\psi$ are $\eta_0,c'_0/2$ by AffineConeExit.md (7), and $x\partial_x C,x\partial_x\eta$ tend to zero by the conormal and ordinary derivative estimates ((2), (3) of HomogeneousEnergy.md). Thus $(-2+d)+X(d)=c'_0(-2+d)-2+2d-|M|^2$, giving the first formula. The second is the torsion equation. These identities also hold for data variations by the finite-order convergence in ConeScattering.md.

For (1), symmetry gives $X=b(z)\partial_z$ with $b(-z)=-b(z)$ and $b(\pm1)=0$. The flow has no azimuthal component by longitude reflection. Suppose lower coefficients of $X$ vanish and denote an order-$j$ coefficient by $X_j=\nabla_\sigma V$. It is a gradient since it is meridional and smooth at the poles. Then (10) gives zero lower torsion and lapse derivative coefficients and
$$
     2\eta_j=\operatorname{div}_\sigma M_j-\tfrac32 d_\theta d_j
           =d_\theta (V-\Delta_\sigma V/2).
$$
The notation $\eta_j$ here indicates a Taylor coefficient of $\eta_0$, and $M_j$ is the raised Hessian of $V$. Use (9)–(10) of ConeScattering.md to take the same Taylor coefficient of $\mathcal Y$. Every lower coefficient of $\mathcal L_0$ vanishes, and the undifferentiated solution at flat has $Z=0$, $\mathcal F=0$. Thus even the differentiated transport tail contributes zero through this order. Only $H_0$ contributes, giving
$$
          \sigma Y_j=
       \big(-\operatorname{Hess}_\sigma V+2\operatorname{sym}
                                \nabla_\sigma\eta_j\big)^{\rm tf}
       =\operatorname{Hess}^{\rm tf}_\sigma(-\Delta_\sigma V/2).
                                                                         \tag{11}
$$
For $b_j=p V'(z)$ the $zz$ component is $-b_j'''(z)/4$, since $\Delta_\sigma V=(p V')'$ and the trace-free Hessian has $zz$ component half the ordinary second derivative of its argument. The oddness and the two endpoint values show that the vanishing first and second $Y_j$ force the first two $X_j$ to vanish. Using (3) at order three now gives
$$
 X^z=e^3 b_3(z)+O(e^4),\qquad
          b_3=\frac8{715}z(z^2-1)(z^4-13z^2+92).                    \tag{12}
$$
It suffices to check the third derivative and the three conditions. In particular
$$
                 b_3'(0)=-736/715,\qquad b_3'(1)=256/143 .
$$
All expansions are in any specified finite number of angular derivatives of the smooth fields after taking sufficiently high input orders. For the scalar $X(z)$ and its derivatives in $z$ at the poles, rotational smoothness allows the usual loss of two meridian derivatives per $z$ derivative. This follows by writing $1-z$ or $1+z$ as a squared radial coordinate times a nonvanishing smooth factor and differentiating an even radial function.


## 4. Propagation of the norm and selection of rays

Use $t=\log(r_0/r)$ in the affine collar, with $r_0$ fixed. For arbitrary small data, write $S$ for the skew-adjoint part of the endomorphism $W\mapsto\nabla_W X$ of the angular tangent space in $h$. With $U(t)=\exp(-t\mathcal L_0)$, the generator on trace-free endomorphisms is
$$
 -\mathcal L_0 D
    =a^{-1}\left(\nabla_XD-[S,D]+(\tfrac12 d+c'_0)D\right).
                                                                         \tag{13}
$$
Indeed $\mathcal L_XD=\nabla_XD-[M+S,D]$ for the ordinary Lie derivative. Using the frozen coefficients from (9) of AffineConeExit.md, the remaining symmetric product is $\tfrac12(MD+DM)^{\rm tf}=(d/2)D$ by the two-dimensional trace-free anticommutator identity. In particular, the action of the skew-adjoint part preserves the norm. Along each trajectory $\omega(t)$ of $-X/a$,
$$
 |(U(t)D)(\omega(t))|_h=|D(\omega(0))|_h
 \exp\left(\int_0^t k(\omega(s))\,ds\right),\qquad
 k=\frac{d/2+c'_0}{a}=
             \frac{d-\alpha-X(d)/(2-d)}{a}.                         \tag{14}
$$
The norms in this identity use $h$ at the two respective points. This is the ordinary covariant transport equation with skew commutator and scalar coefficient, so there is no cost from differentiating the angular flow.

By (11)–(13) of AffineConeExit.md and the construction of $\mathcal Y$, for $Z=A^{\rm tf}$ and fixed $\tau>0$ we have
$$
 \begin{split}
        r\mathcal R(r)&=U(t)\mathcal Y+O(r^{2/3}),\\
        Z(r)-Z(e^{-\tau}r)&=U(t)V_\tau+O(r^{2/3}),\qquad
            V_\tau=\int_0^\tau U(s)\mathcal Y\,ds .
 \end{split}                                                        \tag{15}
$$
The errors hold uniformly on the sphere. Whenever $\mathcal Y(\omega(0))\ne0$, choose $\tau>0$ small enough for $V_\tau(\omega(0))\ne0$. Thus if $k\ge\kappa>0$ along this trajectory, (2) holds for the labels $\omega(t)$ with $\lambda=e^{-\tau}$. In fact a positive lower bound on the time average of $k$ for large $t$ would suffice.

For (1), $k=e^3 b_3'+O(e^4)$, since $\operatorname{div}_\sigma(b_3\partial_z)=b_3'$, $h=\sigma+O(e)$, and the nonlinear terms in (14) are higher order. If $e<0$, the entire equator consists of stationary points. The tensor $\mathcal Y$ there is nonzero by (3) and the two zero lower orders, and $k$ has the asserted value $\kappa$. By compactness one may take a common $\tau$. Take a fixed sufficiently narrow belt $|z|\le\delta$. For every sufficiently small negative $e$, $k\ge c |e|^3$ on the belt. At each boundary circle the vector $-X/a$ points strictly inward by (12), so no forward trajectory leaves.

If $e>0$, take two fixed sufficiently small caps $\pm z\ge 1-\delta$. Again $k\ge c |e|^3$ and $-X/a$ points strictly inward at their boundaries. On the punctured caps the trajectories approach the corresponding pole. In fact $b_3$ has its only zero there at the pole and its derivative is strictly positive on the entire cap. The same is true of $b$ by (12) and $b(\pm1)=0$. Choose an interior nonpolar point in each cap **independently** of $e$. By (3) the two chosen values of $\mathcal Y$ are nonzero for every sufficiently small positive $e$. Apply (14)–(15) to these trajectories. At each exact pole the isotropy rotations force the self-adjoint tidal endomorphism to be scalar and vacuum makes its trace zero, so the moving labels are needed.

In either construction the inward inequalities at the boundaries, the strict lower bound on $k$, and nonvanishing of $\mathcal Y$ at the finitely many selected initial labels persist for nearby inputs by the continuous dependence in ConeScattering.md. In the belt use just one selected equatorial label for this assertion. In this generality a trajectory need not converge. Choose any accumulation point as $t\to\infty$ in the corresponding compact trapping region. We next prove that (2) along the resulting sequence precludes an extension giving an endpoint to that **single limiting ray**.


## 5. Arbitrary Lipschitz charts

We give the local argument since asking for just one endpoint and dropping continuity of the connection both matter. Let $r_i\downarrow0$, $\omega_i\to\omega_*$, with $|A(r_i,\omega_i)-A(\lambda r_i,\omega_i)|\to\infty$ at fixed $0<\lambda<1$. Suppose the ray at $\omega_*$ has an endpoint in a Lipschitz extension. Choose a relatively compact smooth coordinate chart near that endpoint, with a temporal coordinate $x^0$ and uniform timelike margin for its differential. In its overlap with the given open side the metric is smooth and the coordinate connection is bounded. Indeed smooth derivatives there have the Lipschitz bound of the extension on smaller compact patches. Let $F$ denote the embedding in this chart and $\ell=F_*\partial_r$.

Along the given ray $|\ell|\le C|\ell^0|$ in coordinate norms by causality. The geodesic equation gives $|\partial_r\ell^0|\le C|\ell^0|^2$, so $|\partial_{x^0}\log|\ell^0||\le C$. As $x^0$ is bounded and monotone, $\ell$ is bounded. Start sufficiently far along this ray within a smaller compact patch that the remaining affine distance times this bound is arbitrarily small. By smooth dependence at this **positive** initial radius, the initial position and velocity of every nearby ray satisfy the same strict margins with adjusted constants. Integrate $|\partial_r\ell|\le C|\ell|^2$ up to first exit to see that they all stay in the patch and have uniformly bounded velocity for the rest of their open parameter ranges.

Use smooth local angular coordinates also at poles. On this label patch let $Y_i=F_*\partial_i$ for angular indices, and also push forward $n$ from (6) of AffineConeExit.md. For fixed $0<\sigma_0<1/8$, the estimates there and
$$
       \nabla_l Y_i=A^j_iY_j-\eta_i l,\qquad
       \nabla_l n=-2\eta^\sharp,\qquad l=\partial_r
$$
give bounded $Y_i,n$ by Gronwall, since $O(r^{-\sigma_0})$ is integrable. Using $\Delta$ for the difference of chart components at $r$ and $\lambda r$, we have
$$
 \begin{split}
  |\Delta Y_i|&\le C r^{1-\sigma_0},\quad
        |\Delta F|+|\Delta\ell|\le Cr,\\
  |\partial_i\ell|+|\partial_iY_j|&\le C r^{-\sigma_0}.
 \end{split}
$$
The last estimates follow from commutation in the first connection equation and the Gauss formula on the angular surface. Its intrinsic connection is bounded, its two null second forms have size at most $C r^{-\sigma_0}$, and the chart connection contributes only bounded terms.

Against smooth test tensors $P$ supported in a smaller label patch, with coordinate pairings and measure, these bounds imply
$$
       \left|\int (\Delta A):P\right|
        \le C\big(\|P\|_{L^1}+r\|\partial_\theta P\|_{L^1}\big).      \tag{16}
$$
Indeed use $(\gamma A)_{ij}=g(F)(\partial_i\ell+\Gamma(F)(Y_i,\ell),Y_j)$ and raise with $\gamma^{-1}$. Both connection terms separately are bounded. In the derivative term, differences falling on $\gamma^{-1},g(F),Y_j$ cost at most $O(r^{1-2\sigma_0})$ after multiplication by $\partial_i\ell$. Integrate $\partial_i\Delta\ell$ by parts once. All differentiated coefficients cost at most $O(r^{-\sigma_0})$, while the undifferentiated $\Delta\ell$ costs $O(r)$. This gives (16).

At $r=r_i$, choose a coordinate component and sign achieving at least a fixed multiple of the norm of $\Delta A$ at $\omega_i$. Test with the corresponding nonnegative smooth normalized bump in the angular variables of radius $r_i^{1/3}$ about that label, with this signed component and $\|\partial_\theta P\|_1=O(r_i^{-1/3})$. Since $\|\partial_\theta A(r)\|_\infty\le C r^{-\sigma_0}$ in the original smooth marking, the pairing differs from that signed value by at most $O(r_i^{1/3-\sigma_0})$. This contradicts (16). The argument does not assume any regularity of the angular endpoint map or a limiting Christoffel symbol. Together with §4 and homogeneity this proves the assertions of obstruction.

Finally in the affine chart the metric coefficients have continuous traces, bounded tangential derivatives and transverse derivatives $O(r^{-\sigma_0})$ for arbitrarily prescribed $\sigma_0>0$ after choosing the smallness. For compact intervals in $u<0$ the same estimates follow by homogeneity, including the conormal term from differentiating the ratio $r/(-u)$. Continue $\gamma,B,c$ evenly in $r$, keeping the constant cross coefficient $-4\,du\,dr$ in the chart. This gives a continuous nondegenerate Lorentz metric by the positive angular block. Integrating the derivative and taking $\sigma_0<\min(1-\alpha,1/q)$ proves the claimed Hölder and Sobolev regularity. Equality of the traces rules out any additional jump term in the weak derivative. This is a metric extension only.

**Scope.** The signed transport computation detects a local obstruction stronger than failure of a specified double-null gauge. It neither implies generic Lipschitz inextendibility in the entire angular ball nor solves the asymptotically flat formation problem. In particular, the rigidity issue for an exact smooth incoming cap in CapConcentration.md still applies.
