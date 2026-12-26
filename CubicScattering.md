# The first nonlinear singularity of small vacuum similarity exteriors

**Main paper theorem.** In angular dimension two the outgoing affine curvature coefficient is zero through order two for **all** incoming Fefferman–Graham variations of flat data. Its cubic on the full five-dimensional space of magnetic quadrupoles has a nonzero radial projection, which we compute explicitly. This proves generic singularity, sharp cubic size on open sets of directions, and estimates for the fraction of parameters with weak obstruction. The result strengthens the finite-line theorem of GenericConeSingularity.md in several ways and gives a second proof independent of the variable-background linear estimates of RegularExitEstimate.md. It uses the direct characteristic and weighted PDE estimates of HomogeneousEntrance.md, HomogeneousEnergy.md and ConeScattering.md.

The question motivating this work is [Shlapentokh-Rothman, arXiv:2205.11715v2, §1.3 Question 1](https://arxiv.org/abs/2205.11715v2). The paper uses actual solutions on the open wedge. It concerns a model exterior relevant to naked singularities. In particular these angular input variations are not variations through complete asymptotically flat spacelike data on $\mathbb R^3$.

## 1. Statement and normalization

Use the angular data coordinates $d=(a,c)$ of GenericConeSingularity.md, so that $h=\sigma+a$ and the prescribed first transverse derivative is the $h$-trace-free tensor $c-(\operatorname{tr}_h c/\operatorname{tr}_h\sigma)\sigma$. Let $\mathcal Y(d)$ be the trace-free mixed tensor of ConeScattering.md (1), measured in that marking and with the affine normalization there. The incoming and outgoing sphere labels agree by transport along the ingoing transverse rays. Let
$$
       V=\operatorname{Sym}^2_0(\mathbb R^3),\quad
       \langle B,Q\rangle=\operatorname{tr}(BQ),\quad
       J_\omega w=-\omega\times w \quad(w\in T_\omega S^2),
$$
and define the magnetic quadrupole tensor $H_Q$ and data direction $D_Q$ by
$$
       f_Q(\omega)=\omega^T Q\omega,\quad
       H_Q^\sharp=J_\omega(\operatorname{Hess}_\sigma f_Q)^{\sharp,\rm tf},
       \qquad D_Q=(0,6 H_Q).                                        \tag{1}
$$
The sharp sign raises the first index. Multiplication by $J_\omega$ on a symmetric trace-free two by two matrix gives another such matrix. In particular for $Q_\xi=\xi\otimes\xi-I/3$ with $|\xi|=1$, putting $z=\xi\cdot\omega$ gives exactly
$$
       H_{Q_\xi}=dz\otimes R_\xi^\flat+R_\xi^\flat\otimes dz,\qquad
                     R_\xi=\xi\times\omega .
$$
Indeed the trace-free Hessian of $z^2$ is $2dz^2-(1-z^2)\sigma$. This fixes also the sign of the magnetic convention. The map $Q\mapsto H_Q$ is injective, since the trace-free Hessian kills only constants and first harmonics, by taking a divergence. Define $\Pi Y\in V$ by $H_{\Pi Y}$ equal to the round angular $L^2$ orthogonal projection of $\sigma Y$ onto the image of (1), allowing an arbitrary mixed tensor $Y$. The skew part then contributes zero.

**Theorem.** In a sufficiently small $H^N$ ball about flat data, with $N$ sufficiently large, the following assertions hold.

1. The map $\mathcal Y$ has zero derivatives of orders zero, one and two at the origin. Its cubic Taylor term $\mathcal Y_3$ satisfies
$$
          \boxed{\quad \Pi\mathcal Y_3(D_Q)
                         =\frac{24}{11}\operatorname{tr}(Q^2)Q .\quad} \tag{2}
$$
The coefficients in this formula include the Taylor factorials. In particular
$\Pi\mathcal Y(e D_{Q_\xi})=(16/11)e^3Q_\xi+O(e^4)$. Uniformly for $Q$ in a bounded set the remainder in the scaled expansion is $O(e^4)$, in any preassigned finite angular order by taking $N$ sufficiently large. The cubic term is independent of the small positive reference section used in (1) of ConeScattering.md.
2. Let $\mathcal E=\{d:\mathcal Y(d)=0\}$ using the continuous extension to the ball. This relatively closed set intersects every line parallel to $D_Q$, $0\ne Q\in V$, in at most three points. For a **unit** $Q$, on each such line the length in parameter $u$ of the set
$$
       \mathcal L^1\!\left(\big\{u:\ d+uD_Q\text{ lies in the ball},\
                     \|\mathcal Y(d+uD_Q)\|_{L^2}\le\delta\big\}\right)
                          \ \le C\delta^{1/3}.                       \tag{3}
$$
The constant is independent of line, direction and $\delta>0$. Here and below the displayed inequality for a set refers to its one-dimensional measure. In fact $\Pi\mathcal Y$ alone suffices in this bound. The exponent is sharp already on a line through zero.
3. The set of directions $d$ with $\Pi\mathcal Y_3(d)\ne0$ is open dense. Along any such fixed smooth direction the coefficient has size comparable to $|e|^3$ as $e\to0$ for inputs $ed$. There is a common positive lower constant for directions in a fixed sufficiently small neighborhood of $\{D_Q:|Q|=1\}$ and a common sufficiently small range of $|e|$.
4. For any fixed $p>1$ and $0<\alpha\le1$ take the ball sufficiently small. For every smooth input outside $\mathcal E$ the intrinsic tidal and nonextension conclusions of GenericConeSingularity.md §1 hold, and the homothety is spacelike on an open part of the outgoing face. Thus this is a negative answer to Question 1 with a quantitative, five-dimensional family of perturbations of **every** small angular datum, including at fixed incoming sphere metric.

The norm in (3) can be taken in the fixed round marking. To keep the statement independent of any orientation conventions for complex Weyl scalars, $\mathcal Y$ is defined from the real shape equation $r\partial_r Z$, not from the sign in a curvature decomposition.

## 2. A compatibility calculation for homogeneous free curvature

Use the unit wedge in Cartesian coordinates $(t,x)$, $R=|x|$, $s=t/R$, $\omega=x/R$, $u=(t-R)/2$, $v=(t+R)/2$. The faces are $s=-1$ and $s=1$. Let $m$ denote the Minkowski metric and use $L=D\operatorname{Ric}_m$ and $\mathscr R=D\operatorname{Rm}_m$ in the convention of CurvatureObstruction.md (1). Let $h$ be homogeneous of degree zero in Cartesian metric components, smooth up to the entrance. Suppose $Lh$ is regular to both faces, and at $R=1$ the angular and scale derivatives of $h$ have continuous limits, and the first $s$ derivatives grow at most logarithmically, with the same finite angular estimates. Suppose also that
$$
         (1-s)\partial_s^2 h\ \longrightarrow\ B(\omega)              \tag{4}
$$
in Cartesian components, with $B$ having only angular slots. This is exactly the conclusion of ConeScattering.md Theorem 2 for the first Taylor coefficient not already known to be regular. We claim
$$
          Lh \text{ even under } (t,x)\mapsto(-t,-x)
                      \quad\Longrightarrow\quad B=0 .                \tag{5}
$$
Only $Lh$ needs the parity.

For a Cartesian component write $W=R^2\mathscr R h$ and $F=-2 R^4\mathscr R(Lh)$. By commuting ordinary partial derivatives in the linearized Ricci formula,
$$
       \big((s^2-1)\partial_s^2+4s\partial_s+2+\Delta_\sigma\big)W=F .
$$
Let $w,f$ be the coefficients of $W,F$ in any fixed degree-$l$ spherical harmonic. Then
$$
       -((1-s^2)^2 w')'+(2-l(l+1))(1-s^2)w=(1-s^2)f.                \tag{6}
$$
For $l\ge1$ the Legendre derivative $P_l'(s)$ solves the homogeneous equation, has parity $(-1)^{l-1}$ and $P_l'(1)=l(l+1)/2$. By (4), $(1-s)w$ has a limit $c$. Equation (6) now shows $(1-s^2)^2 w'$ has a limit, since its derivative is integrable. This limit is $4c$ by integration, or the quotient rule for a divergent denominator. The Green identity against $P_l'$ therefore has just the endpoint $-4c P_l'(1)$ at $1$, with zero at $-1$ by regularity. But $f$ has parity $(-1)^l$ in $s$ since $Lh$ is even and two derivatives preserve simultaneous parity. The integrated right hand side is zero, hence $c=0$.

Consequently the full Cartesian limit of $(1-s)R^2\mathscr R h$ is a tensor independent of $\omega$ by orthogonal completeness. This removes all but the $l=0$ possibility, for which the preceding Legendre argument would not work. In the limit only the two derivatives of the $s$ argument survive. At $R=1$ the normal covector is $k=dt-\omega\cdot dx$. The limit is the linearized curvature formula with two $k$ factors and $B$, so vanishes on inserting $(1,\omega)$ in any slot. The vectors $(1,\omega)$ for all $\omega$ span spacetime. Hence that constant tensor is zero. The time-angular-time-angular entries then give $-B_{AB}/2=0$, proving (5).

## 3. First derivative and the infinitesimal homothety

Consider any input line through zero, with parameter $e$. Use the fixed wedge of ConeScattering.md §5 and let $h_i=[e^i]g$ denote its Taylor coefficients on the open side. The first coefficient has $Lh_1=0$. Applying (5) gives $Y_1=0$ by (11) of that note and then $h_1$ is regular by its Theorem 2. All regularity orders in this calculation may be fixed large and finite. The Cartesian linearized curvature $\mathscr R h_1$ is odd by Lemma 1 of CurvatureObstruction.md, or by (6) in the homogeneous case. For clarity, the regular scalar kernel is spanned in each degree $l\ge1$ by $P_l'(s)$ and has no $l=0$ term by integration against $w$ in (6). The parity follows immediately.

We next show that the **even part** of $h_1$ equals $\mathcal L_Z m$ for a homogeneous vector field $Z$. Although zero linearized curvature implies a pure infinitesimal coordinate change on this simply connected wedge, the vector field so obtained might at first have a term logarithmic in $R$. We remove precisely this ambiguity.

Write $K=t\partial_t+x\cdot\partial_x$ and use the two-form
$$
             \mathfrak F(g)=d(g(K,\cdot)).
$$
Since $K$ is homothetic with constant dilation rate in vacuum this two-form solves the Maxwell equations. Indeed differentiating $\nabla_a K_b+\nabla_b K_a=2g_{ab}$ and using constant divergence and zero Ricci gives zero divergence of the antisymmetric part, and closedness is automatic. At flat $\mathfrak F=0$. Thus
$$
                 F_1=d(h_1(K,\cdot))
$$
is a free Maxwell field on flat space. Each Cartesian component solves the ordinary scalar wave equation and has homogeneity zero. Its angular mean satisfies $(s^2-1)\partial_s^2\overline F_1=0$ by the polar wave formula at degree zero. We prove that this mean vanishes identically.

Since the background two-form vanishes, the linearized two-form is invariant under every homogeneous change of coordinates equal to the identity at flat. Compute at the **entrance** using HomogeneousEntrance.md (2)–(4), with $r$ there the affine incoming coordinate, equal at flat to $v$. In those coordinates
$$
        g(K,\cdot)=d(-2ur)+u(4c+|B|^2)\,du-u\gamma(B,\cdot).
$$
Here $c=O(r^3)$, $B=O(r^2)$, $B''|_{u=-1,r=0}=-4(\eta'_0)^\sharp$ and
$\eta'_0=\tfrac12\operatorname{div}_{h} p-d K_h$ in the entrance notation. Thus $F_1=0$ at $s=-1$ and its $s$ derivative there on the unit wedge is $-2\,dv\wedge \beta$, where
$$
               \beta=\tfrac12\operatorname{div}_\sigma\dot p
                                    -d\,\dot K_h .                   \tag{7}
$$
Here $\dot p$ is trace-free on the round sphere. In computing the derivative, $dv=(dt+\omega\cdot dx)/2$ and $\partial_s r=1/2$ on the flat unit wedge. No term from the differentiated marking occurs, since the background $d(g(K,\cdot))$ is zero.

The Cartesian components of this derivative have mean zero. In fact the means of the time-space slots pair $\beta$ with the gradients of the coordinate functions $\omega_i$. The space-space ones pair it with the rotations $\omega_i\nabla\omega_j-\omega_j\nabla\omega_i$. The first term of (7) is orthogonal to all these conformal Killing fields by integration by parts. The second is orthogonal to rotations, and $\dot K_h$ is orthogonal to the first harmonics. For the last fact, use
$$
          2\dot K_h=\operatorname{div}\operatorname{div}\dot h
                         -\Delta\operatorname{tr}\dot h
                         -\operatorname{tr}\dot h
$$
at the round sphere and $\operatorname{Hess}\omega_i=-\omega_i\sigma$. This proves the zero-mean claim from the two entrance values.

Let $h_1^+$ be the even part. Its linearized curvature vanishes. Thus $h_1^+=\mathcal L_Z m$ by the two integrations of closed forms in CurvatureObstruction.md §3, initially without an imposed homogeneity on $Z$. The commutator $[K,Z]$ is a Minkowski Killing field by homogeneity of $h_1^+$. It is a translation plus a constant Lorentz-skew linear field, as follows by differentiating the flat Killing equation. Add a translation to $Z$ to cancel the translation in the commutator. Now
$$
         d(h_1^+(K,\cdot))=d\big(m([K,Z],\cdot)\big)
$$
because $d(m(K,\cdot))=0$. The right hand side is the constant two-form of the Lorentz-skew linear map. The left side is the even part of $F_1$, whose mean vanishes. Hence the linear map vanishes as well. We have $[K,Z]=0$. This is the needed homogeneous infinitesimal coordinate change. It is tangent to the two faces since $h_1(K,K)=0$ on both by the exact null graph relation and the quadratic size of the shift norm at flat. The same is true of $h_1^+$, and $(\mathcal L_Zm)(K,K)=2m(Z,K)$ when $[K,Z]=0$.


## 4. Second derivative

Pull back by the flow of $Z$ for time $-e$. This homogeneous change preserves the faces. In order one the new perturbation is $h_1^-=h_1-h_1^+$, odd. In order two the coefficient changes by a regular tensor, a combination of $\mathcal L_Z h_1$ and $\mathcal L_Z^2m$. Write the changed coefficient as $\tilde h_2$. In Taylor conventions
$$
                    L\tilde h_2=-Q_{\rm Ric}(h_1^-,h_1^-),
$$
where $Q_{\rm Ric}$ is the quadratic term of Ricci. This is even by naturality under the inversion. The leading limit (4) of the second coefficient has not changed. By (5) and ConeScattering.md (11) it is zero, so $Y_2=0$. The second coefficient is regular as well. This calculation holds in each smooth direction. Polarization and bounded continuity of the derivatives imply
$$
                    D\mathcal Y(0)=D^2\mathcal Y(0)=0                \tag{8}
$$
in the full data space. Also the transport relating any two choices of reference section is the identity at flat, so by (8) it leaves the third Taylor term unchanged.

## 5. Measuring the singular boundary term

In this section take $\xi=(0,0,1)$ and use $z=\omega_3$, longitude $\phi$, $p=1-z^2$, in the coframe $dt,dR,R\,dz,R\,d\phi$. All components in integrals are at $R=1$, averaged in longitude with mass one. Use the axial first variation $h_0$ from CurvatureObstruction.md (11), with only the two independent entries
$$
       (h_0)_{03}=\tfrac32 zp\,s(s^2+1),\qquad
       (h_0)_{13}=-\tfrac32 zp(3s^2-1).
$$
This index zero is a name for the axial mode, not a Taylor coefficient of order zero. We credit the mode, two rational adjoints $\Lambda,\mathcal M$ and the smooth-mode number $16/33$ to [the archived Truth Mines PR #787, commit 413afa7b1c00d5370b3dd0f4befcf77daa537d10](https://github.com/tomato414941/truth-mines/tree/413afa7b1c00d5370b3dd0f4befcf77daa537d10/TruthMines/SelfSimilarVacuumTwist). See CurvatureObstruction.md §4 and AxialCheck.py for complete independent rational verification in this coframe. We now need a boundary calculation **outside** the class of smooth two-cone variations.

The functional, applied to a covariant rank-two tensor $U$, is
$$
 \begin{split}
 \Lambda U={}&\int_{-1}^1\int_{-1}^1
    \left(-\frac54 zP_2(s)U_{13}
               +\frac5{32}(3s^2+1)p U_{23}\right)dz\,ds\\
     &+\left[\int_{-1}^1 -\frac5{16}s p U_{23}\,dz\right]_{s=-1}^{s=1}.
 \end{split}                                                        \tag{9}
$$
Here $P_2(s)=(3s^2-1)/2$. Suppose $h$ has the regularity of §2 including (4), with $Lh$ continuous up to both ends. Then
$$
                    \Lambda Lh=-\frac5{16}
                      \int_{-1}^1 p B_{23}\,dz .                    \tag{10}
$$
To verify this use (9) first on $-1\le s\le s_0<1$ with its upper endpoint moved to $s_0$. By axial averaging and linearity only the entries $03,13,23$ of $h$ contribute. Put each successively equal to $p f(s,z)$, the other independent entries zero. In each case $f$ is smooth in $z$ at both poles on every such compact interval by smooth rotational invariance (alternatively use polynomial approximation as in CurvatureObstruction.md). Perform the angular integration by parts there. With the bulk and edge coefficients of $\partial_s^i f$ denoted by $a_i,b_i$, $0\le i\le2$, one has $a_0-\partial_s a_1+\partial_s^2a_2=0$. The upper boundary after integration in $s$ is
$$
    \int_{-1}^1\big((a_1-\partial_s a_2+b_0) f
                  +(a_2+b_1)\partial_s f + b_2\partial_s^2 f\big)(s_0,z)\,dz .
$$
The lower boundary vanishes. For all three entries the first two coefficients contain $1-s^2$, with the remaining angular factor divisible by $p$, and the last coefficients are
$$
              b_2^{03}=b_2^{13}=0,\qquad
              b_2^{23}=\tfrac5{32}s(s^2-1)p^2 .                     \tag{11}
$$
For direct checking, the triples $(a_1-\partial_s a_2+b_0,a_2+b_1,b_2)$ in the same order are
$$
 \begin{aligned}
 &\big(0,-15s z(s^2-1)p/16,0\big),\\
 &\big(-15s z(s^2-1)p/16,-5z(s^2-1)p/16,0\big),\\
 &\big(0,-5(s^2-1)(3s^2+1)p^2/64,5s(s^2-1)p^2/32\big).
 \end{aligned}
$$
These follow from the ten entry calculation of CurvatureObstruction.md, or by the exact coefficient routine in CubicCheck.py. In the limit the first two terms vanish even with a logarithmic first derivative. The angular factors displayed here control the coordinate slots uniformly at the poles (in particular $|\partial_z||\partial_\phi|=1$ in the round metric). The last term gives exactly (10) since $p\partial_s^2 f=\partial_s^2 h_{23}$. The continuity of $Lh$ justifies the limit on the original side of (9).

## 6. The axial coefficient

Take $d=e D_{Q_\xi}$ and the resulting metric Taylor coefficients. We need a homogeneous smooth infinitesimal change putting $h_1$ equal to $h_0$. Here is a justification not requiring the variable-background estimate.

The explicit field
$$
          h_{\rm ax}=h_0+\mathcal L_{Z_*}m,\qquad
          Z_*=\tfrac12(1+s)(5-2s-s^2)z\,\partial_\phi
$$
has $(h_{\rm ax})_{uu}=(h_{\rm ax})_{uA}=(h_{\rm ax})_{uv}=(h_{\rm ax})_{vv}=0$, vanishing metric perturbation at $s=-1$, and unit angular first jet $6H_{Q_\xi}$ in $y=(1+s)/2$ there. These follow by differentiating the polynomial, as in FiniteTwist.md §4. It solves $Lh_{\rm ax}=0$. In the actual fixed gauge, $F=h_1-h_{\rm ax}$ thus has zero entrance value and zero first transverse trace-free angular derivative, and $F_{uu}=F_{uA}=0$. Near the entrance subtract $\mathcal L_{\psi\partial_u}m$ with $\psi=-\tfrac14\int_0^v F_{vv}(u,z')\,dz'$ to set the $vv$ slot to zero. This preserves the two previous gauge conditions and the two entrance conditions, since $\psi$ vanishes there with its first jet. The local entrance calculation of CurvatureObstruction.md (5)–(6) then gives zero first jet and zero linearized curvature at the entrance. It applies to smooth homogeneous variations near that face without reference to the other face. Linearized curvature is gauge invariant at flat, so the curvature of $F$ is zero everywhere by the regular free-wave equation (6) with zero entrance value, or Lemma 1 of that note.

Thus $F=\mathcal L_{Z'}m$. Its homogeneity defect is again an infinitesimal Lorentz motion after removing a translation, as in §3. But $d(F(K,\cdot))$ is zero already at the entrance, since this holds for $h_1$ and for $h_0$ (its contraction with $K$ vanishes quadratically there), and $Z_*$ is homogeneous. This kills the constant Lorentz two-form. As before $Z'$ is now homogeneous and tangent to both faces. Pull back by the flow of $Z'+Z_*$ for time $-e$. The new Taylor terms of orders one, two and three are $h_0,J,D$. The latter two differ from $h_2,h_3$ by **regular** tensors by §§3–4. In particular the possible leading singularity (4) of $D$ is the same as that of $h_3$, namely $B=\sigma Y_3$ on the angular slots.

Write $T_{\rm Ric}$ for the cubic term. The Taylor identities in the open wedge are
$$
    LJ=-Q_{\rm Ric}(h_0,h_0),\qquad
    LD=-2Q_{\rm Ric}(h_0,J)-T_{\rm Ric}(h_0,h_0,h_0).
$$
In particular $LD$ extends continuously. Apply Lemma 4 of CurvatureObstruction.md to the **regular** field $J$. We get
$$
 \begin{split}
 \Lambda LD
  &=-\mathcal M LJ-\Lambda T_{\rm Ric}(h_0,h_0,h_0)\\
  &=\mathcal M Q_{\rm Ric}(h_0,h_0)-\Lambda T_{\rm Ric}(h_0,h_0,h_0)
    =-16/33 .
 \end{split}
$$
It would be incorrect to use the smooth identity $\Lambda LD=0$ on this coefficient. Instead (10) yields
$$
            \int_{-1}^1 p(\sigma Y_3)_{23}\,dz=\frac{256}{165}.       \tag{12}
$$
For $H_{Q_\xi}$ the $23$ entry is $p$ and $\int_{-1}^1p^2\,dz=16/15$. The two symmetric off-diagonal slots contribute equally to the projection ratio. The tensor in (12) is symmetric since the lower coefficients $Y_1,Y_2$ vanish and $r\mathcal R$ is self-adjoint for the angular metric. Equivalently use (3) of ConeScattering.md. Axial invariance now fixes the entire projection, giving $\Pi Y_3=(16/11) Q_\xi$.

## 7. The five-dimensional formula and sublevel sets

The construction is equivariant under rotations. This follows from uniqueness and the geometric normalizations. The angular transport is fixed by the incoming marking, and the reference section in (1) of ConeScattering.md is constant. Thus the homogeneous cubic $Q\mapsto\Pi\mathcal Y_3(D_Q)$ commutes with $SO(3)$ conjugation. Every such cubic is a multiple of $\operatorname{tr}(Q^2)Q$. Indeed on diagonal matrices the output is diagonal by the half-turns and permutation equivariant by signed permutations. A diagonal entry is a cubic in the distinguished eigenvalue and the symmetric polynomials of the other two. With trace zero it is a linear combination of the cube of the distinguished eigenvalue and that eigenvalue times $\operatorname{tr}(Q^2)$. The characteristic equation for a trace-free three by three matrix reduces its cube to $\operatorname{tr}(Q^2)Q/2+\det(Q)I$. The output trace is zero, so the scalar part cancels. Orthogonal diagonalization can be chosen orientation preserving. This proves the assertion. Since $|Q_\xi|^2=2/3$, (12) fixes the multiple as $24/11$, proving (2).

For each unit $Q$ take the real function
$$
                  F(t)=\big\langle \Pi\mathcal Y(d+tD_Q),Q\big\rangle .
$$
At the origin the third-derivative tensor evaluated on this direction and paired with $Q$ gives $144/11$. By continuity in operator norm, uniformly for the compact unit sphere of $V$ on a common sufficiently small input ball, $F'''(t)\ge72/11$ whenever the argument lies in the ball. Four distinct zeros would violate Rolle's theorem. Also on a sublevel set $|F|\le c\delta$ of length $\ell>0$ one can choose four ordered points with consecutive separation at least $\ell/5$ (take four interior quantiles with the indicated gaps, or approximate them). The third divided difference has absolute value at most $C\delta/\ell^3$ by the interpolation formula, and equals $F'''(\theta)/6$ at some interior point. This proves (3) since $|\Pi Y|\le C\|Y\|_2$. On a line through zero the $O(|t|^3)$ upper bound shows sharpness. The same polynomial test in a fixed direction applied to $\Pi\mathcal Y_3$ shows its nonzero set is open dense in the data space. Taylor's theorem with the bounded fourth derivative from ConeScattering.md proves the two-sided bounds, including the stated uniform neighborhoods by compactness and (2).

Finally $\mathcal Y\ne0$ is exactly the singular alternative in AffineConeExit.md. Take the exponents there as in §1 of GenericConeSingularity.md to conclude all its tidal and chart-independent nonextension statements. A vanishing exit shift would imply regularity in both the optical and affine gauges by OutgoingTwist.md §3, contrary to (2) of ConeScattering.md and the transport lower bound. Thus the homothety has positive norm squared somewhere on the limiting cone. This finishes the proof.

**Limits.** We have not identified all zeros of the cubic in the infinite-dimensional input space. The estimate for the projection in (2) is exact on the five-dimensional magnetic quadrupole subspace only. The result does not say that all other modes of the outgoing tensor vanish even for those data. Nor does it claim a Lipschitz obstruction or nonextendibility at every individual angular point. The smooth spacelike filling problem is separate and cannot be bypassed by viewing the homogeneous angular data as arbitrary spacelike perturbations.
