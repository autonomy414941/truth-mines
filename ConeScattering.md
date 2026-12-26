# Smooth dependence of the singular curvature coefficient on angular data

**Paper theorem.** This note differentiates the outgoing obstruction in AffineConeExit.md, not a hypothetical regular metric on the closed wedge. It is important that positive affine distance to the unknown outgoing face is the radial coordinate used in identifying the singular curvature. The direct weighted estimates of HomogeneousEnergy.md give a finite-derivative dependence theorem. As usual, each extra data derivative and each extra angular output order may require a smaller ball and higher, but finite, input order. CubicScattering.md computes the first nonzero order.

## 1. Statement

Use the smooth incoming data coordinates $d=(a,c)$ and the actual homogeneous vacuum exterior of GenericConeSingularity.md §1. In the opposite chart reverse the optical directions as in HomogeneousEnergy.md §8. Normalize the angular labels to agree with the incoming labels at the initial face, using the transported $dv$-shift chart of RegularExitEstimate.md §1. In the reversed chart in this note $u=-1$ corresponds to positive original scale $v_{\rm orig}=1$. The positive transverse affine distance $r$ is as in (2) of AffineConeExit.md. Let
$$
       Z=A^{\rm tf},\qquad A=\tfrac12\gamma^{-1}\partial_r\gamma
$$
in that chart. Fix a small constant section $r_0>0$ and set $t=\log(r_0/r)$. Use the transport operator $\mathcal L_0$ frozen at the exit and the corresponding source $H_0$ of (10)–(12) of AffineConeExit.md. Define
$$
 {\cal Y}(d)=\lim_{t\to\infty} e^{t\mathcal L_0}
                 \big(\mathcal L_0 Z(r_0e^{-t})+H_0\big) .            \tag{1}
$$
This is a trace-free mixed tensor in the fixed angular marking. The value depends on the choice of $r_0$ by an invertible transport. In particular its vanishing is independent of that choice.

**Theorem 1.** Given finite $k,j\ge0$, on a small $H^N$ ball with $N$ sufficiently large the map (1) has continuous bounded derivatives through order $j$ taking values in angular $C^k$. This includes a continuous extension with those derivatives from smooth inputs. After increasing $N$ the following expansions hold with the indicated derivatives in data and angular variables and with errors uniform in their operator norms:
$$
   r\partial_r Z=e^{-t\mathcal L_0}\mathcal Y+O(r^{2/3}),\qquad
   r\mathcal R=e^{-t\mathcal L_0}\mathcal Y+O(r^{2/3}).                \tag{2}
$$
Here $\mathcal R=A'+A^2$ is the affine tidal endomorphism. No regularity of the metric at the exit is required. In particular this assertion applies when the curvature blows up there for all nearby data.

A second statement uses Taylor coefficients at flat data, always **including the Taylor denominators**. In the fixed wedge of RegularExitEstimate.md §1 let $g(\tau)$ be the metric on any smooth input line through flat, let $h_i=[\tau^i]g$ be its coefficients on the open side, and write $Y_i=[\tau^i]\mathcal Y$.

**Theorem 2.** If $Y_i=0$ for $1\le i<m$ then those $h_i$ are regular up to both faces to any required fixed finite order. At order $m$ the two left sides of (2) have coefficient $Y_m+O(r^{2/3})$. The metric coefficient $h_m$ has a continuous trace at the exit, has at most logarithmic first radial derivatives, and has a well-defined leading second radial derivative:
$$
       \lim_{r\downarrow0} r\,\partial_r^2 (h_m)_{AB}
                                =2(\sigma Y_m)_{AB}.                 \tag{3}
$$
Here $A,B$ are **covariant angular** slots at original $v_{\rm orig}=1$. The analogous limit is zero for every other slot in the local affine chart. The estimates hold with any prescribed finite number of angular derivatives. If $Y_m=0$ then $h_m$ too has the same finite-order regularity as the earlier coefficients. The order $m$ and all required output orders are fixed before choosing the neighborhood. A statement about the jet at zero along a smooth direction can thus be used at arbitrarily high order even though the size of the neighborhood is not uniform in that order.

## 2. Derivatives on the open side

Use HomogeneousEntrance.md and the regular middle-band Cauchy argument of HomogeneousEnergy.md. Up to any fixed positive $x$ the solution has the claimed ordinary dependence with spare derivatives. The angle transport from the entrance has that property too. Its apparently singular equation $\partial_x\vartheta=-(b/x)(\vartheta)$ on the first band has a regular coefficient since $b$ vanishes quadratically. In the exit chart only a fixed angular relabeling depending on the data is involved, obtained on the middle band. We must prove estimates with losses independent of how close $x$ is to zero.

Use all the notation of HomogeneousEnergy.md, in particular the Fermi screen frame, $U=\sqrt q W_0$, $q=e^{2f}$ and
$$
       \mathscr B=(E,b,\eta,\psi,\tau_{\rm rot},G) .
$$
Here $\tau_{\rm rot}$ is the rotation called $\tau$ there, unrelated to an input parameter. Work with angular Sobolev norms $\|\cdot\|_n$ at one sufficiently high fixed order at each differentiation step. The scalar $x$ here is the ratio in the **reversed optical chart**, before the affine change.

We prove by induction that finite data derivatives of the following quantities obey the indicated bounds, with an arbitrarily small **positive** loss $e$:
$$
 \begin{array}{ll}
 \mathscr B,\ C & O(1),\\
 f,\ q^{\pm1},\ q^{\pm1/2},\ J,\bar\eta,\ x U,\ x W_0,\
                 W_1,W_2,W_3,W_4 & O(x^{-e}).
 \end{array}                                                        \tag{4}
$$
These are bounds of multilinear operators on input directions of norm at most one. They are available at any chosen finite angular order, subject to the stated change of input order. The case of no derivative follows from (10)–(16) and §§5–6 of HomogeneousEnergy.md. In particular one must use the one-order improvement for $W_1$. We need no such uniform assertion for $W_2$.

For the induction, fix a mixed variation of order $i>0$. Write $\dot F$ for that whole variation. All lower variations in the proof may be estimated at two or more extra angular orders with a total loss as small as prescribed. More precisely fix $0<a<1/100$ and take $e_0<a/100$ for the **combined** loss of undifferentiated coefficients, their angular derivatives in use, and products of lower data variations at this step. This is possible since the equations have finitely many factors and the input size and angular orders can be chosen recursively. In terms where there is no top variation, use the same convention. Unweighted coefficients in the induction, and in particular the zeroth order $\mathscr B,C$ errors of the background, retain their uniform bounds. Work on $0<x\le x_0\le1/4$ and put $\partial_t=-x\partial_x$ for this calculation, independent of the additive constant in logarithmic time.

## 3. A weighted differentiated estimate

Let $P^2$ be a sum of squares, each in the norm $\|\cdot\|_n$ with angular components and fixed rotation bundles as in (12) of HomogeneousEnergy.md. The first part consists of the squares of
$$
 \dot{\mathscr B},\quad x^{a/2}\dot f,\quad x^{a/2}\dot C,\quad
 x^{3a}\dot{\bar\eta},\quad x^{3a}\dot J,\quad
 x^{1+a}\dot U,\quad x^{1/2+a}\dot W_1,\quad
 x^{w_2}\dot W_2,\quad x^{w_3}\dot W_3,\quad x^{w_4}\dot W_4,
                                                                    \tag{5}
$$
where
$$
                   w_2=w_3=2a,\qquad w_4=a/4 .
$$
Add for $j=1,2,3$ the paired squares
$$
          \sum_{k=0}^n\int x^{2w_{j+1}+1} q\,|D^k\dot W_j|^2\,
                                                    dA_\sigma .      \tag{6}
$$
These are subdominant since
$$
    w_{j+1}+\tfrac12-w_j>0\qquad
       (w_1=1/2+a,\ 1\le j\le3).
$$
In these estimates use the substitution $U$ on the original first pair before all differentiation, writing also $q W_0=\sqrt q U$ elsewhere. We show for a constant independent of the positive ratio
$$
                   \partial_t P^2\le C x^{a/8}(1+P^2).               \tag{7}
$$
The proof uses only bounds on the actual solution and its lower variations. It does not presume a uniformly regular chart at $x=0$.

Here are the details of the differentiated transport terms. Taking $\dot{}$ in a displayed product means a sum of terms with a single top variation and terms of lower orders. The effects of $\dot q$ and $\dot{\sqrt q}$ have bound $C x^{-a/2-e_0}(1+P)$ by the chain rule. A drift differentiated in a top variation contributes $\dot b$ times an angular derivative of a background, with no top-order angular derivative on that background needed beyond the spare order in (4).

1. The equations for $\dot{\mathscr B}$ have a factor $x$ on their right in $t$ by (4)–(6) of HomogeneousEnergy.md and the stated curvature projections there. Every differentiated product has norm bounded by $C x^{-1/2-a-e_0}(1+P)$ **before** this factor. The worst variation is $\dot W_1$ and there is no $W_0$. Thus the square derivative is bounded by the right of (7).
2. For $f$ use the scalar transport in (6) of that note. The weight $x^{a/2}$ gives damping $a/2$ in the norm, and the background $b$ commutators including divergence cost $C_n\mu$ with $\mu$ arbitrarily small. The source after weighting is bounded by $C x^{a/2-e_0}(1+P)$, since $\dot\psi,\dot b$ are unweighted.
3. For $C$ use $n C=2\psi C-C^2+\mathbf R_n$ in screen covariant derivative. On the component variation the principal matrix for time $t$ around $C_*=-I/(1+x)$ is $1-2/(1+x)\le-3/5$, from its degree term and the differentiated square. Errors from $C-C_*$, $\tau_{\rm rot}$ and $\psi$ and the angular transport commutator have norm $C_n\mu$ before absorption. The external top variation of the curvature is $\dot W_4$, so the weighted sources have size at most $C x^{a/4-e_0}(1+P)$.
4. For $\bar\eta$ use (7)–(8) of HomogeneousEnergy.md with their component version. The part from $I+C_*$ costs $C x$ and the rest of the self-interaction and drift commutator costs $C_n\mu$. The weight provides damping $3a$. After multiplication by this weight the source with $\dot W_3$ costs $C x^a P$. The terms with $\dot C$ multiplying the old $\bar\eta$ or $\eta$ and the lower variations fit in $C x^{a-e_0}(1+P)$. No differentiated angular Codazzi source remains.
5. For $J$ the right side in $t$ has only the exceptional $x\sqrt q\,U$ besides products with the explicit $x$ and the quadratic shape. Its weighted variation has norm at most $C x^{2a-e_0}(1+P)$ from $x^{1+a}\dot U$ and $x^{a/2}\dot f$. All other products retain a positive power from $x$. These bounds prove (7) for the stated transport contributions by choosing $C_n\mu<a/8$.

For the curvature terms retain the **paired** angular derivatives. Use (9) of HomogeneousEnergy.md. In each pair the angular directions are $m,\bar m$, with common coefficients after weighting. Angular integration by parts and the commutator estimates used for (13) there apply unchanged.

* In the first pair the leading coefficient on $x^{1+a}\dot U$ in time $t$ is $\lambda_0-1-a=-a+O(x)$ before the small diagonal and drift terms. The $x^{1/2+a}\dot W_1$ square has its own weight damping. The principal angular pairing in these weighted variables has coefficient $\sqrt{xq}$, so its commutator and coefficient errors cost $C x^{1/2-e_0}P^2$. The remaining top sources on the $U$ row are $\dot b,\dot A_0,\dot\psi$ times $U$ or an angular derivative thereof, and terms with $W_1,W_2$ or their derivatives in the input. The former group costs $C x^{a/2-e_0}(1+P)$ after the weight, since the largest loss on $\dot A_0$ is $a/2$ from $\dot C$. The latter costs at most $C x^{1/2-3a-e_0}(1+P)$ after removing the principal term. In the $W_1$ row one must include $\dot{\bar\eta}$ times $U$, and the derivative of $\bar m f$ times $U$. Use $\bar m f$ expressed by the components of $(\eta+\bar\eta)/2$ exactly as in the undifferentiated equation. These contributions, including the factor $x$ of conversion to $t$, cost at most $C x^{1/2-2a-e_0}(1+P)$ in the weighted norm. All other products here have at least the same spare power or the smaller positive power $a/2-e_0$.


* For $j=1,2,3$ combine (6) with the corresponding square for $\dot W_{j+1}$. The derivative of its first-row $q$ combines with drift into $2\psi q$, as in HomogeneousEnergy.md. The first-row terms without principal angular derivatives are bounded after pairing by
$$
              C x^{2w_{j+1}+1-2w_j-e_0}(1+P^2)
$$
for terms involving $\dot W_j$ and its drift commutators. For the other terms on that row the factor is at worst
$$
             C x^{2w_{j+1}+1-w_j-\max(3a,w_{j+1},w_{j+2})-e_0}
                         (1+P^2),
$$
omitting out-of-range weights. In fact $\dot c_m$ uses $\dot J$ and the remaining data differentiations of coefficients or angular principal directions use the smaller losses given in (5). The angular cancellation leaves errors bounded by $C x^{1+w_{j+1}-w_j-e_0}P^2$. On the second rows the only term that could contain $W_0$ is $-q b_{\bar m} W_0$ at $j=1$. Use $x\sqrt q\, b_{\bar m}U$ with the weight $x^{w_2}$. Its variation is bounded by $C x^{a-e_0}(1+P)$ in the angular norm since $\dot U$ loses $1+a$ and $\dot b_{\bar m}$ uses only $\dot C$. All other second-row sources after removal of the principal term have bound $C x^{1+w_{j+1}-(1/2+a)-e_0}(1+P)$. The diagonal weight on the second row has favorable sign.

Every retained positive exponent is at least $a/8$. These estimates follow by the fixed $H^n$ algebra inequality, putting the single top-order factor in its norm of (5), and paying the total spare loss $e_0$ only on coefficients or lower variations. In particular no factor of the inverse smallest lapse multiplies a commutator on the leading transport equation. This proves (7). Integration yields $P\le C$, since the initial variations have bounded norm and $x^{a/8}$ is integrable in logarithmic time.

To obtain (4) at order $i$, improve $\dot W_1$ at one fewer angular derivative using its $\partial_x$ equation. The most singular differentiated terms involve $\sqrt q$ times $\dot U,\partial_\theta\dot U$ or coefficients with variation of $\bar\eta$ times the old $U$. Their sum is bounded by $C x^{-1-3a-e_0}$. Integration gives $\|\dot W_1\|_{n-1}\le C x^{-4a}$. The definition of $C$ in (2) of HomogeneousEnergy.md gives a uniform bound on $\dot C$ at one fewer derivative using $\dot b,\dot E$ and $x\dot{(qJ)}$. The rest follows from (5) and the chain rule. This proves (4) by taking $a$ small relative to the desired $e$. Differentiating the conormal system of HomogeneousEnergy.md §6 gives exactly the same conclusions with any fixed finite number of conormal derivatives and arbitrarily small positive losses. The derivatives of the ordinary $\partial_x\eta,\partial_x\psi$ use (4) with the improved $W_1$ bound and the curvature projections of its §2. Thus the three lines of its (3) hold for differentiated errors, with a constant for unit input directions instead of the factor $\epsilon$.

## 4. Affine gauge, traces and transport

We justify the convergence in (1) with derivatives. All estimates can first be read for smooth parameter families. The argument just proved is uniform in the unit input directions, at a prescribed finite cost. In what follows one may always start with an arbitrarily small positive loss, choosing it after the finite number of operations. The affine parameter at $u=-1$ is $r=\int_0^x q(y)\,dy$. Its data derivatives satisfy $O(x^{1-e})$, with the same angular and conormal bounds and $q^{\pm1}=O(x^{-e})$. Differentiation at fixed $r$ replaces an input derivative $\partial$ by
$$
                   \partial-\frac{\partial r}{xq}x\partial_x .
$$
The same formula applies for angular derivatives, and $r\partial_r=(r/(xq))x\partial_x$. These identities and $c_e x^{1+e}\le r\le C_e x^{1-e}$ prove the needed small-loss bounds in the new variables at all fixed orders. All ratios in these operations cost only arbitrarily small powers.

Use the exact relations (7)–(9) of AffineConeExit.md in the affine chart (6) there. Its radial derivatives are denoted by primes in the rest of this note. With the chosen finite data and angular derivatives, $A=O(r^{-e})$ and the radial derivatives of
$$
                         \gamma,\quad B,\quad c',\quad \eta,\quad
                         \operatorname{tr}A                         \tag{8}
$$
are $O(r^{-e})$. Indeed the algebraic formulas give preliminary bounds with small losses for all these fields (use $c=O(r^{1-e})$), and the first five equations of (9) there give the claimed derivative bounds. Thus the fields have traces with bounded derivatives and differences from those traces $O(r^{1-e})$ by integration. The same holds for $c/r$ by averaging since $c(0)=0$. These estimates also show that the trace derivatives are genuine derivatives, by uniform convergence of the differentiated fields.

Recall that the equation for $Z$ in that note reads
$$
        rZ'=\mathcal L_0 Z+H_0+\mathcal F,\qquad
                 \mathcal F=O(r^{3/4}).                              \tag{9}
$$
In (9) all the stated finite derivatives of the error obey the same bound. Indeed a difference from a trace in a coefficient supplies $r^{1-e}$ and the remaining factors have arbitrarily small losses, allowing additional angular derivatives for $Z$. The limiting operator is a scalar angular drift on components plus a zeroth-order matrix. Its coefficients are uniformly small with as many angular derivatives as prescribed. Their data derivatives are bounded. Angular transport $\Pi(t)=\exp(t\mathcal L_0)$ for either sign of time has norm at most $C\exp(C\epsilon |t|)$ in angular $C^k$. Its $i$th data derivative as a map from $C^{k+i}$ to $C^k$ has bound
$$
             C_i(1+|t|)^i \exp(C_{k,i}\epsilon |t|).
$$
To verify this, differentiate the transport equation and use variation of constants. Each differentiated operator costs one angular derivative, and each iterated time integral lies on a simplex. The exponential factors along ordered subintervals use only the total length. Equivalently use characteristics differentiated in parameters with extra angular orders to justify the convergence of difference quotients.

Now set $Y(t)=\mathcal L_0 Z+H_0$. Then
$$
 \mathcal Y=Y(0)-\int_0^\infty \Pi(s)\mathcal L_0\mathcal F(r_0e^{-s})\,ds,
 \qquad
 Y(t)=\Pi(-t)\mathcal Y+
        \int_t^\infty \Pi(s-t)\mathcal L_0\mathcal F(r_0 e^{-s})\,ds .
                                                                    \tag{10}
$$
All required differentiated integrals converge uniformly. The tail in the second formula is $O(e^{-3t/4})$ even after these differentiations. Equations (9)–(10) and $r\mathcal R=r Z'+O(r^{1-e})$ give (2), the trace term being controlled by (8). Smallness and compact positive sections justify a common choice of $r_0$.

For completeness, all operations on the open side are differentiable with the finite-order bounds specified above for smooth input directions. Uniform derivative bounds at one more order yield Lipschitz estimates on the retained derivatives by integration on line segments, in their multilinear operator norms on the dense smooth subspace. Thus the functions and derivatives extend uniquely to the smaller Sobolev ball. The integral identity along segments passes to the limit and gives the claimed Fréchet derivatives. No assertion concerning high regularity of an extension as a Lorentz metric at the singular face is involved. This proves Theorem 1.

## 5. Taylor coefficients at zero

Use the change of variables in §1 of RegularExitEstimate.md for **all** the small solutions on their open side. The translation is the integral of $q-1$ from the incoming end to the exit at unit scale in that notation. Its entrance integrability follows with derivatives from $q=1$ and $\partial_v q=0$ there. Its exit integrability, with derivatives, follows from (4). The cutoff change is therefore smooth in parameters to the stated finite orders. In this fixed chart the original coordinate $-u_{\rm orig}$ near the exit is exactly the reversed affine distance $r$. Near the entrance the changes are regular. The Taylor coefficient equations are thus equations on a **common** open wedge, smooth up to its entrance.

At zero data $\mathcal L_0=0$ and $\mathcal Y=0$. If $Y_i=0$ below order $m$, (2) gives $[\,\tau^m\,]\,rZ'=Y_m+O(r^{2/3})$, and the same for $r\mathcal R$. Here the bracket indicates coefficient extraction, not an unscaled derivative. The corresponding $Z_m$ equals $Y_m\log r$ plus a finite trace and $O(r^{2/3})$. If $Y_m=0$ this gives the first convergence estimate for the regularity step. Induct on the data order. In (4) of HomogeneousEntrance.md, which is the local system (9) of AffineConeExit.md without imposing any entrance initial conditions, differentiate in the data at the flat solution. The lower coefficients are regular by induction. The first five radial equations show that if $Z_m$ and the other unknowns are continuous through $j-1$ radial derivatives, the fields (8) are continuous through $j$. At the same time $c/r$ gains that order by averaging. In the equation for $Z_m$ the only remaining coefficient acting on $Z_m$ is the flat one, namely $-2r/(1+r)$, with zero angular drift. The source terms at order $m$ now have the required $j$ derivatives, allowing a finite angular cost. Differentiating $j$ times gives
$$
        r w'=(-j-2r/(1+r))w+H_j,\qquad w=\partial_r^j Z_m ,
$$
with continuous $H_j$. The solution from zero has a continuous trace by the integrating factor $r^j(1+r)^2$. The singular homogeneous term is excluded at $j=1$ by $Z_m'=O(r^{-1/3})$ when $Y_m=0$. For $j\ge2$ the preceding differentiated equation gives $w=O(1/r)$, again excluding that term. This proves regularity at all required orders if $Y_m=0$.

If $Y_m$ is not zero, differentiate $\gamma'=2\gamma A$ once more. All lower coefficients are regular. The radial derivative of the trace has the integrable estimate of (8), while the derivative of the trace-free part has leading $Y_m/r$. This gives (3). Also $B'=-4\eta^\sharp$ and the equation for $c''$ show that $r B''$ and $r c''$ have zero order-$m$ limit. In passing to the metric the mixed coefficients include products of $\gamma$ with the shift, but the undifferentiated-in-data shift at flat vanishes. Thus no other slot has a nonzero limit. The claims on first derivatives and continuous values follow directly from the integrated formula for $Z_m$ and (8). Homogeneity restores all scale derivatives. At fixed Cartesian radius one with $s=t_{\rm cart}/|x_{\rm cart}|$, one has $r=(1-s)/2$ and $v_{\rm orig}=(1+s)/2$ near this face. Consequently
$$
        \lim_{s\uparrow1}(1-s)\partial_s^2(h_m)_{AB}
                                  =(\sigma Y_m)_{AB} ,              \tag{11}
$$
while the other coframe slots of CurvatureObstruction.md §4 have zero limit. Indeed the two $r$ derivatives give the factor $1/4$ and the ratio $(1-s)/r=2$. Terms with scale derivatives of homogeneous coefficients are of lower order by the first derivative bound and the explicit factor $r$ whenever the scaled ratio is differentiated in the scale. This proves Theorem 2.
