# Prescribing both expansions on the same surface in complete vacuum data

**Paper proof.** This strengthens the sign perturbation of VacuumPulses.md to exact local prescription and studies the thin space where *both* expansions are held fixed. The motivation is the issue with perturbing data while retaining a given MOTS in [Chruściel–Galloway, arXiv:1308.6057, pp. 3–4, including footnote 1](https://arxiv.org/abs/1308.6057). Their perturbation theorem controls localization under a no-KID condition. Here we require neither stability nor a no-KID assumption and allow changes of asymptotic charges. Surface metric and normal connection are free. This is not a prescription of full Bartnik boundary data.

For comparison, [Lee–Lesourd–Unger, Proposition 3.5 and Remark 1.2](https://arxiv.org/abs/2112.12017) give surjectivity for constraints and one expansion on a compact boundary and allow prescription of the expansion. [An, Theorem 1.2 and (1.2)](https://arxiv.org/abs/2007.05452) gives a smooth constraint manifold for fixed Bartnik data, including $H$ and the induced trace of $k$, in the exterior of a ball. The requirement here is smooth vacuum data through a marked **interior** surface on the whole manifold. Its compact side can carry signed adjoint obstructions even for Euclidean data, as calculated in §5.

## 1. The results

Let $S$ be a fixed smooth closed connected embedded surface in $\mathbb R^3$. Use the smooth asymptotically flat vacuum space $\mathcal D_\lambda$, $1/2<\lambda\le1$, of GenericVacuum.md §1, and write
$$
 \Theta(d)=(\theta_+,\theta_-),\quad \theta_\pm=-\mathrm{tr}_S k\pm H,\qquad d=(g,k).
$$
The future unit normal $T$, $k=-\mathcal L_Tg/2$, outward unit normal $\nu$, and null normals $T\pm\nu$ are those of the **resulting** data. Comparisons of functions use the given marking of $S$.

**Theorem 1.** The map $\Theta:\mathcal D_\lambda\to C^\infty(S)^2$ is open. More precisely, in every neighborhood of every datum $d$ there is a datum $d'$ with exactly $\Theta(d')=\Theta(d)$ at which a local smooth prescription is possible by an elliptic surface equation with finitely many additional real parameters. Here smooth targets near $\Theta(d)$ give smooth data and continuous dependence in the smooth topology, with smooth dependence on smooth finite-parameter families. One may take $d'-d$ small in the stronger seminorms of weights $1,2$. A local section need not pass through $d$ itself.

Given any realized pair of smooth functions $b=(b_+,b_-)$, put $\mathcal F_b=\{d:\Theta(d)=b\}$ with the relative topology. This is a closed Baire subspace. Let $\widehat\chi_\pm$ be the trace-free null second forms of $S$.

**Theorem 2.** In $\mathcal F_b$ a relatively open dense subset has the following properties simultaneously.

1. Each $\widehat\chi_\pm$ is transverse to the zero section, hence has only finitely many zeros. They have no common zero.
2. For each identically zero $b_\pm$, the full scalar MOTS stability operator of that sheet on the initial slice is invertible.
3. If $b_+=b_-=0$, the two-component extremal surface equation in spacetime normal graphs has invertible differential as well.

Consequently if $b_+=0$ the given **marked outward MOTS persists** in this perturbation and there are strictly outer trapped surfaces arbitrarily close to it in the same slice of each datum in the open dense subset. Its development is future null geodesically incomplete. If $b_\pm\le0$, there are strictly future trapped surfaces arbitrarily close to $S$ in the same development for the open dense subset. Time reversal gives the past versions. These are statements inside an exact level set. Ambient residuality alone would give none of them. No claim is made that the generic principal eigenvalue at a fixed MOTS has a particular sign.

## 2. The signed obstruction

We first prove a stronger dual statement than the separation result of VacuumPulses.md. Write $P=D\Phi_d$, $B=D\Theta_d$, $L=I-\mathcal R P$ for the constraint operator, surface derivative and linear constraint projection of its §2. The interior $\Omega$ is the bounded side of $S$. Take any smooth real pair $\mu_\pm$ on $S$ such that
$$
  \langle\mu,BLw\rangle=0\quad\text{for all compact smooth }w,\qquad
  \langle\mu,B\mathcal R F_i\rangle\ge0\quad\text{for all profiles }F_i. \tag{1}
$$
The pairings use area measure. Profiles are $F_i=a_i^2(1,\epsilon_i n_i/2)$ with $a_i$ compact in an interior ball, $\epsilon_i=\pm1$, $n_i$ the normalized differential of a noncritical phase there. **There is no sign restriction on $\mu$. We claim $\mu=0$.**

Assume otherwise. Exactly the argument through (6) of VacuumPulses.md, which does not use positivity of the surface measures, gives a smooth vacuum KID on $\overline\Omega$, written as lapse $N$ and physical shift $Z=-Y/2$. Its pairing with a constraint source $f$ is
$$
 \langle\mu,B\mathcal R f\rangle
                       =\int_\Omega (N,-2Z)\cdot f\,dV_g \tag{2}
$$
for compact smooth $f$. In particular $N\ge |Z|$ by (1). On $S$,
$$
        Z=w\nu,\qquad \mu_\pm=-w\mp N. \tag{3}
$$
Here $w$ is scalar in the boundary formulas. Let $\sigma$ be the induced metric, $h(X,Y)=g(D_X\nu,Y)$, $l=k|_{TS}$ and $\kappa=k(\nu,\nu)$. With $e=D_\nu N-w\kappa$, the full tangential boundary identities are
$$
                   wh=Nl,\qquad Nh-wl=e\,\sigma. \tag{4}
$$
The first is the tangential Killing equation $\mathcal L_Zg=2Nk$. To verify the second, vary the metric by a tensor $q$ purely tangential in value on $S$ and with $D_\nu q=0$ there, leaving the second form fixed. The change of $H$ is zero, as follows in Gaussian normal coordinates by differentiating $\mathrm{tr}_\sigma(\partial_\nu\sigma)/2$. Both expansion changes are $l:q$. On integrating the scalar variation paired with $N$ by parts, the boundary coefficient on $q$ is $-Nh+(D_\nu N)\sigma$. In the momentum variation the differentiated metric terms paired with $Y$ are
$$
 Y^j\left(-k_j{}^a D^i q_{ia}
       +\tfrac12 k_j{}^a D_a\mathrm{tr}_g q
       +\tfrac12 k^{ab}D_j q_{ab}\right).
$$
They contribute $-w(\kappa\sigma+l)$ at the boundary. Equating the sum to $-2wl$ by (2) applied to $P(q,0)$ gives (4).

In the interior $N>0$ by finite-type uniqueness and $N\ge|Z|$. At a boundary zero of $N$, nonnegativity gives $d_SN=0$, and $|w|\le N$ gives $w=0,d_Sw=0$. Thus $D_AZ=0$ in all components by $Z=w\nu$ on $S$. The mixed and normal Killing equations give $\langle D_\nu Z,E_A\rangle=-\langle D_AZ,\nu\rangle=0$ and $\langle D_\nu Z,\nu\rangle=N\kappa=0$. Now $D_\nu N=0$ by (4). Again this is impossible. Thus $N>0$ on the closure.

## 3. Vanishing normal electric flux

Form the stationary vacuum cylinder of the KID, with metric
$$
 G=-N^2dt^2+g_{ij}(dx^i+Z^idt)(dx^j+Z^jdt),\qquad
 K=\partial_t=NT+Z,\qquad f=-G(K,K)=N^2-|Z|^2\ge0 .
$$
All coefficients are smooth up to the boundary. We will prove $e=0$ on $S$. On the null part of the boundary this already follows from (4), since
$$
                       f h=N e\,\sigma \quad\text{on } S. \tag{5}
$$

On a component of $\{f>0\}\cap S$ consider the stationary timelike tube. Its induced metric is $-f dt^2+\sigma$ by (3), and its outward unit normal is $m=(N\nu+wT)/\sqrt f$. Its second form $D(U,V)=G(\nabla_U m,V)$ satisfies
$$
            D_{AB}=c\sigma_{AB},\qquad
            D_{tt}=-cf,\qquad c=e/\sqrt f .
$$
Indeed the first follows from (4), and the second from $D(K,K)=-m(f)/2$, $K(f)=0$, $\nu(f)=2Ne$. For the latter use $g(D_\nu Z,\nu)=N\kappa$. The mixed components are stationary but need not vanish. In the contracted Codazzi equation of the tube, vacuum gives $\mathrm{div}\,D=d(\mathrm{tr}\,D)$. In a spatial tangential direction the two sides are respectively $\partial_A c$ and $3\partial_A c$. To check the mixed terms, the $t$ derivative vanishes, and the only relevant additional Christoffels are $\Gamma^B_{tt}=\partial^B f/2$ and $\Gamma^t_{tA}=\partial_A f/(2f)$ whose terms cancel. Thus $c$ is constant on the component. By (5), $c\sigma=\sqrt f\, h/N$. If the component has a boundary in $S$, the constant must vanish.

The remaining case is $f>0$ everywhere on the connected $S$. The Killing two-form
$$
                F(U,V)=G(\nabla_U K,V)=\tfrac12 dK^\flat(U,V)
$$
satisfies $dF=d{*F}=0$ by vacuum. In particular $E=F(T,\cdot)$ on the slice is divergence free and $E(\nu)=e$. This last identity follows by antisymmetry and differentiating $G(T,K)=-N$. Hence $\int_S e\,dA=0$. The constant $c$ is zero here as well since $e=c\sqrt f$. This proves the assertion on all of $S$.

## 4. A zero energy identity and the topological contradiction

In addition to $E$ write $B_F=(*F)(T,\cdot)$, $E_K=F(K,\cdot)|_{T\Omega}$ and $B_K=(*F)(K,\cdot)|_{T\Omega}$. Stationarity and the source-free equations imply
$$
 E_K=\tfrac12 df,\qquad d B_K=0
$$
on the slice. Also $B_F$ is up to sign the spatial star of $\frac12 d Z^\flat$, since $K^\flat$ restricts to $Z^\flat$. Consequently
$$
 \int_\Omega (E\cdot E_K+B_F\cdot B_K)\,dV_g=0. \tag{6}
$$
For the first term integrate by parts using $E(\nu)=0$. For the second use Stokes on $Z^\flat\wedge B_K$ and (3), which says that the boundary pullback of $Z^\flat$ vanishes. No global potential for $B_K$ was assumed.

The integrand equals twice the Maxwell stress tensor of $F$ paired with $T,K$, by adding the expressions with $F$ and $*F$. In a $T$-frame it is bounded below by
$$
        (N-|Z|)(|E|^2+|B_F|^2)
$$
since the spatial flux has magnitude $2|E\times B_F|\le |E|^2+|B_F|^2$. Therefore $F=0$ wherever $f>0$. On that open set $df=0$. At each interior zero also $df=0$ by nonnegativity. Connectedness shows that $f$ is constant.

If $f=0$ identically, (3) gives $w=\pm N$ with constant choice on $S$. The stationary exit-boundary contradiction in VacuumPulses.md §4 applies, reversing time if necessary. In particular that argument does not require $K$ timelike anywhere.

If $f$ is a positive constant, $K$ is parallel. The orbit metric
$$
                   g_Q=g+f^{-1} Z^\flat\otimes Z^\flat
$$
on $\overline\Omega$ is flat. Indeed locally the metric is a product with the parallel timelike direction, so the three-dimensional Riemannian factor is Ricci flat and hence flat. Equivalently $K^\flat=-fdt+Z^\flat$ is closed and one can change the time coordinate locally. The boundary is totally geodesic in $g_Q$, since its tangential vectors are horizontal, $m$ is horizontal and $D_{AB}=0$. This is impossible for the bounded side of a connected surface in $\mathbb R^3$.

Here are details of the topology. Double the compact flat region across its totally geodesic boundary. The result is a smooth closed flat manifold by local Euclidean reflection. In its complete Euclidean universal cover the lifts of the separating surface are complete affine planes and are disjoint, hence parallel. The family is locally finite and unbounded in both normal directions, since distance to the union of the planes is bounded by compactness of the double. Each closed complementary slab covers one of the two copies of $\overline\Omega$ with its boundary. This follows by restriction of the covering, using half-ball charts at the planes and path lifting on the copy. The slab is simply connected. Its deck group preserves the middle plane and normal contraction to that plane is equivariant, also under exchange of the two boundary planes. Thus $\overline\Omega$ retracts onto a compact surface without boundary and $H_2(\overline\Omega;\mathbb Z/2)\ne0$. But Alexander duality in $S^3$ gives zero since the complement is connected. This contradiction finishes the proof of (1) implying $\mu=0$.

## 5. A surface equation and a finite-dimensional quotient

Fix an integer $r\ge2$ and $0<\gamma<1$. For a finite-dimensional space of compact smooth seed pairs $q$, form the exact vacuum data
$$
                 d(q)=d+q+\mathcal R z(q),\qquad \Phi(d(q))=0
$$
of GenericVacuum.md §2. The first derivative is $Lq$. On a fixed collar of $S$ use Gaussian time from each resulting initial slice, with the original spatial coordinates on that slice. Use two graph functions $u=(u_0,u_1)$ on $S$ to move the points by time $u_0$ and spatial displacement $u_1$ in the original spatial normal coordinate, retaining the marking. Extend each graph function constantly in the transverse spatial coordinate times a cutoff supported in the collar, equal to one near the surface. This gives a parametrized compact change of the whole slice, spacelike for small $u$ and equal to the original slice elsewhere. Pull back its induced data to the marked $\mathbb R^3$. This realizes the graph expansions exactly as expansions of the **original marked $S$**. It changes neither the vacuum property nor the end. Smooth families of such comparisons exist by local Cauchy evolution as in GenericVacuum.md §3, and only a short compact time interval is used.

For each fixed finite seed family the time collar can be chosen independently of the derivative order. The wave evolution on a slightly larger compact cylinder has a common existence interval from the fixed low Sobolev bounds of the compact comparison lemma in GenericVacuum.md §3.2. Persistence of regularity, and the linear wave estimates for successive parameter derivatives with smooth initial data, give joint smoothness there. Gaussian coordinates then use ordinary smooth geodesic dependence on a shorter common interval, with injectivity by compactness after restricting the parameters. No uniform high-frequency time interval will be needed.

Denote the change of these two expansions from their base values by $\mathcal H(q,u)$. It is a smooth map near zero with graph variable $C^{r+2,\gamma}(S)^2$ and target $\mathcal Y=C^{r,\gamma}(S)^2$. The coefficients use the smooth finite-parameter ambient fields, first derivatives of $u$ for the normals, and the surface second derivatives linearly. At zero,
$$
 D\mathcal H(q,u)=BLq+J u .
$$
The principal rows of $J$ are $\Delta u_0\mp\Delta u_1$, since the second derivative of the graph pairs with $-(T\pm\nu)$ in the trace. The changing normalizations give at most first-order terms. Thus $J$ is elliptic of index zero, by comparison after a constant row operation with two scalar shifted Laplacians. The adjoint null fields are smooth and give the full cokernel by elliptic theory on a closed manifold.

Let
$$
        \mathcal E=\mathrm{ran}\,J+\{BLq:q\ \text{any compact smooth seed}\}.
$$
This is closed of finite codimension $k_0$, since it contains $\mathrm{ran}\,J$. It is obtained with finitely many seeds $q_1,\ldots,q_b$, chosen independent modulo $\mathrm{ran}\,J$. Let $\pi:\mathcal Y\to\mathbb R^{k_0}$ be pairing against a basis of its smooth annihilators and choose a smooth finite-dimensional complement to $\mathcal E$. Denote projection onto $\mathcal E$ along this complement by $\Pi$. On the space $\mathcal X$ of those $b$ seed parameters and graphs complementary to $\ker J$ by smooth pairings, $D\mathcal H$ is an isomorphism onto $\mathcal E$. Its inverse $R_0$ is bounded at these orders and preserves smoothness. Call a datum **regular** if $k_0=0$.

Regularity is open in the data topology. Indeed keep the compact seeds, correction columns, complement and graph charts fixed in local coordinates and use the continuous dependence of the inverses, evolutions and coefficients at finite orders. When testing the definition, one may use any derivatives of smooth genuine data families which have variations of weights $1,2$ at all orders. Such a variation $v$ satisfies $Pv=0$, belongs to the weak correction spaces $X_j$ at all orders and is approximated there by compact seeds $q$. Thus $Lq\to v$ in $X_j$. Taking $j$ sufficiently high and using closedness gives $Bv\in\mathcal E$. In particular surjectivity of any such family modulo the spatial and time graph variables implies regularity, independently of the choice of constraint right inverse. The property is independent of $r,\gamma$ by smooth elliptic regularity and the finite-dimensional cokernel test.

**Example of linear failure.** Take Euclidean data with $k=0$ and a round sphere of radius $R$ centered at zero. For $N=x_i$, the linear lapse in any of the three coordinate directions, the density $(-N,N)$ is a signed annihilator. Indeed for a test metric tensor $q$ and second form variation $p$ the scalar-curvature Green formula gives
$$
 \int_\Omega N\,DR(q)=
  \int_S \left(-2N\,DH(q)+((D_\nu N)\sigma-Nh):q^\top\right)
  =\int_S(-N,N)\cdot B(q,p) .
$$
Here the normal trace terms cancel since $h=\sigma/R$ and $D_\nu N=N/R$. To check the first identity use
$\operatorname{div}q(\nu)-D_\nu\operatorname{tr}q
=-2DH(q)-\operatorname{div}_S(q(\nu,\cdot)^\top)-h:q^\top$,
integrate the surface divergence, and use $D^2N=0$. Thus every genuine tangent to the vacuum data, including every graph variation, satisfies the three independent moment equations. The profiles in §6 have both signs when paired with a nonzero linear lapse as it changes sign in the ball. These moment equations are infinitesimal. The actual image will contain a neighborhood.

## 6. Quadratic directions in the kernel of the differential

If $k_0=0$ the usual implicit function theorem gives local prescription. Suppose $k_0>0$. By (1)–(6) there is **no** nonzero covector nonnegative on every vector
$$
                       c_i=\pi B\mathcal R F_i .
$$
In fact such a covector would give exactly a nonzero $\mu$ in (1). By covering the unit dual sphere with open sets of strict negativity choose finitely many profiles $F_1,\ldots,F_s$ whose vectors positively span the whole quotient. In finite dimension the origin is then in the interior of their convex hull by separation. In particular there are $\alpha_i>0$ with $\sum_i\alpha_i c_i=0$ (include a small positive multiple of the sum of all the vectors and compensate within the hull). The map
$$
                    t\mapsto \sum_i t_i^2 c_i \tag{7}
$$
has a zero at $t_i=\sqrt{\alpha_i}$ where its derivative is onto.

We next realize a quadratic map arbitrarily close to (7) **in the exact kernel of $D\mathcal H$**. Use the real waves $v_{i,\omega}$ of VacuumPulses.md §5.1 with distinct phase scales as there, supported away from $S$, and set $Q=\frac12 D^2\Phi_d$. We need only the linear corrections of that construction. For any fixed number of derivative orders and any fixed power $M$, they can be chosen so that $P v_{i,\omega}=O(\omega^{-M})$ at all those orders. Indeed each additional derivative costs at most one power, and the smooth amplitude recursion is arbitrary in length. In particular
$$
 Lv_{i,\omega}=v_{i,\omega}+O(\omega^{-M}),\qquad
 BLv_{i,\omega}=O(\omega^{-M})
$$
in any finite list of required norms, taking sufficiently many steps. The second assertion uses the vanishing near $S$. Put
$$
      d_i=(v_{i,\omega},0)-R_0(BLv_{i,\omega}).
$$
The term being corrected belongs to $\mathcal E$ by definition. All $d_i$ are in $\ker D\mathcal H$ for the family enlarged by these finitely many seeds. The correction is small to the same prescribed orders in the seed coefficients and graphs by elliptic regularity.

For $d(t)=\sum_i t_i d_i$, we claim that the quotient quadratic form satisfies
$$
       \tfrac12\pi D^2\mathcal H[d(t),d(t)]
                     =\sum_i t_i^2 c_i+o(1) \tag{8}
$$
coefficientwise as $\omega\to\infty$. For the seed terms alone, set $v=\sum_i t_i v_{i,\omega}$. Twice differentiating the exact constraint equation gives the coefficient of degree two in the data as $-\mathcal R Q(Lv,Lv)$. Thus the coefficient for $\mathcal H$ is
$$
         -B\mathcal R Q(Lv,Lv)+\tfrac12 D^2\Theta_d[Lv,Lv].
$$
The last term tends to zero on $S$, and $Lv$ can be replaced by $v$ in the first with error tending to zero by the linear estimates. Terms of the Hessian involving the $R_0$ corrections tend to zero too. More explicitly the pure seed Hessian uses at most two metric and one second form derivatives before $\mathcal R$, bounded in the low Hölder norms of VacuumPulses.md. A mixed seed and graph derivative at the base uses first variations of metric coefficients through two spacetime derivatives on the original surface, given by the Gaussian evolution equations from the spatial jets. In particular the mixed derivative is evaluated at graph zero, hence at Gaussian time zero. The first time derivative of the metric is $-2k$ and the second is $-2(\mathrm{Ric}_g+\tau k-2k\circ k)$. Their variations involve only initial jets of $Lv_{i,\omega}$ and the fixed background. No estimate for the high-frequency linearized evolution at positive time enters. The pure graph Hessian has fixed smooth coefficients and uses at most two graph derivatives. Pairing with the smooth quotient fields needs only supremum bounds on the surface. All these costs are bounded by a fixed polynomial in $\omega$, independently of the length of the linear recursion in the sense of the exponent. For example one may take $M>10$ and the weak estimates through order $r+4$ for the residuals. The inverse $R_0$ then gives the required small graph and coefficient bounds.

By VacuumPulses.md §5.2 each diagonal $Q(v_{i,\omega},v_{i,\omega})=-F_i+o(1)$ in the low target norm. For the mixed terms we need only the quotient. Formula (2) applies to each annihilating density, without any sign assumption for that formula. The mixed sources pair with a smooth interior KID on their compact support. Their leading terms are oscillations with nonstationary phase $\phi_i\pm\phi_j$ by the scale choice, so integration by parts gives a limit of zero. The lower terms are already $O(\omega^{-1})$ uniformly. This proves (8). In contrast to taking an arbitrary boundary trace of weakly convergent sources, (2) makes this passage finite-dimensional and interior.

Fix a **single** sufficiently high frequency. By (7)–(8) and the ordinary implicit function theorem in $k_0$ selected coordinates, the actual projected quadratic form has a zero $t^*$ with surjective derivative. All subsequent arguments use one fixed smooth family.

## 7. Nearby regular points at exactly the original expansions

Use variables $x\in\mathcal X$ and $t\in\mathbb R^s$ to write the arguments of $\mathcal H$ as $x+d(t)$. Solve
$$
                \Pi\mathcal H(x+d(t))=0
$$
for $x=x(t)$ by the implicit function theorem. Then $x(0)=0$, $Dx(0)=0$. The remaining map $G_0(t)=\pi\mathcal H(x(t)+d(t))$ has zero value and differential at zero. Its quadratic term is precisely the left side of (8), since $\pi D\mathcal H=0$. The map
$$
          (\rho,t)\longmapsto \rho^{-2}G_0(\rho t)
$$
extends smoothly to $\rho=0$ with this quadratic value by the integral Taylor formula. At $(0,t^*)$ its $t$ derivative is onto. Solve the zero equation through this point, giving for each small nonzero $\rho$ an exact zero of $\mathcal H$ where the full differential is onto. Indeed for fixed nonzero $\rho$,
$$
            DG_0(\rho t)=\rho D_t[\rho^{-2}G_0(\rho t)] .
$$
The right side is onto at the constructed point by persistence of a nonsingular minor. The first projected block is invertible in $x$, and the reduced derivative is its Schur complement.

The surfaces and induced data are smooth. For clarity, the equation for the graph after projection has a smooth right side in a finite-dimensional space of smooth functions, or an assigned smooth target plus such a term. Its principal part is the induced surface Laplacian times an invertible two by two normal pairing matrix depending on the first jet. This persists for small graphs. Multiplication by its inverse and Schauder regularity give all orders, with continuous dependence by the same estimates or the higher-order implicit theorem with the same complements. At a zero with onto derivative one may choose a complement of its finite-dimensional kernel by smooth tests. Inverting on this complement and bootstrapping gives the claimed local prescription for smooth targets. For the approaching zeros the graphs converge to zero smoothly by the same argument at the initial projected equation. End variations have weights $1,2$ by GenericVacuum.md §2.2 and graph changes are compact. For any fixed low-order target neighborhood given by the local inverse, smooth targets have smooth preimages by the elliptic bootstrap. At each such target apply the higher-order implicit theorem at its **own** solution. Invertibility on the same complement lifts to higher orders by the linear elliptic estimate and regularity. Uniqueness at low order identifies these local solutions. This proves continuity in the smooth topology and smooth dependence on smooth finite-parameter target families without intersecting infinitely many shrinking inverse neighborhoods.

To transfer surjectivity, call the new zero datum $d'$ and use $P',\mathcal R',B'$ and $\mathcal E'$ computed at $d'$. For any smooth target variation, a smooth seed and graph tangent preimage at the zero exists by elliptic regularity. Its induced data variation $v$ satisfies $P'v=0$ and has weights $1,2$ at every order by the preceding end analysis. Approximate it in the weak $X_j$ by compact smooth pairs $w_n$ using $\delta<1$ and smooth cutoff. Then
$$
       B'(I-\mathcal R' P')w_n\longrightarrow B'v
$$
in the target norm for $j$ sufficiently large, by the bounded inverse of GenericVacuum.md §2.1. Closedness places the target in $\mathcal E'$. Every smooth target is obtained, so every smooth annihilator of $\mathcal E'$ vanishes. This last argument uses the finite elliptic cokernel and does not require smooth density in a big Hölder space. This proves Theorem 1, including density of regular points on **every** realized fiber.

## 8. Independent shear variations with both expansions fixed

Work now at a regular point of $\mathcal F_b$. We prove the following infinitesimal statement using derivatives of **actual smooth families in the fiber**. Write $X=-k(\nu,\cdot)|_{TS}$ for the spatial normal connection one-form. Given any two smooth trace-free symmetric tensors $A_\pm$ on $(S,\sigma)$ there are variations with
$$
        \dot\sigma\to0,\qquad \dot X\to0,\qquad
        \dot{\widehat\chi}_\pm\to A_\pm \tag{9}
$$
to any prescribed finite orders. Use local smooth identifications of trace-free bundles at nearby metrics, by trace-free projection for example. The limit in (9) is independent of this choice when the identifications depend only on the surface metric and are initially the identity.

Use a collar with signed spatial distance phase $\phi$ increasing outwards and vanishing on $S$. Extend the tangential tensors
$$
               A=(A_+-A_-)/2,\qquad C=-(A_++A_-)/2
$$
transversely, smoothly trace-free and orthogonal to $d\phi$, with a compact cutoff. Use the leading seed
$$
                h=\tfrac2\omega A\sin(\omega\phi),\qquad
                p=C\cos(\omega\phi).
$$
It kills the mixed principal symbol (13) of VacuumPulses.md by transversality and zero trace. Correct the linear residual to arbitrarily high order by exactly the recursion there. In particular take the residual small by any required power in a fixed list of high norms. The constraint projection $L$ is then negligible as a correction in those norms. On $S$ the extra metric amplitudes start at $\omega^{-2}$ and the extra second form amplitudes at $\omega^{-1}$. Tangential differentiation of the restricted amplitudes costs no frequency since the phase is constant there. The same holds after one normal derivative of the metric with a cost of just one power. Thus $\dot\sigma,\dot X\to0$, the variation of the spatial second form tends to $A$, and that of the tangential restriction of $k$ tends to $C$, to any prescribed finite orders. The expansion derivatives tend to zero and the null second form derivatives tend to $-C\pm A=A_\pm$.

Solve both expansion equations **exactly** for each finite family of seed directions by the isomorphism at the regular point in §5. The first derivatives of its added parameters and graphs tend to zero in any required finite number of norms by the estimates just given and the elliptic inverse. Thus (9) holds also in the fiber. Combining finitely many directions uses one implicit solution with all the finite parameters. No simultaneous high-frequency limit of the resulting nonlinear family is needed.

At any point of $S$ the evaluation differential of the two shears therefore fills their four-dimensional fiber, since its linear image contains arbitrarily close approximations to a basis. Finitely many such variations give a joint family with this property on all of $S$ by compactness and continuity. Ordinary finite-dimensional parametric transversality gives arbitrarily close data with each section and the pair transverse to zero. One can see this by applying Sard to the projection from each of the three smooth zero sets in parameter space times $S$. The rank-four pair has no zero, and each rank-two section has a compact discrete zero set. These conclusions are open by compactness and first-derivative control. This proves assertion 1 of Theorem 2.

## 9. Stability spectra and the spacetime extremal equation

Work in the open set just obtained. Suppose $b_+=0$. For spatial displacement $u\nu$ the MOTS stability operator is
$$
 \mathcal L_+ u=-\Delta u+2 X\cdot \nabla u+
  \left(\mathrm{div}X-|X|^2+\tfrac12 R_\sigma-\tfrac12 a_+\right)u,\qquad
                    a_\pm=|\chi_\pm|^2. \tag{10}
$$
See [Andersson–Metzger, §2, formula following Definition 2.8](https://arxiv.org/abs/0708.4252) with their second form $-k$ and both vacuum constraints. For $b_-=0$ the corresponding formula for deformation along $-\nu$ replaces $X$ by $-X$ and $a_+$ by $a_-$. The operator is real elliptic of index zero. By (9), derivatives of (10) approximate multiplication by any smooth potential $V$ supported in an open patch where $\chi_+\ne0$. Indeed take $A_+=-V\chi_+/a_+$ on its support and zero outside the patch. The other coefficient derivatives tend to zero, including those involving the curvature of $\sigma$, by choosing sufficiently many tangential orders.

If the kernel has dimension $j>0$, take smooth real bases $u_i,v_i$ of the kernel and the adjoint kernel. There exists such a potential with nonsingular matrix
$$
                 \left(\int_S v_i V u_l\,dA\right)_{i,l=1}^j . \tag{11}
$$
In any nonempty open subpatch, evaluation vectors for each basis span $\mathbb R^j$ by scalar elliptic unique continuation on the connected surface. Thus the $j$-tuples of points giving an invertible evaluation matrix are open dense in the patch to the $j$th power for each basis. In any product of open sets choose the points successively to enlarge the span. Take a tuple good for both bases and approximate the sum of its point masses by smooth bumps in the patch. The limiting matrix is a product of two invertible evaluation matrices. This proves (11) and shows that some **actual** fiber derivative has invertible map from the kernel to the cokernel. Here continuous passage uses only the finite test pairings in (11).

Along that smooth parameter curve $\mathcal L_+$ is invertible at all sufficiently small nonzero parameters. Split domain and target by kernel and range at zero. The complementary block stays invertible. Eliminating it gives the parameter times the invertible matrix of the derivative, plus a higher order error, since the off-diagonal blocks vanish initially. This handles a non-self-adjoint operator without assuming a semisimple eigenvalue. Openness of invertibility and the same proof for $\mathcal L_-$ give assertion 2.

If both expansions vanish, use variations $u L_++v L_-$ with $L_\pm=T\pm\nu$. The diagonal entries of the linearized pair are $-a_\pm$ by affine Raychaudhuri, also for variable cuts. The other entries follow from (10) using $\nu=(L_+-L_-)/2$. Thus the spacetime operator at the extremal surface is
$$
        \mathcal J=
        \begin{pmatrix}
           -a_+ & -2\mathcal L_+-a_+\\
           -2\mathcal L_--a_- & -a_-
        \end{pmatrix}. \tag{12}
$$
All normalizations agree at first order here since the expansions vanish. The off-diagonal entries are formal adjoints by (10), and depend only on $\sigma,X$. This elliptic system is self-adjoint. In (9) choose $A_\pm=\chi_\pm$. The operator derivatives then approximate the diagonal multiplication $(-2a_+,-2a_-)$, since the off-diagonal derivatives tend to zero. Its quadratic form is strictly negative on every nonzero smooth pair because both $a_\pm$ are positive off finite sets. On the finite-dimensional kernel this gives an invertible pairing with the cokernel, also for a sufficiently close actual derivative. Apply the preceding block argument. All previously obtained open properties persist in this last perturbation, proving assertion 3.

## 10. Sign consequences and limits

For an outward MOTS with invertible (10), solve the scalar graph equation with small constant negative expansion. Each new surface lies in the same slice and still bounds a compact interior. The one-sided focusing argument of VacuumPulses.md §7 gives future null geodesic incompleteness. Alternatively the nonzero shear gives Chruściel–Galloway Proposition 1.1(iii)(c). Its other hypotheses are the null energy condition, a noncompact Cauchy surface, and a closed connected separating MOTS pointing toward the noncompact side, all present here. This alternative has no outermost or stability assumption. The perturbations from the original datum to the open dense subset retain the *original* fixed MOTS exactly. Passing to another graph here is only to produce a strict witness in the resulting spacetime.

For $b_\pm\le0$ not both identically zero, assertion 1 supplies the only shear input needed in the two-zero-set argument of StrictTrapping.md §3. This includes the case of just one nonempty zero set. If $Z_+=\varnothing$, the measure $\mu_+$ is zero, and the remaining equations are $P_-^*\mu_-=0$ and $a_-\mu_-=0$ in the notation of that argument. Elliptic smoothness and density of $\{a_->0\}$ force $\mu_-=0$. The reversed case is identical. Thus the argument gives a strict trapped deformation in every neighborhood. At a double zero profile use invertibility of (12) and prescribe two small negative constants by the spacetime implicit function theorem. Smooth convergence and embeddedness follow from elliptic regularity and compactness. This proves Theorem 2 and its consequences.

An ambient change giving a new outer barrier would not by itself settle any of the assertions on the fixed fiber, which may have empty ambient interior. Nor does local openness amount to an unrestricted global prescription of two functions, a charge-preserving deformation or a formation theorem near every incomplete past. In particular the distinction between null geodesic incompleteness and incomplete future null infinity remains essential.
