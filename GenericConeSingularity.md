# A singular outgoing face for generic small incoming Fefferman–Graham data

**Main paper result.** In four-dimensional vacuum, smooth small incoming Fefferman–Graham data generically produce an outgoing face with an intrinsic tidal curvature obstruction to extension. For each fixed $p>1$ and positive Hölder exponent $\alpha\le1$, in a sufficiently small neighborhood even the closure of the exceptional set meets each line parallel to **any rotated axial quadrupole** in at most three points. This concerns the actual solutions on the open wedge. It strengthens the negative answer to [Shlapentokh-Rothman, *Twisted Self-Similarity and the Einstein Vacuum Equations*, §1.3 Question 1, p. 9](https://arxiv.org/abs/2205.11715v2) in FiniteTwist.md. The nonzero shift result of that paper alone does not imply a curvature singularity. Even a smooth flat metric can have a twisted homothety.

This is a theorem about angular characteristic data for homogeneous **exteriors**, not residual asymptotically flat spacelike data. In fact CapConcentration.md proves that the exact nonflat untwisted incoming spheres cannot be the boundary data of a smooth vacuum ball with the indicated inward orientation. No smooth collapse from such a ball, no naked vertex in a Cauchy development of the kind in the full conjecture and no disproof of weak cosmic censorship are claimed here.

## 1. Precise result

Use the data coordinates of FiniteTwist.md §1. On the unit sphere $(S^2,\sigma)$ consider smooth pairs in
$$
 \mathcal D=H^N(S^2;\operatorname{Sym}^2 T^*S^2)\oplus
                     H^N(S^2;\operatorname{Sym}^2_0 T^*S^2).
$$
The subscript $0$ denotes trace free for $\sigma$. For input $(a,c)$ the incoming sphere metric is $h=\sigma+a$ and the $h$-trace-free part of its transverse derivative in the normalized double-null chart is
$$
                c-\frac{\operatorname{tr}_h c}{\operatorname{tr}_h\sigma}\sigma .
$$
This is twice the corresponding $\widehat\chi$. The shift vanishes and the lapse is one on the incoming face $v=0$. The self-similar exterior has homothety $K=u\partial_u+v\partial_v$ for $u<0<v$. For any unit vector $\xi\in\mathbb R^3$, write $z(\omega)=\xi\cdot\omega$ and $R_\xi(\omega)=\xi\times\omega$ and put
$$
            d_\xi=\big(0,6(dz\otimes R_\xi^\flat+R_\xi^\flat\otimes dz)\big).
$$
The flat sign uses the round metric.

At the outgoing face $u=0$, use the transverse affine distance
$$
        \rho=\int_u^0 q(w,v,\theta)\,dw
$$
of AffineConeExit.md, where $q$ is the squared lapse in the $dv$-shift double-null gauge, with angles transported on the transverse generators. These are the original $u$-direction null geodesics at fixed $v,\theta$. Write $\mathcal R$ for the tidal endomorphism with the twice inserted velocity $\partial_\rho$, and $A=\tfrac12\gamma^{-1}\partial_\rho\gamma$ for the mixed shape in the transported angular basis. Neither a lower lapse bound nor a smooth double-null chart at this face is assumed.

**Theorem.** Fix $1<p<\infty$, $0<\alpha\le1$, and
$$
                 0<\zeta<\min\{1/10,\alpha/8,1-1/p\}.
$$
For some sufficiently large finite $N$ and a sufficiently small open ball $\mathcal U$ at zero in $\mathcal D$, there is a relatively closed set $\mathcal E\subset\mathcal U$ such that
$$
            \#\{t\in\mathbb R:\ d+t d_\xi\in\mathcal E\}\le3          \tag{1}
$$
for **all** $d\in\mathcal D$ and all unit $\xi$. Every smooth input in $\mathcal U\setminus\mathcal E$ has the following properties.

1. At $v=1$ for some solution-dependent constants $c_*>0$, $0<\lambda<1$ and all sufficiently small $\rho>0$,
$$
   \|\mathcal R(\rho)\|_{L^1(S^2)}\ge c_*\rho^{-1+\zeta},\qquad
   \|A(\rho)-A(\lambda\rho)\|_{L^2(S^2)}\ge c_*\rho^\zeta.             \tag{2}
$$
The same is true on every compact interval of positive $v$, with uniform adjusted constants. The powers in (2) are fixed before choosing the ball. In particular the spacetime $L^p$ integral of the tidal norm diverges on every such interval of positive length.
2. No $C^{1,\alpha}$ Lorentzian extension gives endpoints to all these transverse geodesics even at one fixed $v$. No $C^1$ extension with curvature locally in $L^p$ gives endpoints to all of them on any such interval of positive length. The obstruction does not prescribe any particular regularity for the embedding at the face.
3. On an open part of the outgoing face $K$ is spacelike in the limiting sense of SR. In particular the outgoing face is not another Fefferman–Graham cone for $K$.

Thus these conclusions hold on an open dense set of smooth inputs, for the relative $H^N$ topology and for the smooth topology. They also hold on an open dense subset in each fixed-metric fiber meeting the ball. From **any** smooth starting point in the ball all sufficiently small nonzero perturbations along any one of the directions above have these properties, with the threshold allowed to depend on the starting point and direction. In particular this applies to every sufficiently small nonzero amplitude starting at zero.

The assertion does not distinguish the exceptional set of a single angular generator. What it excludes is regularity of **the entire face**. The quantitative bounds measure a whole angular section. Compare [Sbierski, arXiv:2409.18838](https://arxiv.org/abs/2409.18838) on Lipschitz inextendibility under a curvature blow-up condition at weak null singularities. We prove a different regularity obstruction and produce the indicated blow-up from the incoming data. We do not assert Lipschitz inextendibility.

## 2. Inputs and reduction to closed wedges

For a direct construction and continuation one may use HomogeneousEntrance.md and HomogeneousEnergy.md §8, including their own proofs of the incoming smooth germ and the weak estimates (3) in the latter note. These supply all the existence and weighted inputs below. The original route through the published statements is as follows.

Use [Rodnianski–Shlapentokh-Rothman, arXiv:1705.09674, Theorem 1.3](https://arxiv.org/abs/1705.09674) in angular dimension two, and SR Theorem 6.3 and Corollary 6.1 as explained in OutgoingTwist.md §§1–2. We use their existence on the open side, the middle band and SR Definition 4.4 estimates, without using the unproved-in-that-paper Theorem 6.2 about general twisted seeds. The compatibility of the two gauges and their incoming normalization is detailed there. At the incoming face use the ordinary finite-order estimate of OutgoingTwist.md §3 since the shift vanishes there. At the other face **do not** make that assumption. Use the dichotomy of AffineConeExit.md with the fixed $\zeta$ above and with a high regularity order $P+1$ to be chosen.

Take $\mathcal E$ to be the relative $H^N$ closure in the ball of smooth data having the regular alternative of that dichotomy. Every smooth input outside it has assertions 1 and 2 by AffineConeExit.md. If the exit shift were identically zero, OutgoingTwist.md §3 gives regularity and smallness through any of the prescribed orders in the original double-null chart, and hence in affine coordinates by the regular coordinate change. Equivalently (2) would fail. Thus the shift trace is nonzero somewhere, which gives assertion 3 by positivity of the limiting angular metric and the decay of the lapse contribution to $g(K,K)$ as in OutgoingTwist.md §1.

For every smooth regular datum put the metric in (1) of RegularExitEstimate.md on the **fixed** wedge. Write $G$ for this representative and $\mu$ for its angular translation. In particular
$$
 \begin{split}
  G_{uu}=G_{uA}=0,\qquad G_{uv}&=-2(1+\mu\partial_u d_0),\\
  G_{vA}=G_{vv}=0\ \text{at the entrance},\qquad
   \mathcal C(G)&=0\ \text{at the exit}.
 \end{split}                                                         \tag{3}
$$
Here $d_0=v\chi(v/(v-u))$ is the fixed cutoff translation profile of that note and $\mathcal C(G)=G_{vv}-G_{vA}\gamma^{AB}G_{Bv}$. We may arrange that
$$
       \|G-m\|_{C^{P+1}}+\|\mu\|_{C^{P+1}}\le\delta                   \tag{4}
$$
on the unit wedge and angular sphere as appropriate, for a fixed sufficiently small $\delta$. Only a uniform small bound is needed. By RegularExitEstimate.md §1 every required finite collection of entrance jets is a smooth finite-order differential expression in the incoming angular data. In particular the metric value and the first transverse trace-free angular coefficient use the original physical data. Increase $N$ and decrease the ball to meet these finite requirements after choosing $P$.

For any datum in the relative closure choose limiting representatives by compactness from (4), with convergence through order $P$. They obey (3) and the vacuum equation including all needed derivatives, and all required entrance jets by convergence in the input norms. The proof only uses the existence of such representatives for points of $\mathcal E$. There is no claim that an arbitrary scattering map is differentiable at those points, or that a metric with a nonregular exit can be used in (4).

## 3. Uniform control of unequal differences

We include the details needed to apply the argument of FiniteTwist.md §§3–4 in the new gauge. Use any ordered list of at most four distinct nodes of $\mathcal E$ on a line in (1), with parameters $t_0<\cdots<t_j$, and choose a representative at each node. Use rotation about the origin to put the direction on the third axis and translate the parameter so the first value is zero. Neither operation changes the estimates, using rotation-invariant sphere norms. Write $[i]G=G_i$ and use ordinary divided differences
$$
       [i,\ldots,j]G=\frac{[i+1,\ldots,j]G-[i,\ldots,j-1]G}{t_j-t_i}.
$$
Passages below also apply to every ordered subset of these nodes.

For each order $1\le j\le3$ we have uniform bounds
$$
      \|[0,\ldots,j]G\|_{C^{r_j}}+
      \|[0,\ldots,j]\mu\|_{C^{r_j+1}}\le C_j,                          \tag{5}
$$
independent of all gaps. To set the orders take $r_3=12$. Let $M_j$ be the required right hand order in (5) of RegularExitEstimate.md for output $r_j$. Choose $r_{j-1}\ge M_j+12$ successively for $j=3,2$, also taking $r_1$ large enough that the limiting first variation has all the finite orders needed for §6 of that note. Finally choose $P$ greater than $2(M_1+2)+12$, all the other order requirements of the three estimates and all the required jet and regularity margins. These choices are made before $N$. The data expressions for the entrance jets have bounded first three derivatives on the sufficiently small input ball at these finite orders. Thus the jets of the divided differences are uniformly bounded by the ordinary integral formula on a simplex applied to those expressions. It is the **input** line segment to which this formula applies, with no assertion about intervening space-time solutions.

For the first difference put $H=G_b-G_a$ and $\Delta=t_b-t_a>0$. By (3) the pair $H,\mu_b-\mu_a$ satisfies all the linear restrictions (4) of RegularExitEstimate.md. The scalar relation $\mathcal C(G_i)=0$ is needed only **at the exit**. Taylor's formula there, and for the interior Ricci equation, gives
$$
 \|D\operatorname{Ric}_{G_a}H\|_{C^{M_1}}+
 \|D\mathcal C_{G_a}H|_{\rm exit}\|_{C^{M_1}}
          \le C\|H\|_{C^{M_1+2}}^2 .
$$
The jet norm costs at most $C\Delta$. The linear estimate yields
$$
 \|H\|_{C^{r_1}}+\|\mu_b-\mu_a\|_{C^{r_1+1}}
      \le C\big(\Delta+\|H\|_{C^{M_1+2}}^2\big).
$$
Use interpolation between $r_1$ and $P$, with exponent $(P-M_1-2)/(P-r_1)>1/2$ on the lower norm, taking $M_1>r_1$ as allowed. By (4) the square term absorbs for small fixed $\delta$. This proves (5) at order one. Comparing any such metric directly with $m$ gives the same estimate with $\Delta$ replaced by the input norm, so the backgrounds tend to flat through order $r_1$ as the inputs go to zero.

At order $j=2,3$ put $H=[0,\ldots,j]G$ and $\Delta=t_j-t_0$. Its recursion gives
$$
                  \Delta\|H\|_{C^{r_{j-1}}}\le2C_{j-1}.               \tag{6}
$$
Use the product formula for ordered divided differences
$$
 [0,\ldots,j](AB)=\sum_{i=0}^j [0,\ldots,i]A\,[i,\ldots,j]B .
$$
It also gives the inverse formula by applying it to $G G^{-1}$, with top term $-G_0^{-1}H G_j^{-1}$. Both Ricci and the scalar boundary function use finite products, inverses and derivatives through order two. Consequently the only terms containing $H$ or its derivatives are linear therein, with coefficients at endpoints. Replacing all coefficients by their values at zero index gives exactly $D\operatorname{Ric}_{G_0}H$ and $D\mathcal C_{G_0} H$ at the exit. By the first estimate the coefficient errors are at most $C\Delta$ in the required orders. They cost at most a constant after multiplication by (6). All lower difference terms cost at most a constant by induction. Thus the right hand side in the linear estimate at $M_j$ is bounded, with the entrance estimate already noted. The other metric relations including the cutoff translation are linear in the pair and are preserved at each order. This proves (5).

## 4. Limiting jets and the actual obstruction

If no such ball exists, take four nodes in shrinking input balls with $N$ fixed and the orders chosen above. All backgrounds tend to flat through order $r_1$, and the widths tend to zero since $d_\xi$ has a fixed positive norm. By (5) every subsequential limit of first differences, after extraction through $C^{r_1-1}$, solves the homogeneous linearized vacuum and exit equations at flat space in the linear gauge of RegularExitEstimate.md (4). Its entrance metric value vanishes because the incoming metric is fixed along each line. Its first trace-free angular derivative in the unit wedge variable $y=v/(v-u)$ equals the tensor of $d_\xi$. Indeed $r^{-2}\gamma$ at the entrance has derivative $\partial_v\gamma-2h$ at $u=-1$ and the trace of $\partial_v\gamma$ in $h$ is fixed along the line by the entrance Gauss equation. The added trace adjustment in the data coordinates is a multiple of the round metric. The affine change has zero first correction jet at this face.

Such a limit is unique by §6 of RegularExitEstimate.md applied to differences. In the Cartesian notation of CurvatureObstruction.md §4 it is
$$
      H_{\rm ax}=h_0+\mathcal L_Zm,\qquad
      Z=\tfrac12(1+s)(5-2s-s^2)z R_x,
      \quad s=(u+v)/(v-u),\quad z=\omega_3,\quad R_x=(0,-x_2,x_1,0).
$$
Here the full formula for $h_0$ is the symmetric product of the first two covectors in OutgoingTwist.md (15). In detail, with $t=u+v$, $r=v-u$,
$$
 h_0=w\otimes R_x^\flat+ R_x^\flat\otimes w,\qquad
 w=\frac{3x_3}{2r^5}\big[t(t^2+r^2)\,dt-(3t^2-r^2)x\cdot dx\big].
$$
The verification of $D\operatorname{Ric}_m H_{\rm ax}=0$, the vanishing $uA$ slot and the entrance values is given in FiniteTwist.md §4 and CurvatureObstruction.md (13). Every term pairs with an angular rotation one-form, so the two diagonal null entries and the mixed $uv$ entry vanish. In particular it solves the new exit relation with $\dot\mu=0$. The unique first limit is thus the same on every pair.

Pull the representative at each node back by the flow of $Z$ for time $-t_i$ with $t_0=0$ after translating as above. This homogeneous change preserves the closed wedge. The first differences now converge to $h_0$, and all differences through order three remain bounded in $C^8$ by the product formula applied to the pullback operator. Indeed each angle-flow time derivative costs one additional spatial derivative. The bounds for divided differences of operators can be taken on each fixed input tensor using the simplex integral formula. Pass to subsequences so that second and third differences converge in $C^6$. The two second differences on consecutive triples have the same limit $J$ since their difference equals the width times the bounded third difference. Let $D$ be the third limit.

Use the Taylor conventions of CurvatureObstruction.md with $L=D\operatorname{Ric}_m$ and quadratic and cubic forms $Q,T$. The exact vacuum equations, divided twice and three times, give
$$
       LJ+Q(h_0,h_0)=0,\qquad
       LD+2Q(h_0,J)+T(h_0,h_0,h_0)=0.                              \tag{7}
$$
For example each remainder product of order at least four in the Taylor expansion around flat space has at least one undifferenced vanishing factor after division through order three, with all other differences bounded. The smooth inverse coefficients in the remainder satisfy the same product bounds. This works even for very unequal gaps.

The two rational adjoints $\Lambda,\mathcal M$ of CurvatureObstruction.md §4 apply to **all smooth homogeneous variations on the closed wedge** with sufficient finite derivatives, without either normality or gauge at the exit. Applying them to (7) gives
$$
  0=\mathcal M L J+\Lambda T(h_0,h_0,h_0)
    =-\mathcal M Q(h_0,h_0)+\Lambda T(h_0,h_0,h_0)=16/33 .
$$
This contradiction proves (1). The exact calculation, including boundary terms, is detailed in that note and separately checked in AxialCheck.py. The axial mode and these two adjoints are credited to [closed Truth Mines PR #787 at 413afa7b1c00d5370b3dd0f4befcf77daa537d10](https://github.com/tomato414941/truth-mines/tree/413afa7b1c00d5370b3dd0f4befcf77daa537d10/TruthMines/SelfSimilarVacuumTwist). We have not used a formal claim about characteristic scattering or machine verification of the new theorems.

The open dense and fixed-fiber statements follow directly from relative closedness and (1). In particular the estimate is not merely about the tangent cone of the exceptional set at flat space.

## 5. Scope of the singularity result

The outgoing and incoming constructions produce metrics on the exterior of the similarity vertex. The full-angle obstruction in (2) is at **finite, nonzero scales on the outgoing cone**, while the opposite incoming face is smooth in its own gauge. It does not assert that no angular subpatch can be extended or that a scalar curvature invariant must diverge. The velocity in the tidal tensor is a geometrically normalized affine velocity, not an unbounded arbitrary tetrad boost. Section 6 of AffineConeExit.md explains why it stays bounded in any proposed chart covering the endpoints.

All cited SR results concerning actual small solutions enter at the existence and weak weighted estimate step. In particular the proof uses neither an arbitrary assumed scattering map nor existence on the other side of any twisted characteristic face. The two Homogeneous notes give a separate proof of the required part of those inputs, with a finite-order characteristic construction and four weighted Bianchi pairs. Those arguments too are on paper. They require ordinary local PDE results and are not supplied by the older Lean calculations.
