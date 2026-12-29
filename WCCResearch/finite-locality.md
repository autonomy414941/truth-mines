# Finite-ball tests for the weighted vacuum problem and compact-trace terminal pasts

**Paper argument for audit, 29 December 2026.** We compare the generic problem on the actual constraint manifold with perturbations of local solutions on a closed ball. There are two different reductions below. The first concerns the affine test on the true causal boundaries, [Christodoulou, p. A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf#page=5). The second is an exact open-set alternative for the compact-trace trapped-surface conjecture on [p. A34](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf#page=13). We do not use an unproved implication between the reductions.

## 1. Uniform local lifting with free ADM vector

Use $\mathcal D,p_m,B_R,A_R,r_R,Y_R$ as in [annular-restriction.md](annular-restriction.md), including the **full** local smooth vacuum data space $Y_R$ on $\overline B_R$. The topology on $\mathcal D$ is always the critical one. In this section the asymptotic charges may move.

**Lemma 1.** Fix $m$ and a finite bound $M$ on a sufficiently high but finite $p_j(g-e,k)$, $j\ge m$. There are $R_M,C_M$ such that for $a\in\mathcal D$ with this bound, every $R\ge R_M$ and every $u\in Y_R$ with
$$
             \Delta=p_{j;B_R}(u-r_R a)\le1
$$
there is $a'\in\mathcal D$ with
$$
             r_R a'=u,\qquad p_m(a'-a)\le C_M\Delta .                \tag{1}
$$
There is a continuous section at $r_R a$ in the smooth topologies. The constants in (1) are independent of $R$. No charge assumption or local symmetry hypothesis is needed. The upper bound one on $\Delta$ can be replaced by any fixed bound with corresponding changes of constants.

Here is a proof with the free asymptotic inverse, closely related to [QK, Appendix D](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Quantitative-Near-Kerr-Evolution-and-Generic-C2-Future-Inextendibility-September-23-2026/paper.pdf). We record it to distinguish the uniformity from the cost of preserving the ADM vector, and to give a route using only the compact linear inverse [Mao–Oh–Tao, Lemma 2.2](https://arxiv.org/abs/2308.13031).

In the coordinates $y=x/R$ write $A=\{1<|y|<2\}$ and take pairs $(g(R\cdot),Rk(R\cdot))$. For supported fields on $|y|\ge1$, use the scaled Sobolev norm
$$
   \|v\|_{H^s_\ell}=\|v\|_{H^s(B_4)}
         +\sup_{L\in 2^{\mathbb N}} L^\ell
                      \|v(L\,\cdot)\|_{H^s(\{1/2<|y|<4\})} .
$$
Set $Z=H^s_4$ for sources and $X=H^{s+2}_1\times H^{s+1}_2$ for pairs, $s\ge m+4$. These are Banach spaces with closed support. We first invert the flat equations $L_{\rm flat}$ on these spaces. Let
$$
   -2\Delta U=f_0,\quad \Delta W_i=f_i,\qquad
   Gf=(Ue,\partial_i W_j+\partial_j W_i
                          -\tfrac12\operatorname{div}W\,\delta_{ij})
$$
using decaying Newton potentials, so $L_{\rm flat}Gf=f$. Then $\|Gf\|_X\le C_s\|f\|_Z$ without a support restriction on the output. Indeed $|f|\lesssim\langle y\rangle^{-4}\|f\|_Z$ gives $|U|+|W|\lesssim \langle y\rangle^{-1}\|f\|_Z$ by splitting into radii below $|y|/2$, comparable radii and radii above $2|y|$. Scaled interior elliptic estimates give the $H^{s+2}_1$ bounds for both potentials, using finitely many neighboring scales at each radius. One derivative of $W$ has weight two.

Take a smooth radial cutoff $\chi$ equal to zero through radius $1.2$ and one from $1.8$ on. The error $E f=L_{\rm flat}((1-\chi)Gf)$ is supported in $\overline A$ and has zero ten moments since the pair defining it is compactly supported. With the compact projected inverse $\mathcal R$ of the annular note (4), set
$$
                  Kf=\chi Gf+\mathcal R E f .
$$
This is a bounded right inverse $Z\to X$ supported in the desired exterior. Its compact part has the ordinary derivative commutator bounds of that note. In particular the error uses a multiplier on $f$ and a commutator of $L_{\rm flat}$ with a compact cutoff applied to $Gf$. Ordinary derivatives commute with the Newton potentials on smooth sources with the indicated bounds, by integration by parts at infinity. This gives the same derivative gains for $[\partial_i,K]$, now supported in a bounded region.

For the nonlinear equation, use the smooth boundary extension from §5 of the annular note on the difference $u-r_R a$, with cutoff in $A$. The background on the exterior has norm $\le C_s(M+1)/R$ in $X$ relative to flat (without the support condition), and the added term has corresponding size $C_s\Delta/R$. The scaled constraint error $F$ extended by zero inside is smooth and supported in $\overline A$ with $\|F\|_Z\le C_s\Delta/R$. Write $w$ for the modified background with the flat part subtracted. On the exterior solve
$$
                 f=-F-\{Q(w+K f)-Q(w)\}
$$
with the bracket extended by zero to the interior. Here $Q$ denotes the nonlinear remainder in the constraints. In $Z$ the bracket has Lipschitz constant $O_s((M+1)/R)$ on the ball of radius $2C_s\Delta/R$. In fact on scale $L$ the scale-one pair, including multiplication of the second form by $L$, has size $O_s((M+1)/(RL))$. The difference gets another $1/L$ with its norm, and the equations contribute $1/L^2$ on undoing that scaling. This is exactly the weight four on sources. Thus a base-order contraction gives $\|Kf\|_X\le C_s'\Delta/R$.

For the smooth topology, first bound every fixed ordinary derivative of the iterates in $Z$ by induction, with constants for the fixed data and $R$. Use the first commutators above and the chain rule as in §2 of the annular note. The highest differentiated source has the same contracting coefficient. This controls all orders on compact sets, including at the boundary. For the extra weights on derivatives at infinity take words in the dilation $y\cdot\partial_y$ and rotations $y_i\partial_j-y_j\partial_i$. On $|y|\ge3$, $Kf=Gf$ exactly. Commuting one of these vector fields through the potentials gives the same potentials of the differentiated sources plus constant multiples of the original potentials. This follows by homogeneity for dilations and rotation invariance for rotations, with constant matrix terms for the first derivatives of $W$. The identities hold by decay, or differentiation of the change of variables in the integrals. Thus the highest word acting on $Kf$ there is $K$ applied to that word on $f$, up to lower words with the same gains. The potential at a compact point samples arbitrarily large shells, so one should avoid estimating $K$ applied to a highest word on the compact remainder just by ordinary derivatives. Use the following separation.

Take the differentiated iteration **only** on scales wholly beyond radius three, using the potential commutations there on the entire source. Bound the compact part of the differentiated output directly, with no commutator of $K$ and a growing field on that part. The far bound for a highest word is then at most $C_s(M+1)/R$ times its **whole** source norm plus a fixed lower-order term. The compact bound for this word of the output is independent of the highest word norm of the input, by the ordinary derivative induction. The coefficient on the highest word is independent of its length, since in the Leibniz rule it occurs once per differentiated jet and commutation through an ordinary derivative adds only shorter words. Increasing $R_M$ at base order suffices. This gives every fixed word bound by induction, first for smooth iterates (finite word norms are preserved by the same potential identities) and then for the solution. These words span the scaled spatial derivatives on fixed annuli. For continuity, bound one additional order uniformly on convergent sequences of smooth inputs and interpolate on every rescaled shell with the base convergence, using the same weight before interpolation. Scaling back gives (1) and the smooth section. The corrected metric is positive on the exterior by smallness, and agrees with $u$ inside. Completeness follows by decay. This proves the lemma.

## 2. Locality of experiments with a compact past

In a globally hyperbolic vacuum development with Cauchy surface $\Sigma$ write $J_\Sigma^-(p)=J^-(p)\cap\Sigma$ for a future point. For $V\subset\Sigma$ put
$$
             D^+(V)=\{p\in J^+(\Sigma):J_\Sigma^-(p)\subset V\}.
$$
The past version reverses time. We use the corresponding union for $D(V)$. Compact sets of future points have compact initial shadows. For an open $V$, $D(V)$ is open and globally hyperbolic with Cauchy surface $V$, and above the slice it contains all causal predecessors of its points down to $\Sigma$.

We use the domain identification for maximal developments, as in universal-shielding.md §2.1. In the maximal globally hyperbolic development (MGHD) of data on $\Sigma$, $D(V)$ is the MGHD of the restricted data on the open set $V$. Here is a reminder of the maximality step. Embed $D(V)$ in the latter MGHD and glue the two developments along this copy. It has past saturation above $V$ and future saturation below $V$ in both, since a causal curve departing toward the base before meeting it would have an inextendible portion in the copy missing its own Cauchy surface. If a pair of distinct future limits threatened Hausdorffness, take a common converging sequence. Its initial shadows in the smaller-data development are contained in the compact shadow in $V$ of a point strictly later than the proposed limit there. Thus in the original development every initial point timelike before the proposed limit belongs to this compact subset of $V$. Every null contact on the spacelike initial slice is a limit of such points by a short spacelike variation. The original limit then belongs to $D(V)$, so the two limits are identified. The signs match by timelike relations with the initial surface. Initial limits agree by the initial embedding, and one argues backward for past limits. The gluing is therefore Hausdorff and the original whole initial surface is Cauchy by saturation on the two sides. Maximality proves the assertion. This uses geometric uniqueness, not an evolution initialized by artificial data outside $V$.

In particular all extensions of $u\in Y_R$ share the MGHD of the data on $B_R$. For a compact experiment in its future, the entire past to the initial slice is there, with compact initial footprint contained in $B_R$. On this open future the true causal trace from a subset $F\subset\Sigma$ agrees with that from $F\cap B_R$ in the restricted development. This follows by past saturation and holds in a neighborhood, hence for lateral frontiers as well. It applies in particular to the **exterior** of an enclosing rim whose bounded side is compactly inside $B_R$. No global competitor can enter unseen.

We use two basic finite-time facts.

* A fixed compact portion with compact past footprint in the initial open set persists, with its metric on a slightly smaller portion close in any specified finite order, under sufficiently small changes of smooth local data. Use smooth vacuum Cauchy stability on a slightly larger compact past domain with a margin. One can cover the finite interval by finitely many local estimates. In such a comparison, past curves from the compact portion cannot enter through artificial lateral boundaries. Otherwise first exits in a fixed compact enlargement have a converging subsequence, using uniform causal speeds in a smooth temporal parameter up to the exits. The limit gives a background exit contrary to the margin. Use time reversal for past portions.
* A strict regular normal segment test is open in this topology. A normal strictly before its cut and before its end has neither focal points nor a competing arrival, by the null index lemma and push-up. Near a compact prefix use the local inverse of the normal flow and compactness of possible competitors. The latter have their feet in the compact shadow just described. Their affine velocities with initial unit energy are bounded above and away from zero in the temporal parameter by integrating the geodesic equation on the compact comparison region. Hence neither a new focal point nor a competitor can first appear on a shorter prefix under convergence. Near the initial surface use the regular collar. At a meeting of two fronts from disjoint rims the null rays cannot be parallel, since otherwise their backward geodesics would give the same initial foot. Thus a crossing of regular fronts persists by transversality. Compactness of the rim gives uniform margins. See also [critical-ends.md](critical-ends.md) §8.

For these facts the required local input can be measured just on a large enough compact initial portion. The constants can depend on the particular successful experiment.

## 3. A uniform local obstruction for the affine question

For definiteness fix the coordinate reference $B_b$, $b>0$, and integer $n\ge1$. Let $F_{b,n}$ mean the following strict finite test on the full data. The outward normalized normals generate the actual boundary strictly beyond length $n$. There is a smooth bounded enclosing domain containing $\overline B_b$ in its interior, with all the normalized incoming normals generating strictly beyond their crossing of that outgoing front plus $n$. Require the outgoing normal at each meeting to generate strictly beyond the meeting as well. All crossings are in the positive future. Require regularity before and at each of these observations. This means the segments lie before their cuts and ends, with the usual initial collar. The enclosing domain can vary. These are the strict experiments of the preceding section. They are open and decreasing in $n$. Passing every $n$ with this $b$ gives exactly the infinite assertion for this reference. In the reverse implication one simply asks for a longer test to obtain the strict margins. In particular we never require one enclosing domain to work at all lengths.

Let $F^R_{b,n}\subset Y_R$ be the same strict test in the MGHD of the **open** ball, with the enclosing domain compactly contained there. Use the respective starting sides in this ball. It is an open local condition by §2. If $b\ge R$ take the event empty. For all $a\in\mathcal D$,
$$
       F_{b,n}(a)\quad\Longleftrightarrow\quad
       F^R_{b,n}(r_R a)\ \text{for every sufficiently large }R.        \tag{2}
$$
In fact success at even one such $R$ suffices for the reverse implication. In the forward direction use slightly longer compact regular segments than required. The continuous crossing parameters and the compact rims give a compact experiment including these margins. Include the rims, the enclosing closure and all past footprints in a ball. The causality statement in §2 proves both directions.

**Theorem 2.** For $a\in\mathcal D$,
$$
 a\in\overline{F_{b,n}}\quad\Longleftrightarrow\quad
 \forall j,\quad \liminf_{R\to\infty}
     \inf_{u\in F^R_{b,n}}p_{j;B_R}(u-r_R a)=0 .                     \tag{3}
$$
The $\liminf$ can be replaced by a limit, or radii confined to any fixed sequence tending to infinity. The infimum of the empty set is infinite.

Indeed if global successes approach $a$, each one supplies local successes on **all** larger balls by (2). For the converse take any desired finite global order and tolerance, then the finite input order in Lemma 1 bounding this output. The vanishing lower limit supplies an arbitrarily large sphere with a local success close enough to use (1). It extends to a global success within tolerance. This also proves the assertion with the other limits.

**Consequence of failure of the primary claim.** If $W$ is not residual in $\mathcal D$, there exist a nonempty open patch $O$, an integer $b$ as large as needed subject to choosing the patch, integers $n,j$ and $\epsilon,R_0>0$ such that for every $a\in O$ and every $R\ge R_0$,
$$
    \{u\in Y_R:p_{j;B_R}(u-r_R a)<\epsilon\}
                            \ \cap\ F^R_{b,n}=\varnothing .           \tag{4}
$$
Moreover one may choose $b$ after prescribing a common bound on the initial end norms on an initial open patch with locally nonmeagre failures. Under the initial exterior theorem used in exterior-delay.md this permits a common complete outgoing reference and all sufficiently far regular incoming crossings there. Thus the missing part can be the **post-crossing** interval alone.

To see this, the complement of $W$ is nonmeagre by the Baire property of the data space. By a countable norm exhaustion and localization take a nonempty open patch of bounded initial $p_8$ and nonmeagre failures. In a general metric space localization can use a maximal disjoint family of open pieces on which the failure is meagre. Their union still has meagre failure by grouping the nowhere dense terms relative to the disjoint opens and adding their frontier. If the union is dense this contradicts nonmeagreness. Hence one may arrange nonmeagre failures in every nonempty subpatch. Choose $b$ sufficiently large there. All failures lie in $\bigcup_n F_{b,n}^c$, a countable union of closed sets, so some complement contains a relatively open patch. Choose a weighted norm ball lying in this patch and a smaller concentric ball with a positive margin. Apply Lemma 1 for the order controlling that margin. Shrink the inner patch once more to bound the required higher seminorm at a fixed center plus one. Now $j,\epsilon,R_0$ can be taken uniformly in (1). Any local success in (4) would give a global one on the excluded patch.

The same argument works for any **finite list** of smooth reference regions fixed in the marking. Use successive closed-complement localizations and take the maximum order and radius and the minimum tolerance. The incoming rim is unrestricted in (4). A proof excluding such a uniform local obstruction for sufficiently large coordinate references would suffice for the original assertion. Existence of (4) for a particular reference alone would not disprove it. In a fixed timelike tail class the earlier compact inverse instead gives the tolerance of order $1/R$ around the perturbed centers of the annular note, preserving an assigned end once the starting center has that end.

## 4. Compactness is a finite open exit test

Let $K$ be compact in an initial slice $\Sigma$ (either the whole marked space or the open ball). The statement
$$
              E_K:\qquad D^+(K)\ \text{is compact}                  \tag{5}
$$
is intrinsic to the development of any open initial neighborhood of $K$. Indeed all points in question have initial footprint in $K$, and the domain comparison in §2 in both directions carries the whole $D^+(K)$ to the same set. By a terminal indecomposable past (TIP) in this section we mean $P=I^-(\gamma)$ for a future-endless timelike curve, using the standard characterization of TIPs in a globally hyperbolic spacetime. When taking a future development, use the past in the full development to take the trace.

**Lemma 3.** The following are equivalent.

1. $E_K$ holds.
2. There is no TIP with $\overline{P\cap\Sigma}\subset K$.
3. For some smooth Cauchy temporal splitting $F:\mathbb R\times\Sigma\to M$ by timelike threads, $F(0,x)=x$, there is a finite $T>0$ such that
$$
                F(T,K)\subset I^+(\Sigma\setminus K).                \tag{6}
$$
4. For every such splitting there is such a $T$.

Moreover $E_K$ is open on the smooth local data and on $\mathcal D$. Its success can be certified by compact comparisons in any larger initial open set containing $K$.

To see this, in the positive future $D^+(K)$ is the complement of $I^+(\Sigma\setminus K)$. If a causal predecessor starts outside $K$, a small spatial change on the open exterior gives a timelike predecessor even in the null case. Thus $D^+(K)$ is closed there, and also at the initial slice by the local timelike collar outside $K$. If a TIP as in 2 exists, a future tail of $\gamma$ is contained in $D^+(K)$ by push-up along $\gamma$. This precludes compactness.

A smooth temporal splitting based at the given smooth spacelike Cauchy surface is available by [Bernal–Sánchez](https://arxiv.org/abs/gr-qc/0512095) and threading by the normalized temporal gradient. For fixed $s\ge0$ put
$$
             K_s=\{x\in K:F(s,x)\in D^+(K)\}.
$$
These are nested compact sets by the initial past containment of $D^+(K)$. Every point of $D^+(K)$ is on one of the threads from $K$. If the $K_n$ are all nonempty, a single $x$ belongs to all of them and the whole infinite timelike thread produces a TIP with trace closure in $K$. If one is empty, $D^+(K)$ is a closed subset of the compact image of $[0,n]\times K$. This proves all equivalences and gives a single endless observer for **each** chosen timelike Cauchy threading in the noncompact case.

To prove openness, work intrinsically in the development of an open neighborhood of $K$. Take a compact smooth domain $L$ containing $K$ in its interior and lying inside this neighborhood. At positive times the lateral wall $F((0,T]\times\partial L)$ is chronologically from outside $K$, by the timelike threads. The same holds for the entire top $F(T,L)$ by (6) and the threads outside $K$. This last assertion is stable on the compact top. Use finitely many strictly timelike arrivals from the exterior covering the top in endpoint neighborhoods and retain margins. All of the cylinder and these arrivals have compact past down to the slice in the restricted development. Cauchy stability as in §2 supplies the same cylinder for nearby data with timelike threads and the same strict arrivals. Near the bottom one uses the initial collar, with the whole bottom identified in the initial marking.

For any positive point of $D^+(K)$ in the perturbed development, follow a causal path to it from the initial surface, starting necessarily in $K$. It must begin inside the cylinder and cannot leave through the positive lateral wall or top, by push-up. The initial surface cannot be crossed a second time. The entire set $D^+(K)$ is therefore in this compact cylinder and closed there. This proves openness without choosing a common global time for different solutions.

**Link to [#1826](https://github.com/tomato414941/truth-mines/pull/1826).** In a full extension on $\mathbb R^3$, take the causal past saturation $D=J^-(D^+(K))$. Its initial trace is exactly $K$ and its future part is $D^+(K)$, since an initial predecessor of an intermediate point is a predecessor of the final point. In the orthogonal splittings of that result, with $S=\{t=-1\}$, $g=-N^2 dt^2+h$ and $G=N^2 dt^2+h$, the integral is
$$
 I(c,D)=\int_{(0,1]}\ \sup_{\substack{x\in D_s\\ v,w\ne0}}
 \frac{N\,|(\partial^c_w g)(v,v)|}{|w|_G\,|v|_G^2}(-s,x)\,ds .
$$
Here $D_s$ denotes the section at $t=-s$. By the cited theorem (5) is equivalent to finiteness in any one such chart and then in every such chart. Its failure forces divergence in **every** such chart of **every** complete AF extension of the same local data. It also forces this divergence on the individual TIP from the thread above. This last assertion uses the theorem again on the TIP, not a restriction of a divergent integral to a smaller set. Thus the open exit alternative is a local perturbation test for the actual integral criterion. We do not assume continuous dependence of a globally optimized gauge.

## 5. Exact open-set alternative for A34

Let $H_U$ denote existence in $D(U)$ of a smooth closed future trapped surface, both expansions strictly negative. To work entirely to the future one may instead use $D^+(U)\cap I^+(\Sigma)$ consistently below. The same statements apply with the additional requirement that the surface be acausal. When it is necessary to allow a general open neighborhood with several components use open sets without a connectedness restriction. For the convention that a domain is connected, take connected open sets. Compact surfaces and their causal shadows down or up to the slice have strict room in the common development. The condition $H_U$ is therefore open by §2, strictness and compactness. Acausality, when required, persists by compactness away from the diagonal and local spacelikeness near the diagonal, using the same compact control of competitors.

Let $\mathcal P$ be the A34 property in the chosen convention. For every TIP with compact trace closure and every open domain containing that closure, require $H_U$ for that domain. Take a countable list of pairs $K\subset U$ made from finite unions of closed rational balls and open rational balls with $\overline U$ compact and $K$ compactly inside $U$. Use the same connectedness convention for $U$. These choices give
$$
                   \mathcal P=\bigcap_{K,U}(E_K\ \cup\ H_U).         \tag{7}
$$
Indeed if $E_K$ fails there is a TIP as in Lemma 3, and conversely any compact trace in a proposed open neighborhood fits in such a pair with $\overline U$ inside that neighborhood. For connected neighborhoods add finitely many chains of small balls along joining paths. The monotonicity of the domain of dependence gives the required surface in the original neighborhood. Thus $\mathcal P$ is $G_\delta$.

**Theorem 4.** The following are equivalent.

1. $\mathcal P$ is residual on the full weighted vacuum constraint space.
2. Every $E_K\cup H_U$ in (7) is dense on that space.
3. There is no pair as in (7), radius $R$ with $\overline U\subset B_R$, and nonempty relatively open $V\subset Y_R$ meeting $r_R(\mathcal D)$ such that **every** member of $V$ has noncompact $D^+(K)$ and no strict trapped surface in the indicated domain of dependence of $U$.

If 1 fails, for a fixed pair the sets $V$ in 3 can be taken at **every sufficiently large radius**, containing a ball
$$
          \{u:p_{j;B_R}(u-r_R a)<\epsilon\}                         \tag{8}
$$
for a fixed datum $a$, finite order $j$ and $\epsilon>0$. In (8) every local datum has a complete AF extension inside one global open failure patch. They all give the divergences of §4 in every such extension. Thus the local difficulty is an open set of genuine vacuum data on a finite ball, with no matching condition on its boundary other than smooth vacuum regularity.

Proof. The data space is Baire, so (7) gives the first equivalence. A set as in 3 pulls back to a nonempty open failure set by locality and continuity. Conversely failure of 2 gives a weighted ball missing one fixed $E_K\cup H_U$. Apply Lemma 1 with a smaller tolerance inside this ball to get (8), for all sufficiently large $R$. By locality every extension has the indicated properties of the two smaller sets, regardless of the ADM vector or the other properties of the extension. This proves the theorem.

There is also a fixed-tail version. In any timelike leading-tail class, the same three statements are equivalent with the residual and density assertions relative to the class and the image in 3 that of the class. For the nontrivial direction use [annular-restriction.md](annular-restriction.md) Theorem 1 at a center in the relatively open failure patch. It supplies the freely perturbable ball in $Y_R$ of size $c t^2/R$ about the new restriction, with exact exterior fixed. This holds at every sufficiently large $R$ after $t$ is chosen. The converse uses continuity alone. This argument does not require the long-annulus gluing theorem or separability of the full space.

## 6. Genericity under changes of Cauchy slice

There is a way of passing from a generic assertion on the original slice to a simultaneous one about other slices. The following is useful because A34 concerns all traces of all TIPs, whereas the category quantifier acts on **marked initial data**. We give details to avoid an intersection of uncountably many residual sets.

**Proposition 5.** If $\mathcal P$ of §5 is residual on $\mathcal D$, then for residual data in $\mathcal D$ it holds simultaneously on **every smooth spacelike Cauchy surface** in the MGHD, using that surface to take traces and domains of dependence. The converse is immediate. The same equivalence holds relative to a fixed Baire class saturated under agreement off compact sets. The property on other Cauchy surfaces is the geometric one and requires no asymptotic class on those other surfaces.

### 6.1. A reversible operation on actual data

For $f\in C^\infty_c(\mathbb R^3)$ take the normal geodesics of the initial surface and evaluate at signed proper time $f(x)$. On the open domain where this exists and gives a smooth embedded spacelike Cauchy surface with the indicated marking, write $G_f$ for its induced datum. The datum agrees with the old one off the support. There is an inverse on an open image. For data $(h,k')$ on the new slice, with future unit normal $T'$, use the unit future field
$$
                V=(1+|df|_h^2)^{1/2} T'-\operatorname{grad}_h f .
$$
From each point follow the geodesic with this initial velocity for signed time $-f(x)$, retaining the same label. Where the construction gives an embedded spacelike Cauchy surface, take its induced data. Along a smooth variation of a unit timelike geodesic field the scalar product of the velocity with the position variation at fixed parameter is constant, since its derivative is half the variation of the squared speed. Shifting the evaluation time by a label-dependent function subtracts its differential from this scalar product. For the forward trajectory the final product is therefore $-df$, exactly the condition specifying $V$. For the inverse the final product is zero, hence the transported velocity is the future unit normal to the recovered slice. Uniqueness of the geodesic equation and maximal Cauchy uniqueness give mutually inverse marked operations. In particular reversing a graph with height $f$ is generally **not** a graph of height $-f$ along the new normals.

For completeness, a Cauchy surface in the original MGHD has that same MGHD for its induced data. If the new MGHD were larger, its embedded open subdevelopment contains the new Cauchy surface. Each component of an inextendible causal curve inside this subdevelopment is inextendible there and so crosses the new surface. There is exactly one component, which then crosses the original surface. Thus the larger development would be a Cauchy development of the old surface as well.

The domains and images above are open and the operations continuous, also with $f$ varying in a fixed compact support. The geodesic portions over a compact set of labels have compact image with a margin in the domain of geodesic existence. Include the compact comparison between the two surfaces and its past and future footprints on the initial surface. Smooth Cauchy stability on these compact reaches and geodesic dependence give smooth convergence of the marked graphs there. The spacelike condition is open. To check the global Cauchy assertion, use a timelike threading of the old comparison region from the initial slice to its graph. Take a compact base large enough for the projected graph perturbation and include a collar where the graphs are unchanged. Extend the comparison threading to a smooth timelike field on the new spacetime by convex interpolation and rescale for completeness if needed. Its trajectories meet the initial surface exactly once. Projection of the perturbed graph along them to the initial slice is a local diffeomorphism close to the old projection on this compact piece, and is the identity off it. It is proper of degree of absolute value one, hence is a diffeomorphism. Thus the graph separates the spacetime into sides. Its height in a Cauchy temporal function based at the initial slice is bounded since it equals that slice outside a compact set. Any inextendible causal curve passes from the lower to the upper side, and all crossings have the same strict orientation by spacelikeness. This proves the Cauchy property. Outside the support the output data are the input data, so the asserted continuity is in the weighted topology. The same reasoning applies to the inverse.

Take a countable dense list of compactly supported smooth heights for each integer support ball, using the smooth topology there. All finite compositions from this combined list are homeomorphisms of open subsets onto open subsets. Include the identity. The inverse image of a meagre set under any of these operations, on its domain, is meagre also in the ambient space. They preserve the given saturated classes in both directions. Consequently for any residual property of the initial data there is a residual set of initial data for which **all defined** compositions in this countable family have that property.

Every compact change to a smooth spacelike Cauchy surface can be approximated geometrically in the full smooth topology with a common compact support by surfaces obtained this way. To see this, take two Cauchy temporal functions having the two surfaces as their zero levels. Their convex interpolants are Cauchy temporal, since the differentials are in the same open timelike cone and both functions tend to the respective infinities on inextendible causal curves. The zero levels make a smooth path with common compact change, lying between the initial and target graphs along a timelike threading. By compactness and the normal collar theorem the path can be divided into finitely many steps, each a small normal graph over the preceding surface. Use the induced markings, enlarging the support ball finitely many times if necessary. Approximate the finitely many height functions in order, using openness and continuity. The final marking may differ by a spatial diffeomorphism, which does not change $\mathcal P$.

### 6.2. Realizing a compact piece of an arbitrary Cauchy surface

We record a construction in a smooth globally hyperbolic spacetime. Let $\Sigma$ be the original surface and $S$ any smooth spacelike Cauchy surface. Given compact $C\subset S$, there is a smooth spacelike Cauchy surface agreeing locally with $S$ around $C$ and with $\Sigma$ outside a compact set.

Take smooth Cauchy temporal functions $T_0,T_1$ vanishing on $\Sigma,S$ respectively. Choose smooth nonnegative compactly supported densities so their integrals $v_+(p)$ over $J^+(p)$ and $v_-(p)$ over $J^-(p)$ are both positive on $C$, using a finite cover and bumps strictly to the future and past. These volume functions are $C^1$ by [Chruściel–Grant–Minguzzi, Lemma 3.3](https://arxiv.org/abs/1301.2909v2), and respectively nonincreasing and nondecreasing toward the future. With a sufficiently large fixed $A$, the two functions
$$
        l=T_0-A v_+,\qquad h=T_0+A v_-
$$
have future-increasing timelike differentials and $l<T_1<h$ on a neighborhood of $C$. The clamped time $\max(l,\min(T_1,h))$ is $T_1$ there and bounded between $l$ and $h$. On a fixed strip $|T_0|\le D$ both $l,h$ coincide with $T_0$ off a compact subset, since $J^\pm$ of the compact density supports intersect this strip in compact sets by Cauchy compactness. Take $D$ larger than the two uniform bounds on $A v_\pm$ plus two and large enough to include $C$ in the open strip. The clamped function has opposite strict signs on the ends of the strip.

Here are details of smoothing while retaining the prescribed pieces. On the compact transition region approximate the volume functions in $C^1$ by smooth ones, zero outside a slightly larger compact region in a slightly wider strip. This preserves the temporal margins and the strict inequalities near $C$. Smooth each minimum and maximum using $(x+y\mp\varphi_\delta(x-y))/2$ with a smooth convolution of the absolute value by an even probability bump of radius $\delta$. It equals absolute value for arguments of size $\ge\delta$, has slope in $[-1,1]$ and error $\le\delta$. The new differentials are convex combinations of the original timelike differentials. The result equals $T_1$ on a smaller neighborhood of $C$. In a compact outer collar where both bounding functions are identically $T_0$, it differs from $T_0$ by at most $2\delta$. Interpolate there by a fixed cutoff to $T_0$ outside. The additional derivative error is $O(\delta)$ on that compact collar and is absorbed by its uniform timelike margin. The strip-end signs persist. Every inextendible causal curve traverses the strip, so the smooth zero level is a spacelike Cauchy surface with the required agreements.

### 6.3. A failure persists under small changes of the slice in one spacetime

Suppose $\mathcal P$ fails on $S$, witnessed by $P=I^-(\gamma)$ and a relatively compact open $U$ containing its compact trace closure, with no required surface in $D(U)$. Such a smaller $U$ can always be chosen inside the original failing domain. Apply §6.2 with $C=\overline U$. The resulting compact modification $S'$ has the same trace of $P$. Indeed any point of $P\cap S'$ outside the common piece lies strictly before or after $S$. In the first case a timelike continuation in $P$ crosses $S$ at a point of $P$ (continue to and along $\gamma$). In the second case extend a timelike curve to the past through the point and meet $S$ in $P$. Both contradict acausality of $S'$ because $P\cap S$ is in the common piece. The domain of dependence of the spacetime subset $U$ is unchanged. This transfers the failure to $S'$.

For a nearby compact graph change of $S'$ with fixed support the trace still has closure in a smaller marked open $U'$ with $\overline{U'}\subset U$. The reason is
$$
                 \overline P\cap S'=\overline{P\cap S'}^{\,S'} .
$$
For points approximated from above, use the timelike threading down to $S'$. For points approached from below, continue in $P$ to $\gamma$ and past the slice. In a small spacelike collar near the proposed limit the causal speed bound forces those crossings to approach the limit, since the initial time gaps go to zero. This proves the equality, and compactness on the changing support gives the asserted stability of trace containment. The image of $\overline{U'}$ on the new slice lies inside $D(U)$ by its open margin. The domain of dependence of this smaller subset lies in $D(U)$, since each inextendible causal curve through a point of the smaller domain meets a point whose own domain condition forces that same curve to meet $U$. Therefore failure persists. For the future-only convention first move the graph slightly to the future on a compact neighborhood of $\overline{U'}$, with a strict margin, then allow an open set of perturbations. Its future domain there is contained in $D^+(U)\cap I^+(S')$, so the same exclusion works.

If the original and repaired slices differ outside $U$, the future portion of $D(U)$ is still defined by the subset $U$ itself. All its strictly future points are timelike to that open subset by the same initial variation as in §4. Hence the future-only comparison also applies when first replacing $S$ by $S'$. It follows that failure is witnessed on one of the countably approximating compact graph compositions of §6.1. For a datum in the residual set there this is impossible. This proves Proposition 5.

## 7. Further restrictions on a stable failure

**No acausal weakly trapped surface, even at an exceptional center.** Assume the openness of the expansion map proved in the research note prescribed-expansions.md, Theorem 1, at weight one. If an open patch of $\mathcal D$ has no strict trapped surface in $D(U)$, then **none** of its members can have a smooth closed acausal weakly future trapped surface there. The same is true with the open future version of the region. A connected component suffices.

Indeed put such a component on a smooth spacelike Cauchy surface by [Bernal–Sánchez, Theorem 1.1](https://arxiv.org/abs/gr-qc/0512095). Use §6.2 to retain the surface near the component by a compact change of the initial slice. This exact change is obtained by finitely many normal graphs in §6.1 with unrestricted fixed smooth heights. Its action is a local homeomorphism. On its image, the two expansions on the fixed marked surface can be changed from $(\theta_+,\theta_-)$ to $(\theta_+-\epsilon,\theta_--\epsilon)$ for some $\epsilon>0$ within **any** given neighborhood by the stated openness. The resulting surface is strictly trapped. Use the inverse composition to return to the original open patch. Its domain of dependence condition persists by compact Cauchy stability with a margin for the marked surface and its initial shadows. This is a contradiction. For the fixed-tail version when working on an unrestricted local failure patch $V$ in Theorem 4, pull $V$ back to the full space first. The local conclusion applies to any complete extension in this pullback. No expansion-prescription result at fixed charges is needed for this argument.

The earlier strict-trapping.md also gives a same-spacetime weak-to-strict deformation on residual data. The point of the open-map argument is that a single acausal weak surface at **any** member suffices to contradict stable absence. It supplies no weak surface at a singular limit.

**Semicontinuous scalar tests.** A useful way to localize the two alternatives is by a smooth proper nonnegative exhaustion $w$ of the marked initial surface. Define
$$
 \begin{split}
  a_w&=\inf_{P}\sup_{x\in P\cap\Sigma}w(x),\\
  b_w&=\inf_{S}\sup_{x\in J_\Sigma(S)}w(x).
 \end{split}                                                        \tag{9}
$$
Here $P$ runs through TIPs. The second infimum runs over the relevant smooth closed strict trapped surfaces in the development, and $J_\Sigma(S)$ is the union of initial causal shadows from the two time directions, using just the past shadow in the future-only version. Empty infima are infinite. For a finite value of $a_w$ the infimum is attained. Take nested compact sublevels at heights $a_w+1/n$ and their sets of enduring thread labels from Lemma 3. They are nonempty nested compact subsets of the first such sublevel. A label in the intersection gives the required TIP. Thus
$$
    a_w>s\ \Longleftrightarrow\ E_{\{w\le s\}},\qquad
    b_w<s\ \Longleftrightarrow\ H_{\{w<s\}} .
$$
The second equivalence uses compactness of the shadow of each compact surface. Consequently $a_w$ is lower semicontinuous and $b_w$ upper semicontinuous, both with values in the compactified half line. They are individually continuous at residual data for each fixed $w$ by the elementary Baire theorem for semicontinuous functions. A countable family of exhaustions suffices to detect failures with arbitrary open neighborhoods: for each rational pair $K,U$ take $w=0$ on $K$ and $w\ge 2$ outside $U$, smooth, nonnegative and proper. A failure detected by that pair has $a_w=0$ and $b_w\ge2$. Conversely a strict gap $a_w<b_w$ gives a TIP with trace in an open sublevel whose dependence region has no required trapped surface. For the connected-domain convention take the component containing the trace closure. In fact $P\cap\Sigma$ is path connected. Given two of its points take a single point of $\gamma$ chronologically to the future of both. Project the two timelike connecting paths along the timelike threads back to $\Sigma$. The projected paths are in $P$ by push-up and have a common endpoint. Thus the trace closure is connected.

These scalar tests separate existence and continuity of a minimizing **value** from regularity of a horizon. Neither uniqueness of the minimizing TIP nor differentiability of its trace is implied. For example even in a model with a flat initial surface and a closed future cone removed, a family of observers can disappear at the missing boundary. This model need not be a maximal vacuum development.

## 8. Remaining problem

The reductions place real conditions on an obstruction. A stable failure in Theorem 4 would survive all smooth local perturbations in (8). Each of these has an endless observer with compact initial past and divergent variation in every admissible global chart, and no strict trap in the larger region. Under the stated additional input no acausal weak trap can already be present there either. A density argument would need to create one, or clear the entire compact past by the finite exit test, with the smallness measured on **initial data**. None of the continuation criteria gives that perturbation from divergence alone.

The primary affine test has its own necessary obstruction (4). Even proving A34 generically requires care in passing from its trapped surfaces to quantitative control of all incoming generators for arbitrarily long intervals. In particular the initial neighborhood in the trapped-surface assertion can depend on the whole trace. The argument here does not make those neighborhoods bounded independently of a sequence of observations escaping to infinity.
