# Localizing the generic trapped surface conjecture to a fixed Schwarzschild exterior

**Paper argument.** Target the conjecture at A34 of [Christodoulou](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), also [Luk, ICM §4.4, Conjecture 4.8](https://web.stanford.edu/~jluk/ICMcorrected.pdf). The closure of the initial footprint is included, and domains of dependence are taken in the future development. We give an equivalence for genericity in the weighted smooth topology, including a transfer of **open sets of counterexamples**, if any. Neither truth nor falsity of the conjecture is assumed. The ambient exterior is the same for all data in the smaller test space. No nonlinear stability theorem for black hole exteriors is needed.

## 1. Two spaces

Let $\mathcal D$ be all smooth complete vacuum data on $\mathbb R^3$ with all seminorms
$$
 p_m(g-I,k)=\sum_{j=0}^m
 \left(\sup\rho^{1+j}|\partial^j(g-I)|+
       \sup\rho^{2+j}|\partial^j k|\right)<\infty,\qquad
 \rho=\sqrt{1+|x|^2}.
$$
Use these seminorms on differences. This is a smooth weighted topology. The finite derivative losses below are allowed because the input order of a neighborhood can be increased. We make no equivalence claim for a fixed-order Banach data space. Fix **any** mass $\mu>0$. On $|x|\ge2$ prescribe a fixed smooth copy $d_e$ of the time-symmetric Schwarzschild bridge of mass $\mu$ from a sphere at positive depth on the left end, across the bifurcation sphere, to the entire right infinity. Fix the coordinate identification, standard isotropic near right infinity. Fix the annulus $A=\{1<|x|<2\}$ and use the relative data space
$$
 \mathcal X=\{d\in\mathcal D:\ d=d_e\text{ on }|x|\ge2,\
                      \operatorname{KID}_d(A)=0\}. \tag{1}
$$
The last condition is absence of a solution other than zero of the formal adjoint homogeneous linearized constraints on the **whole connected open annulus**, with no boundary condition. It allows open subsets with Killing fields. In $\mathcal X$ perturbations have fixed support in $\overline B_2$ and the topology tests all smooth orders there. Both spaces are Baire. Indeed the ambient space of weighted pairs is Fréchet by local smooth convergence and the global weighted Cauchy bounds. Positivity is open by decay and compactness, and implies completeness. Constraints and equality on the exterior are relatively closed. KID absence is open as explained in §4.

Write $L$ for the following property in the maximal globally hyperbolic vacuum development with initial surface $\Sigma$.

> For every terminal indecomposable past set $P$ with compact $K=\overline{P\cap\Sigma}$ and every open domain $V\supset K$ on $\Sigma$, $D^+(V)$ contains a smooth closed future trapped surface.

Use strict negativity of both expansions. Let $L_1$ be the same assertion just for $K\subset B_1$. One may also require $\overline V\subset B_1$ in testing $L_1$, by shrinking $V$. A terminal past here is the chronological past of a future-inextendible timelike curve, necessarily entering the future of $\Sigma$.

**Theorem.** The space $\mathcal X$ is nonempty. Every one of its elements admits complete future null infinity in the affine sense of Christodoulou A26 and a closed future trapped surface in the future of the prescribed bridge. Moreover the following are equivalent.

1. $L$ holds on a residual subset of $\mathcal D$.
2. $L_1$ holds on a residual subset of $\mathcal X$.

For either space its indicated property is a $G_\delta$. If the generic assertion is false in either, **both** spaces contain nonempty open sets on which all data have a common pair of nested test domains, with noncompact future dependence for the smaller closed domain and no closed future trapped surface in the dependence of the larger open domain. The pair is fixed within each open set and in $\mathcal X$ lies strictly inside $B_1$. No common location of an individual singular point is asserted. In fact existence of even a single failure of the pointwise property transfers in both directions.

The theorem allows the fixed exterior mass to be as small as desired. It does not assert that one can approximate arbitrary data in weighted norm by these fixed-tail data. The interior test for $L_1$ cannot be discharged by the preexisting exterior trapped surface, and no converse from completeness of infinity to $L_1$ is used.

## 2. A countable local formulation

Use open bounded connected domains $U,V$ with smooth compact boundaries and $\overline U\subset V$. Write
$$
 C_U=\{d:D^+(\overline U)\ \text{is compact}\},\qquad
 T_V=\{d:D^+(V)\ \text{contains a closed future trapped surface}\}.
$$
For $T_V$ use the open initial set and the future part of its open Cauchy development, including the initial part. One may push a strict surface slightly to the future if it touches the initial surface. For the closed set use
$$
 D^+(F)=\{p\in J^+(\Sigma): J^-(p)\cap\Sigma\subset F\}.
$$
This is the ordinary closed domain for $F=\overline U$, since all past-inextendible paths cross $\Sigma$. The same shadow test with an open set gives the open version relative to the future. The initial shadow is compact and upper semicontinuous. For example, the shadows of an approaching sequence of future points lie in the compact shadow of a common later point, and the causal relation is closed. For closed $F$ the displayed set is closed by openness of strict timelike relations, since a null initial endpoint outside $F$ can be moved slightly on $\Sigma$ to an exterior timelike predecessor.

Take a countable family cofinal for compact inclusions. For instance use finite connected unions of rational balls and a choice of smooth intermediate connected domains between each pair of such unions nested with positive margin. A compact connected set in an open domain fits into such nested choices, by finite covers and smoothing. The footprint here is connected. Indeed the timelike shadows on $\Sigma$ of successive points on a generating timelike curve in the future are increasing and connected. For the latter assertion, the timelike past of a point above the slice, restricted to strictly above the slice, is path connected by timelike paths towards a common small neighborhood of the point. Project along a smooth timelike splitting to the slice. Its image is precisely the timelike initial shadow. Taking the union and then closure preserves connectedness.

For these pairs,
$$
 L=\bigcap_{\overline U\subset V}(C_U\cup T_V), \tag{2}
$$
and likewise for $L_1$ using pairs inside $B_1$ with margins. Here is the proof. If the closed domain is noncompact, in a surjective smooth Cauchy temporal splitting with $\Sigma$ at zero and range $\mathbb R$ ([Bernal–Sánchez, Theorem 1.2](https://arxiv.org/abs/gr-qc/0512095)) its spatial labels lie in $\overline U$ by timelike projection, so its time is unbounded. Passing to a limit of labels of points at times tending to infinity gives a whole future-inextendible timelike coordinate line in that domain by backwards saturation and closedness. Its past is terminal, with initial footprint closure in $\overline U$. Thus $L$ gives the corresponding $T_V$. Conversely a terminal past with footprint in $U$ forces noncompactness of $D^+(\overline U)$, since a tail of its generating timelike curve stays there by the shadow condition and is not totally imprisoned. Insert a nested test pair around the footprint inside any prescribed domain. This proves (2).

There is also an integral version of the first alternative by IntrinsicPast.md. In fact put $P_U=I^-(D^+(\overline U))$. Its trace is contained in $\overline U$. If $C_U$ holds its future slab has compact closure. If $C_U$ fails the line just constructed is contained in $P_U$ above the base. Thus $C_U$ is equivalent to finiteness of (1) of that note for $P_U$. This observation is **not required** for the equivalence theorem here.

## 3. Openness and dependence on the initial restriction

For each $y\in\partial U$ follow the future inward null normal $T-N$ from $y$. We claim that $C_U$ is equivalent to the following strict test.

> On each ray there is a finite regular point chronologically after a point of $\Sigma\setminus\overline U$.

If the domain is compact the ray cannot remain in it, by non-imprisonment. A geodesic with an endpoint in a compact chart and finite causal time there continues as a geodesic, by integrating its logarithmic energy in local time. A point outside the domain gives a strict witness by the preceding initial variation. Conversely every future boundary point of the closed domain above the slice is reached by one of these normals. Its shadow touches $\partial U$ by upper semicontinuity, the path from there must be null geodesic with no timelike shortcut, and first variation along $\partial U$ forces orthogonality. An outward normal is excluded by varying the initial point outward to shorten the path. Once a strict witness occurs all later points remain outside. The witnesses are open in the initial label and a finite subcover confines the future boundary to a compact set of finite geodesic segments. To see that this suffices, above the maximum boundary time in a Cauchy splitting, each connected spatial slice would have to be entirely inside or entirely outside the domain. It cannot be entirely inside since labels outside $\overline U$ are excluded. This bounds the time on the closed domain and proves compactness.

In particular, when $C_U$ fails there is a future-inextendible inward normal that never leaves the boundary. It stays in the domain by absence of a strict witness, and a later timelike point has a strict witness since the ray starts at the rim. It is achronal and has no focal point to the rim before any of its points, by first and second variation. When the initial inward expansion is $\le-c<0$ on the rim, this ray has affine lifetime at most $2/c$ by Raychaudhuri, with initial tangent $T-N$. This applies to all sufficiently large coordinate balls of any fixed AF datum. The bound can grow with the radius. It is not an estimate of the remaining affine time after crossing a reference sheet.

The openness assertions need only smooth compact Cauchy stability. For $C_U$, there is also a proof avoiding any stability assertion on the cut locus. Choose a positive splitting time strictly above the compact domain. Over the closed label set $\overline U$ every point of this top face has a strict timelike predecessor outside $\overline U$ on the initial surface. Take a finite cover by patches where these strict witnesses persist. The trapped-surface test is likewise strict in the development of the open initial surface $V$ (see the lemma below). The compact comparisons include the flow cylinder from $\overline U$ to the top face, the finitely many witness paths and the trapped surface when used. For the cylinder start with a slightly enlarged open set of labels, with a margin at the top. Under a small perturbation the vertical curves stay future timelike. No perturbed point with shadow contained in $\overline U$ can be beyond the compared cylinder. Indeed extend its timelike threading to a smooth future timelike field on the perturbed development by convexity, agreeing on the closed comparison cylinder. A line through such a point has initial label in $\overline U$ by the Cauchy property. It cannot already have passed the top by backward saturation of the closed domain. Hence the closed domain is in a compact set. The same compact stability and strictness preserve a trapped surface. Thus both $C_U$ and $T_V$ are open.

Here compact Cauchy stability is the usual consequence of the smooth local vacuum Cauchy theorem. Use wave-map gauge to the reference solution with initial identity and identification of unit normals. On a compact past portion down to the base the reduced quasilinear equations need only finitely many local Cauchy steps on slightly enlarged compact pieces. The gauge constraint propagates, Sobolev continuous dependence at a sufficiently high finite order gives the required comparison and geometric uniqueness identifies the portion in the new maximal development. For open initial data the compact shadow is taken strictly inside the open surface. All comparisons use only finitely many derivatives and finite times in a smooth reference solution. No continuity of the time of first singularity is implied.

**Lemma on open initial data.** The open Cauchy development of $V$ inside the full maximal development is the maximal development of the restricted data. The causal shadows to the initial surface agree there.

Embed that open development in the maximal development of the open data by Choquet-Bruhat–Geroch, and glue the two maximal spacetimes over this common open piece. In either spacetime the common future piece is past saturated to its base. An earlier exit above the base along a past causal arc would already give a past-inextendible arc there missing its Cauchy surface. The same holds with time reversed. This proves equality of shadows within the common piece. To see the gluing is Hausdorff, consider two supposedly distinct limits of a common sequence. A limit in the open-data spacetime on its base already lies in the common piece. For a future limit there, the full limit must also be to the future of the base by the persistence of a strict past relation from a base point (use an intermediate point in the common region before the limit). All initial shadows of the sequence eventually lie in one compact subset of $V$, by taking the shadow of a point just beyond the limit in the open-data spacetime. Every strict timelike predecessor on the full initial surface of the full limit belongs to that compact subset. Their closure contains the entire causal shadow by the initial null endpoint variation. The full limit therefore lies in the common open piece, a contradiction. The past argument is the time reversal. The glued spacetime has the full initial surface as a Cauchy surface by saturation. Indeed a backward arc from either future piece stays there until meeting the base, and the analogous statement holds on the past side. Maximality and uniqueness fixing the base give the lemma.

It follows that both tests in (2) depend only on the restriction of the data to $V$. The domain for $\overline U$ is contained in the open development, so compactness is intrinsic to it as well. From (2) and the Baire property, failure of either residual assertion gives a **single** nested pair with nonempty open set of simultaneous failure in its data space.

## 4. Moving small perturbations through the constraints

Two different local surgeries will be used.

### From a weighted open set to a condition on a bounded ball

Let a property $F$ depend only on data on a bounded $V$ and hold throughout a weighted neighborhood of some $d$. Then there is a finite closed coordinate ball containing $\overline V$ in its interior, and a compact $C^m$ neighborhood of the restriction of $d$ there, such that all data of $\mathcal D$ in this restriction neighborhood have $F$. This conclusion uses solvability of the constraints, since ordinary interpolation does not preserve them.

To verify it take an order $m_0$ and a tolerance specifying a smaller weighted neighborhood. Fix an integer $s\ge m_0+4$. Let $L$ be a large fixed radius enclosing $\overline V$. For a second solution $a$ close to $d$ in $C^{s+2}$ on $\overline B_{2L}$ keep $a$ on $B_L$ and switch smoothly from $a$ to $d$ on $1.2L<|x|<1.8L$. Rescale by $x=Ly$ using data components $(g(Ly),L k(Ly))$. For the exterior solve only, cut the background off to $(I,0)$ inside $1/2<|y|<1$, equal to the given rescaled interpolation near and above $|y|=1$. Use the scaled norms
$$
 \|u\|_{H^j_b}=\|u\|_{H^j(B_2)}+
 \sup_{R\ge1}R^b\|u(R\cdot)\|_{H^j(\{1<|y|<2\})}.
$$
The background difference from flat has norm $O_d(L^{-1})+o_a(1)$ in $H^{s+2}_1\times H^{s+1}_2$ for $L$ fixed then $a\to d$ on the ball. The exterior constraint residual extended by zero to the unit ball is supported in the fixed interpolation annulus, with $H^s_4$ size $o_a(1)$. All higher symbol bounds are finite for both inputs.

Here is a direct exterior correction argument. It also explains the elliptic construction compared with Appendix D, Proposition D.1 of the September 2026 manuscript *Quantitative Near-Kerr Evolution and Generic C² Future Inextendibility*, without needing that manuscript as a theorem. Use the constraint map $\Phi$ with momentum row $\operatorname{div} k-d\operatorname{tr} k$. Let $P_0$ be its derivative at $(I,0)$. Write $\beta$ for the rescaled background with the artificial interior. Denote by $\mathcal Y$ the subspace of $H^s_4$ of sources supported in the closed exterior, and let $\mathcal B=H^{s+2}_1\times H^{s+1}_2$.

For $z=(f,F)\in\mathcal Y$ take global decaying Newton solutions $-2\Delta u=f$, $\Delta W_i=F_i$. Set
$$
     Gz=(u I,\ \partial_i W_j+\partial_j W_i
                                  -(\operatorname{div}W)\delta_{ij}/2).
$$
Then $P_0Gz=z$. The Newton potentials have $H^{s+2}_1$ norm bounded by $C_s\|z\|_{\mathcal Y}$. Indeed the pointwise convolution of $|x|^{-1}$ with $\langle x\rangle^{-4}$ is bounded by $C\langle x\rangle^{-1}$ by splitting at half and twice the evaluation radius. Use scaled interior estimates for Poisson on a fixed enlargement of each annulus, and a fixed ball for the interior.

Choose smooth radial $\chi$ zero below radius $1.1$ and one above $1.8$. The error
$$
                z-P_0(\chi Gz)=P_0((1-\chi)Gz)
$$
has support in $1\le |y|\le1.8$. It has zero scalar affine moments and zero vector moments against all six Euclidean Killing fields. Indeed its potential on the right has compact support on all of space, and the flat adjoint annihilates exactly those tests. Use the annular operators of [Mao–Oh–Tao, Lemma 2.2](https://arxiv.org/abs/2308.13031) to invert the error in $1\le |y|\le2$. Apply their double divergence to the trace-reversed metric and their symmetric divergence to the trace-reversed second form. The reversal is $h\mapsto h-(\operatorname{tr}h)I$, invertible in dimension three. Their estimates extend from interior test functions to whole-space integer Sobolev inputs supported in the closed annulus, by smooth inward displacement near the boundary followed by mollification. The moment identities persist by continuity, or one can subtract fixed interior tests dual to the ten moments in the approximation. Write $Rz$ for $\chi Gz$ plus this correction. Then
$$
                P_0 Rz=z,\qquad \|Rz\|_{\mathcal B}\le C_s\|z\|_{\mathcal Y},
           \qquad \operatorname{supp}Rz\subset\{|y|\ge1\}.
$$
For the moment-free inverse, here and below one may use the operators defined on all annular sources in that lemma, with the right-inverse identity used only when the moments vanish.

Write $f_0$ for the exterior error of $\beta$ extended by zero into the ball. Solve
$$
  z=-f_0-\big(\Phi(\beta+Rz)-\Phi(\beta)-P_0 Rz\big).
$$
On a small $\mathcal Y$ ball the bracket is Lipschitz with constant at most $C_s(\|\beta-(I,0)\|_{\mathcal B}+\sup\|z\|_{\mathcal Y})$. To see the full weight four, every nonlinear summand contains two or more factors from the changes of data, with two derivatives in total if second form factors count as one derivative. Coefficient inversions near $I$ are bounded smooth operations. On rescaled annuli use the $H^s$ algebra inequality on a fixed enlargement. The bracket vanishes on the unit ball. Taking $L$ large before shrinking the tolerance gives a contraction, with solution norm at most $2\|f_0\|_{\mathcal Y}$. The resulting datum is vacuum in the exterior.

We justify smoothness at **one** smallness threshold, even with uncontrolled higher norms of $a$. Start the iteration at zero. Each iterate is smooth, and every fixed ordinary derivative of it belongs to $\mathcal Y$, by the estimates of the same operators at higher orders. On differentiating the iteration with a multi-index $\alpha$ of length $j>0$, the unique term with all $j$ derivatives hitting the unknown (apart from commutators) is
$$
             -(D\Phi_{\beta+Rz}-P_0)R\partial^\alpha z .
$$
This has the same small operator norm as in the contraction. All other terms are uniformly bounded in $\mathcal Y$ if $\partial^\nu z$ is uniformly bounded there for $|\nu|<j$. In detail, global Newton potentials commute with ordinary derivatives by integration by parts and decay. A first commutator $[\partial_i,R]$ has support in the fixed closed annulus, with the same two or one derivative gains there, by (S4), (T4) of Mao–Oh–Tao and the smooth cutoff commutators. In the error supplied to those operators one can use $(1-\chi)z-[P_0,\chi]Gz$, where the commutator is of lower differential order. Higher commutators $[\partial^\alpha,R]z$ are sums of derivatives of a first commutator on lower derivatives of $z$. Their fixed-annulus estimates cost at most $j-1$ further ordinary derivatives of $z$ at the base order, and the local higher Newton estimates follow by commuting the derivatives first. For the differentiated products all factors except the leading term use these lower derivatives or the fixed smooth input. Ordinary derivatives of the background still satisfy its base weights. The same annular product proof therefore applies. Induction on $j$ and the geometric series give uniform bounds for every fixed ordinary derivative of the iterates in $\mathcal Y$ (without demanding extra decay from these derivatives). Local weak compactness and the base norm convergence give smoothness of $z$ and $Rz$ across the unit sphere, with zero extension there.

To recover the full symbol weights at infinity, outside radius 2 the correction is exactly $Gz$. The equations $\Phi(\beta+Gz)-\Phi(\beta)=0$ there form an elliptic system for $(u,W)$ with principal part a small perturbation of $(-2\Delta,\Delta I)$. The scalar row has no second derivatives of $W$, and the momentum row has no second derivatives of $u$. On a fixed rescaled annulus use $(u(R\cdot),W(R\cdot))$ and $(g(R\cdot),R k(R\cdot))$ for the background, rescaling the constraints by $R^2$. The base norm of the potentials is $O(R^{-1})$ in $H^{s+2}$ on an enlargement. All background errors from flat are $O_j(R^{-1})$ in each fixed order there. Uniform interior elliptic bootstrapping gives the same $O_j(R^{-1})$ for the potentials at every order on a slightly smaller annulus. Indeed differentiate the system, leave the principal coefficient on the highest derivatives, and use the preceding-order Sobolev algebra bounds on the differentiated coefficients and lower terms, all of which contain a potential or its derivatives. Interior $H^2$ estimates for the differentiated equation with bounded Lipschitz principal coefficients gain one order at a time, with finitely many nested annuli for any requested order. Thus the second form correction has weight two at all orders as required.

Finally discard the artificial ball and restore $a$ there. The correction is smooth and flat at its inner boundary. For the datum $d'$ in the original variables the exterior contribution of the correction to $p_{m_0}$ is at most $C_{s,m_0}L\|Rz\|_{\mathcal B}$ by scaled Sobolev embedding, since metric derivatives scale by $L^{-j}$ and second form derivatives by $L^{-1-j}$. The uncorrected interpolation contributes at most $C_{L,m_0}\|a-d\|_{C^{s+2}(\overline B_{2L})}$. Both bounds tend to zero with $L$ now fixed. Hence $F$ holds for $d'$ and therefore for $a$ itself by locality. The construction is free to change the asymptotic charges. That freedom will not be used in the reverse transfer.

### Keeping a fixed exterior

On a connected open region the KID equations are of finite type. A KID $(N,Y)$ is determined by $(N,dN,Y,\operatorname{skew}DY)$ at one point. Indeed the symmetric gradient of $Y$ is given by $Nk$ up to convention, $D^2N$ is a linear expression in $N,Y,DY$ with coefficients from spatial Ricci, $k,Dk$, and the second derivatives of $Y$ follow by differentiating the symmetric-gradient equation and commuting. Thus the indicated finite vector satisfies linear transport equations with smooth coefficients. This proves uniqueness from its values and openness of absence on the fixed annulus. For the latter, normalize any putative persisting nonzero jets at one point to length one, pass to a subsequence, and use continuous dependence along paths and local radial segments to obtain a nonzero solution at the limit, with all path agreements inherited. Also absence on $A$ holds already on some connected closed subannulus with open interior compactly contained there. Otherwise the same normalized-jet argument on an exhaustion would give a solution on $A$.

Fix $a\in\mathcal X$. Every $d\in\mathcal D$ sufficiently close to $a$ on $\overline B_2$ in a sufficiently high finite smooth norm can be replaced by a datum in $\mathcal X$ agreeing with $d$ on $B_1$ and as close as desired to $a$ in any prescribed finite smooth norm. Choose a KID-free subannulus $A'$ as above and switch from $d$ to $a$ in its interior with a fixed smooth cutoff. Write $\widetilde d$ for this interpolation. Its constraint error $f$ has support in a fixed interior compact set.

Use [Chruściel–Delay, gr-qc/0301073, Theorem 5.9, Proposition 5.10 and Corollary 5.11](https://arxiv.org/abs/gr-qc/0301073). Distinguish carefully the two backgrounds in Theorem 5.9. The reference pair $(K_0,g_0)$ is $a$ on $A'$, whose adjoint kernel is zero. Equation (5.11) thus has identity projection. The varying pair $(K,g)$ is $\widetilde d$, equal to $d$ near the inner boundary, and the requested change of sources is $-f$. Theorem 5.9 measures the difference between the varying and reference pair in $x^{-2}W^{k+3,\infty}_{x^2}\times W^{k+4,\infty}_{x^2}$, **without** a growing exponential, where $x$ is a smooth boundary defining function. In particular a small unweighted $C^{k+4}$ difference suffices, even when the boundary values differ. The reference conditions (5.10) hold by smoothness and positivity up to the boundary. The positive exponential weight is used for the error and for the solution of the correction problem, which must vanish at both boundaries. All required weighted source norms are small by fixed compact support in the interior.

For precision, prescribe any output order $m_1$ and take the integer $k\ge m_1+5$. With an exponential parameter fixed in the theorem the local inverse bound at zero gives, uniformly for the above nearby backgrounds,
$$
 \|\delta K\|_{x^2 H^{k+2}_{x^2,\exp(s/x)}}
       +\|\delta g\|_{x^4 H^{k+2}_{x^2,\exp(s/x)}}
       \le C_{k,A',a}\|d-a\|_{C^{k+5}(\overline B_2)} .
$$
Indeed the inverse in the proof of (5.11) is uniformly bounded by continuity near the reference and the nonlinear term is absorbed in a fixed small ball. The source uses at most one extra order in the momentum row and two derivatives of the data as well as fixed cutoff derivatives on a fixed compact region. On balls of radius comparable to $x^2$ the exponential varies by bounded factors. Scaled Sobolev embedding costs at most a fixed power of $1/x$ per ordinary derivative and for volume, absorbed by the exponential. Thus the same right side with a new constant controls the unweighted $C^{m_1}$ norm of the correction extended by zero. Proposition 5.10 and Corollary 5.11 give smoothness with flat extension for smooth background and source at this one finite threshold (decrease it also for the low-order hypotheses of Proposition 5.10). The original interpolation is small in $C^{m_1}$ as well. This proves the replacement with comparison order $m_2=k+5$, including membership in (1) by openness. For related applications see [Chruściel–Isenberg–Pollack, §4](https://arxiv.org/abs/gr-qc/0403066) and [Beig–Chruściel–Schoen on KID absence](https://arxiv.org/abs/gr-qc/0403042).

## 5. Realizing any compact ball in $\mathcal X$

For every $d\in\mathcal D$ and finite closed coordinate ball $F$ there is an $a\in\mathcal X$ whose restriction to a ball compactly contained in $B_1$ is a diffeomorphic copy of the data on a neighborhood of $F$. The diffeomorphism is chosen once for the datum and may then be kept fixed for comparing nearby restrictions. This realization is exact, with no rescaling of the physical interior geometry.

Use the assembly of UniversalShielding.md §1 with four poles on the unit three-sphere whose four Euclidean position vectors in $\mathbb R^4$ are linearly independent. The inner pieces are a two-ended Schwarzschild bridge of the specified mass truncated far down its left end, the given one-ended $d$ truncated beyond $F$, and two flat filler balls. We recall why the assembly applies. Let $h_\lambda$ be standard Berger metrics with Hopf direction stretched by $\lambda\uparrow2$ and $q=8-2\lambda^2>0$ their constant scalar curvature. Solve
$$
 (-8\Delta_h+q)G=32\pi\sum_{i=0}^3\delta_{o_i},\qquad
 A_0=\frac{128\pi}{q\,\mathrm{Vol}(h)},\quad h=h_\lambda .
$$
The positive $G$ equals $A_0+1/|x|+O(1)$ in normal coordinates at each pole, and $G/A_0\to1$ smoothly on compact sets away from the poles. Subtract the constant and cutoff fundamental solutions. The remaining source is uniformly bounded in $L^2$ by the $O(1/|x|)$ fundamental-solution error, the mean of the remainder is bounded, and on mean-zero functions the spectrum has a uniform gap. Elliptic estimates prove the claims.

In separate charts $x=c y/A_0$ the scalar-flat metric $(c A_0)^{-2}G^4h$ tends smoothly on fixed annuli to $(1+1/(c|y|))^4 I$, by the expansion and the rescaled elliptic equation. Take $c$ large. Use the four marked asymptotically flat ends as **inner** data at radii $L,2L$, after scaling to unit annuli by $L$. At the Schwarzschild end this means the left end in its own asymptotic coordinates. The scaled inner data tend to flat as $L\to\infty$. Use the Berger side as **outer** data at radii 32 to 64 in $y$. The limiting energy jump in the normalization of [Mao–Oh–Tao, Theorem 1.7 and Remark 1.9](https://arxiv.org/abs/2308.13031) is $16\pi/c+O(c^{-2})$ from the radial derivative of the conformal factor to the fourth power. The other nine limiting jumps vanish by parity and time symmetry. The square of the Sobolev error is $O(c^{-2})$. Thus (1.15)–(1.19) there hold strictly, for example with $s=4,\Gamma=2$, by taking $c$ sufficiently large first, $L$ large next, and $\lambda$ close enough to two last. These choices work simultaneously for all poles. Smooth persistence gives exact vacuum gluing on disjoint regions, and multiplying the assembled metric by $L^2$ and second form by $L$ restores the physical scale of all four marked pieces.

The topology is $\mathbb R^3$ by filling three punctures by balls and the fourth by the retained bridge and exterior. Identify the fixed portion $|x|\ge2$ with the prescribed exterior starting at the fixed left sphere. Take a larger ball than $F$ in the retained datum and identify it with a ball compactly inside $B_1$, so the region between this inner ball and the left sphere contains the unmodified central Berger region away from the poles. In making the identification choose $B_1$ itself to be a slightly larger retained ball of the marked datum. The intervening region is a smooth sphere collar after the two filler balls are attached. The coordinate identifications extend across it, by isotopy of the small pole balls to round balls and of orientation-preserving two-sphere identifications to one another. In particular the annulus $A$ has a nonempty open patch of exact Berger conformal data. The next step verifies the required KID condition there.

### The annulus has no KID

On a time-symmetric scalar-flat patch the KID equations decouple as the Killing equation and the static equation
$$
 D^2 N=N\,\mathrm{Ric}.
$$
On a compact patch away from the poles rescale the central metric by a constant to $(G/A_0)^4 h_\lambda$, tending smoothly to $h_2$. Constant scaling changes neither equation. Let $C_{ijk}=D_i\mathrm{Ric}_{jk}-D_j\mathrm{Ric}_{ik}$ at constant scalar curvature. For a static potential, commuting the Hessian shows $NC_{ijk}=0$ for three distinct indices in any Ricci eigenframe. The first derivatives of $N$ paired with off-diagonal Ricci vanish there, and $R_{ijk}{}^l=0$ for three distinct indices by the three-dimensional curvature formula.

For $h_\lambda$ horizontal Ricci is $4-2\lambda^2$ and vertical Ricci is $2\lambda^2$. In an oriented invariant frame with $[E_1,E_2]=2\lambda E_3$ and $E_3$ vertical, one has
$$
 C_{123}=\big((4-2\lambda^2)-2\lambda^2\big)\,2\lambda .
$$
Indeed the covariant derivative of an off-diagonal entry in the horizontal-vertical block is the difference of eigenvalues times the corresponding connection coefficient. The alternating difference gives the bracket. At $\lambda=2$ this is nonzero and remains so up to sign for every choice of the two orthonormal horizontal axes. The simple third eigendirection persists. By compactness of frames the three-distinct component in an ordered eigenframe stays bounded away from zero on a smaller patch for the rescaled metric. Hence any static potential vanishes on that patch.

A Killing vector of $G^4 h_\lambda$ is conformal Killing for $h_\lambda$. The latter has constant nonzero Cotton norm by homogeneity and the computation above, so the vector is Killing for $h_\lambda$ itself. Indeed the covariant three-index Cotton tensor in dimension three is conformally invariant, whereas its norm has conformal weight minus three. A local conformal map preserving this constant norm must have conformal factor one. Thus the vector also annihilates $G$. Preservation of the simple vertical Ricci line implies preservation of the round metric, obtained by undoing the constant stretch on that line. The local round Killing field therefore agrees with a constant infinitesimal rotation in $\mathbb R^4$ restricted to $S^3$, by matching the value and skew derivative at a point and uniqueness. Both $h_\lambda$ and $G$ are real analytic off the poles (analytic elliptic regularity in the second case). Thus the infinitesimal rotation annihilates $G$ throughout their connected complement. It must vanish at each pole. Otherwise the derivative of the leading $1/r$ term in a suitable direction is of order $r^{-2}$ with nonzero leading coefficient. This follows rigorously by rescaling the singular function on shrinking annuli, where $r_0 G(r_0\cdot)$ tends in $C^1$ to $1/|\cdot|$ for the fixed metric by the same elliptic argument. Four independent pole vectors force the rotation to be zero.

Thus both parts of the KID vanish on a common open patch. Finite-type uniqueness in §4 precludes any nonzero KID on $A$, even though part of it may be exactly stationary. This proves the realization and nonemptiness in (1).

## 6. The same complete infinity for all test data

Use geometric uniqueness on the retained open initial bridge portion. The full right domain of outer communications above the time-symmetric slice belongs to its development, as does a neighborhood of the bifurcation sphere, by the causal structure of Kruskal in the former case and ordinary local existence in the latter. Past containment down to the initial surface is preserved in the full one-ended development by the same open-data property as in §3. Small round spheres in the black hole block close to the bifurcation sphere, at constant Kruskal time and spatial coordinate zero, have both future expansions negative since $r$ decreases along both future normals. They are included independently of the cap.

For the actual affine test take $B_0$ the bounded side of a right round sphere of areal radius $r_b>2\mu$ and $B$ the analogous domain at $R\gg r_b$. In Schwarzschild time $t_S$, with
$$
 r_*(r)=r+2\mu\log(r/(2\mu)-1),
$$
their outgoing reference and inward dependence sheets are $t_S-r_*=-r_*(r_b)$ and $t_S+r_*=r_*(R)$ in the right exterior. Causal comparison there is exact by the radial speed bound, and the crossing radius $r_c$ satisfies $2r_*(r_c)=r_*(R)+r_*(r_b)$. No path from elsewhere in the cap can create an earlier cut there since the past in this region down to the slice is contained in the right exterior. Every future boundary generator comes from the corresponding initial rim by the initial-shadow and first-variation argument. The outgoing normals stay on the boundary and are future complete. The incoming ones all continue on the actual boundary at least to any fixed $r_f>2\mu$ below $r_c$. With initial tangent $T-N$ at $R$, their affine derivative of $r$ is the constant $-\sqrt{1-2\mu/R}$ by conservation of Killing energy. The post-crossing length to $r_f$ is $(r_c-r_f)/\sqrt{1-2\mu/R}\to\infty$. This proves A26 with the prescribed normalization.

## 7. Proof of the category equivalence

Suppose first that the residual assertion fails in $\mathcal D$. By §§2–3 there is a nonempty weighted open patch of failures of $C_U\cup T_V$ for one pair. Pick a member $d$. These failures depend only on the restriction to $V$. By the first part of §4 **all** data sufficiently close to $d$ on some fixed larger ball have the same failure. Place an even larger ball of $d$ into $B_1$ by §5. For clarity the identification on the retained inner ball can be chosen to be just a coordinate dilation onto $B_1$, without rescaling the tensors except by pullback. That coordinate dilation extends to a diffeomorphism of all $\mathbb R^3$ equal to the identity near infinity, by choosing an increasing radial reparametrization over a sufficiently wide intervening annulus. Ball centers may be taken at the origin. Undo this fixed diffeomorphism on nearby members of $\mathcal X$ solely to test the compact closeness. Thus on an entire relative neighborhood in $\mathcal X$ the transported smaller pair fails, so $L_1$ is not residual there. This argument does not claim that the constructed centers approach $d$ in $p_m$.

Conversely suppose the residual assertion fails in $\mathcal X$. Find an open relative patch of failures of one pair inside $B_1$. Fix a member $a$. The second part of §4 replaces every sufficiently close datum of $\mathcal D$ by one in that patch preserving the entire inner ball. The original datum has the same two failures by locality. This gives a weighted open set of failures in $\mathcal D$.

For a single counterexample in $\mathcal D$ use §5 to move one failed pair into $B_1$ and apply locality without the small-perturbation step. In the other direction simply forget the fixed exterior. This completes the proof. The equivalence does not prove density of the regular-or-trapping alternatives (2), and no implication from A34 to the full cut-sensitive affine test for arbitrary data was used.
