# Positive Wilson couplings on a thin sheet obstruct both replica bounds

30 December 2026 · w-4e1a · Finite-volume theorem with exact geometry checks

## 1. Statements

Take normalized Haar links of pure SU(2) on the periodic cubical lattice, with the usual fundamental plaquette weight
\[
 w_j(g)=\exp[-j\ell(g)],\qquad
 s(g)=\tfrac12\operatorname{ReTr}(g),\qquad \ell(g)=1-s(g).
\]
The spatial side is $L$ in each of $x,y,z$. Write $Z(m)$ for the integral at time length $m$. Write $Z_0(m)$ for the average of the eight integrals with independent electric center twists. For a twist $g\in\{0,1\}^3$, replace $s(U_p)$ by $(-1)^{g_i}s(U_p)$ on the $it$-plaquettes with lower corner $x_i=L-1$, $t=m-1$. Keep the constant in the action unchanged. Equivalently, average the eight center insertions in the transfer trace. There is no boundary condition on any other link.

**Theorem 3.** Put $\varepsilon=2^{-24}$ and $u=\exp(-b/2^{37})$. For every $b\ge 2^{80}$ and $L=16k$, $k=2^j$, $j\ge6$, there is a number $h\in[1/64,2]$ and a common assignment
\[
 J_p\in\{\varepsilon,1,h,b\}
\]
of period 32 in $z,t$, equal to $b$ unless the plaquette base has **both** $x,y\in\{0,\ldots,15\}$, for which
\[
 \frac{Z(L/2)^2}{Z(L)}\ \ge\ 2-48u,\qquad
 \frac{Z_0(2L)^2}{Z_0(4L)}\ \ge\ 2-48u . \tag{10}
\]
In particular both half-logarithms exceed $0.34$. The same pattern and $h$ are used at all four lengths. The pattern apart from the values of $b,h$ is fixed once and for all. The number of changed plaquettes is $O(L^2)$, their fraction $O(L^{-2})$. The minimum coupling is an absolute positive constant, including as $L,b\to\infty$.

**Theorem 4.** Fix $b\ge2^{80}$. There is a **single** $h_\infty\in[1/64,2]$ such that the resulting assignment on $\mathbb Z^4$ admits two Gibbs measures with separated expectations of a gauge-invariant local plaquette trace. For every $n\ge1$, the normalized site-Hamming influence in [Theorem 1](proof.md), even with the strength supremum restricted to translates of this one pattern, is at least one. For each translate at most $6\cdot16^2(n+2)^2$ incident plaquettes differ from $b$.

**Theorem 5.** Regard the cap strength $h$ as a single complex variable. For either the ordinary or the center-projected trace at time $4L$, there exists a real $h_*\in[1/64,2]$ such that the trace has a simple zero at
\[
 h_*+\frac{i\pi/2+e}{M},\qquad M=4k^2,\qquad
 |e|<2^{-14},\qquad |e|=O((\log b)/b).
 \tag{11}
\]
The corresponding trace at time $2L$ does not vanish there. Thus the doubled-time ratio has an uncancelled pole. The projected choice can be the $h$ of (10). The ordinary choice may differ. The scale $\pi/(2M)$ is sharp as $b$ increases, by the elementary zero-free bound below.

**Scope.** This rules out extending a seed estimate to all uniformly positive sparse plaquette interpolations, even in a fixed-width neighborhood of a coordinate two-torus and with good reflection planes in the long directions. It also excludes a uniform contracting block criterion with those interpolations. It does not refute the unmodified, isotropic periodic seed, an estimate restricted to actual flat sewing cuts, or a homogeneous block test. The zeros here are in $h$, not in the common bulk coupling $b$. There is no assumption of continuous scaling, prior phase coexistence or a positive spectral gap.

## 2. A cell, a sheet and a local preference

We use the 38 plaquettes of [§2 of the first proof](proof.md), including its conventions for the based loops $A_t,B_t$, path $P_t$, central link signs and chord distance $d$ on $S^3$. The two annuli at $t=0,1$ have 12 and 16 faces. Their boundary orientations give opposite identifications of the transported loops, and the ten sweep faces identify the two base paths. In particular the sign $\sigma$ of $s(A_0)$ has
\[
 d(A_0,\sigma),\ d(B_1,\sigma)\le3\delta ,
\]
where $\delta$ is the sum of the 38 distances $d(U_p,1)$. For the second inequality, use $d(A_0,A_0^{-1})\le 2\delta$, hence $d(A_0,\sigma)\le\sqrt{2}\delta$, then transport to $B_1$ along the first annulus and the $B$ sweep at additional cost at most $\delta$. The same bound with the enlarged $\delta$ holds for rings reached by a chain of straight sweeps. A zero trace can be assigned either sign and has probability zero.

At time length $4L$ the $zt$-torus is tiled by $k\times 4k$ squares of side 16. Coordinates in a first tile are relative to $(8,8,8,8)$. Extend the entire tile by successive reflections in the site planes $z,t\in16\mathbb Z$, in absolute coordinates. The two reflections commute and two successive parallel reflections translate by 32.

* **Core.** Append the tube from $A_{-4}$ to $A_0$ to the 38 faces, making 54. The central link signs of the first proof, restricted to these links, preserve every core face and negate $A_0,B_1,A_{-4},A_1$.
* **Main set.** From $A_{-4}$ sweep its unit $xy$-ring straight in $z$ to both $-8$ and $8$, and in $t$ to $-8$. From $A_1$ sweep in $t$ to $8$. This makes $54+4(8+8+4+7)=162$ faces, all of strength $b$. Only their four terminal rings meet the walls. Across a wall the two halves join into a straight annulus. They share the rim links and no faces.
* **Auxiliary piece.** In a second copy of the 38 faces remove the $xy$-face $C$ at $(1,0,0,0)$. Map the remaining 37 faces by
\[
 (x,y,z,t)\longmapsto(2+y,x-1,1+z,2+t)
\]
in tile coordinates. Give them strength $b$. The missing perimeter is now $B_2$. Connect $B_1$ to $B_2$ by a straight four-face tube. Its $xt$-face based at $(2,0,1,1)$ has strength 1 and the other three strength $b$.
* **Cap.** Add the $xy$-face filling $A_0$ with strength $h$.

These 204 faces are the selected faces. Set every other face sharing **a link** with a selected face to strength $\varepsilon$, leaving all others at $b$. Call the $\varepsilon$-faces neighbors. There are at most $24\cdot204M<8192M$ of them because every link lies in six plaquettes. Link orientation under reflection is handled by inversion, and the real trace is invariant under reversing an oriented face. In particular the prescription for neighbors respects all these site reflections.

Here are details on disjointness. In each tile the original head is at $t=0,1$ and $-1\le z\le1$. The $z$ tubes are at $t=-4$. The $t$ tubes have $z=0$, $0\le x,y\le1$. The auxiliary piece has $2\le x\le3$, $-1\le y\le2$, $0\le z\le2$, $t=2,3$. Its connector has no intermediate ring. The main part and the auxiliary piece are vertex-disjoint, and the connector meets each exactly along its end ring. Except for the prescribed end rings, the annuli between cores have disjoint links from each other and from all other selected pieces. Only terminal rings reach a wall and none reaches two walls. Even adding a neighboring face leaves absolute $x,y$ bases in $[0,15]$. These facts require no continuum placement or subdivision.

For a tile $v$, let $E_v$ be its **main** sum of 162 defects, and let $\sigma_v$ be the sign from its core. A good tile has $E_v\le\tau=2^{-32}$. A core-good tile satisfies this condition on just its 54 core faces. Since $\delta^2\le2\cdot162 E_v$ for the main faces, on a good tile all four terminal holonomies and $A_0,B_1$ are within $54\sqrt\tau<\eta=1/256$ of its sign. Adjacent good tiles have the same sign. Core-good suffices for the conclusion about $A_0,B_1$.

### A quantitative preference for negative sign

For the moment set just the neighbors to zero. This separates all unselected variables. Integrating the auxiliary piece and its connector, up to a positive constant independent of the core, gives at $a=B_1$ the factor
\[
 W_b(a)=\mathbb E_{\nu_b}\int
    (\widetilde w_b^{*3}*w_1)(a v U_C^{-1}v^{-1})\,dv,\qquad
 \widetilde w_b=w_b/\!\int w_b .
 \tag{12}
\]
Here $\nu_b$ is free product Haar weighted by the 37 remaining faces, normalized to probability. This follows from the cylinder formula in [§1 of the first proof](proof.md), which works equally for distinct central factors by the same successive convolutions. The swap of $x,y$ makes no difference because inversion preserves the conjugacy class in SU(2). As $w_1$ is the final factor, $e^{-2}\le W_b\le1$, and $\log W_b$ is 1-Lipschitz for $d$. Indeed each translate of $w_1$ obeys the same multiplicative bound in both directions, which survives averaging.

We prove
\[
 \log W_b(-1)-\log W_b(1)>1/8 . \tag{13}
\]
First, under $\nu_b$ the 37 plaquette words are independent with density $\widetilde w_b$, and the loop $g=A_0$ in the original auxiliary coordinates is independent Haar. A direct elimination proves this. Cut the first annulus along $P_0$. In the resulting disk choose a face adjacency tree across **interior** edges rooted at the missing $C$. Peel the other 11 faces in parent-first order, each along its edge to its removed parent. Such edges are free at removal and are off the two rims and the cut. Next peel the two $P$ sweep faces along the lower path, the four $B$ sweep faces along $B_0$, the 16 faces of the second annulus starting at an exposed $B_1$ edge and continuing along a dual spanning tree, and the four $A$ sweep faces along $A_1$. No edge of $A_0$ is used. An edge occurring once in just the current face may be replaced by that face word by translations and inversion of Haar. Repeated substitution gives the stated independent variables. In particular this is an assertion about a free surface with one aperture, without a product constraint on its face words.

If each of those 37 distances is at most $r$, then $U_C$ is within $39r$ of a conjugate of $g^2$ or $g^{-2}$. To see this, the boundary of the first cut disk agrees up to conjugation and orientation with $g\,p_0 b_0^{-1}p_0^{-1}$. In its product of conjugated face words keep the term from $C$ and remove the other 11 at cost $11r$. The other annulus and the three sweeps compare $p_0 b_0^{-1}p_0^{-1}$ with $g$ at cost at most $(16+4+4+2\cdot2)r$. Thus the total cost is at most $39r$. This argument uses bi-invariance, not commutation. The finite checker independently peels in lexicographic order, gauges the remaining tree to identity and obtains exponent $-2$ with the looser substitution cost $45r$. Both estimates suffice.

Take $r=2^{-14}$. A $\widetilde w_b$ variable lies outside the chord ball of radius $r$ with probability at most $2^{49}\exp(-3br^2/8)<2^{-50}$, by restricting the denominator to the geodesic cap of radius $r/2$, of Haar mass at least $(r/2)^3/16$. Apply this to the 37 faces and the three normalized connector steps. As $w_1$ itself is 1-Lipschitz, $W_b(\pm1)$ differs from
\[
 \mathbb E\exp(-1\pm X),\qquad X=s(g^2)=2s(g)^2-1 ,
\]
by at most $48r+40\cdot2^{-50}<1/128$. Isotropy of $S^3$ gives $\mathbb E X=-1/2$. Also $\mathbb E\sinh X\le-1/2+\sinh(1)-1<-1/4$ by the power series. Hence the minus expectation exceeds the plus expectation by more than $1/(2e)>1/6$. After both errors the difference still exceeds $1/8$. On $(0,1]$ taking logarithms only increases a positive difference. This proves (13).


## 3. Order at every real cap strength in the interval

All probabilities in this section use the ordinary periodic trace at time $4L$, with **positive** neighbors. They are uniform for $1/64\le h\le2$.

### Reflection estimate

For $E_v>a$ on all $M$ tiles the numerator is at most $e^{-baM}$ times the partition function of the unselected $b$ faces. Indeed discard the nonnegative costs of the neighbors and all selected terms other than the main set. In the denominator keep that same spectator integral and restrict all selected links, at most $816M$ of them, to geodesic radius $b^{-1/2}$ about identity. The log Haar cost per tile is at most $816(4+\frac32\log b)$. Four such links give defect at most $8/b$. All 204 selected terms therefore cost at most $8\cdot204$ per tile, and the neighbors cost at most $2\varepsilon\cdot8192=2^{-10}$. These losses sum to less than $2048\log b$ per tile. We get
\[
 \Pr(E_v>a\ \text{for every }v)\le
 \exp\{M(2048\log b-ba)\}.
\]

For any subset $S$ of tiles this implies
\[
 \Pr(E_v>a\ \text{for all }v\in S)
 \le\min(1,\exp(2048\log b-ba))^{|S|}. \tag{14}
\]
Here is the reflection argument. Bisect the torus along two opposite tile walls normal to $z$ or $t$. Conditional on the tangential links in these site planes the two open halves are independent reflections. No plaquette crosses a plane without ending on it. Normal links belong to their respective halves, with inversion under reflection. A face contained in a plane contributes only to the plane measure. A tile event uses only its half and the plane links. Cauchy–Schwarz therefore bounds its joint probability for $S$ by the geometric mean of the probabilities for the two sets obtained by retaining one half and reflecting it into the other. The sum of the two new cardinalities is $2|S|$.

Divide by the right hand side of (14) and maximize the ratio over all subsets. If the maximum exceeds one, each of the two reflections of a maximizing set is maximizing. Starting with an occupied tile, one may double a contained rectangular patch repeatedly by reflecting at a wall along its side, retaining the half containing it. This is possible until a direction fills because each length is a power of two. Do this in both directions. The full set would then violate the all-tiles estimate, a contradiction. This proves (14) with no independence assumption between neighboring tiles.

In particular, $2048\log b\le b/2^{33}$ for $b\ge2^{80}$, so any $j$ prescribed bad tiles cost probability at most $q^j$, $q=\exp(-b/2^{33})=u^{16}$. Also $\mathbb E E_v\le(2048\log b+1)/b$ by integrating the tail.

### Contours

For any two tiles,
\[
 \Pr(\sigma_v\ne\sigma_w)<u,\qquad u<2^{-100}. \tag{15}
\]
To verify this, ignore wrap edges and use the **open** $k\times4k$ grid. Join disagreement edges on a common square. By the square parity argument of [§4 of the first proof](proof.md) each component is itself a cut. If it contains $m$ edges, at least $m/4$ of its at most $2m$ endpoints must be bad, since two good neighbors agree. By (14) this costs at most $4^m q^{m/4}$. The bound $648m^4\,324^{m-1}$ on the number of such components separating a fixed pair still holds. In the case that the component box has a full projection, $k\le m+1$ and there are at most $8(m+1)^2$ possible initial edges. Otherwise the exterior of the component box is connected and the box contains one of the prescribed vertices, giving the previous root count. The traversal bound is unchanged. Summing gives at most
\[
 \frac{648\cdot4u^4}{1-16\cdot324\cdot4u^4}<u .
\]
This avoids any inference that single winding contours on a torus are cuts.

### Selecting either sign

At $h=1/64$ call positive the wrong sign. At $h=2$ call negative the wrong sign. Then every tile $v$ has
\[
 \Pr(\sigma_v\text{ wrong})\le e^{-M/64}+1024u. \tag{16}
\]

First consider the measure with neighbors zero. Integrate each full inter-core annulus and each auxiliary piece as above. The remaining core density, relative to core Haar, has core Wilson factors, annular factors and the local factors
\[
  w_h(A_0)\,W_b(B_1).
\]
Apply the central link signs simultaneously to all **cores**. Each annular factor is invariant because both endpoints negate. For a core-good tile of wrong sign, the logarithm of the old to new local factor ratio is at most
\[
 \begin{cases}
 1/32-1/8+2\eta & (h=1/64),\\
 -4(1-\eta^2/2)+2 & (h=2).
 \end{cases}
\]
Both bounds are less than $-1/16$, by (13) and the Lipschitz bound. On every other tile the log ratio is at most 6. Thus the event of at least $511M/512$ core-good wrong tiles has probability at most $\exp(-M/32)$ by change of variables. This event only uses the retained variables. Restoring all neighbors changes its probability by at most a **factor** $e^{M/1024}$, giving an upper bound $e^{-M/64}$. This extensive comparison is used only on an exponentially rare event.

For a fixed tile $v$ the expected fraction of tiles that are bad or disagree with $v$ is at most $q+u\le2u$ by (14)–(15). With probability at least $1-1024u$ this fraction is at most $1/512$. If $\sigma_v$ is wrong on this event, at least $511M/512$ tiles are core-good and wrong. This proves (16).

## 4. Center projection and the two replica lengths

Let $f$ be the sign of the normalized $xy$-plaquette trace at $(x,y,z)=(8,8,8)$ in a spatial slice. At $t=0$ and $t=2L$ it is the sign on a terminal ring. Its two occurrences $f_0,f_{2L}$ disagree with probability at most $2q+u\le3u$. At either endpoint value of $h$ the probability that $f_0$ is wrong is at most $e^{-M/64}+1025u$.

To specify all normalization factors, work in $L^2$ of spatial link Haar. Integrate a slab with both time slices held fixed, including half the spatial action at each end. Time links are integrated, so the usual gauge averaging is included. Joining slabs is operator multiplication. The $L/2$ slab from time zero has a strictly positive continuous kernel $R$. It is positive semidefinite and trace class, since site reflection about its midpoint factors it as the product of a Hilbert–Schmidt operator and its adjoint. All the required midpoints are reflection planes and $32\mid L/2$. Slabs of length $L/2$ repeat exactly. In particular $T=R^4$ is the $2L$ slab.

Let $C_g$ multiply by the center on each chosen coordinate seam of spatial links and $P=\frac18\sum_g C_g$. This is an orthogonal projection commuting with $R$ and multiplication by $f$. Acting on both ends of a slab extends to the same transformation throughout the slab and preserves the action. Acting on one end when taking the trace puts exactly the specified signs on the last temporal plaquettes. Hence $Z(jL/2)=\operatorname{Tr}R^j$ and $Z_0(jL/2)=\operatorname{Tr}PR^j$. Trace identities follow directly by gluing the two half-slabs, including for $j=1$.

Write $A=PT$. In kernel notation
\[
 A(X,Y)=\tfrac18\sum_g T(X,C_gY),\qquad
 \tfrac18\|T\|_{HS}^2\le\|A\|_{HS}^2\le\|T\|_{HS}^2 . \tag{17}
\]
The lower bound keeps just the eight diagonal terms, using pointwise nonnegativity. The upper bound follows by Jensen. For invariant slice observables at the two cuts the projected probability law is represented by density $A(X,Y)^2/\|A\|_{HS}^2$ against product Haar. Indeed a second projection can be inserted because $P^2=P$ and the tests commute with $P$. For invariant events Jensen and (17) give a probability at most eight times the ordinary probability. In particular the projected probability of disagreement is at most $24u$. The probability of a wrong sign at the endpoints of the $h$ interval is at most $8(e^{-M/64}+1025u)<1/2$.

The projected expectation of $f_0$ is continuous in $h$ by finite-volume integration. Choose $h$ with this expectation zero. The two-cut law is symmetric, so both means vanish. Multiplication by the two sign indicators gives orthogonal projections $F_\pm$. Put $c=\mathbb E_0 f_0 f_{2L}\ge1-48u$. Then
\[
 \operatorname{Tr}\big[(F_\pm A F_\pm)^2\big]
   =\frac{1+c}{4}\operatorname{Tr}(A^2).
\]
On the left the square is **inside** the trace. Each compression is positive, so its trace dominates the square root of the trace of its square. Adding the two bounds gives
\[
  \frac{(\operatorname{Tr}A)^2}{\operatorname{Tr}(A^2)}
  \ \ge\ 1+c\ \ge\ 2-48u .
\]
This is the second inequality in (10).

For the first inequality use the **same** $h$. A top eigenvector of $R$ can be taken nonnegative, by replacing a maximizing vector by its absolute value in the Rayleigh quotient. Averaging that nonzero nonnegative vector over the center group gives a nonzero invariant top eigenvector. Normalize the nonnegative eigenvalues of $R$ to probabilities $p_i$ in a joint eigenbasis with $P$, with $p_0$ a retained largest atom. Let $s_2=\sum_i p_i^2$. If $s_2\le1/2$ the conclusion already holds. Otherwise $p_0\ge s_2>1/2$. Delete the non-invariant atoms, renormalizing. Purity cannot decrease in this case. Indeed if the total deleted mass is $d<1/2$, its sum of squares is at most $d^2$, and
\[
 (s_2-d^2)/(1-d)^2\ge s_2 .
\]
Raising the retained probabilities to the fourth power and renormalizing cannot decrease purity either. For probabilities $r_i$ put $H(t)=\log\sum_i r_i^t$. Convexity makes $H(2t)-2H(t)$ nondecreasing for $t\ge1$, first for finite lists and then by truncation. Thus $s_2$ is bounded by the purity of $PR^4$, at most $1/(2-48u)$. This proves (10) in both cases. Deleting sectors without the purity condition would not in general be monotone.

The proof uses only the stated site reflections of the modified action. It does not infer either a full-trace or a projected bound from abstract reflection positivity alone.


## 5. A single positive profile for all block sides

We prove Theorem 4 with ordinary periodic laws. Fix $b$ as stated. In each $k\times4k$ array choose a tile $w_k$ going to infinity from the first tile in periodic distance. By (16) choose $h_k$ for which $\mathbb E\sigma_{w_k}=0$. Pass to a subsequence with $h_k\to h_\infty$. The limiting infinite assignment is periodic in $z,t$ and supported as a change from $b$ in the indicated $x,y$ strip, without periodic copies in $x,y$.

Condition the torus laws separately on $\sigma_{w_k}=+1$ and $-1$. These have probability $1/2$ each before conditioning. At any fixed tile $v$, conditional disagreement with the prescribed sign has probability at most $2u$ and conditional failure of goodness has probability at most $2q$. Its cap trace therefore has signed expectation at least $1-\eta^2/2-4(u+q)>99/100$. Take simultaneous weak limits along a further subsequence, lifting the fields periodically to the countable product lattice. The limits obey the infinite Gibbs specifications. Indeed for every fixed finite set the conditioning is exterior for large $k$, and all local interactions converge uniformly there. The resampling kernel on continuous local tests converges uniformly by compactness and strict positivity of the denominator. The conditional integral identities thus pass to the limit on those tests and determine the laws on all Borel sets. The two limiting plaquette expectations are separated. No conditioning is put on a fixed link at finite distance in the limit.

For precision we give a finite-volume obstruction to contraction that also tracks the quantifiers over translated profiles. Suppose for some fixed $n$ the coefficient restricted to translates at $h_\infty$ is $Q<1$. For large $L$, every translated $n$-block on the torus, including its interactions, sees a translate of the same infinite pattern at $h_k$. In $x,y$ the next copy is farther away than the whole interaction neighborhood. In $z,t$ the pattern is already periodic. At most $6\cdot16^2(n+2)^2$ incident strengths are exceptional. For fixed $n$ the coefficients at $h_k$ have upper limit at most $Q$. In fact the conditional action changes uniformly by at most $2N_n|h_k-h_\infty|$ for a finite face count $N_n$. The normalized density ratios converge uniformly to one. The cost to couple the two corresponding interiors at an unchanged exterior is at most $n^4$ times their total variation, by matching their common mass. Apply the triangle inequality to both exterior data. This estimate is uniform in translations and boundary values. Hence the coefficients are at most some $Q'<1$ for all large $k$.

On a torus with $V$ sites let $K$ resample a uniformly chosen translate of the block from its conditional distribution. Denote by $\operatorname{Lip}$ the Lipschitz seminorm for site Hamming distance on the full torus. For configurations differing at one site, $n^4$ translates remove that difference completely. Every other translate retains it and adds expected differences bounded by the corresponding exterior coefficient, zero off the interaction collar. Their sum is at most $n^4Q'$. Telescoping along one-site changes gives
\[
 \operatorname{Lip}(K F)\le
 \lambda\operatorname{Lip}(F),\qquad
 \lambda=1-n^4(1-Q')/V .
\]
All functions below are bounded Borel. This argument requires no choice of a jointly measurable optimal coupling.

Write $g=\sigma_{w_k}$ and $F=\frac12\sum_v\sigma_v$. The sign supports at distinct tiles are site-disjoint, each using at most four sites. Thus $\operatorname{Lip}(F)\le1$. Stationarity and the diameter bound imply $K^j F\to\mathbb E F$ uniformly. In $\mathbb E[g(I-K)K^j F]$, a block disjoint from the support of $g$ contributes zero by conditional expectation. At most $4n^4$ translates remain, and each update changes at most $n^4$ sites. Therefore
\[
 \frac M2(1-2u)
 \ \le\ \operatorname{Cov}(g,F)
 \ =\ \sum_{j\ge0}\mathbb E[g(I-K)K^jF]
 \ \le\ \frac{4n^8}{V}\sum_{j\ge0}\lambda^j
 \ =\ \frac{4n^4}{1-Q'} .
\]
The first inequality is (15) and the choice of the unbiased sign. Sending $k$ to infinity contradicts the bound. The subsequence defining $h_\infty$ was chosen independently of $n$, which proves the simultaneous assertion.

## 6. A sharp scale of complex zeros

Consider the $4L$ torus. Use the projected $h_*$ of §4 or, for the ordinary law, choose $h_*$ with $\mathbb E f_0=0$ by (16). For the projected law use the genuine positive joint measure of the eight twisted integrals, normalized by their sum. The twists can be placed at the far edge of either half when testing the other half, by a center change of variables on a whole collection of time slices. In particular every purely spatial plaquette trace is unchanged by moving the time seam.

For an event $\mathcal E$ involving spatial plaquette traces in one $2L$ half and its boundary cuts, let $T_{\mathcal E}$ be the kernel of that half with the event inserted. Then $0\le T_{\mathcal E}\le T$, and Cauchy–Schwarz and (17) give
\[
 \Pr_0(\mathcal E)=\frac{\langle T_{\mathcal E},PT\rangle_{HS}}{\|PT\|_{HS}^2}
 \ \le\ \sqrt{8\Pr(\mathcal E)} .
 \tag{18}
\]
Indeed $\|T_{\mathcal E}\|_{HS}^2\le\langle T_{\mathcal E},T\rangle_{HS}$. The argument for the second half uses transposition of the other kernel. This estimate concerns a single half and does not assert a bounded full-volume likelihood ratio for twisted and untwisted laws.

Let $S_v=s(A_0)$ at each tile and $\overline S=M^{-1}\sum_v S_v$. In the ordinary law
\[
 \mathbb E|S_v-f_0|\le
 \eta^2/2+2(2q+u).
\]
This follows by matching the cap sign to the sign of a tile touching the first cut and using (14)–(15). For the projected estimate apply (18) to the event $|S_v-f_0|>\eta^2/2$ itself, which only uses two spatial traces. Its ordinary probability is at most $2q+u$. Consequently in either law
\[
 \mathbb E_*|\overline S-f_0|\le
 \eta^2/2+2\sqrt{8(2q+u)}<2^{-16}. \tag{19}
\]
A bound tending to zero follows by replacing the threshold with $1458a$ for $a\ge0$. Indeed $1-|S_v|\le 9\cdot162 E_v$ and disagreement of its sign with $f_0$ costs at most $q+u$ in the ordinary law. Thus the probability in either law of $|S_v-f_0|>1458a$ is at most
\[
 \min\{1,\sqrt{8}\exp((2048\log b-ba)/2)\}+\sqrt{8(q+u)} .
\]
Integrate the first term to infinity and the second only over the possible distance range $[0,2]$. The expectation in (19) is also at most
\[
 B(b)=1458(2048\log b+\log8+2)/b+2\sqrt{8(q+u)} .
\]

Use $Z_*$ for the chosen partition function and write $h$ explicitly. Every cap is spatial and has the same strength. Therefore
\[
 e^z\frac{Z_*(4L,h_*+z/M)}{Z_*(4L,h_*)}
   =\mathbb E_* e^{z\overline S}.
\]
This entire function differs from $\cosh z=\mathbb E_*e^{zf_0}$ by at most $|z|e^{|\operatorname{Re}z|}\mathbb E_*|\overline S-f_0|$. On the circle about $i\pi/2$ of radius $\rho=\min(2^{-14},4B(b))$, this is less than $2\min(2^{-16},B(b))\le\rho/2$. There $|\cosh z|=|\sinh(z-i\pi/2)|\ge\sin\rho>\rho/2$, using $|\sinh(x+iy)|^2=\sinh^2 x+\sin^2 y$. Rouché's theorem gives exactly one zero counting multiplicity inside. It is simple and satisfies (11).

For real part arbitrary, removing the nonzero constant factor from the cap weights leaves the transform of a positive measure supported on $[-M,M]$. Its real part is positive when $|\operatorname{Im}h|<\pi/(2M)$. At time $2L$ there are $M/2$ caps, so the zero-free strip extends to $\pi/M$. The zero in (11) lies strictly inside that larger strip. No cancellation with the shorter-time numerator is possible.

## 7. What this excludes at fixed physical length

For any fixed $r_*>0$ set $a=r_*/L$ on the indicated dyadic sizes. Every trajectory with $b/\log(a^{-1})\to11/(3\pi^2)$ eventually satisfies the temperature condition. The assignment is common between replica lengths, and changes a vanishing fraction of the Wilson couplings. The lower bounds in (10) tend in half-log units to $(\log 2)/2$ from below. This contradicts any proposed extension of the $0.01981$ seed bound to all such profiles, on every subsequence also satisfying any additional side constraint. The proof of Theorem 4 rules out repairing the all-interpolations block hypothesis merely by imposing a fixed small positive floor or a quadratic exception budget of the stated size. It says nothing against a proof using special structure of the homogeneous action or a much more restricted interpolation.

**Verification boundary.** The companion [sheet checks](verify_sheet.py) use [the first checker](verify.py) for the independent face lists. They verify the elimination, the untwisted control, all ring incidences, strength support and site-reflection rules including a wrong-reflection control, dissemination on finite arrays, the purity comparison on sample spectra and rational margins. These finite checks supplement the arguments for all sizes. The formal specification is a closed statement. The analytic arguments are not certified by a proof kernel.
