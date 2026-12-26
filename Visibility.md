# A finite area bound for visibility of trapped surfaces

Paper argument. This is a separate causal step toward the issue after Christodoulou A34. No assertion of external novelty or machine verification. It works at first arrivals including cut points, and uses neither affine completeness of the arriving geodesics nor a bound on their entry frequencies.

Let $M$ be a smooth globally hyperbolic four-dimensional spacetime with null convergence, and $S$ a smooth closed embedded spacelike surface with both future null expansions nonpositive. Write $A=|S|$, $E=\partial J^+(S)$. The following estimates are unconditional in particular in vacuum.

### Area accounting

Use the two-sheeted bundle of future null normal directions on $S$, normalized by any smooth unit future field. Its area with the pulled back metric is $2A$. Every point of $E$ off $S$ lies on a normal ray in this bundle with no focal point strictly before arrival, by the causal first and second variation theorems. The whole segment lies on $E$. Before the first focal point the screen area Jacobian $j$ satisfies $(\log j)'=\theta$, $\theta'\le-\theta^2/2$, hence $j\le1$, also at a first focal endpoint by continuity. The determinant here uses two label variations modulo the ray. A smooth change of hitting parameter adds multiples of the null tangent orthogonal to both variations by the null Gauss lemma, so induces the same area density.

For any smooth spacelike acausal hypersurface patch $H$ disjoint from $S$, the two-dimensional Hausdorff measure in its induced metric satisfies
$$
 |E\cap H|_2\le 2 A. \tag{V1}
$$
Indeed hitting $H$ is transverse. Cover the relevant incidence pairs (label, affine time) by countably many implicit function patches. Retain only pairs with endpoint on $E$ and assign overlaps to the first patch. These are measurable sets, since on each patch the time is a smooth function of the label, the incidence condition is closed relative to its domain, and earlier patches give Borel exclusions. Each label is used at most once by acausality. Apply the area formula on each patch (exhaust by relatively compact charts) and sum. Crossings of different rays only decrease image measure. In particular it is unnecessary to postulate a smooth cut or omit a potentially complicated crease.

Now take a smooth embedded **achronal** null sheet $N$ swept from a starting spacelike cut to an ending cut with smooth generator labels, disjoint from $S$, with start outside $J^+(S)$. Suppose the generators have nonpositive future expansion throughout. Then
$$
 |\text{end cut}\cap J^+(S)|_2\le 2 A. \tag{V2}
$$
For each reached label of $N$ take the first arrival, which exists by closedness and belongs to $E$. The arriving normal from $S$ is transverse to $N$. If tangent it must coincide backwards with the sheet generator, either reaching $S$ on the sheet or putting the start in $J^+(S)$. Apply the same patch argument to hits on $N$, now projecting each hit forward along $N$ to the end cut. Projection does not increase the area determinant because the metric on the quotient by the generator evolves with nonpositive area expansion. This remains true on a variable hitting cut by the same null degeneracy. A label from $S$ cannot have two transverse hits on $N$. A causal arc between points of an achronal null sheet would have to be tangent at the first point, since moving the first point slightly backwards on its sheet generator and rounding the corner would otherwise give a timelike shortcut. This move is available since the first hit is strictly after the start. The argument counts even all hits on $E$ and so does not require any regularity of the first hitting time. Initial nonpositive expansion suffices by Raychaudhuri.

### A single signal and the width it consumes

In a regular exterior strip suppose $v\in[R,2R]$, $u\in[u_-,u_+]$ and the metric is
$$
 -2\Omega^2(du\,dv+dv\,du)+\gamma_{AB}(d\vartheta^A-b^Adu)(d\vartheta^B-b^Bdu).
$$
Increasing $u,v$ is future, $\Omega\ge c>0$, $c R^2 I\le\gamma\le C R^2 I$, $|b|\le C/R$ in a fixed angular coordinate disk. On $v=2R$ assume the sheet hypotheses of (V2) from $u_-$ to the cuts used below, with enough angular margin for the generators. If $p=(u_p,R,\vartheta_p)\in J^+(S)$ has fixed interior angular margin, then
$$
 R\min(u_+-u_p,c_0R)\le C_0 A. \tag{V3}
$$
The constants depend only on the displayed bounds and angular margin. Indeed for $0<\delta\le\min(u_+-u_p,c_0R)$ take straight coordinate paths to $v=2R$, $u=u_p+\delta$, with angular displacement of norm at most $\kappa\sqrt{\delta/R}$. They are timelike since in $v$ parametrization the positive term is at most $2C(\kappa^2+C^2c_0)\delta/R$, strictly below $4c^2\delta/R$ for small fixed $\kappa,c_0$. The reached disk has area at least $\pi c\kappa^2 R\delta$. Apply (V2). In particular any fixed positive retarded-time margin excludes even a single such signal at sufficiently large radius.

### A second criterion using spacelike cuts only

Assume a chart about $p\in E$ disjoint from $S$ contains $|t|<L$, $|x|<L$, centered at $p$, with acausal time cuts, $h\ge c I$, coordinate causal speeds at most $C$, and all future directions of time speed 1 and spatial speed below $c$ timelike. Then
$$
 L^2\le C'(c,C) A. \tag{V4}
$$
Indeed $E$ contains a graph $t=F(x)$ over $|x|<r=\min(1,c)L/4$. Vertical lines there go from the strict past of $p$ at $-L/2$ to the strict future at $L/2$. The first arrival is unique as a boundary point and $F$ is $1/c$-Lipschitz by comparing straight timelike lines. At every differentiability point the arriving generator segment gives $1=\nabla F\cdot dx/dt$, so $|\nabla F|\ge1/C$. Euclidean coarea and (V1) imply
$$
 \frac{4\pi r^3}{3C}\le\int |\nabla F|\,dx
 =\int_{-L/2}^{L/2}\mathcal H^2_{\rm Eucl}(F^{-1}(t))\,dt\le 2LA/c .
$$
Acausality here is in the whole spacetime, not just in the chart. On a connected chain of such large boxes disjoint from $S$ with the bounds at every center, $J^+(S)$ cannot change membership. This yields a censorship criterion where a regular exterior is known without having to control affine normalization or global smoothness of an incoming optical function.

### Remaining global input

These estimates localize a failure of the visibility argument. A signal can still approach the very last cut with margin only of order $A/R$, or lose the required exterior geometry. Neither a uniform margin nor a trace domain containing a trapped surface visible from that strip has been proved from failure of the affine-length test. The exterior stability of the initial end alone describes a region that may already be causally inaccessible from the collapsing center. For comparison see Christodoulou, *On the global initial value problem and the issue of singularities*, A26 and A34, arXiv:gr-qc/0005031 Thm 3.2 on conformal asymptotic predictability, and Shen–Wan arXiv:2506.16117 Remark 6.2 and Prop. 6.4. There is no inference here from one trapped surface to completeness or to a count of black hole components.
