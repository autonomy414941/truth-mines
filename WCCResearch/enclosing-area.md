# A mass bound for enclosing prescribed weakly trapped sets in the marked problem

**Research proof for audit, 30 December 2026.** We use the Jang graph and harmonic mass method of [Allen–Bryden–Kazaras–Khuri (ABKK), arXiv:2504.10641v1](https://arxiv.org/abs/2504.10641v1). Their Theorem 1.1 and Remark 1.2 give a universal suboptimal bound for a choice of outermost apparent horizon under their asymptotic conditions. Here we want the estimate for *specified* regions, on the whole marked vacuum space including critical trace decay, with a simultaneous application to proper time. We give the barrier, compactness, cap and end arguments explicitly. The estimates use published theorems as indicated and are on paper.

## 1. Statement

Use the marked smooth complete vacuum data $(\mathbb R^3,h,k)$ with $h-e=O_\infty(r^{-1})$, $k=O_\infty(r^{-2})$, $k=-\mathbf g(\nabla T,\cdot)$ on the slice. Write $m=\sqrt{E^2-|P|^2}$ in ADM units. No parity condition or faster trace decay is assumed. For a bounded set $D$ let $\mathcal A(D)$ be the infimum of the total areas of smooth compact boundaries of bounded open regions **containing $\overline D$ in their interiors**.

**Theorem.** Suppose $D$ is a bounded smooth open set. On each outer boundary component choose one of
$$
                 H+\operatorname{tr}_S k\le0,\qquad
                 H-\operatorname{tr}_S k\le0,                     \tag{1}
$$
where $H$ uses the outward normal. The sign must be fixed on the component. Then
$$
                \mathcal A(D)\le C_* m^2,\qquad
    C_*=\frac{4096\pi}{L^4}<150000,                               \tag{2}
$$
with $L$ from [signed volumes](area-levels.md). The same bound works for the union of **all** bounded weakly past outer trapped domains, and separately for the union of **all** bounded weakly future outer trapped domains. It holds anew on every smooth spacelike Cauchy slice agreeing with the original one outside a compact set, with the same mass.

Here outer components are the ones retained on filling bounded holes. By separation in $\mathbb R^3$ we can start with the filled region. Its connected pieces have disjoint closures and connected boundaries. There is no assumption that the prescribed boundaries are stable or outermost. For the unions with just one sign, every such domain lies inside a common large coordinate sphere by the mean-curvature comparison at a maximum of radius. Apply [Andersson–Metzger, Theorem 7.3](https://arxiv.org/abs/0708.4252v3) on the large ball with empty inner boundary and the indicated sign of the tensor. If the trapped region is nonempty its outer boundary is a smooth stable marginal surface. This reduces the union to (1). For the union of both sign classes even with intersections one gets $2C_*m^2$ immediately by taking unions of two smooth enclosures, perturbing to transversality and smoothing. We do not infer (1) with one sign on a connected component of such a union.

**Consequence for proper time.** On such a slice take a large ball $G$ as in [the one-sided construction](one-sided-jang.md). All initial starting points with unbounded distance to events having shadows in a fixed compact set, allowing that compact set to vary with the starting point, lie in a set of enclosing area at most $C_*m^2$. This includes all initial chronological footprints of timelike curves of infinite proper time with compact trace, simultaneously. In fact (4) of that construction gives a marginal enclosure of the whole unbounded-additive-excess set. Under the tidal hypothesis one can take smooth enclosures of area below $150000m^2$ if $m>0$ with the comparison uniform on their entire exteriors for a neighborhood of the data. Use the strict region there and a fixed enclosure with interior margin and strict area slack. Mass and the area of this fixed boundary vary continuously at the specified decay. The region cut off by the comparison and the final small-area enclosure can differ. At $m=0$, a nonempty open region has positive enclosing area by metric comparison and Euclidean isoperimetry, so there is no such exceptional region.

## 2. Reduction to a rest exterior

First suppose we can prove (2) with $E$ on the right when outside a compact set $k=0$ and $h$ is an exact Schwarzschild rest metric. We justify the reduction including the area issue.

Fix $\delta>0$. By positive mass $E\ge|P|$. Choose exact vacuum exterior data from a tilted plane in Schwarzschild with ADM vector $(E+\delta,P)$ and mass
$$
                           m_\delta=\sqrt{(E+\delta)^2-|P|^2}.
$$
In static isotropic coordinates $(t,x)$ take $t=v\cdot x$ with $|v|=|P|/(E+\delta)$ and direction giving $P$ in the convention for $k$. Take $x=A\xi$ with $A$ the identity across the tilt and dilation $(1-|v|^2)^{-1/2}$ along it. Then the limiting metric in $\xi$ is Euclidean. Time reversal switches the momentum sign.

For a direct check put the tilt along direction three, $\gamma=(1-v^2)^{-1/2}$, $\phi=m_\delta/|A\xi|$, and $D_0=\operatorname{diag}(1,1,2\gamma^2-1)$. The first-order perturbation of the static spacetime metric is $2\phi$ times the Euclidean four-metric. Thus the spatial perturbation is $2\phi D_0$ and the leading $k$ is
$$
 k_{ab}=2\gamma^2v(\delta_{a3}\partial_b\phi+\delta_{b3}\partial_a\phi)
                        -(D_0)_{ab}\,T_0\phi,\qquad
                   T_0=\gamma(\partial_t+v\partial_{x^3}).
$$
This follows by contracting the lowered Christoffel symbols with $T_0$ and the constant tangent vectors. On the unit direction sphere with $c=n_3$, the leading flux densities in MOT units including the radial area factor are $2m_\delta\gamma^2(1+(\gamma^2-1)c^2)^{-3/2}$ and $-v$ times this in direction three. The transverse momenta vanish by symmetry. Integration using the primitive $c/\sqrt{1+(\gamma^2-1)c^2}$ gives $E=\gamma m_\delta$, $P_3=-v\gamma m_\delta$ in ADM units.

For all sufficiently large $R$ glue the original data to these data, retaining the inside through $2R$ and the outside beyond $32R$ in the marked coordinates $\xi$. Use [Mao–Oh–Tao (MOT), Theorem 1.7, Remark 1.9 and §5.6](https://arxiv.org/abs/2308.13031) with fixed Sobolev index sufficiently high for the estimates and persistence of smooth regularity. In their normalization on the unit annulus the translation jump is $8\pi(\delta,0)/R+O_\delta(R^{-2})$. The other six jumps are $O_\delta((1+\log R)/R^2)$. Indeed the flat divergences are $O(r^{-4})$ by the constraints and a first-moment test costs one factor $r$, as in [the annular estimates](bounded-bridges.md). The squared input errors are $O_\delta(R^{-2})$. Thus all the strict inequalities hold for a fixed boost ratio bound greater than one. The scaled output metric error on the annulus is $O_\delta(R^{-1/2})$ in $C^0$.

Farther out bend the Schwarzschild plane to $t=0$ by multiplying $v\cdot x$ by a smooth cutoff from one to zero over a sufficiently long fixed interval of $\log(|x|/R)$, starting beyond the gluing. Its slope in $x$ has norm at most $(1+|v|)/2$ by choosing the derivative of the cutoff sufficiently small. This gives smooth spacelike vacuum data for all large $R$. In $x$ coordinates near infinity the data are exactly rest data with $E_{\rm new}=m_\delta$. In the original global $\xi$ coordinates the metrics for $|\xi|\ge R$ are uniformly comparable to the Euclidean metric with constants depending on $\delta$, independent of $R$.

An enclosure from this new data of area $\le C_* m_\delta^2+\eta=:B$ may extend into the changed region. By coarea there is a transverse sphere of radius $s\in[R,2R]$ with total Euclidean intersection length at most $C_\delta B/R$. The part of the sphere in the enclosing region has Euclidean area at most $C_\delta B$, since every ray from it meets the boundary farther out, and radial projection of that boundary to the sphere has Euclidean area dilation at most one. Thus it occupies less than a hemisphere for large $R$. Spherical isoperimetry bounds its area by $C_\delta B^2/R^2$. Intersect the enclosing region with this ball and smooth the corners at arbitrarily little area cost, away from $\overline D$. The resulting area in the **original** metric is at most $B+o_{R\to\infty}(1)$. Send $R\to\infty$, then $\eta,\delta$ to zero. This also works at zero ADM vector. We used only a uniform metric comparison far out, without claiming invariance of minimizing surfaces under changes of the end.

## 3. The prescribed barrier in the rest case

Use $\mathcal J_k$ of [the one-sided construction](one-sided-jang.md). We construct a genuine exterior Jang graph by auxiliary solutions on the whole slice. No DEC will be needed for the auxiliary tensors. On each piece of (1) use a signed distance coordinate $s$ positive outside. Treat the plus sign first. For small $d>0$ replace $k$ locally by
$$
                      k_d=k-(d\chi+\lambda_d)h .                   \tag{3}
$$
Here $\chi\ge0$ is smooth with compact support and equals one on a fixed collar, chosen disjoint from the other filled pieces and their collars. Choose a width $a_d\downarrow0$ inside that collar so that
$$
                    H_s+\operatorname{tr}_{S_s}k\le d/4
                           \qquad (|s|\le a_d)
$$
for the outward parallel leaves. Take $\lambda_d=M$ on the piece up to $s=-a_d$, with smooth taper to zero before $s=0$, $0\le\lambda_d\le M$. The constant $M$ will be independent of $d$. For the minus sign reverse (3), which amounts to changing $(f,k)$ to $(-f,-k)$. Combine the modifications using disjoint neighborhoods.

Use solutions of
$$
                   \mathcal J_{k_d}(f_\epsilon)=\epsilon f_\epsilon   \tag{4}
$$
with zero boundary values on exhausting large coordinate spheres. The ordinary Dirichlet capillarity theorem applies for each fixed $d,\epsilon$, as in [Andersson–Eichmair–Metzger (AEM), §§3.2–3.5](https://arxiv.org/abs/1006.4601v2), inserting $-k_d$ in their convention. The outer-sphere inequality $H>|\operatorname{tr}_S k_d|$ here means strictness on each sphere, with no common positive lower bound needed. The maximum principle gives $|\epsilon f_\epsilon|\le C$ independently of $d$ and the outer sphere.

Here is an upper barrier on a plus piece including the outer collar $s<a_d$. Start at the constant $-d/(2\epsilon)$ on the piece up to $s=-2a$ for a fixed small $a>0$. Set
$$
   v(s)=\frac{w'(s)}{\sqrt{1+w'(s)^2}}
            =\frac{A\,\xi(s)}{\sqrt{A^2+(a_d-s)^2}}\quad(-2a\le s<a_d)
$$
with a smooth nondecreasing cutoff $\xi$ from zero to one on $[-2a,-a]$ and $A\ge1$. Then $w\to+\infty$ at $a_d$. The operator on the collar is
$$
 \mathcal J_{k_d}(w)=v'+v H_s+\operatorname{tr}_{S_s}k
         +(1-v^2) k(\partial_s,\partial_s)-(3-v^2)(d\chi+\lambda_d).
$$
For $|s|\le a_d$ the errors $|v'|$ and $1-v^2$ are bounded by $2a_d/A^2$ and $4a_d^2/A^2$. Decrease $a_d$ so their combined effect, including the $H_s$ error, is at most $d/4$. On the remaining part of the piece $v'$ and the geometric terms are bounded independently of $d$, and on the constant part use simply $\operatorname{tr}_h k_d$. Taking $M$ large gives $\mathcal J_{k_d}(w)\le-d\le\epsilon w$ everywhere on the comparison region. Thus $f_\epsilon\le w$. On the entire closed piece $w\le-d/(2\epsilon)+C_d$ for a finite $C_d$. The same estimate for $-f_\epsilon$ holds on a minus piece. The divergent value at the outer rim makes these separate comparisons compatible.

Choose a diagonal sequence $d\downarrow0$, $\epsilon\downarrow0$ and exhausting radii so the functions tend uniformly to $-\infty$ or $+\infty$, respectively, on every prescribed closed piece. The choices only use the preceding bounds. In particular on any fixed compact height slab the graphs eventually lie **outside** all the $\lambda_d$ modifications. Where they lie, the tensor agrees with an everywhere smooth tensor tending to $k$ in every local smooth norm. The uniform bound on $\lambda_d$ controls mean curvature even at heights outside the slab. Large derivatives in the interior taper never enter a local regularity estimate on the slab.

## 4. The exterior graph and its ends

There is a uniform height bound at infinity in (4). In the exact rest portion let $\ell$ be outward proper distance from a fixed large coordinate sphere and $R(\ell)$ its parallel area radius. The functions $\pm A_0\ell^{-1/2}$ are outer barriers for $A_0$ large and fixed. For the positive one $w$,
$$
 \mathcal J_0(w)=\frac{w'}{\sqrt{1+w'^2}}
          \left(\frac{2R'}{R}-\frac{3}{2\ell(1+w'^2)}\right)<0 .
$$
Indeed $2\ell R'/R\to2$ and on a bounded interval starting at zero the second term in parentheses is bounded by $6\ell^2/A_0^2$. Use blow-up at the fixed sphere and zero data at the exhausting spheres.

We record why ordinary Jang compactness works with this diagonal. As in [the one-sided construction, §3](one-sided-jang.md) use upper sets in the product. Uniformly bounded mean curvature, vertically extended normal calibration and the compactness and regularity of [Eichmair, Appendix A](https://arxiv.org/abs/0711.4139v3) give, after passage to a subsequence, a limiting upper set $F$ with smooth boundary, smooth local convergence of the boundaries and convergence of supports. The prescribed equations in local graphs have uniform smooth coefficients on fixed height slabs by the last observation of §3. In particular on the entire limiting boundary
$$
                         H+\operatorname{tr}_{\rm tangent} k=0 .
$$
The vertical lapse has one sign and satisfies the homogeneous linear equation from vertical translations. Every connected boundary component is graphical or vertical by the strong minimum principle. Over the outer end we obtain a finite graph by the height barriers. A graphical component cannot meet even the edge of a filled piece, since its projection is open and over the interior there are no finite-height boundary points.

Here is further detail about the geometry of the ends, including the two signs. As in [AEM §§3.4–3.5](https://arxiv.org/abs/1006.4601v2), the graphical components have smooth cylindrical limits. To see this directly translate $F$ up and down by quantities tending to infinity. By nesting the two limits are products $F_-\times\mathbb R\subset F_+\times\mathbb R$ in local volume. Both limiting boundaries are smooth, with smooth support convergence as above, now for a fixed equation invariant in height. Take the open representatives. At a common base boundary point the entire vertical line lies on $\partial F$, by the two inclusions sandwiching $F$. Its connected component is vertical by the lapse principle. Conversely any vertical component persists in both translated boundaries. Hence the common components are locally isolated from all other boundary components **in the two product limits**. They also have an open base neighborhood free of graphical points. Otherwise graphical points approaching them have a subsequence with finite limiting height or with height diverging in one direction. In the first case local embeddedness of $\partial F$ at the vertical component rules this out. In the second case translate to height zero and use single-sheet smooth convergence there, since the vertical component is still there. This excludes touching of opposite ends of a graph.

The remaining boundaries of $F_\pm$ locally have a graphical side, on which the heights go uniformly to the corresponding infinity. Indeed away from these boundaries and the vertical components, a base point in $F_+\setminus\overline{F_-}$ has a nonempty proper upper half-line as fiber. This follows also by eventual inclusion and exclusion on compact subsets off the limiting supports, using support and volume convergence. At a boundary, finite limits of heights would give a graphical or vertical point, both impossible on the remaining components. Translates converge smoothly to the corresponding cylinder, so each end for sufficiently large absolute height is a single normal graph over that cylinder with all derivatives tending to zero. The compactness of these base boundaries follows from the barriers at infinity. There are only finitely many components.

Let $X$ be the graph over the connected open set $U$ containing the outer end. Thus $X$ is complete with metric $\bar h=h+df^2$, one asymptotically flat end and finitely many cylindrical ends. The open set $U$ is disjoint from the prescribed closed pieces. On the flat end $f=O_\infty(r^{-1/2})$. For the derivative statement scale each annulus and the vertical coordinate by $1/r$. The minimal graphs have vanishing scaled height, hence converge smoothly locally to a plane by the same compactness. Uniform ellipticity and interior estimates applied to the homogeneous equation give the derivative bounds with the scaled height factor. Thus the energy stays $E$ and the scalar curvature of $\bar h$ is integrable at infinity.

The Jang scalar identity in [ABKK (3.4)–(3.5)](https://arxiv.org/abs/2504.10641v1), with their tensor equal to $-k$, gives
$$
      \bar R\ge 2|X_0|_{\bar h}^2-2\operatorname{div}_{\bar h}X_0,
  \qquad X_0^\flat=d\log\nu+k(D^hf/\nu,\cdot),\qquad \nu^2=1+|Df|_h^2 .
                                                               \tag{5}
$$
This uses vacuum only where the actual graph lies. In particular no small error has to be integrated down a long cylinder. At infinity $X_0=O(r^{-4})$. On cylindrical ends it is bounded. Indeed $1/\nu$ is the positive vertical lapse, and its homogeneous elliptic equation has bounded smooth coefficients on fixed size neighborhoods there. Harnack and the gradient estimate bound $|d\log\nu|_{\bar h}$ uniformly. The second term in (5) is bounded since $|D^hf/\nu|_h\le1$ and $\bar h\ge h$.

## 5. Capping and applying the harmonic estimate

For clarity we give the mass input following [ABKK §§3.1–3.2](https://arxiv.org/abs/2504.10641v1) with the topology of this graph. Cut the cylinders at absolute height $j$ and cap on the far side. The truncation projects diffeomorphically to the exterior of smooth compact regions in $\mathbb R^3$, since the cut sections project to small normal graphs over the omitted boundaries and the projected outer component is on their exterior side. Use exactly these complementary regions as topological caps. In particular **no genus assertion** is needed and the resulting manifold is diffeomorphic to $\mathbb R^3$. Use fixed compact cap models with product collars. Identify their boundaries by the cylindrical parametrizations, extend the graph metric one unit into the collars and interpolate smoothly to the product on a further fixed collar using the actual continued cylinders. Use any smooth extension farther inside. These metrics have uniformly bounded cap volumes, curvature and boundary areas, and converge smoothly in cap coordinates. The full metrics are unchanged up to the cuts.

On these capped manifolds take harmonic functions $u_j^i$ with linear asymptotics $x^i$, uniformly bounded off a fixed neighborhood of spatial infinity. To recall the argument, restrict a harmonic coordinate system at the common asymptotically flat end and cut it off to zero inside a fixed annulus. Such coordinates with $x^i+O_2(r^{1-q_0})$ exist for any fixed $1/2<q_0<1$ by the usual asymptotic harmonic-coordinate theorem, as in ABKK (3.10). Correct the compactly supported Laplace error by zero Dirichlet solutions on large truncations. An upper bound on their absolute values is a fixed large multiple of $r^{-1/2}$ made constant inward of a large fixed sphere before the error annulus. Its Laplacian is strictly negative on the annulus and nonpositive weakly across the join. Pass to infinity by interior estimates. This gives uniform bounds and the desired derivative asymptotics by scaling on the end.

Along a common subsequence the functions converge smoothly on compact subsets of $X$ to harmonic $u^i$. The gradients of $u_j^i$ go uniformly to zero on the caps including the cuts, and those of $u^i$ tend to zero down the infinite cylinders. In fact a nonzero limiting gradient would give a nonconstant bounded harmonic function on a limiting cylinder or a capped half-cylinder. On either one the Caccioppoli inequality with cutoffs of length $N$ bounds the Dirichlet integral on every fixed compact set by $O(1/N)$, a contradiction. Smooth pointed convergence for the cap or for translated cylinders justifies the extraction.

On each capped manifold apply [Bray–Kazaras–Khuri–Stern, (6.28)](https://arxiv.org/abs/1911.06754v1) as in ABKK (3.22). This is the integral inequality **before** any use of nonnegative scalar curvature. The topology above rules out extra closed regular level components by the maximum principle. With $u=u_j^i$ it gives
$$
              16\pi E\ \ge\ \int\left(\frac{|\nabla^2u|^2}{|Du|}
                                                 +R|Du|\right).
$$
All derivatives and norms in this formula use the capped metric. Drop the nonnegative Hessian term on the caps. The scalar term there is $o(1)$ by the uniform gradient decay. On the unchanged graph use (5) and integrate the divergence by parts. The cut boundary terms are $o(1)$ by the bound on $X_0$ and the gradient decay, and the boundary terms at infinity vanish. The remaining pointwise estimate is
$$
  2|X_0|^2 |Du|+2\langle X_0,D|Du|\rangle
     \ge-\frac{|D|Du||^2}{2|Du|}\ge-\frac{|\nabla^2u|^2}{3|Du|},
$$
by trace freeness. The integration is legitimate for the locally Lipschitz norm $|Du|$, or by regularization. Passing to compact subsets where $DU$ is nonsingular for the **limiting** triple of functions (here $DU$ denotes their differential), we get for each function a bound $24\pi E$ on its weighted Hessian integral there. Exhaustion and addition give $Q\le72\pi E$ for [the area estimate](area-levels.md).

The singular-value distance tends to zero on the asymptotically flat end and to $\sqrt3$ down each cylinder. For any regular level strictly between zero and one take the component of the sublevel reaching infinity. Its projected exterior omits neighborhoods of all cylindrical boundaries, and its boundary is a union of projected level components with total area no greater than their graph area since $\bar h\ge h$. The bounded side contains $\overline D$ with interior margin. Taking the infimum and using (2) of the area estimate proves the claimed rest bound. Section 2 completes the proof. $\square$

## 6. Scope

This bounds **least enclosing area**. Raw areas of horizon cross sections, lengths of necks, boosts of observers, and curvature fluxes on the exterior are different quantities. A small-area surface enclosing a region of large volume can lie in a thin neck. No reverse area monotonicity for arbitrary enclosing surfaces is available in the argument. The estimate applies to either time orientation and does not by itself turn past outer trapping into a signal that is shielded from future null infinity.
