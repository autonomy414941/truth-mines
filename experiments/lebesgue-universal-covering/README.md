# A sharper area bound for Gibbs's planar universal cover

Let $L$ be the least area of a convex set containing an isometric copy of every planar set of diameter one. Isometries may reverse orientation. Write $A(\sigma)$ for the area of the cover $\mathcal H(\sigma)$ in Gibbs's Definition 10, with the slant in degrees. For the rational number $s=1.549400933602341879$,

$$
 L\le A(s)<0.844093594386489758783.
$$

The difference from Gibbs's published ceiling $0.8440935944$ is $1.3510241217\times10^{-11}$. Most of it comes from evaluating the continuous boundary more tightly. Changing the slant gives a smaller cover even when both areas are evaluated to the same precision. In particular,

$$
 1.5814\times10^{-17}<A(1.5494)-A(s)<1.5815\times10^{-17}.
$$

There is a local minimizer of $A$ in $(s-10^{-18},s+10^{-18})$. The upper bound uses only the single witness $s$. [Gibbs, Theorem 1 and Definition 10](https://arxiv.org/pdf/1810.10089) · [Gibbs's construction in coordinates](https://github.com/PhilipGibbs/Lebesgue/blob/d4ad5f9960ca57f55138f184672793f80241d704/Lebesgue.java)

## Which boundary is integrated

Gibbs's Theorem 1 gives universality for $0<\sigma<10^\circ$, and his construction gives convexity. Every planar set of diameter one has a completion of constant width one, so this theorem applies to arbitrary sets of diameter one. Here the new calculation is the area of this known cover. The witness, reference and local minimizer bracket all lie inside the theorem's range. [Gibbs, preliminaries and Theorem 1](https://arxiv.org/pdf/1810.10089)

The [primary verifier](certify.py) constructs the hexagon counterclockwise from $F_1=(-1/2,1/(2\sqrt3))$. Write $d$ for its intersections with the hexagon rotated through $30^\circ+\sigma$. Their first two points are $(-1/2,\tan(15^\circ-\sigma/2)/2)$ and $(-1/2,\tan(-15^\circ-\sigma/2)/2)$. Rotations through $60^\circ$ generate the other ten. Use $e$ and $z$ for the same points at $-\sigma$ and zero. These arrays use Gibbs's source indices, starting at zero. The polygon in `build` joins his boundary points in counterclockwise order. Six edges stand for positive minor arcs of unit circles. Their starting indices and centers are as follows.

| Starting index | Center | Boundary portion |
| ---: | --- | --- |
| 1 | $d_6=C_3$ | At $E$, up to $U$ |
| 3 | $d_8=B_3$ | At $E$, from $T$ to the tangency foot |
| 7 | $d_0=F_3$ | At $C$, from $G$ to the tangency foot |
| 11 | $d_2=E_3$ | At $A$, up to $X(\theta,\tau)$ |
| 12 | $e_5$ | From $X(\theta,\tau)$ to the tangent point $V$ |
| 15 | $G$ | From the image of $V$ to the opposite-side tangency foot |

At a foot on an opposing hexagon edge or slant cut, the parallel supporting lines are exactly one unit apart. In particular $e_1$ and $e_9$ are the feet of $d_6$ and $d_2$ on the corresponding opposite hexagon edges. The remaining endpoints come from intersections of explicit unit circles, a unit-circle tangent, or the contact map below. Thus the six segments in the table have unit radii at both ends.

There is a center-label discrepancy in the prose following the shortest-path prescription of Definition 8. Write $Q_+=L(\theta)=e_5$, $G=L(-\theta)$, $N=E_3=N(\tau)$, and $B=N(-\tau)=2M-N$. By definition $X=X(\theta,\tau)$ lies on the circle at $Q_+$; the circle at $G$ occurs on the image side. The original Java uses these centers. The following check derives the selected path from the shortest-path prescription.

The available $DE$ contacts fill $[B,N]$, and the $DC$ contacts fill $[Q_+,G]$. Indeed, the other end of the unit segment lies on the vertical line $EF$, so the abscissa of the $DC$ contact is $-1/2+\cos(30^\circ+u)$ with Gibbs's convention $L(-\theta)=G$. The endpoint directions from $EF$ to $DC$ have angles strictly between $-60^\circ$ and $0^\circ$, so this abscissa varies monotonically. Reflection across the perpendicular bisector of $DE$ exchanges the two unit segments at those angles. In particular, it takes $F_3$ to $Q_+$.

Let $d$ be the unit vector from $Q_+$ to $G$ and $j$ its left normal. For every $c\in[Q_+,G]$, $v\in[B,N]$, we have $(v-c)\cdot d<0$ and $|c+j-v|\le1$. The first inequality is affine and the second is convex in $(c,v)$, so it suffices to check the four endpoint pairs. Three disk inequalities are strict. At $(G,B)$ reflection across the line through the origin parallel to $DC$ takes $G$ to $G+j$ and $F_3$ to $B$, giving equality. The unit arc from $c+j$ to $c+d$ in the first quadrant of the basis $(d,j)$ crosses the unit circle at $v$: its first endpoint is inside or on that disk and its last endpoint is outside. This intersection is the one near $A$. Indeed $(c-v)\cdot j<0$ and $(c-v)\cdot d>0$, so the determinant with the first-quadrant radius is positive. Consequently for each point $p=X(u,v')$ in Gibbs's region the radius $p-c$ has nonnegative projection on $d$. It follows that $|p-Q_+|\ge1$. The open disk at $Q_+$ is an obstacle for every admissible path.

The shorter tangent path around this disk consists of the minor arc from $X$ to the contact $V$ followed by $VW$, where $W=X(0,0)$. The chord $XW$ enters the forbidden disk, and the positive arc to $V$ subtends less than $90^\circ$; the opposite tangent route wraps through the longer angle. To verify admissibility, the code checks $|p-G|\le1$, $|p-N|\le1$, and $|p-B|>1$ throughout the path. On the arc both coordinates decrease: the radii at $Q_+$ stay in quadrant II. The distance to $N$ decreases and the squared distance to $G$ increases because $(Q_+-G)$ has two negative coordinates and so does the arc tangent. On $VW$ the two closed disks are convex. The entire path has $p_y-B_y>1$. Together with $|p-Q_+|\ge1$, these inequalities give a unit contact on each of $[Q_+,G]$ and $[B,N]$ by continuity. The determinant for the intersection near $A$ is positive on the entire coordinate box of the path and contacts. Thus the tangent path attains the shortest length allowed by the obstacle while staying in the required region.

The other curved portion is the image of a straight segment. Put $W=X(0,0)$ in Gibbs's notation. The positive dot product $(e_5-X)\cdot(W-X)$ at $X=X(\theta,\tau)$ selects the arc-and-tangent branch of Definition 8. For $p=W+t(V-W)$, take the contact on $DE$ at distance one from $p$, the contact on $DC$ at distance one from $p$, and the corresponding point on $EF$ at distance one from that second contact. Intersect the two unit circles centered at the $EF$ and $DE$ points on the side toward $A$, then reflect in the line through the midpoints of $DE$ and $AB$. This is $X(u,v)\mapsto X(-u,-v)$ from Definition 8. Denote the result by $\gamma(t)$. For each line-circle operation the admissible contact is the forward exit on the oriented line in `build`. The signed projection of the contact minus the circle center is affine in both variables. It is positive at the four endpoint pairs of each pair of segments, hence positive throughout. For the $EF$ contact its admissible segment is the reflection of $[Q_+,G]$. At $W$ these forward contacts are $M$, $z_5$ and $z_0$ respectively. Reflection fixes $M$ and interchanges $z_0$ and $z_5$. The circle-circle operation selects the point to the left of the directed segment of centers. The map fixes $W$. On the preceding arc centered at $e_5$ the $DC$ contact is fixed at $e_5$, so its paired $EF$ contact reflects to $G$. The image of this arc and the adjoining original arc therefore continue along the same unit circle at index 15. [Gibbs, Definitions 8–10 and Figures 7–11](https://arxiv.org/pdf/1810.10089) · [Gibbs's `cover` and `image` constructions](https://github.com/PhilipGibbs/Lebesgue/blob/d4ad5f9960ca57f55138f184672793f80241d704/Lebesgue.java#L105)

At $E$, Definition 9 requires a convex hull. We check that its face is the chord $UT$. The verifier places $R$ strictly between $F_3$ and $F_2$, $S$ strictly between $C_3$ and $B_1$, and $U$ and $T$ in the interiors of the two boundary arcs of the original lens. Each endpoint belongs to the other defining disk of that lens. At $U$ the relevant constraints are the disk centered at $C_3$ and the zero-slant cut half-plane. At $T$ they are the disks centered at $S$ and $B_3$, where $S$ is the point on $CB$ in Definition 9. In each pair let $a,b$ be the outward normals in counterclockwise order. With $n$ the right normal to $T-U$, the verifier checks $a\times b>0$, $a\times n>0$ and $n\times b>0$. Thus $n$ is a positive combination of the active outward normals at each endpoint. Each corresponding intersection lies in the supporting half-plane through $UT$, and the endpoints belong to the respective intersections by construction. The chord supports their convex hull. This test matters because another slant could call for a circular piece at this join. For the six arcs the verifier also checks that the ordered radii have positive determinant and positive dot product.

One can verify convexity directly for these slants. The code checks positive turns at vertices 0, 2, 3, 5, 6, 7, 9, 10 and 12. The joins at 1, 4, 8, 11 and 16 are perpendicular feet, and 13 is the constructed tangency. At 14 the image map in the local contact coordinates is $(u,v)\mapsto(-u,-v)$, hence its derivative at $(0,0)$ in plane coordinates is minus the identity. At 15 the image of the tangent join at 13 remains tangent under the differentiable contact map. The square roots defining these local coordinates have positive radicands at the joins, and the tangent dot products are positive. The only noncircular curved piece has positive curvature and negative horizontal speed, as verified below, so its turn lies in $(0,\pi)$. The sum of the corner turns and the six circular turns is positive and less than $3\pi$. The total turn, a multiple of $2\pi$, is therefore exactly $2\pi$. A closed curve with that nondecreasing tangent angle bounds a convex set: relative to any fixed tangent, the signed height first increases and then decreases to its initial value over a full circuit. Each tangent therefore supports the curve.

## Area and error bounds

Let $P$ be the polygon through the constructed vertices, with the chord from $W$ to $\gamma(1)$ in place of the image curve. For a unit arc with half-chord length $u$, its signed area correction is $b(u)=\arcsin u-u\sqrt{1-u^2}$. The preceding arc signs give

$$
 A(\sigma)=\operatorname{area}(P)+\sum_{j=1}^6 b(u_j)
 +\frac12\int_0^1(\gamma(t)-W)\times\gamma'(t)\,dt .
$$

This follows from Green's theorem. Translating by $W$ makes the integral on the replaced straight chord zero. The last integral is along the continuous image curve, including both endpoints.

There are 128 equal integration cells. Let $F$ be the integrand including the factor $1/2$, $m$ a cell midpoint, $h=1/256$ its half-length, and $N=24$. Real Arb series at $m$ give $c_j=F^{(j)}(m)/j!$. A second evaluation, replacing the constant coefficient $m$ by the whole interval $[m-h,m+h]$, gives an interval $C_N$ enclosing $F^{(N)}(t)/N!$ throughout the cell. All divisions and square roots on the chosen branch yield finite series there. Taylor's theorem, odd-term cancellation, and the even exponent $N$ give the enclosure

$$
 \int_{m-h}^{m+h}F(t)\,dt\ \in\ 2h\left(\sum_{0\le j<N,\;j\ {\rm even}}
 \frac{c_j h^j}{j+1}+\frac{C_N h^N}{N+1}\right).
$$

The series for the coordinates retain terms through degree $N+1$ to allow differentiation. A fifth-order Taylor enclosure of each of $\gamma'$ and $\gamma''/2$ also checks $\gamma'_x<0$ and $\gamma'\times\gamma''>0$ on every cell. The verified coordinate formulas, their signed areas, and all comparisons use ball arithmetic at 192-bit precision. The displayed rational ceiling is compared directly against the area ball.

For the local-minimum statement the verifier evaluates the same branch on the full slant interval $[s-10^{-18},s+10^{-18}]$. The formulas are continuous there. Each endpoint, evaluated separately at its exact rational slant, has area more than $6\times10^{-42}$ above $A(s)$. The extreme value theorem puts a minimum of that closed interval in its interior. This argument gives existence and the bracket. It does not establish a global optimum over slants.

## Prior bounds

Gonzalez certified the Gibbs construction at $1.5494^\circ$, reporting a margin of $9.3\times10^{-12}$ below the printed ceiling and a numerical estimate near $0.84409359438649$. Comparing only against the printed ceiling would overstate what changing the slant achieves. The two-sided area difference above compares the actual covers. [Gonzalez, §7](https://f-keys.com/papers/pdf/rigorous-areas-classical-lebesgue-universal-covering.pdf) · [Archived certificate](https://doi.org/10.5281/zenodo.21701519)

The December 2, 2026 search included arXiv, Zenodo and GitHub. On the lower side, Mishra gives $0.8344$, Tomar gives a kernel-checked $0.8366$, and Eren reports $0.8368$. These lower bounds play no role in the upper certificate. [Mishra](https://arxiv.org/abs/2608.30538) · [Tomar](https://doi.org/10.5281/zenodo.24644666) · [Eren](https://doi.org/10.5281/zenodo.23711421) · [Search report](prior-work.md)

A separate October deposit asserts $L\le0.844093$ in Theorem 3. Its proof gives neither the dimensions of the six trims in (6) nor an argument that every diameter-one set fits after trimming. There is a direct obstruction if one interprets the trims as six congruent cuts with rotational symmetry. A convex cover invariant under rotation through $60^\circ$ contains a translated equilateral triangle of side one. Rotate that triangle through $0,120,240$ degrees around the symmetry center. Its three translations average to zero when the reference triangle is centered at its centroid. By convexity the cover contains the centered triangle, then its $60^\circ$ rotation, hence their regular hexagonal hull of area $\sqrt3/2$. The October value is a competing claim whose universality argument we could not verify. [López Miranda, §4](https://doi.org/10.5281/zenodo.23535128)

## Reproduction

The primary verifier uses Python and `python-flint==0.9.0`. From this directory run

```sh
uv run --no-project --with python-flint==0.9.0 python -B certify.py
```

It checks the upper bound, the two-sided difference and the local-minimum bracket. Its two negative controls use the smaller putative ceiling $0.844093594386489758782$ at the new slant and the new ceiling at the reference slant. In both cases the entire area interval lies above the false ceiling.

Claude Opus 5.5 reviewed the geometric proof and primary verifier, including the corrected circle label, the four-endpoint contact tests, convexity and the signed Taylor remainder. The final verdict was **ACCEPT**. A separate Claude Opus 5.5 session wrote [a second verifier](quadrature.py) from Gibbs's public Java construction without reading the primary implementation. It uses forward-mode differentiation and validated Gauss–Legendre integration over complex balls, splitting the parameter interval into 64 pieces. Both verifiers use FLINT for outward rounding. The quadrature verified the three area comparisons independently, with 13 checks passing in total, including four false-bound controls.

```sh
uv run --no-project --with python-flint==0.9.0 python -B quadrature.py
```

The finite-difference and sampled Java checks printed by the second verifier are diagnostics. Its strict area comparisons use the continuous integral.
