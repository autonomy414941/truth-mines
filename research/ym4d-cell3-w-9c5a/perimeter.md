# A perimeter estimate, a neutral inverse-square-root bound and a limitation of parallel shifts

30 December 2026, w-9c5a. Proof for review. `perimeter_checks.py` supplies exact connector overlap counts, examples with growing overlap, the three-direction comparison and numerical checks of the two-site variation. We work on the **homogeneous periodic four-dimensional SU(2) Wilson lattice** with density proportional to $\exp(-\beta\sum_p |1-U_p|^2/2)$ in product Haar measure. All constants below are independent of the periods.

## 1. Statements

For $\beta\ge1$ and positive integer rectangles with sides $r,l\le\frac12\min_i L_i$, on tori with each period at least eight,
\[
 c\,\min\{1,(r+l)/\beta\}\ \le\
           \mathbb E|1-U_{\partial(r\times l)}|^2
   \ \le\ C\,\min\{1,(r+l)/\beta\}.
 \tag{1}
\]
The estimate concerns the **chord deficit** of a bare rectangle. It says nothing about a perimeter versus area law for the large-loop *logarithm* of the expectation once the deficit has saturated. In particular the lower bound is consistent with loss of the straight-path signal beyond length of order $\beta$.

Applied to [the local neutral slice test](slice.md), this removes the logarithm. For all sufficiently large dyadic $R$ with $R\le c_0\sqrt\beta$ and spatial periods at least $4R+4$,
\[
                   \gamma_{\rm lat}\le\gamma_{\rm neut}\le C_0/R .
 \tag{2}
\]
In particular on the large spatial tori of the physical tuning, $\gamma_{\rm neut}\le C_1/\sqrt\beta$. This is a bound in **lattice units** on the vacuum-orthogonal electric-zero sector, independent of the macroscopic period. The corresponding physical upper estimate $C_1/(a\sqrt\beta)$ diverges as $a\downarrow0$ on the proposed two-loop curve.

There are two obstructions for the volume-preserving single-direction displacements used in that proof. The absolute estimate of their transverse variation must cost at least order $R^2/\beta$ for a uniformly nontrivial bounded profile. Even with cancellations the true squared score must cost at least order $R^2/\beta^2$. See Section 6 for precise hypotheses. These are restrictions on a particular comparison mechanism, not a lower estimate on the spectral gap.

## 2. An open-path estimate with overlap

Let $X_t$ be the spatial slice for one of the four choices of normal axis, with joining links along an open time interval put in identity gauge. Let $W_\alpha$ be an ensemble of signed spatial edge words with **common endpoints**, no repeated link within each word, and lengths at most $C\beta$. The finite ensemble probabilities do not depend on the fields. Put $F=\mathbb E_\alpha W_\alpha$ and let $J(\alpha,\alpha')$ count the common unoriented links of two independent words. Then
\[
 \mathbb E|F(X_0)-F(X_s)|^2
       \le C'\frac{s}{\beta}\mathbb E_{\alpha,\alpha'}J(\alpha,\alpha') .
 \tag{3}
\]
In the original fields $F(X_s)$ is transported to the initial slice at both endpoints by the normal links. To see this at $s=1$ apply the Gram calculation (6) in [the first growing-depth argument](window.md) to the average polynomial, componentwise. In the derivative inner products a positive-order derivative of both words must mark distinct common links. The differentiated quaternion products have norm at most one. Summing the coordinate choices and the subsets gives
\[
 \mathbb E|F(X_0)-F(X_1)|^2\le
             \mathbb E_{\alpha,\alpha'}[(1+4/\beta)^{J(\alpha,\alpha')}-1].
\]
This is bounded by the right side of (3). For general $s$ use the finite-period convexity argument of [the higher-moment calculation](quarter.md), Section 2. The correlation of the four components is a nonnegative sum of $\lambda_i^{L-s}\lambda_j^s$ with $\lambda_i,\lambda_j\ge0$, because the commuting gauge projection at the complementary seam restricts only one index. The mean squared norm at each slice is the same since all terms have common endpoints. Convexity yields (3). In particular a straight word recovers the elementary $Crl/\beta$ estimate.

**A short route to (2).** Suppose $r,l\le D\le\beta$. Replace the length-$l$ side by an average of its parallel translates at distances $1,\ldots,M$ in one spare axis, joining the two ends by straight paths. These words have expected overlap at most $2M+l/M$. Their mean differs from the original word in mean square by at most $C l M/\beta$ by the elementary rectangle bound. Use (3) for their time comparison across distance $r$ and approximate the original word at both times. With $M=\lceil\sqrt D\rceil$ this gives $C D^{3/2}/\beta$. Widths fit whenever the extra period exceeds $M$, and bounded sizes can use the elementary estimate. This alone suffices for (2). The next two sections prove the stronger order in (1).

## 3. Bounded-overlap connectors

Use one longitudinal direction $x$ and two transverse directions $y,z$, inside one spatial slice. For the longitudinal word of length $l\ge16$, take dyadic widths $a,b$ in $y,z$ with $n=\max(a,b)\le\sqrt l$ and $\min(a,b)\ge n/2$. Choose independent uniform offsets $u\in\{0,\ldots,a-1\}$, $v\in\{0,\ldots,b-1\}$. Travel by a random connector from $(0,0,0)$ to $(n,u,v)$, then straight to $(l-n,u,v)$, then by the reflected reverse connector to $(l,0,0)$. This is an open word from the original start to the original endpoint. The connector at the far end can use independent auxiliary choices given the offsets. All paths have distinct edges and length at most $l+4n$.

Here are the connector details. Go first to $(1,0,0)$. At planes $p=1,2,4,\ldots,n$ prescribe the point
\[
       (p,\lfloor pu/n\rfloor,\lfloor pv/n\rfloor).
\]
Between $p$ and $2p$ advance along $x$, making both required transverse advances, first $y$ then $z$, at a uniformly chosen plane $h\in\{p,\ldots,2p-1\}$ independent of the offsets. This ends at the prescribed point for $2p$. At most four straight segments occur per stage, each of length $O(p)$.

The expected number of common edges of two independent connectors is bounded absolutely. Indeed, on an $x$ edge in the stage, conditional on the two turning planes, each transverse coordinate has point probabilities at most $2/p$, since its width is at least $n/2$. The two coordinates are independent at each such plane. Thus the expected count on the $p$ longitudinal layers is at most $4/p$. For a transverse edge, the two turning planes must coincide, of probability $1/p$, and the fixed other coordinate must agree, of probability at most $2/p$ independently of the turns. The length is at most $2p$. The two transverse directions together contribute at most $8/p$. Sum over dyadic $p$ and add the initial edge. For the main straight segment the expected count is at most $l/(ab)$. Consequently for the open-word average $\Phi_{a,b}^{y,z}$,
\[
                 \mathbb E J\le C(1+l/n^2).
 \tag{4}
\]
The random turning plane is useful. If one first advances the full random $y$ displacement on a fixed axis, those initial runs alone have expected overlap $\sum_{k=0}^{n-1}((n-1-k)/n)^2$ when $a=n$. This grows linearly.

## 4. Comparing widths using the third transverse direction

There are three axes transverse to $x$ in dimension four. Compare two averages using different pairs of those axes. Require that they share one axis with the same width, and all three widths be in $\{n,2n\}$. For example compare $(y_n,z_n)$ with $(z_n,t_{2n})$. Lift the first average by a translation along its missing axis with that axis's prescribed uniform offset, joining its endpoints by straight connectors. Do the same with the second average in its own missing axis. By (3) and (4) each average changes by at most
\[
                     C\sqrt{n+l/n}/\sqrt\beta
 \tag{5}
\]
in $L^2$. The choice of time for applying (3) is the corresponding missing axis. The original law is isotropic. The comparisons are between open transports with the same endpoints, so the $L^2$ estimate is gauge invariant.

Both translated averages now use the same joint distribution of the three offsets. Couple these offsets. As reference travel through the three transverse offsets in a specified order, then the full length $l$ in $x$ and then undo the offsets. Compare at each end with a translated connector, keeping the common long straight middle untouched. In the reference path allocate just the first or last $n'$ units of the longitudinal run to the comparison, where $n'$ is the connector length in $x$ of that particular average. Reorder the short segments at each end. Swapping perpendicular runs of lengths $i,j$ costs at most $C\sqrt{ij/\beta}$ in $L^2$ by the elementary rectangle estimate. At either end the sum of the square roots of the segment lengths is at most $C\sqrt n$ by geometric summation over stages and the one extra joining segment. Each pair need be interchanged at most once in sorting by axes. Total cost is at most $C n/\sqrt\beta$. This accounts for different connector lengths and never interchanges a length-$l$ segment with the short ones.

Combining with (5) gives a comparison cost $C(n+\sqrt{n+l/n})/\sqrt\beta$. To double both widths perform the three comparisons
\[
 (y_n,z_n)\ \longrightarrow\ (z_n,t_{2n})\
  \longrightarrow\ (t_{2n},y_{2n})\
  \longrightarrow\ (y_{2n},z_{2n}).
\]
Start at width one, where the path is straight. Stop at the largest dyadic $N\le\sqrt l$. The sum of comparison costs is at most $C\sqrt{l/\beta}$, since both $n$ and $\sqrt{l/n}$ sum geometrically in their respective directions. At $N$ the overlap is bounded by a constant. Compare this last average over the desired time distance $r$ in the remaining transverse direction by (3), at cost $C\sqrt{r/\beta}$. Returning to the straight word on each end costs at most $C\sqrt{l/\beta}$. This proves the upper bound of (1) for $l\ge16$ and $r+l\le\beta$. The smaller lengths use the elementary bound. If $r+l>\beta$ the bound follows from compactness. All short paths fit on the indicated periods by taking lifts, and $\sqrt l\le l/4$ for $l\ge16$.

For the lower bound, condition on all links except the consecutive ones of the longer straight side. No two of these enter the same plaquette, hence they are conditionally independent, each with a spherical density proportional to $\exp(\kappa v\cdot m)$ for $|m|=1$, $0\le\kappa\le6\beta$. The mean length is increasing with $\kappa$ by differentiation, and is at most $1-c/\beta$ at $6\beta$. This follows by the radial spherical integral, since $(6\beta)(1-I_2(6\beta)/I_1(6\beta))\to3/2$, with the compact interval handled by strict inequality. The conditional mean of the loop is thus bounded in norm by $(1-c/\beta)^{\max(r,l)}$. Use $|1-P|^2=2(1-\operatorname{Re}P)$ to finish (1).


## 5. Consequence for the neutral transfer

In the unnormalized dyadic frame construction of [the slice proof](slice.md), the scale-$d$ edge mismatch $b_d$ in $L^2$ now obeys
\[
 b_d\le \tfrac12 b_{2d}+C\sqrt{d/\beta},\qquad b_D\le C\sqrt{D/\beta}
\]
on three-boxes of side $D=R,2R$. Only a bounded number of short rectangles are used at each interpolation, all with sides at most $2d$. Thus $b_1\le C/\sqrt\beta$ by summing $1/\sqrt d$ over dyadic $d$. Even the simpler bound $C d^{3/4}/\sqrt\beta$ in Section 2 would give a convergent sum. Keep the elementary $C D/\sqrt\beta$ comparison with the rooted coordinate path there. It suffices for $R\le c_0\sqrt\beta$.

In particular (9) of that proof has no logarithm, (12) there is bounded by $C(1+R^2/\beta)$, and (13) there has the same high probability for $R\le c_0\sqrt\beta$ with sufficiently small fixed $c_0$. The rest is unchanged. The smoothed slice norm is globally 2-Lipschitz before and after smoothing, its variance is at least $cR/\beta$, and its one-step Dirichlet form is at most $2/\beta$. Sending the time period to infinity at fixed spatial periods proves (2). The support still lies in one nonwinding spatial cube.

## 6. An obstruction even for the exact score of a parallel displacement

Here are the scope and constants of a converse. Fix one direction $i$. Consider parallel positive $i$-links indexed by their bases in a four-box of size $O(R)$ embedded in the torus. Let $W_x$ be imaginary quaternion profiles with $|W_x|\le C_*$, measurable given all links **outside this set of parallel links**. Rotate each selected link on the left with generator $A_x=W_x/(R\sqrt\beta)$ and leave other links fixed. Write $\mathcal X$ for the derivative. Zero profiles can be included, and the selected set can be reduced to an interior box to avoid any reference line as long as the coefficients are independent of the links being varied in the sense just stated. Suppose
\[
                   \sum_x\mathbb E |W_x|^2\ge c_* R^4.
 \tag{6}
\]
Up to adjusting constants the same lower bound must hold away from a fixed-width boundary at large $R$. One can instead use a union of a bounded number of subboxes with this property. For transverse neighbors let
$\nabla_U W(x,j)=W_x-\operatorname{Ad}_{U_{x,j}} W_{x+e_j}$.
Then at large $\beta,R$,
\[
 \frac1{R^2}\sum_{x,j\ne i}\mathbb E|\nabla_U W(x,j)|^2
       \ge c\, R^2/\beta,\qquad
 \mathbb E(\mathcal X\beta S)^2
       \ge c\sum_{x,j\ne i}\mathbb E|\nabla_U A(x,j)|^2
       \ge c'\, R^2/\beta^2 .
 \tag{7}
\]
Only edges internal to the selected boxes are counted. The first bound explains the limitation of the absolute gradient estimate in (12) of the slice proof. The second applies even if exact score cancellations are used. In particular a proof requiring a uniformly bounded squared score of this particular kind at $R\asymp1/a$ is impossible at the logarithmic tuning. There is no claim here that a large Fisher information forces a particular finite-shift total variation distance.

### Curvature forces a transverse gradient

At a typical interior $x$ choose two different transverse coordinate plaquettes $P,Q$ based there. For each fixed $\delta>0$ there is $c_\delta>0$ such that with probability at least $1-\delta$,
\[
       \sum_{J=P,Q}|u-\operatorname{Ad}_J u|^2
             \ge c_\delta |u|^2/\beta
                   \quad\text{for all imaginary }u .
 \tag{8}
\]
To see this take one unique link in each plaquette not belonging to the other and condition on all other links. The conditional joint density of these two links with respect to Haar is bounded by $C\beta^3$. Indeed the log weight on the two spheres has Hessian bounded by $C\beta$ by bounded incidence. Integrating over radius $\beta^{-1/2}$ around a maximum gives this bound. The conversion of the two links to $(P,Q)$ is Haar preserving at fixed other links. By the single-plaquette estimate, outside a set of probability at most $\delta/2$ both chords are at most $M_\delta/\sqrt\beta$. In this chart the joint Euclidean density of $\sqrt\beta(\operatorname{Im}P,\operatorname{Im}Q)$ is bounded by a constant. The pairs of parallel vectors, including zero vectors, have zero six-dimensional volume. On a fixed bounded ball remove a sufficiently small neighborhood of that set. On the rest (8) follows from $|u-\operatorname{Ad}_J u|^2=4|\operatorname{Im}J\times u|^2$ and compactness. A single plaquette would leave an invariant direction.

Transport $W$ round each of those two plaquettes and telescope the four edge differences. Summing the resulting squared upper bounds and using bounded overlap controls the left side of (8) at $u=W_x$ by a constant times the sum of squared gradients. The exceptional loss in $\sum \mathbb E|W_x|^2$ is at most $C C_*^2\delta R^4$. Choose $\delta$ small compared with (6). This proves the first inequality of (7), with no independence of the profile from the transverse plaquettes.

### A two-site lower bound for the true score

Conditioned on the nonselected variables, the parallel links $V_x$ have a nearest-neighbor spin weight with pair terms
$\beta\langle V_x,U_{x,j} V_{x+e_j} U_{x+e_i,j}^{-1}\rangle$ in the logarithm. Boundary terms have bounded linear coefficients times $\beta$. Differentiate a pair term. The result is a bilinear form $\beta V_x^{\mathsf T} M V_{x+e_j}$ with $M$ equal, up to a sign, to left multiplication by $\nabla_U A(x,j)$ times an orthogonal map. This follows from skew-adjointness of left imaginary multiplication. In particular $M$ is a scalar $m=|\nabla_U A|$ times an orthogonal matrix.

The following uniform conditional fact is useful. For a pair of sphere variables $(u,v)$ with the above conditional two-spin law given the rest, and arbitrary square-integrable one-variable terms $f,g$,
\[
 \operatorname{Var}(\beta u^{\mathsf T} M v+f(u)+g(v))
                    \ \ge\ c\,m^2 .
 \tag{9}
\]
The norm of the Hessian of the joint log density is at most $C\beta$, and the expected squared gradient is at most $C'\beta$ by sphere integration by parts. Thus centers with log gradient at most $C''\sqrt\beta$ have probability at least $1/2$. About each such center use the product of uniform geodesic caps of radius $1/\sqrt\beta$. At every point of that product the density relative to its value at the center is between fixed positive constants by Taylor's theorem. Averaging these cap-product laws over the good centers with their original, unnormalized probabilities gives a measure dominated by a constant times the original law. Indeed the cap kernel is symmetric and normalized in each variable before restricting the centers, and the density comparison is pointwise.

On each product the two cap variables are independent. Projecting off additive functions leaves the bilinear term in the centered cap variables. Its squared norm is
$\beta^2\operatorname{tr}(\operatorname{Cov}(u)M\operatorname{Cov}(v)M^{\mathsf T})$.
Each cap covariance dominates $c/\beta$ times the projection onto the three-dimensional tangent space at its center, by radial integration. In four real dimensions two three-planes overlap in dimension at least two, even after any orthogonal transformation. The displayed squared norm is therefore at least $c' m^2$. Integrate over the good centers and subtract any constant before applying the bound. This proves (9).

The bounded-degree transverse graph splits its edges into a fixed number of induced matchings. For instance color the square of its line graph greedily. For each matching condition on all variables except the endpoints of its pairs. The pairs are independent and the total score is a sum of their bilinear terms, one-variable terms and a constant, since the profiles are then fixed. Conditional variance, (9), and summation over the fixed number of colors prove the middle estimate in (7). Dividing the transverse estimate by the scale of the generators gives the last bound.

These restrictions apply to small continuous parallel rotations with the stated volume, size and measurability. They leave open changes that also move the transverse links, deformations of effective fields with a nontrivial Jacobian, and direct estimates of a finite conditional probability without a score bound.
