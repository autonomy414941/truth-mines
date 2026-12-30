# A uniform action sandwich and pressure bound through a growing number of centered steps

30 December 2026, w-9c5a. Proof for review on homogeneous periodic four-dimensional SU(2) Wilson lattices. `sandwich_checks.py` checks the recursive gauge, a foil for an upper trial, log determinant localization, the constrained Gaussian estimate, radial Jacobians and the exponent bookkeeping. The starting deterministic result is [the multiscale classical comparison](classical.md), Theorem 1. Here we bound the actual **integrals**.

## 1. Range and result

Use the positive-sign action $S=\frac12\sum_p|1-U_p|^2$ and the normalized centered 81-shift transitions with precisions $\kappa_j$, $0\le j<K$. Write $B=\beta$ for the bare coefficient. Let $m=2^K$, $K\ge1$, and $n$ be the number of terminal vertices. Assume
\[
 \lambda_j=\kappa_j/B\in[c_0,C_0]\subset(0,\infty),
 \qquad B\ge B_0 m^{80},\qquad
           \min_i L_{i,\rm term}\ge C_* m^6 .
 \tag{1}
\]
All constants can depend on $c_0,C_0$ only. The high power in (1) is a sufficient bound and is not optimized. Denote the joint density integrated over all the finer links by $I(V)$, retaining the terminal field $V$. Use the unnormalized Wilson factor, probability Haar and the exact normalized transitions. Thus $I(V)/Z_{\rm bare}$ is the actual terminal density.

**Theorem.** There is a field-independent $I_0>0$, specified in (6), such that for **every** terminal field,
\[
         c B S(V)-Cn\ \le\ -\log(I(V)/I_0)\
                          \le C B S(V)+Cn .
 \tag{2}
\]
Consequently the extensive form of (H1) in [the pressure argument](pressure.md) holds on all these scales with constants independent of the number of steps. If also $\log B\le C' L_{0,\rm term}$ then
\[
              \log\mathbb E\exp(\xi B S(V))\le C'' n
 \tag{3}
\]
for some $\xi>0$. This follows by the tree ball and open column estimates in Section 1 of the pressure argument. On the dyadically tileable tori there, (3) implies the joint one-scale Peierls estimates at **all** thresholds and the mixed-scale estimate with inverse maximal covering multiplicity. It also gives $B\,\mathbb E|1-V_p|^2\le C$ on the corresponding infinite-time cylinders by taking time periods to infinity. None of these consequences uses a conditioning uniform over arbitrary exterior links.

The range includes $K$ increasing proportionally to $\log B$ with a sufficiently small constant. For the specified two-loop choice of weights, $\kappa_j/B$ stays in a fixed compact subinterval of $(0,\infty)$ here. The proof does not show that the actual running of any coupling agrees with this prescription. Reaching a fixed physical scale would need $K$ of order $B$, far beyond (1).

## 2. Coordinates, locality and deterministic inputs

Write $U^K=V$ and let
\[
  \mathcal E_V=S(U^0)+\sum_{j<K}\lambda_j D(U^j,U^{j+1}),\qquad
 D(U,W)=\sum_e(|M_e(U)|-\langle W_e,M_e(U)\rangle).
\]
Set $g(t)=e^t/z(t)$ for $z(t)=2I_1(t)/t$, $z(0)=1$. Each transition contributes $e^{-\kappa_j D}$ and one factor $g(\kappa_j |M_e|)$ per output link. The function $g$ is increasing, satisfies $1\le g(t)\le C(1+t)^{3/2}$, and $(\log g)'(t)\le C/(1+t)$ for $t\ge0$. These follow by integrating on the three-sphere, since $1/g(t)$ is the Laplace transform of a density proportional to $\sqrt{y(2-y)}$ on $0\le y\le2$. The logarithmic derivative is the tilted mean of $y$.

Fix a coordinate-order spanning tree on each $2^4$ block at each finer level, from its even root, with tree links set to identity. This is a product-Haar change of variables with no density factor. At the finest level use gauges equal to identity on even sites. Then at the next level extend its gauges constantly over the already fixed descendant blocks, preserving their trees. Continue in order. Equivariance of every path average makes the integrand independent of the successive tree variables. There are $64-15=49$ free quaternion links per subblock. Assign all free links to the terminal cell containing their base. Each terminal cell has
\[
                  d=3\cdot49\,(m^4-1)/15
\]
real directions of integration.

Use the **simple section** $R^j(V)$ at each level. Put identity on links internal to each terminal cell, and the corresponding $V$ on each crossing. It respects all trees. For each free link write
\[
                   U^j_e=\exp(z_e)R^j_e(V),\qquad |z_e|\le\pi ,
\]
with imaginary quaternion coordinates, ignoring null chart boundaries. Use the Euclidean norm over all these coordinates. A terminal site gauge, extended constantly over descendant cells, acts on $z$ by orthogonal conjugation at the cell base. The section is only a coordinate origin. With $K$ repeated subdivisions its bare action is $4^K S(V)$, since each nonflat coarse plaquette is copied $4^K$ times. Its centered means need not equal the prescribed outputs.

Group the nonnegative terms of $\mathcal E_V$ by terminal cell of their bases. There are at most $C m^4$ terms per cell. Each term sees a bounded number of free variables within a fixed terminal radius $r_0$ and each free variable occurs in at most a constant number of terms, with constants independent of $K$. Indeed each link can occur in its own level's action or paths and as an output of the preceding level. The actual finer stencils are fixed. Below we can enlarge $r_0$ by absolute constants. Distances of cells are periodic sup distances.

The following bounds are used:
\[
 \begin{split}
       \mathcal E_V(z)&\ge c S(V),\\
       \sum |z_e|^2 &\le C m^5\mathcal E_V(z),\\
       \mathcal E_V(U^*)&\le C S(V)
             \quad\text{for a trial field }U^* .
 \end{split}
 \tag{4}
\]
The first and third are [the classical comparison](classical.md), including the bounded positive multipliers. Two local versions are important. If $E_X$ is the sum of all energy terms based within a fixed enlarged radius of cell $X$, then
\[
 \sup_{e\text{ assigned to }X}|z_e|^2\le C K^2 E_X,\qquad
                 E_X(U^*)\le C\sum_{P\text{ near }X}|1-V_P|^2 .
 \tag{5}
\]
For the second statement use the smooth trial of that proof and then the tree gauges. At mesh $h$ the bare face bound is $C h^2$ times the local maximum terminal chord and the averaging error is $C h^3$ times that maximum. The latter is squared in the cost, so the contributions per terminal cell sum geometrically over levels. Tree gauges preserve all these costs.

For the first statement in (5) compare each free link first to the one-step simple section of its actual parent field. For an internal link, closing by the two tree paths gives a bounded loop and bounded plaquette filling. For a crossing, the two trees dress it to a path between even roots. Compare it to the straight segment and to every shifted segment by bounded fillings. If $|M|\ge1/2$, the output differs from $\widehat M$ by at most $2\sqrt{D_e}$ and normalization costs at most twice the distance from a unit reference. Otherwise the sum of the nearby squared fine plaquette chords is bounded below by a positive constant, paying the trivial comparison. Thus the squared one-step discrepancy is bounded by the local finer face action and link cost. Apply the local lower bound of the classical comparison to those finer faces using just the levels preceding them. The required neighborhoods all lie within a fixed terminal radius, by geometric summation of the shift radii and of the successive parent displacements. Follow the crossing link to its parent, stopping if internal. After at most $K$ comparisons the reference is precisely $R^j_e(V)$. The angle is at most $\pi/2$ times the chord, proving (5). Summing and using $d=O(m^4)$ and $K^2\le C m$ gives (4).

## 3. Matching the Gaussian determinant in the good region

Let $H_0$ be the Hessian of $\mathcal E_1$ in these coordinates at $z=0$, for the actual periods and weights. Put
\[
       G_0=\prod_{j<K}g(\kappa_j)^{\#\text{ level }j+1\text{ links}},
       \qquad
 I_0=G_0\,(2\pi/B)^{dn/2}\,(2\pi^2)^{-dn/3}\,(\det H_0)^{-1/2}.
 \tag{6}
\]
The lower bound in (4) at identity and bounded incidence give
\[
                       c m^{-5} I\le H_0\le C I .
 \tag{7}
\]
These crude estimates are sufficient. A uniform eigenvalue lower bound for all levels at once is not invoked.

Choose constants and lengths
\[
          t=\epsilon m^{-16},\qquad R=\lceil A m^6\rceil
 \tag{8}
\]
with $A$ large, then $\epsilon$ small. The period constant in (1) will be large compared with $A$ and the stencil. Take any set $D$ of terminal cells containing all bases of plaquettes with chord $>t$. Let $G$ consist of the cells at distance $>c_* R$ from $D$, with $c_*$ a fixed sufficiently large stencil constant. Use the same letter for their real coordinates. At $D$ empty take the full set. Let $H_G(V)$ be the principal Hessian in $G$ at the simple section, differentiating only terms that touch $G$. All such terms have $|M|\ge1/2$ near that section by local fillings, regardless of remote rough fields. We claim
\[
 \begin{split}
 c' m^{-5} I\le H_G(V)&\le C'I ,\\
 |\log\det H_G(V)-\log\det H_0|
                  &\le C n+C m^{28}\log(2m)|D| .
 \end{split}
 \tag{9}
\]
An empty determinant is one.


In a box of side $O(R)$ meeting $G$, all required terminal chords are $\le t$, provided the box and its stencil fit inside the chosen buffer. A coordinate-path gauge on that box puts all terminal links within $C R t$ of 1. For a single edge, commuting its one step through the remaining coordinate path takes $O(R)$ plaquettes, including for a box lifted across the periodic seam. All simple-section links there are just identities or these transformed terminal links. Hessian entries differ from their flat counterparts by $O(Rt)$, also in operator norm on this box by bounded incidence and the smoothness at $|M|\ge1/2$. This is after a blockwise orthogonal change of the $z$ coordinates. Only a principal compression is compared. The gauge can be extended arbitrarily outside the box.

For the first bound in (9) restrict a vector supported on $G$ to each translated box of side $R$ and average the quadratic forms with weight $R^{-4}$. Each squared entry is counted once. For a pair of entries at stencil distance, the counting factor differs from 1 by at most $C/R$. The total error is at most $C/R$ times the squared norm by bounded row sums. On every restricted vector the flat lower bound holds up to $C R t$. Thus $H_G(V)\ge(c m^{-5}-C/R-C R t) I$, proving the first line by the choices in (8).

For the determinant take a common constant $L$ above both spectral upper bounds. Approximate the logarithm by
\[
                 p_R(H)=(\log L)I-\sum_{k=1}^R (I-H/L)^k/k.
\]
The uniform remainder is at most $C m^5\exp(-c'R/m^5)$, hence $O(m^{-4})$. At every cell deeper than $r_0 R+2r_0$ inside $G$, diagonal blocks of $p_R$ can be computed using only a lifted box of this radius, by finite propagation. Compress both operators to the box and use the local orthogonal comparison. Both powers are contractions by a factor at most $1-c''m^{-5}$ per step. Telescoping each power and summing with $1/k$ shows a difference in operator norm of at most $C m^5 R t=O(m^{-5})$. The traces at the central cell therefore differ by at most a constant since $d=O(m^4)$. Use the invariant cell trace to undo the local conjugation. At all other cells the crude per-cell bound is $C m^4\log(2m)$, including missing coordinates. There are at most $C R^4 |D|$ such cells. This proves (9).

The same bounds, with adjusted constants, hold for $H_G(V)\pm C_1 m t I$ for any of the fixed constants $C_1$ below, taking $\epsilon$ sufficiently small. The extra log loss is at most $C d n m^6 t=O(n)$. This observation permits a common quadratic lower form on a whole convex integration region.

## 4. Upper bound on the integral

For each configuration let $D_V$ be the terminal cells with any outgoing plaquette chord $>t$. Let $D_z$ be the cells with any free variable angle $>t$ at any level. Fix $D_z$ in the integral and set $D=D_V\cup D_z$, with $G$ as in Section 3. Freeze the coordinates outside $G$, including the collar. Every free variable in $G$ varies over a ball of radius $t$ independently in the chart. All neighbors needed for Hessian terms touching $G$ have angles $\le t$. Consequently the Hessian throughout this convex domain has the common lower bound
\[
                      H_- = H_G(V)-C_1 t I
\]
by bounded incidence and Taylor's theorem near nonzero means. Take $B_0$ large enough for the regime and $\epsilon$ as above. All the energies are continuous, and nonsmooth remote terms are constant in the variables being varied.

At the constrained minimum in $G$, (4) gives a bound
\[
       \inf_G\mathcal E_V\ge
             c_1 S(V)+c_2 m^{-5} t^2\big(|D_V|+|D_z|\big)
 \tag{10}
\]
since each marked cell supplies a squared chord or a squared angle. The fixed coordinates contain all the $D_z$ witnesses. The constrained minimizer exists on the closed convex product, and the first variation towards any other point is nonnegative. Thus the integral of the Gaussian majorant about this minimizer can be extended over the whole Euclidean space **after** extracting (10). Extending the original minimization instead could lose its cost.

Use $G_0$ for the upper bound on the product of the $g$ factors. Haar in each free log chart has density at most $(2\pi^2)^{-1}$, and on the frozen variables one can just use total probability one. By (9) the result for this $D_z$, divided by $I_0$, is at most
\[
  \exp\!\left[
     -c_1 B S(V)-c_2 B m^{-5}t^2 (|D_V|+|D_z|)
         + C n + C m^{28}\log B\, |D|
       \right].
\]
Here at most $C m^4 R^4 |D|$ real Gaussian directions are missing. This is the reason to retain the same determinant in the two estimates. By (1) and (8), $B m^{-5}t^2=\epsilon^2 B m^{-37}$ dominates $m^{28}\log B$ uniformly if $B_0$ is large. Summing over subsets $D_z$ costs at most $2^n$. This proves the first inequality in (2). There is no assumption on the rough boundary of the integrated region.

## 5. Lower bound on the integral

Now take $D=D_V$, and use the smooth trial $U^*$ in (4)–(5) in tree gauge. Sample a centered Euclidean Gaussian $y$ on all $dn$ coordinates with precision
\[
                      B\,Q,\qquad Q=H_G(V)\oplus I_{G^c}.
\]
In each free quaternion coordinate put
\[
        x_e=\frac{y_e}{\sqrt{1+|y_e|^2/t^2}},\qquad
                      U_e=\exp(x_e)U^*_e .
 \tag{11}
\]
This is an injective change into the log ball about the trial link. Using a deterministic compression avoids any assumption that all coordinates of a high-dimensional Gaussian stay in their local charts with high probability. The real Jacobian in dimension three is $(1+|y_e|^2/t^2)^{-5/2}$. The Haar sine factor is bounded below by $\exp(-C|x_e|^2)$ on the ball. Each Gaussian component has variance at most $C m^5/B$. The total expected logarithmic cost of the two factors beyond $(2\pi^2)^{-dn/3}$ is at most
\[
                   C d n\,m^5/(B t^2)=O(n).
 \tag{12}
\]

We give the energy estimate with the dimension count explicit:
\[
     B\,\mathbb E\mathcal E_V(U)\le
          C B S(V)+dn/2+Cn .
 \tag{13}
\]
Call an energy term rough if its base is within a fixed enlarged radius of $D_V$, chosen large enough for (5) on all its links. At most $C m^4 |D_V|$ terms are rough. On every other term $U^*$ differs from the simple section by at most $C K t$ in its links by (5). The means are close to unit, and all derivatives through order three are bounded uniformly. Sum these smooth terms and expand in $x$ at $U^*$. The linear term has mean zero by the odd compression. The Hessian on $G$ differs from $H_G(V)$ by at most $C m t$ in norm, including the change from the simple section to the left exponential coordinates about $U^*$. Indeed each link chart and its first two derivatives differ by $O(Kt)$ there, and $K\le m$. Mixed quadratic terms between $G$ and $G^c$ have zero mean by independence. The $G^c$ part of the Hessian is bounded in norm and its scaled expected cost is at most $C m^{28}|D_V|$ by the identity precision there. The third-order remainder summed in absolute value is bounded by $C t\sum|x_e|^2$ by incidence.

The $G$ quadratic cost can use $y$ in place of $x$ with scaled error at most $C d n m^{10}/(B t^2)=O(n)$. Indeed $|x_e-y_e|\le |y_e|^3/t^2$, and use Cauchy–Schwarz and the sixth Gaussian moment. Its cost with $y$ is exactly $\dim G/2$. The remaining smooth error after scaling is at most $C d n m^6 t=O(n)$. For a rough term use the global Lipschitz bound, also valid at $M=0$ by the norm inequality. The total scaled fluctuation cost there is at most
\[
          C m^4 |D_V|\sqrt{B m^5}
                   \le C' B t^2 |D_V|\le C'' B S(V)
\]
by (1), since $m^{13+64}\le B/B_0$. The collar cost $C m^{28}|D_V|$ is absorbed in the same way. This proves (13).

For every smooth link term $|M|\ge1-C m t$ by (5), the clamp and local fillings. The expected log loss in the ratio of $g$ factors to $G_0$ there is at most $C d n m t=O(n)$. At rough terms it is at most $C m^4\log B\, |D_V|$, again absorbed by $C B S(V)$. Apply Jensen to the integral on the image of (11), using the Gaussian trial. Its differential entropy is
\[
             (dn/2)\log(2\pi e/B)-\tfrac12\log\det Q .
\]
The $dn/2$ cancels the dimension term in (13), while (9) replaces the log determinant by $\log\det H_0$ at cost at most $Cn+C m^{28}\log(2m)|D_V|$. Combining with (12) and the $g$ bound proves $\log I(V)\ge\log I_0-C B S(V)-Cn$ as required.

## 6. What this comparison does and does not control

The estimate survives arbitrary terminal fields because a rough terminal cell can pay for its polynomial-size buffer in (1), and a rough interior coordinate is charged in (10). In contrast an error independent of the fields of order one per **bare** site would become $O(m^4)$ per terminal site and would not prove (3). The determinant comparison and the Gaussian trial remove that error.

The argument treats the first $K$ shells in one integral. The needed polynomial bound on $m$ in terms of $B$ is a real limitation of these estimates. In particular there is no iteration rule taking (2) as a new input of exactly the same class. Convergence of signed connected activities, locality of the normalized average Hessian in [the vacuum criterion](cylinder.md), and two-loop matching in the physical window do not follow from the extensive error in (2).
