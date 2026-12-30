# An action sandwich up to the fourth power of the stride times a polynomial in depth

30 December 2026, w-9c5a. Proof for review. This improves [the earlier action estimate](sandwich.md) for the actual normalized 81-shift hierarchy on the homogeneous periodic 4D SU(2) Wilson lattice. We use the two pathwise inequalities in [the classical comparison](classical.md) and the interpolation idea from [the moderate-deviation calculation](deviations.md). We choose the **tree coordinates** themselves differently. This permits local spectral estimates at polynomial cost in $1+K$. To integrate the nonlinear error we retain the cancellation of a cubic tensor contracted with a color-invariant covariance.

## 1. Result

Put $m=2^K$, $k=1+K$, $K\ge1$, $B=\beta$, $c_0\le\lambda_j=\kappa_j/B\le C_0$ with positive fixed endpoints. Write $n$ for the terminal volume, $S=\tfrac12\sum_p |1-U_p|^2$, and
\[
  \mathcal E=S(U^0)+\sum_{j<K}\lambda_j\sum_e
      \big(|M_e(U^j)|-\langle U^{j+1}_e,M_e(U^j)\rangle\big).
\]
Use probability Haar and the exact normalized spherical transitions with weights $2^{-4-|z|_1}$ and uniform independent shortest connectors. Let $I(V)$ be the density integrated up to terminal $U^K=V$, including the unnormalized bare factor $e^{-B S(U^0)}$. The integral over $V$ is the bare partition function.

**Theorem.** For some constants $C,p<\infty$ depending only on $c_0,C_0$, assume
\[
           B\ge C m^4 k^p,\qquad \min_i L_{i,\mathrm{term}}\ge C k^p .
 \tag{1}
\]
Then for a common positive constant $I_0$ specified in (9), for every terminal $V$,
\[
           c B S(V)-C'n\ \le\ -\log(I(V)/I_0)\
                                 \le C' B S(V)+C'n .
 \tag{2}
\]
In particular for every fixed $\alpha<1/4$, strides $m\le B^\alpha$ are included for sufficiently large $B$ with the stated period margin. If $\log B\le C'' L_{0,\mathrm{term}}$, the pressure conclusion of [the pressure argument](pressure.md) gives
\[
              \log\mathbb E e^{\xi B S(U^K)}\le C''' n
 \tag{3}
\]
for a fixed $\xi>0$. On the indicated dyadically tileable tori that proof gives joint Peierls bounds with weight $B u^2$ at **all** thresholds and with the inverse maximum covering multiplicity for mixed depths. At the two-loop *chosen* kernel precisions the compact ratio hypothesis holds throughout this window. This proves an extensive (H1) in the stated range. Condition (1) still limits the depth to a constant times $\log B$.

### Convention on powers in the proof

Write $P$ for a positive quantity bounded by $C k^a$ with fixed finite exponent $a$, allowed to increase from line to line. These quantities do not include any positive power of $m$ or $B$. All volume costs are displayed separately. We choose an inverse polynomial threshold $s$ and a polynomial collar width $W$ below. We use $P$ also for fixed powers of $W$ after it has been chosen. The estimates involving the choice of $s$ will be independent of $1/s$. We specify the order of choices in Section 7. The exponent in (1) is not optimized.

## 2. Triangular coordinates and their deterministic control

### Reference links

For fixed $V$ take the smooth trial connection from the upper half of Theorem 1 of the classical comparison, sampled in consistent frames on all dyadic subdivisions. Denote its links by $R_j$, with $R_K=V$. A coarse reference link equals the product of the two straight reference halves. At spacing $h=2^j/m$, on a bounded terminal patch with largest terminal chord $q$, the reference plaquettes have chords at most $C h^2 q$, using a fixed enlargement for $q$. On any box of terminal side $T$ admitting a lift there is a common gauge in which all reference links on the box satisfy
\[
                 |R_j-1|\le C(1+T) h q .
 \tag{4}
\]
Indeed put the smooth connection in radial gauge about a point in the box. The radial integral formula bounds the potential by the diameter times the curvature bound. We only need radial gauges on lifted boxes, with no global trivialization of a torus bundle. The total reference energy is at most $C S(V)$. These properties are used also for rough $V$, except that small-link estimates are applied only where $(1+T)q$ is small.

### A linear prescription of the tree values

At an actual finer link write $U^j_e=\exp(z_{j,e})R_{j,e}$, with a left imaginary vector at its base. Put $z_K=0$. Define $\mathcal I_j$ from coarse to fine link vectors as follows. For a fine $\mu$-edge starting at $2y+\varepsilon$, $\varepsilon\in\{0,1\}^4$, take one half the average of the parallel coarse $\mu$-vectors at $y+b$, $b_\mu=0$ and $0\le b_\nu\le\varepsilon_\nu$ for $\nu\ne\mu$. Each is transported to the fine base from $2(y+b)$ using the adjoint of a fixed bounded coordinate path in $R_j$. More precisely the path product goes from the fine base to the indicated even vertex. For the second half on the unshifted coarse edge use the reverse first half as the path. The row sum of the positive coefficients is $1/2$, the column sum 8. On link $\ell^p$ norms,
\[
                         \|\mathcal I_j\|_{p\to p}\le16^{1/p}/2 .
 \tag{5}
\]
These maps are equivariant for arbitrary simultaneous changes of reference and actual site frames, consistently restricted at even vertices.

In each $2^4$ block use the coordinate-order tree rooted at its even site. Impose
\[
               z_j=\mathcal I_j z_{j+1}+r_j,
                    \qquad r_{j,e}=0\quad\text{on tree links}.
 \tag{6}
\]
Take the remaining $r_{j,e}$ as independent integration coordinates. The prescription on tree links can be made **exactly** by site gauges. Start at the coarsest integrated level, after the coarser links are known. At each internal tree edge fix its target group element $\exp((\mathcal I_j z_{j+1})_e)R_{j,e}$. The site changes identity at the roots and determined along the tree carry the original tree links to these targets. Conditional on the tree links and the coarser layers, the other links retain product Haar under these multiplications. Apply the site changes also at the corresponding finer retained sites, extending arbitrarily on the others. The normalized joint weight is unchanged by covariance. Now integrate the redundant tree variables and descend. This is a Haar change of variables before including the weight. It is legitimate even though the prescribed group elements depend on the coarser variables.

On free links use principal logarithms, with the null boundaries immaterial. The change from free $z$ to free $r$ is triangular with unit determinant. The domain is given by $|z_{j,e}|\le\pi$ on free edges, a convex set of linear preimages of balls. On tree links $|z|\le\pi/2$ by (5), inductively. Free $r$'s lie in balls of radius $3\pi/2$. The Haar factor in each free triple is
\[
                  (2\pi^2)^{-1}\left(\frac{\sin |z|}{|z|}\right)^2.
\]
Assign each free variable to its terminal cell by the link base. The number of real coordinates per cell is
\[
                     D=3\cdot49(m^4-1)/15 .
\]
A $z$ row depends only on $r$ in a fixed terminal neighborhood, by the geometric sum of distances in (6). Group the terms of $\mathcal E$ by terminal cells in the same way, calling them $\mathcal E_x$. Each group sees $r$ only within a fixed radius, independent of $K$. Write $|r_x|$ for the second norm of **all** real entries assigned to $x$.

### A local converse

Let $E_x$ be the sum of the actual nonnegative energy terms in a fixed enlarged neighborhood of $x$. We claim that for an inverse polynomial $s_0$,
\[
    E_x\le s_0^2 \quad\Longrightarrow\quad
                          |r_x|^2\le P E_x .
 \tag{7}
\]
Here and in this local assertion enlarge the box by an absolute amount to include the inputs of each comparison. To see this, set $e=\sqrt{E_x}$. The local classical lower bound applied to **sets** of faces gives the second norm bound $C e$ for actual plaquette chords on every needed grid. The relative output chords to the normalized means have the same bound, since all needed means have length at least $1/2$ for small $e$. Terminal chords are bounded by $C e$, so the reference chord second norms at every level on a bounded patch are at most $C e$ by $h^2$ scaling and the $O(h^{-4})$ count.

Suppose the next coarser $z$ is small in fourth norm. Compare the actual field to $\tilde U^j=\exp(\mathcal I_j z_{j+1})R_j$, which agrees on the prescribed trees. Its product on each straight double edge equals $U^{j+1}$ exactly, by the chosen transports on the two halves. Its face chords have second norm at most
\[
                   C(e+\|z_{j+1}\|_4^2)
\]
on the local patch. Here is the verification. In the frame (4) with bounded $T$, the ordinary coarse linear curl of $z_{j+1}$ has second norm at most $C(e+\|z_{j+1}\|_4^2)$ by expanding the actual and reference face products. The reference link deviations have fourth norm $O(e)$ on this patch. Removing the transports in $\mathcal I_j$ costs at most $C e\|z_{j+1}\|_4$ in second norm by Hölder. The curl of the flat interpolation is one quarter the transverse interpolation of the coarse curls on faces, with the corresponding coarse face in the two longitudinal directions. This follows by differencing the two linear transverse averages, or by subtracting adjacent half-edge values. Its second norm is at most the original curl second norm by row sum $1/4$ and column sum at most 4. Expanding the resulting fine plaquettes proves the assertion.

For an internal edge, closing by the trees in the actual and predicted fields now bounds the discrepancy by fixed fillings of their face chords. For a crossing edge, dress it by the trees to a path between roots. Compare this path with the straight double link in each field. The actual double link differs from $U^{j+1}$ by a fixed local chord sum and the relative draw error. The predicted one is exact. The corresponding discrepancies in group links have second norm at most $C(e+\|z_{j+1}\|_4^2)$. For small values the predicted logarithm is small and the actual link is close to the prediction, so this bounds the free log differences as well. Consequently
\[
      \|r_j\|_2\le C(e+\|z_{j+1}\|_4^2),\qquad
      \|z_j\|_4\le\|z_{j+1}\|_4+C(e+\|z_{j+1}\|_4^2) .
\]
The norms here use nested patches, adding a fixed number of grid spacings when passing to the coarser inputs. Their total enlargement is bounded in terminal units. Start from $z_K=0$. For $e\le c k^{-2}$ with $c$ sufficiently small, induction gives $\|z_j\|_4\le C' k e$ and $\|r_j\|_2\le C'e$. Summing over $j$ proves (7). All constants in this proof are independent of the eventual collar width. It follows also that whenever $s\le s_0$,
\[
           \sum_x\min(|r_x|^2,s^2)\le P\,\mathcal E .
 \tag{8}
\]
This uses bounded overlap and the trivial bound on boxes with $E_x>s_0^2$.

## 3. The flat Hessian and stability in small boxes

Let $H_0$ be the Hessian of $\mathcal E$ at zero for $V=1$, $R_j=1$, in the free $r$ coordinates, using the actual periods and multipliers. Take the reference constant in (2) to be
\[
    I_0=\prod_{j<K}g(\kappa_j)^{\#\text{links at level }j+1}
          (2\pi/B)^{Dn/2}(2\pi^2)^{-Dn/3}(\det H_0)^{-1/2},
           \qquad g(t)=e^t/z(t).
 \tag{9}
\]
Only the first factors are indexed by $j$. The exact integrand before Haar factors is $e^{-B\mathcal E}\prod_{j,e} g(\kappa_j |M_e|)$. We use $g(t)\asymp(1+t)^{3/2}$, $g$ increasing, and $(\log g)'(t)\le C/(1+t)$, from the polar integral on the unit sphere of quaternions.

We have
\[
                          P^{-1} I\le H_0\le P I .
 \tag{10}
\]
The lower bound follows by linearizing (8). For the upper bound let $\mathcal I^0$ denote flat interpolation, $C_1$ the linearization of the actual centered link map and $T_1$ the unshifted straight sum. The linear energy consists of squared norms of the bare curl and $\sqrt{\lambda_j}(z_{j+1}-C_1 z_j)$. The flat curl bound used above gives $\|d z_j\|_2\le\|d z_{j+1}\|_2+C\|r_j\|_2$. Also $T_1\mathcal I^0=I$ and $\|(C_1-T_1)z_j\|_2\le C\|d z_j\|_2$ by bounded loop fillings. Summing gives the upper bound. These upper estimates hold even if an additive forcing in (6) is present on **all** edges instead of just the free ones. We use this when varying the transports.


### Local estimates with polynomial constants

We give details of the perturbative estimates to track the dimension factor in the next two sections. Work on any lifted box with side bounded by a polynomial in $k$ and include a fixed margin for each stencil. A statement about derivatives on such a box means the variables are extended by zero as needed in taking variations. All the following operator estimates allow principal compressions. In a common reference frame from (4), write $A_j=\log R_j$. For a small upper bound $\delta$ on the terminal chords and the cell second norms $|r_x|$ throughout the enlarged box, the following estimates hold for sufficiently small inverse polynomial $\delta$. They use a polynomial depending on the box size but no inverse power of $\delta$.

* As a linear function of free $r$, the whole list $z$ has norm at most $P$ from the second norm to the fourth norm and to the sup norm. This follows by (5)–(6), summing over at most $K$ levels. In particular each scalar $z$ row has Euclidean norm at most $P$.
* The reference logarithms have $\|A_j\|_4\le P\delta$. Their curls and the discrepancies $A_{j+1}-T_1 A_j$ have second norms at most $P\delta$ by (4), the reference curvature bound and the exact products on straight halves. In these estimates the number of elementary operations in one stencil is bounded independently of $m$.
* On the box the local energy terms can be written $\frac12\sum_\alpha F_\alpha^2$. Use the real coordinates of the quaternion differences at a bare plaquette, and of $\sqrt{\lambda_j |M|}\,(U^{j+1}-\widehat M)$ at a transition. These functions are smooth with bounded derivatives of each fixed order as functions of their finitely many **link** arguments close to identity. They vanish at the flat configuration with zero log variables. As a vector $F$ they satisfy
\[
    \|F\|_2\le P\delta,\qquad
    \|F'\|_{2\to2}\le P,\qquad
         \|F^{(a)}[u_1,\ldots,u_a]\|_2
                              \le P\prod_i\|u_i\|_2\quad(2\le a\le5).
 \tag{11}
\]
Primes here differentiate in $r$. The estimates for $a\ge2$ follow by Hölder using fourth norms on two linearized link arguments, sup norms on the others and bounded incidence at the link level. For the first derivative, a naive bound by the second norm of the whole list $z$ would not suffice. In the flat linear stencils use (10), writing
\[
          z_j=\mathcal I^0 z_{j+1}+r_j+
                               (\mathcal I_j-\mathcal I^0)z_{j+1}.
\]
The extra forcing has second norm at most $P\delta\|r\|_2$ by the fourth norm of the reference logs times that of $z$, since each transport is along a bounded path. The change from the flat first derivative of the local functions to the actual one has the same bound using the fourth norms of $A,z$ in the background. For $F$ itself the linear terms in $A$ are controlled by its curl and straight discrepancies, and the quadratic terms again by fourth norms. This proves (11).

We record the corresponding estimates along a path from the flat problem to these local data. Replace $A_j,r$ by $t A_j,t r$ for $0\le t\le1$, recalculating the linear map (6) with the reference transports from $\exp(tA_j)$. The reference links along this comparison need not be exact samples at intermediate $t$. The bounds in (11) on $F$ at this moving point and on its $r$ derivatives through order three hold for their first and second derivatives in $t$ with extra bounds $P\delta$ and $P\delta^2$, respectively. More precisely the bounds for each of those $t$ derivatives, without any additional factor for the value of $F$, are $P\delta^i$ at order $i=1,2$. To verify this, differentiating a transport in the interpolation produces a bounded sum with one or two factors of $A$. In the fourth norm the resulting linear maps on $r$ have norms $P\delta^i$ by (5) and the product rule over at most $K$ factors. In the flat first derivative estimate the differentiated forcing also has second norm at most $P\delta^i$ per unit input, by Hölder with at least one $A$ and one linearized $z$. The pure reference term of first order uses the stated curl and discrepancy bounds for $A$. Every second-order term in $t$ either has two small link factors, or comes from differentiating the interpolation as just bounded. This establishes the assertions. All estimates hold for a fixed set of local energy terms, or the union of such terms inside the comparison box.

In particular the Hessian $H(t)$ on the free variables of any such region differs from its flat counterpart in operator norm by at most $P\delta$, with first derivative at most $P\delta$ and second derivative at most $P\delta^2$. Its local third derivative as a trilinear form has norm at most $P$. For the third tensor of **one cell group** $\mathcal E_x$ we also need the Hilbert–Schmidt estimate
\[
      \|\mathcal E_x^{(3)}\|_{\rm HS}\le P\sqrt D,\qquad
      \|\partial_t\mathcal E_x^{(3)}\|_{\rm HS}
                                               \le P\sqrt D\,\delta .
 \tag{12}
\]
Indeed $F_\alpha''$ and $F_\alpha'''$ each have Hilbert–Schmidt norm at most $P$, being sums of boundedly many products of $z$ rows. The same holds with $P\delta$ for their $t$ derivatives. There are at most $C D$ scalar indices for the cell. In $\sum_\alpha F_\alpha' \otimes F_\alpha''$ use the **operator** norm bound for the first map on the index $\alpha$, and the Hilbert–Schmidt norm of the list of second derivatives. Permutations cost only a fixed factor. For $\sum_\alpha F_\alpha F_\alpha'''$ use Cauchy–Schwarz with $\|F\|_2$. The same estimates with a differentiated factor prove (12).

## 4. Local spectral and color cancellations

Let $G$ be a set of terminal cells with all needed neighborhoods up to width $W$ good in the sense that terminal chords and cell norms of $r$ there are at most a sufficiently small $s$. Consider the principal Hessian $Q$ in $G$ at this configuration. It only uses the smooth terms meeting $G$. Denote the principal compression of $H_0$ by $Q_0$. We will use $W$ polynomially large, independent of $1/s$. Smoothness is required in the neighborhoods even where a variable is frozen. Put
\[
       h_y^2=\sum_{p\ {\rm based\ at}\ y}q_p(V)^2+|r_y|^2
\]
in the good neighborhoods, and set $h_y=0$ elsewhere. Define $\delta_x$ as the maximum of $h_y$ within the comparison box of cell $x$, of polynomial side inside the collar. Then $\sum_x\delta_x^2\le P\sum_y h_y^2$ with the sums restricted to centers using these boxes.

First, $Q$ is positive with spectrum in $[P^{-1},P]$, with constants that can be taken twice the flat upper bound and half the flat lower bound of (10). Its cell range is bounded absolutely by the support rule in (6). To see the lower and upper comparisons, localize a vector by restriction to each translated terminal box of side $W_1$, and sum the forms divided by $W_1^4$. Each diagonal cell is counted with coefficient one. Each pair of cells at bounded range is counted with coefficient within $C/W_1$ of one. The error is at most $P_0\|v\|^2/W_1$ by the bounded cell degree and a one-cell operator bound $P_0$ from (11) on a fixed box. There is **no factor $D$** in this step because one uses block operator norms. Take $W_1$ polynomially large relative to (10) and $P_0$. In each local frame use the comparison of Section 3 with $\delta\le C s$, making the perturbation sufficiently small by the later choice of $s$. At flat data the orthogonal changes of reference frames do not have to agree between the boxes. Each restricted comparison uses only the spectral bounds of the flat problem on that box. This proves the claimed spectrum, also for arbitrary principal compressions of $Q$.

For clarity, under a local change of frame the coordinates $r$ are transformed by the adjoint at their bases, consistently for all layers. This follows from the reference transports in (6), also on a non-tree edge. Thus the matrices being compared are related to the true matrices by orthogonal conjugation in the box. Grouped traces and the local tensor norms are unchanged.

### Determinant and Gaussian contraction

Let $W_2$ be a polynomially large degree so that $\log t$ and $1/t$ on the common spectral interval can be approximated by polynomials with error at most $D^{-4}$. Specifically use the series for $\log t$ and $1/t$ about a scalar $L$ above the spectral maximum, in $1-t/L$. Their remainders are at most $P\exp(-W_2/P)$ and $\log D=O(k)$. The resulting matrix polynomials have first and second derivative bounds polynomial in $k$ on this interval. Indeed the powers are contractions and there are at most $W_2^2$ placements for two differentiated factors in each power. Use a collar $W$ large enough for the propagation of these polynomials, with the fixed support margins and $W_1$. The terminal periods are taken larger than the comparison boxes.

We have
\[
          |\log\det Q-\log\det H_0|
                  \le C n+P D\left(|G^c|+\sum_y h_y^2\right).
 \tag{13}
\]
Compare the diagonal cell trace at $x\in G$ to that for $Q_0$ using the polynomial for the logarithm. Both are computed on a principal compression to the comparison box, including the original omission of all variables outside $G$. In the local reference gauge the entire polynomial comparison can use the path of Section 3. At zero data the first derivative of the cell trace is an invariant linear functional of the algebra-valued local arrays $A$ and $r$. Simultaneous global conjugation acts by the adjoint representation on each three-vector. The trace is invariant because the coordinate rotation preserves the compression, so this derivative vanishes. The second derivative is bounded by $P D\delta_x^2$ by the operator bounds and the cell dimension. The full-to-polynomial error costs at most $C D^{-3}$ per cell. Sum over $G$ and use eigenvalue interlacing between $Q_0$ and $H_0$ to pay at most $P D |G^c|$ for the missing variables. This proves (13).

Write $T_x$ for the symmetric third derivative of the group $\mathcal E_x$ in $G$, extending by zero when no variable is present. With contraction of two slots, we have
\[
              \|T_x:Q^{-1}\|_2 \le C+P D\delta_x .
 \tag{14}
\]
Only a fixed neighborhood of $x$ enters the two contracted indices. Approximate that block of the inverse by its polynomial and use a compression including the propagation radius. In the local gauge, (12) bounds the tensor difference from its flat value by $P\sqrt D\,\delta_x$. The inverse polynomial difference has operator norm at most $P\delta_x$, so its relevant block has Hilbert–Schmidt norm at most $P\sqrt D\,\delta_x$. The inverse approximation error after contraction is at most $P D\cdot D^{-4}\le C$. The remaining flat contraction is an invariant **vector** under common conjugation on each triple of the free coordinates, so it is zero. This applies even with missing coordinate cells, since whole triples are retained. Combining gives (14). We include the constant term to permit the polynomial truncation error. This color cancellation is important. A scalar tensor $e_1\otimes I_D$ has Hilbert–Schmidt norm $\sqrt D$ but contraction of its last two slots against $I_D$ has norm $D$.


## 5. Gaussian integration with a small local remainder

Take $G$ as above and fix a center in the small coordinate domain, writing $y$ for a displacement of the free variables in $G$, zero elsewhere. Let $R_x(y)$ be the remainder of $\mathcal E_x$ after its Taylor polynomial of degree two at this center. Only cell groups touching $G$ enter. Let $\Omega$ be a set of displacements with each cell second norm at most $2s$ and set $R=\sum_x R_x$. Denote by $\mu$ the centered Gaussian in $G$ of precision $B Q$. We claim
\[
       \log\int_\Omega e^{-B R(y)}\,d\mu(y)
           \le Cn+\frac{P D^2}B\sum_y h_y^2 ,
 \tag{15}
\]
for the choices in (1). In this formula the sum on the right is over cell indices in the good neighborhoods of the **center**.

For $X$ distributed by $\mu$, let $J_x$ indicate that every cell in the fixed variable support of $R_x$ has second norm at most $2s$ in $X$. By the spectral bound, $\Pr(J_x=0)\le C\exp(-B s^2/P)$ if $B s^2\ge P D$ with sufficiently large polynomial. This follows by the Gaussian squared-norm moment generating function in at most $C D$ coordinates. All constants can be chosen independently of $s$. Define
\[
             R_0(X)=\sum_x J_x R_x(X),\qquad
             G_0(X)=\sum_x J_x\nabla R_x(X)
\]
where terms outside the indicator are taken as zero. The latter is a truncated vector, not the derivative of an indicator. The following estimates suffice:
\[
 \begin{split}
       |\mathbb E R_0|&\le P D n/B^2,\\
       \mathbb E\|G_0\|^2
         &\le P\left[
                  \frac{D n+D^2\sum h_y^2}{B^2}+
                                    \frac{D^2 n}{B^3}\right].
 \end{split}
 \tag{16}
\]
The cubic term in the first estimate has zero expectation by symmetry, including the indicator. In the rest of the Taylor expansion each elementary scalar energy term sees only a bounded number of link logarithms. The displacements in those logarithms are linear rows of norm at most $P$ with Gaussian fourth moments at most $P/B^2$. The fourth derivatives in link coordinates are bounded. There are $O(D)$ such terms per cell. This gives the first bound.

For the second bound, expand the gradient remainder of each cell as $\tfrac12 T_x[X,X]$ plus terms of third order and higher. On $J_x=1$ the latter have squared norm in expectation at most $P D^2/B^3$ per cell by the triangle inequality in $L^2$, Gaussian sixth moments for the same link rows and a row norm factor at most $P$ for the derivative. For the leading term, discard $J_x$ in the squared-norm upper bound and use Gaussian pairings:
\[
 \mathbb E\|T_x[X,X]\|^2
  \le B^{-2}\big(2\|Q^{-1}\|_{\rm op}^2\|T_x\|_{\rm HS}^2+
                                             \|T_x:Q^{-1}\|^2\big).
\]
Apply (12) and (14). The gradient vectors from the cell groups have bounded overlap, independent of the rank $D$. This proves (16).

To prove (15), let $\nu$ be the tilted probability obtained by normalizing its integrand against $\mu$, when the integral is nonzero. Couple $Y\sim\nu$ to $X\sim\mu$ by the Gaussian quadratic transport inequality:
\[
             \mathbb E\|Y-X\|^2\le (P/B)\,{\rm KL}(\nu\Vert\mu).
 \tag{17}
\]
This is the usual Talagrand inequality for a Gaussian, scaled by its covariance norm. One proof first uses the increasing map $T$ from a standard normal in one variable to a smooth positive density. Changing variables and integrating by parts gives entropy equal to the expectation of $(T(x)-x)^2/2+T'(x)-1-\log T'(x)$. The last three terms are nonnegative together. The successive conditional version gives the same inequality on a product by the entropy chain rule. Approximation of finite-entropy targets by smoothing and lower semicontinuity of the cost, then linear transformation, give (17).

Where $J_x=1$ Taylor's inequality between $X$ and $Y$ in the local support bounds $-R_x(Y)$ by
\[
     -R_x(X)-\nabla R_x(X)\cdot(Y-X)
                       +P s\,\|(Y-X)_{\rm loc}\|^2.
\]
Indeed the local Hessian of the remainder has norm at most $P s$ there by (11). At $J_x=0$ bound $|R_x(Y)|$ by $P s^3$ directly. After summing, taking expectations and multiplying by $B$, Cauchy–Schwarz with (17) bounds the cross term by $\tfrac14{\rm KL}+P B\,\mathbb E\|G_0\|^2$. The quadratic term costs at most $P s\,{\rm KL}$, made at most $\tfrac14{\rm KL}$. The exceptional terms cost at most $P B n\exp(-B s^2/P)\le C n$ by (1). Hence
\[
     -B\,\mathbb E_\nu R-{\rm KL}(\nu\Vert\mu)
                 \le B|\mathbb E R_0|+P B\,\mathbb E\|G_0\|^2+Cn .
\]
The left side is the logarithm in (15). Since $B\ge P D$ for sufficiently large $p$ in (1), (16) proves the claim. The argument costs no factor for requiring every Gaussian cell to be simultaneously small.

## 6. Upper and lower integrals for all terminal configurations

### Upper bound

Let $\mathcal B_V$ be the set of cells with a terminal plaquette based there of chord $>s$, and $\mathcal B_r$ the cells with $|r_x|>s$. Split the integral by the latter set. Use $G$ the cells farther than a sufficiently large fixed multiple of $W$ from $\mathcal B=\mathcal B_V\cup\mathcal B_r$. Then $|G^c|\le P|\mathcal B|$. Freeze variables outside $G$. The remaining domain in $G$ is convex, by the linear chart constraints and the local norm balls. All variables in the required neighborhoods of $G$ are small, including the frozen variables there. Minimize the energy on the closure of this domain. At a constrained minimizer $r^*$, with $E_*=\mathcal E(r^*)$, the first variation toward every permitted point is nonnegative. In degenerate zero-volume domains no estimate is needed. The local classical lower bound and (8) give
\[
       E_*\ge c S(V)+P^{-1}s^2|\mathcal B|,\qquad
                    \sum_y h_y^2\le P E_* .
 \tag{18}
\]
Here $P$ can increase, and $c$ is an absolute positive number. The marked $r$ witnesses are frozen, so the minimization has not erased their cost. The second assertion concerns only the small neighborhoods used at $r^*$.

Use $g(\kappa_j)$ and $(2\pi^2)^{-1}$ as upper bounds for the normalizers and Haar densities per link. Taylor-expand about $r^*$, retaining the constant and the positive Hessian $Q$ in the free variables of $G$ and dropping the nonnegative linear term. The displacement is in the set of (15). Gaussian integration, (13) and (15) show that the contribution, divided by $I_0$, is bounded after integration of the frozen variables by the supremum of
\[
        \exp\left[-B E_*+C n+
                  P (D+D^2/B)E_*+ P D\log(2B)|\mathcal B|\right] .
 \tag{19}
\]
Indeed the missing Gaussian dimensions cost at most $C D \log(2B)|G^c|$ in the logarithm, and the frozen variables have coordinate volume at most a constant to that number of dimensions by the bounded chart. The determinant of the omitted flat part is included in (13). By (1) with $p$ large, the terms involving $E_*$ and $|\mathcal B|$ in the error of (19) are absorbed by half of $B E_*$ using (18). Summing over at most $2^n$ sets $\mathcal B_r$ proves $I(V)\le I_0\exp(-c' B S(V)+C'n)$.

### Lower bound

Now take $\mathcal B=\mathcal B_V$ only and define $G$ with the same collar. Use center $r=0$, the smooth trial, of energy at most $C S(V)$. Let $Q$ be the principal Hessian in $G$ there. For the good variables use the Gaussian $\mu$ of precision $B Q$, conditioned on
\[
                      |r_i|\le s/\sqrt D
                         \quad\text{for every scalar coordinate}.
 \tag{20}
\]
For the remaining variables use independent uniform scalar intervals $[-1/B,1/B]$, independent also of the conditioned Gaussian. Every cell has second norm at most $s$, so (5)–(6) give $|z_e|\le C s$ and the chart constraints are respected.

We recall two elementary Gaussian facts for this truncation. For a centered Gaussian conditioned on a symmetric convex set, the marginal density of a scalar linear functional is its unconditioned Gaussian density times an even log-concave weight up to normalization. Indeed for a fixed value of the functional translate the independent Gaussian residual by its linear conditional mean and integrate the convex-set indicator. Log concavity follows from marginal log concavity (Prékopa's theorem). The weight decreases in the absolute value, so every nondecreasing function of that absolute value has conditional expectation at most the unconditional one. This proves domination of the individual second and fourth moments, and, by conditioning on one strip at a time, a lower bound for the probability of (20) by the product of the individual strip probabilities. Each missing scalar tail is at most $2\exp(-B s^2/(P D))$. Thus (1) makes the probability at least $\exp(-C n)$, since $\log D=O(k)$. These arguments do not assert that the truncation has probability near one uniformly in volume.

Let expectations in the rest of this section be under this trial. For the energy we claim
\[
       B\,\mathbb E\left[\mathcal E(r)-
                         \tfrac12\langle r_G,Q r_G\rangle\right]
                         \le C B S(V)+Cn .
 \tag{21}
\]
In the groups touching $G$ expand at zero to degree three. Linear and cubic terms have zero expectation by joint central symmetry. The purely good quadratic is the one subtracted, and the mixed term vanishes by independence and centering. The remaining quadratic costs at most $P D n/B$ after multiplication by $B$, by the local operator bound and the interval variances. Each link-log displacement has fourth moment at most $P/B^2$ by (5)–(6), the Gaussian moment comparison, and independence of the outside intervals. For the intervals themselves this follows by expanding the fourth power of a linear combination of independent centered entries. The Taylor errors therefore cost at most $P D n/B$ after multiplication by $B$. At groups not touching $G$ all relevant $r$ entries are bounded by $1/B$ in each coordinate, so the sup bound in (5) gives $|z|\le C/B$. Use the global Lipschitz bound for each elementary energy term, valid even at $M=0$. The cost above its value at zero after multiplication by $B$ is at most a constant per such term, at most $P D|\mathcal B_V|$ in all. This is absorbed by $B S(V)$ since $s^2|\mathcal B_V|\le2 S(V)$ and (1) holds with large $p$. This proves (21).

The expected negative log of the sine corrections to Haar costs at most $C\sum_e\mathbb E |z_e|^2\le P D n/B$. In the smooth groups the loss in $\log g$ from replacing the mean length by 1 costs at most $C(1-|M|)$ per output, by the derivative bound after (9). By the path variance identity this is bounded by the sum of a fixed number of local squared plaquette chords. At the trial center the squared chords over one level sum to at most $C S(V)$ by the reference curvature estimate and overlap. Moving from zero costs at most an extra $C\sum_e |z_e|^2$ in the bound, using bounded path length and the squared triangle inequality. Summing costs $C k S(V)+P D n/B$. At groups outside the smooth region the crude normalizer loss is at most $P D\log(2B)|\mathcal B_V|$. It is again absorbed by $B S(V)$.

Use Jensen on the integral restricted to this trial support. In the Gaussian coordinates the quadratic removed in (21) cancels the inverse Gaussian density exponent exactly. The remaining Gaussian factor is $(2\pi/B)^{D|G|/2}(\det Q)^{-1/2}$ times the probability of (20). For $G^c$ use the volume $(2/B)^{D|G^c|}$. The difference of these dimension factors from (9), the determinant error in (13) at zero, the Haar and normalizer losses and (21) are bounded in total by $C B S(V)+C'n$ in the logarithm. This proves the other half of (2).

## 7. Order of choices and scope

All powers can be selected in the following order.

1. Fix the local radii, the inverse polynomial $s_0$ of (7), and the flat spectral polynomial of (10). For fixed boxes, (11) uses only polynomial constants as soon as the smallness threshold is below a fixed inverse polynomial.
2. Choose $W_1$ for the flat spectral comparison and $W_2$ for polynomial approximation on the interval with twice the flat upper and half the flat lower bound. These choices use the flat bounds and fixed-range local estimates only. Fix a polynomial $W$ covering both propagation lengths and their fixed margins.
3. Apply (11)–(14) on the resulting polynomial boxes. Take $s\le s_0$ inverse polynomial, sufficiently small for the spectral comparison, the comparison paths and (15), including the local displacements of size $2s$. The constants controlling these choices are polynomial before $s$ is chosen. No iteration of a factor larger than one for $K$ steps enters these estimates.
4. Enlarge $p,C$ in (1) to cover the period margin and all the finitely many conditions $B\ge P D$, $B s^2\ge P D\log(2B)$ and $B s^2/(P D)\ge C(1+\log D)$ in the integral bounds. This is possible because $D\asymp m^4$, $\log D=O(k)$, and $B/\log(2B)$ is increasing for $B$ large.

The gain over the earlier estimate comes from the linear interpolation in the triangular Haar coordinates and from using (12) and the two color cancellations. Bounding every cubic by its absolute supremum times a quadratic would lose this gain. `residual_checks.py` constructs the flat two-depth Hessians in both coordinate systems, tests prescribed nontrivial trees in the nonlinear 81-shift map, checks a Gaussian integral comparison and shows the trace obstruction for scalar tensors. On its 833-variable one-color test the lower eigenvalue moves from about $0.01667$ to $0.07686$, with equal log determinant. A nonlinear projected Hessian test with all color triples has symmetric log determinant slopes of about $-0.0000324,-0.0000081,-0.0000020$ under successive halvings of the displacement. After projection to a subspace breaking the color symmetry the slopes stay close to $-0.0209$. These checks are independent of the proof.

The extensive comparison retains a polynomial dependence on the **depth** and a restriction proportional to the **number of fine sites per terminal cell**. The latter is still exponential in depth. In particular no part of (2) proves transport of the action through order-$\beta$ steps, nor does it identify a running two-loop coefficient. The small-field spectral estimates above apply to the constrained integration coordinates with comparable precisions. They do not restore uniform exponential locality for the separate classical action with a physically running precision.
