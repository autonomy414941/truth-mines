# Rational points off the accumulating curves on smooth del Pezzo surfaces of degree one

Every smooth del Pezzo surface $X$ of degree $1$ over $\mathbb Q$ embeds via the pluri-anticanonical
graded ring $\bigoplus_{m \ge 0} H^0(X, -m K_X)$ as a sextic hypersurface in weighted projective space

$$
y^2 = x^3 + g(u, v)\, x + h(u, v) \subset \mathbb P(1, 1, 2, 3),
$$

where $g, h \in \mathbb Z[U, V]$ are homogeneous binary forms of degrees $4$ and $6$ whose weighted
branch locus $\{F(u, v, x) := x^3 + g(u, v)\, x + h(u, v) = 0\}$ is smooth off the cone vertex over
$\overline{\mathbb Q}$ ([Glas and Hochfilzer, Proposition 1.4 and §8](https://arxiv.org/pdf/2401.04759v1)).
On primitive integral representatives $(u, v, x, y) \in \mathbb Z^4 \setminus \{0\}$ modulo the
$\mathbb G_m(\mathbb Q)$-action $(u, v, x, y) \mapsto (c u, c v, c^2 x, c^3 y)$, the anticanonical
height is equivalent to $\max(|u|, |v|, |x|^{1/2}, |y|^{1/3})$, and $|y| \le C_{g, h} B^3$ is forced on
the surface once $|u|, |v| \le B$ and $|x| \le B^2$.

Unlike smooth del Pezzo surfaces of degrees $d = 3$ and $d = 2$, the linear system $|-K_X|$ on a
degree-$1$ del Pezzo surface has a unique base point $[0 : 0 : 1 : 1]$ and defines a genus-$1$
Weierstrass pencil $[u : v] \in \mathbb P^1$. Consequently, in addition to the at most $240$
$\mathbb Q$-rational exceptional $(-1)$-curves (represented as polynomial sections
$(x, y) = (A_2(u, v), B_3(u, v))$ of weighted degrees $(2, 3)$), at most $12$ singular anticanonical
fibres $\Delta(u, v) = 4 g(u, v)^3 + 27 h(u, v)^2 = 0$ can be $\mathbb Q$-rational nodal or cuspidal
plane cubics of anticanonical degree $1$ and geometric genus $0$, which may contribute $\asymp B$
rational points (or $\asymp B (\log B)^{\rho - 1}$ overall; see
[Glas and Hochfilzer, §8](https://arxiv.org/pdf/2401.04759v1)). Let $U \subset X$ denote the complement
of the $\mathbb Q$-rational $(-1)$-curves and $\mathbb Q$-rational singular anticanonical fibres, and
let $N_U(B)$ count rational points in $U(\mathbb Q)$ of anticanonical base height at most $B$. Then
for every $\varepsilon > 0$,

$$
N_U(B) \ll_{g, h, \varepsilon} B^{1 + \varepsilon}.
$$

[`manin_degree_one_upper`](Balance.lean) establishes this bound unconditionally for **every** finite
set of pairwise non-equivalent nonzero integral representatives $(u, v, x, y)$
([`WeightedSeparatedDP1`](Model.lean)) in $\mathbb P(1, 1, 2, 3)(\mathbb Q)$ with
$|u| \le B$, $|v| \le B$, and $|x| \le B^2$ ([`WeightedSmallDP1`](Model.lean)) lying off the
accumulating genus-$0$ curves ([`OffAccumulatingDP1`](Model.lean)), requiring neither primitivity nor a
sign choice. [`SmoothDP1`](Model.lean) tests the three partial derivatives of $F(u, v, x)$ over
$\overline{\mathbb Q}$.

For the explicit smooth surface

$$
X_{\mathrm{diag}} : y^2 = x^3 - 432\bigl(u^6 + 31 u^4 v^2 + 31 u^2 v^4 + v^6\bigr)
  \subset \mathbb P(1, 1, 2, 3),
$$

[`DiagonalSurface.lean`](DiagonalSurface.lean) certifies:

* [`diagonalDP1_smooth`](DiagonalSurface.lean): smoothness in $\mathbb P(1, 1, 2, 3)$ over
  $\overline{\mathbb Q}$ via explicit polynomial Bézout elimination on $(\partial_u h, \partial_v h)$.
* [`diagonalDP1_witness_points`](DiagonalSurface.lean): six pairwise
  $\mathbb P(1, 1, 2, 3)(\mathbb Q)$-inequivalent integral rational points
  $[1 : 0 : 12 : 36]$, $[0 : 1 : 12 : 36]$, $[1 : 1 : 48 : 288]$, $[1 : -1 : 48 : 288]$,
  $[2 : 3 : 192 : 684]$, and $[3 : 4 : 489 : 8163]$.
* [`diagonalDP1_offAccumulating`](DiagonalSurface.lean): **zero** $\mathbb Q$-rational $(-1)$-curves
  and **zero** $\mathbb Q$-rational singular Weierstrass fibres (via Fermat's Last Theorem for exponent
  $3$ on the Mordell fibres $Y^2 = X^3 - 432$ over $[1 : 0], [0 : 1]$ and $Y^2 = X^3 - 27648$ over
  $[1 : \pm 1]$ against the quadratic parallelogram identity
  $A_2(1, 1) + A_2(1, -1) = 2(A_2(1, 0) + A_2(0, 1))$).
* [`diagonal_dp1_upper`](DiagonalSurface.lean): $N(B) \ll_\varepsilon B^{1 + \varepsilon}$ for **all**
  $\mathbb P(1, 1, 2, 3)(\mathbb Q)$-distinct rational points on $X_{\mathrm{diag}}$ with **no**
  excluded subvariety.
* [`card_diagonal_dp1_int_solutions_le`](DiagonalSurface.lean):

  $$
  \#\bigl\{(u, v, x, y) \in \mathbb Z^4 : |u| \le B,\; |v| \le B,\; |x| \le B^2,\;
    y^2 = x^3 - 432(u^6 + 31 u^4 v^2 + 31 u^2 v^4 + v^6)\bigr\} \ll_\varepsilon B^{1 + \varepsilon},
  $$

  counting all ordered unrestricted integer solutions (including the base-point locus
  $(0, 0, k^2, \pm k^3)$ for $|k| \le B$, all sign choices, and all $(1, 1, 2, 3)$-weighted integer
  multiples $(m u, m v, m^2 x, m^3 y)$). Because $(0, 0, k^2, k^3)$ ($1 \le k \le B$) already
  contributes $\ge B$ solutions, the exponent $1 + \varepsilon$ is sharp up to $B^\varepsilon$.

## Comparison with existing results

The upper exponent $1 + \varepsilon$ matches Manin's prediction up to $B^\varepsilon$, leaving the
logarithmic power $(\log B)^{\rho(X) - 1}$ and Peyre's constant open. Together with classical results
for $d \ge 4$, [`CubicSurfaces.manin_upper`](../CubicSurfaces/Projective.lean) ($d = 3$), and
[`DelPezzoDegreeTwo.manin_degree_two_upper`](../DelPezzoDegreeTwo/Balance.lean) ($d = 2$), this
completes the sharp upper exponent $O_{X, \varepsilon}(B^{1 + \varepsilon})$ of Manin's conjecture across
smooth del Pezzo surfaces over $\mathbb Q$ of every degree $1 \le d \le 9$.

* **Prior unconditional bounds for smooth degree-$1$ del Pezzo surfaces:**
  [Bonolis and Browning, IMRN 2023](https://doi.org/10.1093/imrn/rnac034) prove the uniform bound
  $N_U(B) \ll B^{3 - 1/20} (\log B)^2$ ($2.95$, and $B^{3 - 1/12 + \varepsilon}$ under non-constant
  $j$-invariant). Combining $2$-torsion class-group bounds of
  [Bhargava, Shankar, Taniguchi, Thorne, Tsimerman, and Zhao](https://arxiv.org/pdf/1701.02458) with
  Helfgott–Venkatesh sphere packing on individual elliptic fibres gives
  $N_U(B) \ll_X B^{2.87}$ (quoted in [Glas and Hochfilzer, p. 3](https://arxiv.org/pdf/2401.04759v1)).
  Salberger's uniform determinant bound $B^{3 / \sqrt{2} + \varepsilon}$
  ([Proc. LMS 126(4) (2023)](https://doi.org/10.1112/plms.12508)) covers $2 \le d \le 5$ and does not
  apply to $d = 1$.
* **Prior conditional bound (now unconditional $B^{2 + \varepsilon}$):**
  [Glas and Hochfilzer, Theorem 1.2 and §8](https://arxiv.org/pdf/2401.04759v1) prove
  $N(B) \ll_{X, \varepsilon} B^{2 + \varepsilon}$ conditionally on the Elliptic Curve Rank Conjecture
  $\operatorname{rank}(E) = o(\log N_E)$ (summing $O_\varepsilon(B^\varepsilon)$ points per smooth
  Weierstrass fibre over the $O(B^2)$ primitive pairs $(u, v) \in [-B, B]^2$), and note on p. 2 that
  Manin's conjecture was unknown for every smooth del Pezzo surface of degree $1 \le d \le 3$. Even
  making the rank bound unconditional yields $B^{2 + \varepsilon}$ by fibrewise summation alone,
  requiring a two-dimensional global determinant and relative-Jacobian sieve to reach $B^{1 + \varepsilon}$.
* **Singular Gorenstein degree-$1$ surfaces:**
  [Colpo, Derenthal, and Hwang (Dec 2026)](https://arxiv.org/pdf/2612.22699v1) establish an asymptotic
  formula for a singular Gorenstein del Pezzo surface of degree $1$ and Fano index $2$ (singularity type
  $K_5 + A_4$), noting on p. 1 that Manin's conjecture remained open in all smooth cases of degree at
  most $3$ and for ADE-cases of degree $1$.

## Proof outline and provenance

1. **Weighted normalization, base point, branch sextic, and two affine charts
   ([`Model.lean`](Model.lean)).** [`normalizeDP1`](Model.lean) scales every nonzero solution to a
   canonical primitive representative ($\gcd(|u|, |v|, |x|) = 1$) without enlarging $\max(|u|, |v|, |x|^{1/2})$.
   The base locus $u = v = 0$ reduces to the single point $[0 : 0 : 1 : 1]$. Points with $y = 0$ lie on
   the smooth weighted sextic curve $x^3 + g(u, v)\, x + h(u, v) = 0$ in $\mathbb P(1, 1, 2)$;
   weighted Bézout elimination shows no horizontal or vertical curve component lies in $\{F = 0\}$,
   and mod-$q$ tangency in $(u/v, x/v^2)$ gives [`branch_locus_dp1_bound`](Model.lean) of size
   $O_{g, h, \varepsilon}(B^\varepsilon)$. Points with $y \ne 0$ have $(u, v) \ne (0, 0)$ and are
   covered by the chart $v > 0$ together with the swapped chart $(u, v) \leftrightarrow (v, u)$ via
   `g.swap, h.swap`, mapped injectively up to $\pm y$ into $(a, b) = (u/v, x/v^2)$ with height
   denominator $v^2 \le B^2$ ([`choose_lifts_dp1`](Model.lean)).
2. **Uniform rational-point bound on smooth Weierstrass fibres ([`WeierstrassFibre/`](WeierstrassFibre/UniformWeierstrassPoints.lean)).**
   Vertical lines $a = u_0 / v_0$ in the $(a, b)$-plane are the anticanonical genus-$1$ fibres
   $E_{u_0, v_0} : Y^2 = X^3 + g(u_0, v_0)\, X + h(u_0, v_0)$ with discriminant
   $\Delta(u_0, v_0) \ne 0$ and height $\ll B^6$, where $1$-dimensional mod-$q$ auxiliary determinants
   cannot directly eliminate $F|_{u_0, v_0}$ when it has no square factor. Adapting the $2$-descent,
   halving-field, and Arakelov determinant architecture from the MIT readable edition of
   Alpöge–Anonymous–Claude ([`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude),
   Apache-2.0; see [`NOTICE`](NOTICE)):
   * [`DualNumberMinpolyRigidity.lean`](WeierstrassFibre/DualNumberMinpolyRigidity.lean) and
     [`UnramifiedFieldCount.lean`](WeierstrassFibre/UnramifiedFieldCount.lean) count number fields of
     bounded degree unramified outside the bad places of $2 \Delta$ via dual-number minimal-polynomial
     rigidity and $p$-adic Krasner packing.
   * [`HalvingFieldRankBound.lean`](WeierstrassFibre/HalvingFieldRankBound.lean) embeds
     $E(\mathbb Q) / 2 E(\mathbb Q)$ into $S$-unramified degree-$\le 4$ halving fields generated by
     $[2]^{-1}(P)$ to obtain $\operatorname{rank} E(\mathbb Q) = o(\log |\Delta|)$.
   * [`DoublingArakelovDeterminant.lean`](WeierstrassFibre/DoublingArakelovDeterminant.lean) and
     [`CanonicalHeightLowerBound.lean`](WeierstrassFibre/CanonicalHeightLowerBound.lean) establish a
     uniform lower bound $\hat h(P) \ge c |\Delta|^{-\kappa}$ on non-torsion rational points via a
     $7$-fold doubling Vandermonde–Arakelov determinant, and
     [`UniformWeierstrassPoints.lean`](WeierstrassFibre/UniformWeierstrassPoints.lean) combines this
     with Euclidean sphere packing on $E(\mathbb Q) \otimes \mathbb R$ to bound the number of points of
     height $\le B^2$ on each smooth fibre uniformly by $O_{g, h, \varepsilon}(B^\varepsilon)$.
3. **Weighted auxiliary polynomial determinant on irreducible curves in $(a, b) = (u/v, x/v^2)$
   ([`CurveDeterminant.lean`](CurveDeterminant.lean)).** Write $B = X^K$. Vertical curves $p(a) = 0$
   split into smooth rational Weierstrass fibres (bounded by Step 2) and singular/irrational factors.
   Non-vertical irreducible curves $p(a, b) = 0$ with $\deg_b p \ge 2$ are bounded via polynomial
   resultants in $b$ and mod-$q$ tangency ($q > 2 X^{2 K}$). For $\deg_b p = 1$, i.e. rational sections
   $b = r_1(a) / r_2(a)$ (weighted degree-$2$ sections $x = A_2(u, v)$ when $r_2 = 1$, or higher-degree
   rational curves when $\deg r_2 \ge 1$), Newton–Hensel lifting of $\sqrt{F|_C}$ in
   $(\mathbb Z / q^L \mathbb Z)[T]$ across $N \times N$ monomial Vandermonde determinants forces an
   auxiliary algebraic relation $A(u/v)^2 - F|_C(u/v)\, B(u/v)^2 = 0$ on every mod-$q$ residue class
   unless $F|_C$ is a square over $\mathbb Q$ — which occurs only for $\mathbb Q$-rational exceptional
   $(-1)$-curves ($r_2$ constant, excluded by `OffAccumulatingDP1`) or impossible high-genus square
   relations ruled out by smooth branch-sextic ramification.
4. **Weight-$1$ placewise rescaling and three ordinary logarithmic relative-Jacobian charts
   ([`Balance.lean`](Balance.lean)).** Iterating the second-moment residue-class selector
   ([`PlaneCurveSieve.lean`](../Core/NumberTheory/SurfaceSieve/PlaneCurveSieve.lean)) across
   $n = r + 1$ primes in $(X^\ell, X^{\ell + 1}]$ ($\ell = b_{r + 1} + 2 r + 19$, $K = r \ell$,
   $m = 6(r + 1)$) produces algebraically independent generic pairs $(a_i, b_i) = (u_i/v_i, x_i/v_i^2)$
   in the ultrafield limit, with $c_i^2 = b_i^3 + g(a_i, 1)\, b_i + h(a_i, 1)$ ($c_i = y_i / v_i^3$).
   Applying the [relative Jacobian theorem](../Core/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean)
   ([`Core/NOTICE`](../Core/NOTICE)) via
   [`ShearedJacobian.lean`](../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean) relative to the
   invariant differential $\omega_i = (da_i \wedge db_i) / c_i$, the three ordinary logarithmic
   coordinate pairs $(b_i, c_i)$, $(a_i, c_i)$, and $(a_i^3 / c_i, b_i^{3/2} / c_i)$ (realized
   polynomially on a $\sqrt{b_i}$ quadratic cover via the $(1, 1, 2)$-weighted Euler identity
   $a_i F_u + F_v + 2 b_i F_x = 6 c_i^2$) have relative Jacobians proportional to $F_u$, $F_x$, and
   $F_v$. Crucially, rescaling placewise by the **weight-$1$** coordinate ratio
   $t = v_i / v_{\text{base}}$ (with $|v_{\text{base}}|_v = \max(|u_{\text{base}}|_v, |v_{\text{base}}|_v, |x_{\text{base}}|_v^{1/2})$)
   places $(t a_i, t, t^2 b_i) = (u_i, v_i, x_i) / v_{\text{base}}^{(1, 1, 2)}$ on the weighted unit
   sphere, keeps $|t^3 c_i|_v \le 1$ at all finite places, and scales all three weighted partial
   derivatives uniformly as $(t^5 F_u, t^5 F_v, t^4 F_x)$ so the weighted Nullstellensatz
   ([`weighted_partials_lower`](Model.lean)) prevents extra height loss while each selected prime
   contributes $\log q_k \ge \ell \log X$ against the weight-$1$ base budget $K \log X = r \ell \log X$.

The target `lake build TruthMines.DelPezzoDegreeOne.DiagonalSurface` compiles all modules and theorems
in `TruthMines/DelPezzoDegreeOne/`.
