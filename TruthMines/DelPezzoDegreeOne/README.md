# Rational points off the accumulating curves on smooth del Pezzo surfaces of degree one

Every smooth del Pezzo surface $X$ of degree $1$ over $\mathbb Q$ embeds via the pluri-anticanonical
graded ring $\bigoplus_{m \ge 0} H^0(X, -m K_X)$ as a sextic hypersurface in weighted projective space

$$
y^2 = x^3 + g(u, v)\, x + h(u, v) \subset \mathbb P(1, 1, 2, 3),
$$

where $g, h \in \mathbb Z[U, V]$ are homogeneous binary forms of degrees $4$ and $6$ whose weighted
branch locus $\{F(u, v, x) := x^3 + g(u, v)\, x + h(u, v) = 0\}$ is smooth off the cone vertex over
$\overline{\mathbb Q}$ (J. Kollár, *Rational Curves on Algebraic Varieties*, Springer, 1996,
Chapter III.3; A. Várilly-Alvarado, *Arithmetic of del Pezzo surfaces*, Simons Symposia, 2013;
[Glas and Hochfilzer, §8](https://arxiv.org/pdf/2401.04759v1)). On primitive integral representatives
$(u, v, x, y) \in \mathbb Z^4 \setminus \{0\}$ modulo the $\mathbb G_m(\mathbb Q)$-action
$(u, v, x, y) \mapsto (c u, c v, c^2 x, c^3 y)$, the anticanonical height is comparable to
$\max(|u|, |v|, |x|^{1/2}, |y|^{1/3})$, and $|y| \le C_{g, h} B^3$ is forced on the surface once
$|u|, |v| \le B$ and $|x| \le B^2$.

Unlike smooth del Pezzo surfaces of degrees $d = 3$ and $d = 2$, the linear system $|-K_X|$ on a
degree-$1$ del Pezzo surface has a unique base point $[0 : 0 : 1 : 1]$ and defines a genus-$1$
Weierstrass pencil $[u : v] \in \mathbb P^1$. Consequently, there are two classes of
anticanonical-degree-$1$ genus-$0$ curves defined over $\mathbb Q$ that can each carry $\Theta(B^2)$
rational points of anticanonical height at most $B$:

* the at most $240$ $\mathbb Q$-rational exceptional $(-1)$-curves, represented as polynomial
  sections $(x, y) = (A_2(u, v), B_3(u, v))$ of weighted degrees $(2, 3)$, where coprime pairs
  $(u, v) \in \mathbb Z^2$ with $|u|, |v| \le c B$ contribute $\Theta(B^2)$ points; and
* the at most $12$ $\mathbb Q$-rational singular anticanonical fibres where
  $\Delta(u, v) = 4 g(u, v)^3 + 27 h(u, v)^2 = 0$ over $[u_0 : v_0] \in \mathbb P^1(\mathbb Q)$,
  which are nodal or cuspidal rational curves of anticanonical degree $(-K_X \cdot F) = 1$ (for
  example, on the smooth surface $y^2 = x^3 + v(u^5 + v^5)$ with $g = 0, h = v(u^5 + v^5)$, the
  cuspidal fibre $v = 0$ contains the pairwise $\mathbb P(1, 1, 2, 3)(\mathbb Q)$-inequivalent
  points $[u : 0 : t^2 : t^3]$ for all coprime positive integers $1 \le u, t \le B$, already
  contributing $\Theta(B^2)$ rational points; see also [Glas and Hochfilzer, §8](https://arxiv.org/pdf/2401.04759v1)).

Let $U \subset X$ denote the complement of the $\mathbb Q$-rational $(-1)$-curves and
$\mathbb Q$-rational singular anticanonical fibres, and let $N_U(B)$ count rational points in
$U(\mathbb Q)$ of anticanonical base height at most $B$. Then for every $\varepsilon > 0$,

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

[`DiagonalSurface.lean`](DiagonalSurface.lean) provides a concrete non-vacuity witness
([`diagonalDP1_nonvacuous`](DiagonalSurface.lean)) on

$$
X_{\mathrm{diag}} : y^2 = x^3 - 432\bigl(u^6 + 31 u^4 v^2 + 31 u^2 v^4 + v^6\bigr)
  \subset \mathbb P(1, 1, 2, 3),
$$

verifying smoothness over $\overline{\mathbb Q}$ ([`diagonalDP1_smooth`](DiagonalSurface.lean)),
pairwise inequivalent nonzero integral witness points $[2 : 3 : 192 : 684]$ and $[3 : 4 : 489 : 8163]$,
and unconditional absence of both $\mathbb Q$-rational $(-1)$-curves and $\mathbb Q$-rational singular
fibres ([`diagonalDP1_offAccumulating`](DiagonalSurface.lean), via Fermat's Last Theorem for exponent
$3$ on the Mordell fibres over $[1 : 0], [0 : 1], [1 : \pm 1]$). Specializing `manin_degree_one_upper`
with `diagonalDP1_offAccumulating` therefore bounds all $\mathbb P(1, 1, 2, 3)(\mathbb Q)$-distinct
points of $X_{\mathrm{diag}}$ by $O_\varepsilon(B^{1 + \varepsilon})$ with no excluded subvariety.

## Comparison with existing results

The upper exponent $1 + \varepsilon$ matches Manin's prediction up to $B^\varepsilon$, leaving the
logarithmic power $(\log B)^{\rho(X) - 1}$ and Peyre's constant open. Within this repository, it
complements [`CubicSurfaces.manin_upper`](../CubicSurfaces/Projective.lean) ($d = 3$) and
[`DelPezzoDegreeTwo.manin_degree_two_upper`](../DelPezzoDegreeTwo/Balance.lean) ($d = 2$). Externally,
Manin's conjecture is settled for toric del Pezzo surfaces of degrees $6 \le d \le 9$
(Batyrev and Tschinkel, *J. Algebraic Geom.* **7** (1998)). In degrees $d \in \{4, 5\}$,
[Browning and Sofos, *Math. Z.* **291** (2019)](https://arxiv.org/pdf/1609.09057) establish the exact
order of magnitude $N_U(B) \asymp B (\log B)^{\rho(X) - 1}$ for smooth quartic del Pezzo surfaces with a
conic bundle structure and $X(\mathbb Q) \ne \emptyset$, Manin's asymptotic is proved for split smooth
quintic del Pezzo surfaces ([de la Bretèche, *Duke Math. J.* **113**(3) (2002)](https://doi.org/10.1215/S0012-7094-02-11332-5))
and for several non-split quintic families admitting a conic bundle ([de la Bretèche and Fouvry,
*J. Reine Angew. Math.* **576** (2004)](https://doi.org/10.1515/crll.2004.086);
[Heath-Brown and Loughran, `arXiv:2506.02829`](https://arxiv.org/pdf/2506.02829)), and
[Glas and Hochfilzer, Theorem 1.3](https://arxiv.org/pdf/2401.04759v1) establish
$N_U(B) \ll_{X, \varepsilon} B^{1 + \varepsilon}$ whenever $X$ ($d \in \{4, 5\}$) admits a conic bundle
over $\mathbb Q$, whereas smooth del Pezzo surfaces of degrees $d = 4$ and $d = 5$ without a
$\mathbb Q$-conic bundle structure remain open in general (see [Glas and Hochfilzer, p. 2](https://arxiv.org/pdf/2401.04759v1)
and [Heath-Brown and Loughran, §1](https://arxiv.org/pdf/2506.02829)).

* **Prior unconditional bounds for smooth degree-$1$ del Pezzo surfaces:**
  Under the additional hypothesis that the sextic constant-term form $h(u, v)$ is separable,
  [Bonolis and Browning, `arXiv:2007.14182`, Theorem 1.1](https://arxiv.org/pdf/2007.14182) prove the
  surface-uniform bound $N(S; B) \ll B^{3 - 1/20} (\log B)^2$ across all points of weighted height at
  most $B$. Combining the $2$-Selmer and rank bound
  $\operatorname{rank}(E) \le (0.2784\dots + \varepsilon) \log_2 |\operatorname{Disc}(E)| + O_\varepsilon(1)$
  of [Bhargava, Shankar, Taniguchi, Thorne, Tsimerman, and Zhao, *J. Amer. Math. Soc.* **33**(4)
  (2020), Theorem 1.2(b)](https://arxiv.org/pdf/1701.02458) with Helfgott–Venkatesh integral-point
  bounds on individual elliptic fibres gives $N_U(B) \ll_X B^{2.87}$ with a surface-dependent constant
  (reported in [Bonolis and Browning, p. 2](https://arxiv.org/pdf/2007.14182) and
  [Glas and Hochfilzer, p. 2](https://arxiv.org/pdf/2401.04759v1)). For degrees $2 \le d \le 5$,
  [Salberger, *Proc. LMS* **126**(4) (2023)](https://doi.org/10.1112/plms.12508) (as reported in
  [Glas and Hochfilzer, p. 2](https://arxiv.org/pdf/2401.04759v1)) gives
  $N_U(B) \ll_{X, \varepsilon} B^{3 / \sqrt{d} + \varepsilon}$ with a surface-dependent anticanonical
  constant, which does not apply to $d = 1$.
* **Fibrewise elliptic rank bound ($B^{2 + \varepsilon}$ barrier):**
  [Glas and Hochfilzer, Theorem 1.2 and §8](https://arxiv.org/pdf/2401.04759v1) prove
  $N_U(B) \ll_\varepsilon B^{2 + \varepsilon}$ (with an implied constant independent of $X$ when
  $d = 1$) conditionally on Conjecture 1.1 ($\operatorname{rank} E = o(\log N_E)$), by summing
  $O_\varepsilon(B^\varepsilon)$ points per smooth Weierstrass fibre over the $O(B^2)$ primitive base
  pairs $(u, v) \in [-B, B]^2$. Even with Conjecture 1.1 over $\mathbb Q$ established unconditionally
  via bounded-degree unramified field counting (`ClassGroupsAndFields` in
  [`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude);
  see also [Goel, `hexagon:2612.01114v1`, Theorem A](https://hexagonmath.org/2612.01114v1)),
  fibrewise summation cannot go below $B^{2 + \varepsilon}$; reaching $B^{1 + \varepsilon}$ requires a
  two-dimensional weighted curve-determinant and weight-$1$ relative-Jacobian sieve across fibres.
* **Singular non-Gorenstein degree-$1$ surfaces:**
  [Colpo, Derenthal, and Hwang (Dec 2026)](https://arxiv.org/pdf/2612.22699v1) establish an asymptotic
  formula $N_{U, H}(B) = c B^2 + O_\varepsilon(B^{2 - 1/369 + \varepsilon})$ for a singular
  non-Gorenstein del Pezzo surface of degree $1$ and Cartier (Gorenstein) index $2$ in
  $\mathbb P(3, 2, 1, 1)$ with log-terminal singularities of type $K_5 + A_4$, noting on p. 1 that
  Manin's conjecture remained open in all smooth cases of degree at most $3$ and for ADE-cases of
  degree $1$.

## Proof outline and provenance

1. **Weighted normalization, base point, and two affine charts ([`Model.lean`](Model.lean)).**
   [`normalizeDP1`](Model.lean) scales every nonzero solution to a canonical primitive representative
   ($\gcd(|u|, |v|, |x|) = 1$) without enlarging $\max(|u|, |v|, |x|^{1/2})$. The base locus
   $u = v = 0$ reduces to the single projective point $[0 : 0 : 1 : 1]$. Points with $(u, v) \ne (0, 0)$
   are covered by the chart $v > 0$ together with the swapped chart $(u, v) \leftrightarrow (v, u)$ via
   `g.swap, h.swap`, mapped injectively (up to $\pm y$ when $y \ne 0$) into
   $(a, b) = (u/v, x/v^2)$ with height denominator $v^2 \le B^2$ ([`choose_lifts_dp1`](Model.lean)).
2. **Internal uniform rational-point helper on smooth Weierstrass fibres
   ([`WeierstrassFibre/`](WeierstrassFibre/UniformWeierstrassPoints.lean)).**
   Vertical lines $a = u_0 / v_0$ in the $(a, b)$-plane are the anticanonical genus-$1$ fibres
   $E_{u_0, v_0} : Y^2 = X^3 + g(u_0, v_0)\, X + h(u_0, v_0)$, which by `OffAccumulatingDP1` have
   nonzero discriminant $\Delta(u_0, v_0) \ne 0$. Adapting internal field-counting and Arakelov
   determinant helpers from [`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude)
   (Apache-2.0; see [`NOTICE`](NOTICE) for full external-status details):
   * [`DualNumberMinpolyRigidity.lean`](WeierstrassFibre/DualNumberMinpolyRigidity.lean) and
     [`UnramifiedFieldCount.lean`](WeierstrassFibre/UnramifiedFieldCount.lean) formalize
     `card_subfields_unramified_outside_le_rpow` ($O_{d, \varepsilon}(m^\varepsilon)$ subfields of
     degree $\le d$ unramified outside $m$, a qualitative corollary over $\mathbb Q$ of
     `UnramifiedOutsideWith` in `statements/ClassGroupsAndFields.lean`, project 11 of
     `alpoge-anon-claude`).
   * [`HalvingFieldRankBound.lean`](WeierstrassFibre/HalvingFieldRankBound.lean) maps each rational
     point on a scaling-minimal short Weierstrass model across the three complex $2$-torsion roots
     $e_0, e_1, e_2$ to a triple of degree-$\le 6$ subfields $\mathbb Q(e_i, \sqrt{\delta_i(P)}) \subset \mathbb C$
     unramified outside $6 \operatorname{rad}(N_W)$, with at most $4$ cosets of $2 E(\mathbb Q)$ per
     triple, deducing $\operatorname{rank} W(\mathbb Q) \le \varepsilon \log \operatorname{rad}(N_W) + C_\varepsilon$
     (`elliptic_rank_le_rpow_conductor`; compare [Glas and Hochfilzer, Conjecture 1.1](https://arxiv.org/pdf/2401.04759v1)
     and [Goel, `hexagon:2612.01114v1`, Theorem A](https://hexagonmath.org/2612.01114v1)).
   * [`DoublingArakelovDeterminant.lean`](WeierstrassFibre/DoublingArakelovDeterminant.lean) and
     [`CanonicalHeightLowerBound.lean`](WeierstrassFibre/CanonicalHeightLowerBound.lean) give
     self-contained internal proofs (using [`TruthMines.Core.NumberTheory.ABC`](../Core/NumberTheory/ABC/Main.lean))
     of uniform torsion finiteness and Lang's logarithmic canonical-height lower bound
     $c \cdot \operatorname{logCurveHeight}(A, B) \le \hat h(P)$ on non-torsion points of
     scaling-minimal short Weierstrass models (`IsScalingMinimal A B`, where
     $\operatorname{logCurveHeight}(A, B) = \log \max(|A|^3, B^2, 2)$) via threshold-selected
     $4^{m + 1} \times 4^{m + 1}$ doubling Arakelov evaluation determinants (deduced conditionally on
     Szpiro's conjecture by Hindry and Silverman, *Invent. Math.* **93** (1988), Corollary 4.2, and
     unconditionally in `LangSilvermanConjecture` of `alpoge-anon-claude`), and
     [`UniformWeierstrassPoints.lean`](WeierstrassFibre/UniformWeierstrassPoints.lean) combines these
     with Mordell–Weil sphere packing to obtain `weierstrass_uniform_rational_points_le`, bounding
     rational points of projective height $H([x : y : 1]) \le B$ in $\mathbb P^2(\mathbb Q)$ by
     $O_\varepsilon(B^\varepsilon)$ across all smooth Weierstrass elliptic curves over $\mathbb Q$ (the
     plane Weierstrass cubic case over $\mathbb Q$ of [Glas and Hochfilzer, Proposition 1.4](https://arxiv.org/pdf/2401.04759v1)).
3. **`(1, 2)`-weighted auxiliary curve determinants and `y = 0` branch locus bound
   ([`CurveDeterminant.lean`](CurveDeterminant.lean)).** Write $B = X^K$. Division-free elimination
   (`prime_curve_int_coeffs`) replaces any prime curve $p \in \mathbb Q[U, V]$ of total degree $\le d$
   having $> (2 d + 1)^2$ points with an integer-coefficient associate $P_{\mathrm{int}}$ of bounded
   height, and `curve_bound_dp1` splits on its $(1, 2)$-weighted degree $w = \operatorname{wdeg}_{1, 2}(P_{\mathrm{int}})$:
   * $w \le 1$ (`curve_wdeg_one_bound`): prime curves of $(1, 2)$-weight $\le 1$ have $w = 1$ and define
     vertical lines $u / v = u_0 / v_0$, which by `OffAccumulatingDP1` correspond to smooth Weierstrass
     fibres of projective height $H([x : y : 1]) \le c_{g, h} B^3$ and are bounded via
     `vertical_fibre_dp1_bound` (instantiating Step 2 at exponent $\varepsilon / 3$, specialized at
     $\varepsilon = 1$ in `curve_wdeg_one_bound` so $C_{\mathrm{fib}} X^K \le X^{K + 4}$ for
     $X \ge \lceil C_{\mathrm{fib}} \rceil + 1$).
   * $w \in \{2, 3\}$ (`curve_wdeg_two_three_bound`): curves $L(U) V - M(U) = 0$ ($\deg L \le 1$,
     $\deg M \le 3$), where substituting $x / v^2 = M(a) / L(a)$ into $y^2 = F(u, v, x)$ produces
     $w_y^2 = H(a)$ with $H \in \mathbb Q[T]$ non-square (by `OffAccumulatingDP1` when $w = 2$, and
     unconditionally when $w = 3$ via odd degree $9$ or a coprime simple root of $L$); Newton–Hensel
     square-root lifting mod $q^L$ at primes $q \in (X^{K + 2}, X^{K + 3}]$ gives $\le X^{K + 4}$.
   * $w \ge 4$ (`curve_wdeg_ge_four_bound`): Newton–Hensel implicit lifting of $P_{\mathrm{int}}(a, b) = 0$
     mod $q^L$ with a $(1, 2)$-weighted L-shaped monomial basis avoiding the leading monomial of
     $P_{\mathrm{int}}$ yields a non-multiple auxiliary polynomial on each mod-$q$ residue class,
     bounding each $w \ge 4$ curve directly by $\le X^{K + 4}$ without needing to rule out higher-degree
     square pullbacks of $F$. For the $y = 0$ branch locus $F_{\mathrm{aff}}(a, b) = b^3 + g(a, 1)\, b + h(a, 1) = 0$
     (`branch_locus_dp1_bound`), monicity of $F_{\mathrm{aff}}$ in $b$ forces the $(1, 2)$-leading
     monomial of every prime factor $q \mid F_{\mathrm{aff}}$ in $\mathbb Q[U, V]$ to be a pure power of
     $b$, so any prime factor of $(1, 2)$-weight $< 4$ has weight $2$ ($q = c_1 b - Q_q(a)$ with
     $\deg Q_q \le 2$) and defines a $\mathbb Q$-rational $(-1)$-curve section $(A_2, 0)$ excluded by
     `OffAccumulatingDP1`, while every prime factor of weight $\ge 4$ is bounded by
     `curve_wdeg_ge_four_bound` to give $O_{g, h, \varepsilon}(B^{1 + \varepsilon})$ (combined with the
     $y \ne 0$ charts in [`Balance.lean`](Balance.lean)).
4. **Weight-$1$ placewise rescaling and three rational logarithmic relative-Jacobian charts
   ([`Balance.lean`](Balance.lean)).** Iterating the second-moment residue-class selector
   ([`PlaneCurveSieve.lean`](../Core/NumberTheory/SurfaceSieve/PlaneCurveSieve.lean)) across
   $n = r + 1$ primes in $(X^\ell, X^{\ell + 1}]$ ($\ell = \operatorname{widthDP1}(r) = \operatorname{budget}(r + 1) + r + 9$,
   $K = r \ell$, $m = 6(r + 1)$) produces algebraically independent generic pairs
   $(a_i, b_i) = (u_i/v_i, x_i/v_i^2)$ in the ultrafield limit, with
   $c_i^2 = b_i^3 + g(a_i, 1)\, b_i + h(a_i, 1)$ ($c_i = y_i / v_i^3$). Applying the
   [relative Jacobian theorem](../Core/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean)
   ([`Core/NOTICE`](../Core/NOTICE)) via
   [`ShearedJacobian.lean`](../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean) relative to the
   invariant differential $\omega_i = (da_i \wedge db_i) / c_i$, the three rational logarithmic
   coordinate pairs $(b_i, c_i)$, $(a_i^3 / c_i, b_i^3 / c_i^2)$, and $(a_i, c_i)$ (`ordinaryDP1`) have
   relative Jacobians $-F_0 / (2 b_i c_i)$, $3 F_1 / (2 a_i b_i c_i)$, and $F_2 / (2 a_i c_i)$
   (`ratioDP1`) via the $(1, 1, 2)$-weighted Euler identity $a_i F_0 + F_1 + 2 b_i F_2 = 6 c_i^2$
   (`weighted_euler_branchPoly`). Rescaling placewise by `normalize_weighted_dp1` ($t = v_i$ at finite
   places, and $t = v_i / M$ at the archimedean place with
   $M = \max(|u_i|, |v_i|, \lfloor\sqrt{|x_i|}\rfloor + 1) \le 2 X^K$) places
   $(A, D, B_2) = (t a_i, t, t^2 b_i)$ inside `UnitBox v` with at least one coordinate $\ge 1$ at finite
   places and $\ge 1/4$ at $\infty$, keeps $|t^3 c_i|_v \le 1$ at all finite places, and scales each
   relative Jacobian with **weight-$1$** numerator factor $t^1$ ($\log|t|_v \ge \log|v_i|_v - \operatorname{arch}_v(K \log X + \log 2)$)
   while [`smoothDP1_loss`](Model.lean) lower-bounds $\max(|t^5 F_0|_v, |t^5 F_1|_v, |t^4 F_2|_v)$ via
   the homogeneous Nullstellensatz. Across $m = 6(r + 1)$ samples and $n = r + 1$ primes of width
   $\ell$, the congruence gain $(m - 2) n \ell = (6 r^2 + 10 r + 4) \ell$ strictly exceeds the total
   cost $(6 r^2 + 10 r) \ell + 2$, contradicting the product formula for large $X$.

The targets `lake build TruthMines.DelPezzoDegreeOne.Balance TruthMines.DelPezzoDegreeOne.DiagonalSurface`
compile all modules and theorems in `TruthMines/DelPezzoDegreeOne/`.
