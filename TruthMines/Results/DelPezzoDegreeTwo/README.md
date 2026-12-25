# Rational points off the exceptional curves on smooth del Pezzo surfaces of degree two

Every smooth del Pezzo surface $X$ of degree $2$ over $\mathbb Q$ is realized by its
anticanonical double cover $\pi : X \to \mathbb P^2$ as a hypersurface

$$
y^2 = F(x_0, x_1, x_2) \subset \mathbb P(1, 1, 1, 2),
$$

where $F \in \mathbb Z[X_0, X_1, X_2]$ is a homogeneous quartic form whose branch curve
$\{F = 0\} \subset \mathbb P^2_{\overline{\mathbb Q}}$ is smooth. Let $N_U(B)$ count
rational points of anticanonical height at most $B$ lying on no $\mathbb Q$-rational
exceptional $(-1)$-curve of $X$. Then for every $\varepsilon > 0$,

$$
N_U(B) \ll_{F, \varepsilon} B^{1 + \varepsilon}.
$$

[`manin_degree_two_upper`](Balance.lean) establishes this bound unconditionally for
**every** finite set of pairwise non-equivalent nonzero integral representatives
$(x_0, x_1, x_2, y)$ ([`WeightedSeparated`](Model.lean)) in $\mathbb P(1, 1, 1, 2)(\mathbb Q)$
with $\max(|x_0|, |x_1|, |x_2|) \le B$ (whence $|y| \le C_F B^2$ on the surface), requiring
neither primitivity nor a sign choice. [`SmoothQuartic`](Model.lean) tests the three
partial derivatives of $F$ over $\overline{\mathbb Q}$. Under $\pi([x_0 : x_1 : x_2 : y]) =
[x_0 : x_1 : x_2]$, the $56$ geometric $(-1)$-curves lie in pairs over the $28$ bitangent
lines of $\{F = 0\}$, and $\pi^{-1}(\ell)$ splits into two $\mathbb Q$-rational $(-1)$-curves
if and only if $F|_\ell$ is a square over $\mathbb Q$ (non-split bitangents have at most two
$\mathbb Q$-points on $E^+ \cap E^-$). [`OffExceptional`](Model.lean) excludes precisely the
points lying on a $\mathbb Q$-rational $(-1)$-curve.

For the Fermat double plane $x_0^4 + x_1^4 + x_2^4 = y^2$,
[`fermatQuartic_offExceptional`](FermatDoublePlane.lean) proves by rational elimination that
the surface has **no** $\mathbb Q$-rational $(-1)$-curves. Consequently:

* [`fermat_double_plane_upper`](FermatDoublePlane.lean) bounds **all** weighted-projectively
  distinct rational points of base height at most $B$ on $x_0^4 + x_1^4 + x_2^4 = y^2$ by
  $O_\varepsilon(B^{1 + \varepsilon})$ with **no** excluded subvariety.
* [`card_sum_three_fourth_powers_eq_square_le`](FermatDoublePlane.lean) gives

  $$
  \#\{(x_0, x_1, x_2, y) \in \mathbb Z^4 : |x_0|, |x_1|, |x_2| \le B,\;
  x_0^4 + x_1^4 + x_2^4 = y^2\} \ll_\varepsilon B^{1 + \varepsilon},
  $$

  counting all ordered unrestricted integer solutions (including zero coordinates, all sign
  choices, and arbitrary common factors via $g = \gcd(|x_0|, |x_1|, |x_2|) \implies g^2 \mid y$,
  and in particular all positive integer solutions). Both the trivial axis solutions
  $(k, 0, 0, \pm k^2)$ and the positive multiples $(12 k, 15 k, 20 k, 481 k^2)$ of the primitive
  positive solution $12^4 + 15^4 + 20^4 = 481^2$ recorded in
  [Lander, §5](https://www.fq.math.ca/Scanned/28-2/lander.pdf#page=5) contribute $\gg B$
  solutions, so the exponent $1 + \varepsilon$ is sharp up to $B^\varepsilon$.

## Comparison with existing results

The exponent $1 + \varepsilon$ matches Manin's prediction up to $B^\varepsilon$, leaving
the logarithmic power $(\log B)^{\rho(X) - 1}$ and leading Peyre constant open. The bound
is ineffective and the implied constant depends on $F$ and $\varepsilon$.

* **Prior unconditional bounds on degree-$2$ del Pezzo surfaces:**
  [Broberg, Corollary 2](https://doi.org/10.1016/S0022-314X(03)00043-X) gives
  $N_U(B) \ll_{X, \varepsilon} B^{9/4 + \varepsilon}$.
  [Ghosh, Kumar, Mallesham, and Singh, Theorem 1 and Corollary 1](https://arxiv.org/pdf/2010.11139#page=2)
  prove $N(B) \ll_{F, \varepsilon} B^{2 + 1/10 + \varepsilon}$ ($2.1 + \varepsilon$) for the
  unrestricted integral cover count $F(x_1, x_2, x_3) = y^2$ on $[-B, B]^3$ (improving
  Broberg's $9/4 + \varepsilon$ and Munshi's $B^{9/4} (\log B)^{3/4}$, and noting
  $O_{F, \varepsilon}(B^{2 + \varepsilon})$ when a diagonal $x_i^4$ coefficient is nonzero).
  [Salberger, Proc. LMS 126(4) (2023)](https://doi.org/10.1112/plms.12508) (quoted for
  del Pezzo surfaces of degree $2 \le d \le 5$ in
  [Glas and Hochfilzer, p. 2](https://arxiv.org/pdf/2401.04759#page=2)) gives the uniform
  unconditional bound $B^{3 / \sqrt{2} + \varepsilon} \approx B^{2.1213 + \varepsilon}$ over
  $\mathbb Q$ (and announced $B^{11/6 + \varepsilon}$ when $X$ is split over $\mathbb Q$).
* **Prior conditional bound:** [Glas and Hochfilzer, Theorem 1.2 and §7](https://arxiv.org/pdf/2401.04759#page=2)
  prove $N_U(B) \ll_{X, \varepsilon} B^{3/2 + \varepsilon}$ conditionally on the Elliptic
  Curve Rank Conjecture $\operatorname{rank}(E) = o(\log N_E)$, and note on p. 2 that for
  $1 \le d \le 3$ Manin's conjecture was previously unknown for any single smooth del Pezzo
  surface.
* **Fermat double plane $x_0^4 + x_1^4 + x_2^4 = y^2$:**
  [Browning, p. 53, problem (v)](https://cims.nyu.edu/~tschinke/books/gauss-dirichlet/browning.pdf#page=15)
  explicitly asks for an exponent strictly below $2$ for the unrestricted integer count
  $\#\{(x_0, x_1, x_2, y) \in \mathbb Z^4 : |x_0|, |x_1|, |x_2| \le B,\;
  x_0^4 + x_1^4 + x_2^4 = y^2\}$ (where diagonal representation bounds give only
  $O_\varepsilon(B^{2 + \varepsilon})$, and indefinite forms such as $x_0^4 + x_1^4 - x_2^4 = y^2$
  with $\mathbb Q$-rational $(-1)$-curves genuinely have $\gg B^2$ integral solutions).
  [`card_sum_three_fourth_powers_eq_square_le`](FermatDoublePlane.lean) establishes the optimal
  exponent $1 + \varepsilon$ for this unrestricted integer count.
* **Smooth cubic surfaces ($d = 3$) and shared relative-Jacobian machinery:**
  [`CubicSurfaces.manin_upper`](../../CubicSurfaces/Projective.lean) settled $d = 3$ in
  $\mathbb P^3$; here $d = 2$ is a weighted double cover of $\mathbb P^2$ whose fiber over
  every non-bitangent rational line in $\mathbb P^2$ is a genus-$1$ (or non-split singular)
  curve $y^2 = F|_\ell(u)$ rather than three collinear points in $\mathbb P^3$. While the
  general-type statement of Vojta's height inequality does not apply to Fano surfaces
  ($K_X = -(-K_X)$ anti-ample), [`Balance.lean`](Balance.lean) directly reuses the
  [relative Jacobian theorem](../../Core/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean)
  from [OpenAI's formalization](../../Core/NOTICE).

## Proof outline

1. **Branch quartic and three affine charts ([`Model.lean`](Model.lean)).** Points with
   $y = 0$ lie on the smooth plane quartic $F(x_0, x_1, x_2) = 0$ in $\mathbb P^2$;
   [`smoothQuartic_no_line`](Model.lean) and mod-$q$ tangency give
   [`branch_locus_bound`](Model.lean). Points with $y \ne 0$ have $(x_0, x_1, x_2) \ne 0$
   and are covered by permuting $(x_0, x_1, x_2)$ so $x_2 \ne 0$, where $\pi$ has fiber
   size at most $2$ ([`choose_lifts_dp2`](Model.lean)).
2. **Uniform plane-curve and rational-line determinant bounds
   ([`LineDeterminant.lean`](LineDeterminant.lean)).** Write $B = X^K$. For irreducible
   plane curves $p \in \mathbb Q[a, b]$ of degree $2 \le \deg p \le d$,
   [`plane_curve_ge_two_bound`](LineDeterminant.lean) applies linear elimination and mod-$q$
   tangency directly to the weight-$1$ coordinates $(x_0, x_1, x_2)$ ($q > 2 X^K$), forcing
   collinearity in $\mathbb P^2$ within each residue class while an invertible affine shear
   excludes lines from $\{p = 0\}$. For $\deg p = 1$ (rational lines $\ell \subset \mathbb P^2$),
   [`line_locus_dp2_bound`](LineDeterminant.lean) lifts the square root of $F|_\ell$ on each
   mod-$q$ residue class ($X^{K + 2} < q \le X^{K + 3}$) by Newton–Hensel iteration in
   $(\mathbb Z / q^L \mathbb Z)[T]$ ($d_0 = K + 1$, $N = 4 d_0$, $L = N(N - 1)/2$).
   Multilinear alternating expansion of the $N \times N$ monomial matrix on
   $\{1, \dots, u^{2 d_0}, w_y, \dots, w_y u^{2 d_0 - 2}\}$ shows $q^L \mid \det M$, while
   $|\det M| \le N! (C_F X^{2 K d_0})^N < q^L$ forces $\det M = 0$ for every $N$-tuple in
   the class. Rank deficiency yields a nonzero relation $A(u) + w_y B(u) = 0$ on the entire
   class, and coprime cancellation in $\mathbb Q[u]$ ensures $A^2 - F|_\ell B^2 \ne 0$ of
   degree $\le 4 d_0$ whenever $F|_\ell$ is not a square in $\mathbb Q[u]$.
3. **Three ordinary logarithmic charts and multi-prime relative Jacobian balance
   ([`Balance.lean`](Balance.lean)).** Iterating the shared second-moment class
   selector ([`PlaneCurveSieve.lean`](../../Core/NumberTheory/SurfaceSieve/PlaneCurveSieve.lean))
   across $n = r + 1$ primes in $(X^\ell, X^{\ell + 1}]$ ($\ell = b_{r + 1} + r + 9$,
   $K = r \ell$, $m = 6(r + 1)$) produces algebraically independent generic tuples in the
   ultrafield limit, over which $c_i^2 = F(a_i, b_i, 1)$ is an algebraic extension of
   bounded height. Applying the
   [relative Jacobian theorem](../../Core/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean)
   ([`Core/NOTICE`](../../Core/NOTICE)) via [`ShearedJacobian.lean`](../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean)
   relative to $(da_i \wedge db_i) / c_i$, the three ordinary
   coordinate pairs $(b_i, c_i)$, $(a_i, c_i)$, and $(a_i^2 / c_i, b_i^2 / c_i)$ have Jacobians
   $-F_0 / (2 b_i c_i)$, $F_1 / (2 a_i c_i)$, and $F_2 / (a_i b_i c_i)$ (the last via Euler's
   identity $a_i F_0 + b_i F_1 + F_2 = 4 c_i^2$). Placewise rescaling by
   $t = x_2 / x_{\text{base } r}$ puts $(t a_i, t b_i, t)$ on the unit sphere, forces
   $|t^2 c_i|_v \le 1$ at every finite place, and bounds $\max_k |t^3 F_k|_v \ge e^{-E(v)}$
   via the $3$-variable Nullstellensatz ([`ProjectiveSmooth.loss`](../../Core/NumberTheory/AdelicPlaceCharges.lean)).
   Summing the sheared gains at the $n$ selected primes against the relative Jacobian inequality
   contradicts the product formula for large $X$.

The target `lake build TruthMines.Results.DelPezzoDegreeTwo.Solution` compiles the statement (`Statement.lean`), proof modules (`Model.lean`, `LineDeterminant.lean`, `Balance.lean`, `FermatDoublePlane.lean`), and all four headline claims in `Solution.lean`.
