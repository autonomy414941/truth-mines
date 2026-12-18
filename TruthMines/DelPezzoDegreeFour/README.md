# Manin's Conjecture Upper Bound for Every Smooth del Pezzo Surface of Degree Four over $\mathbb{Q}$

## Main Theorems

Every smooth del Pezzo surface $X$ of degree $4$ over $\mathbb{Q}$ is embedded by its
anticanonical linear system $-K_X = \mathcal{O}_X(1)$ as a smooth complete intersection of two
quadrics

$$X = V(Q_1, Q_2) \subset \mathbb{P}^4, \qquad Q_1, Q_2 \in \mathbb{Z}[X_0, X_1, X_2, X_3, X_4],$$

where the $2 \times 5$ Jacobian matrix $(\partial_j Q_1(u), \partial_j Q_2(u))$ has rank $2$ at
every nonzero point $u \in \overline{\mathbb{Q}}^5$ with $Q_1(u) = Q_2(u) = 0$ (`SmoothPair Q₁ Q₂`).
Let $U \subset X$ denote the complement of the $\mathbb{Q}$-rational lines on $X$ (`OffLines5 Q₁ Q₂`),
and let $N_U(B)$ count points $P = [x_0 : x_1 : x_2 : x_3 : x_4] \in U(\mathbb{Q})$ represented by
coprime integer vectors of anticanonical height $\max_{0 \le i \le 4} |x_i| \le B$.

1. **General Unconditional Manin Upper Bound ([`Balance.lean`](Balance.lean), `manin_degree_four_upper`)**:
   For **every** smooth complete intersection of two quadrics $X = V(Q_1, Q_2) \subset \mathbb{P}^4$
   over $\mathbb{Q}$ and every $\varepsilon > 0$, there exists $C = C(Q_1, Q_2, \varepsilon) > 0$
   such that every finite set $s \subset \mathbb{Z}^5 \setminus \{0\}$ of pairwise projectively
   distinct points (`Separated5 s`) on $V(Q_1, Q_2)$ (`OnDP4 Q₁ Q₂ x`) away from all
   $\mathbb{Q}$-rational lines (`OffLines5 Q₁ Q₂ x`) with $\max_{0 \le i \le 4} |x_i| \le B$
   (`Small5 B x`) satisfies

   $$\#s \le C B^{1 + \varepsilon}.$$

   No $\mathbb{Q}$-rational conic bundle structure on $X$, no rationality hypothesis, and no
   elliptic-curve rank conjecture is assumed.

2. **Zero-Excluded-Subset Bound on a Minimal Non-Rational Surface ([`MinimalDiagonalSurface.lean`](MinimalDiagonalSurface.lean), `minimal_diagonal_dp4_upper`, `card_minimal_diagonal_dp4_int_le`)**:
   Consider the smooth complete intersection $X_0 = V(\mathrm{diagQ}_1, \mathrm{diagQ}_2) \subset \mathbb{P}^4$
   defined by

   $$5 x_0^2 + 5 x_1^2 + x_2^2 = 5 x_3^2 + 6 x_4^2, \qquad 5 x_0^2 + 2 x_1^2 + 2 x_2^2 = 4 x_3^2 + 5 x_4^2.$$

   We certify in Lean that:
   * $X_0$ is smooth over $\overline{\mathbb{Q}}$ (`diagDP4_smooth`);
   * None of the $5$ singular rank-$4$ pencil quadric discriminants
     $\delta_k = \prod_{j \ne k} (A_j B_k - A_k B_j) \in \{-1875, 15600, 1680, 300, -455\}$
     (squarefree parts $\{-3, 39, 105, 3, -455\}$) is a square in $\mathbb{Q}$
     (`diagDP4_pencil_discriminants_nonsquare`), so $\operatorname{rk} \operatorname{Pic}(X_0) = 1$,
     $X_0$ is **non-rational** over $\mathbb{Q}$, and $X_0$ admits **no $\mathbb{Q}$-rational conic bundle**;
   * $X_0(\mathbb{Q})$ contains the non-proportional points $[1 : 1 : 1 : 1 : 1]$ and
     $[11 : 7 : 1 : 5 : 11]$ (`diagWitness1_onDP4`, `diagWitness2_onDP4`,
     `diagWitness_not_proportional`), whence $X_0$ is $\mathbb{Q}$-unirational and $X_0(\mathbb{Q})$
     is Zariski-dense;
   * Modulo $3$, $X_0$ is anisotropic on every coordinate hyperplane $\{X_r = 0\}$, so every
     nonzero rational or integer solution has all $5$ coordinates nonzero (`diagDP4_coord_ne_zero`)
     and $X_0$ contains **zero** $\mathbb{Q}$-rational lines (`diagDP4_offLines`).

   Consequently, for every $\varepsilon > 0$, **all** projectively distinct rational points of
   $X_0(\mathbb{Q})$ of height $\le B$ satisfy $N_{X_0}(B) \ll_\varepsilon B^{1 + \varepsilon}$
   with **zero** excluded subvariety (`minimal_diagonal_dp4_upper`), and the total number of
   unrestricted integer solutions $(x_0, x_1, x_2, x_3, x_4) \in [-B, B]^5$ satisfies
   $\ll_\varepsilon B^{1 + \varepsilon}$ (`card_minimal_diagonal_dp4_int_le`), optimal up to
   $B^\varepsilon$ by $\pm k \cdot (1, 1, 1, 1, 1)$ and $\pm k \cdot (11, 7, 1, 5, 11)$.

## Comparison with Prior Literature

| Result | Surface Scope | Hypothesis | Upper Bound on $N_U(B)$ |
| --- | --- | --- | --- |
| [Browning & Swarbrick-Jones (2014)](https://arxiv.org/abs/1305.3358); [Glas & Hochfilzer (2024), Thm. 1.3](https://arxiv.org/abs/2401.04759) | Degree-$4$ del Pezzo surfaces **admitting a $\mathbb{Q}$-conic bundle** ($\rho(X) \ge 2$) | Requires a $\mathbb{Q}$-rational conic bundle on $X$ | $B^{1 + \varepsilon}$ |
| [Glas & Hochfilzer (2024), Thm. 1.2](https://arxiv.org/abs/2401.04759) | General smooth degree-$4$ del Pezzo surfaces over $\mathbb{Q}$ | **Conditional** on the Elliptic Curve Rank Conjecture | $B^{5/4 + \varepsilon}$ |
| [Salberger (2023)](https://doi.org/10.1112/plms.12508) | General smooth degree-$4$ del Pezzo surfaces over $\mathbb{Q}$ | Unconditional | $B^{3/2 + \varepsilon}$ |
| **This directory (`manin_degree_four_upper`)** | **Every smooth degree-$4$ del Pezzo surface over $\mathbb{Q}$** (including minimal $\rho(X) = 1$, non-rational surfaces with no $\mathbb{Q}$-conic bundle) | **Unconditional** | **$B^{1 + \varepsilon}$** |

Note on blowing up a rational point: when $\rho(X) = 1$ and $P \in X(\mathbb{Q})$ (such as on $X_0$
above; see [Kunyavskii–Skorobogatov–Tsfasman (1989)](https://doi.org/10.24033/msmf.338) and
[Shramov & Trepalin (2025)](https://arxiv.org/abs/2512.19660)), blowing up $P$ produces a smooth
cubic surface $\pi : Y \to X$ ($K_Y^2 = 3$) with a conic bundle, **not** a conic bundle on $X$:
because $-K_Y = \pi^*(-K_X) - E$, points on $X$ of anticanonical height $H_{-K_X}(Q) \le B$ can lift
to $-K_Y$-height up to $B$ only away from $P$ and in general distort the anticanonical height by the
exceptional divisor $E$ (which is precisely why Glas & Hochfilzer obtain only conditional
$B^{5/4 + \varepsilon}$ via elliptic fibrations after blowing up two points). Note also that
[Tran (2018)](https://doi.org/10.4064/aa170321-24-3) treats genus-$1$ **curves**
$C = V(Q_1, Q_2) \subset \mathbb{P}^3$, not surfaces in $\mathbb{P}^4$.

## Proof Architecture and Module Layout

* [`Model.lean`](Model.lean):
  * Homogeneous $5$-variable projective model `OnDP4`, `SmoothPair`, `OffLines5`, and coordinate
    permutation charts `ChartDP4` (`x 4 ≠ 0` and vertical $2 \times 2$ Jacobian minor
    $M_{23}(x) = (\partial_2 Q_1 \partial_3 Q_2 - \partial_3 Q_1 \partial_2 Q_2)(x) \ne 0$).
  * `exists_chartDP4`: uses Euler's quadratic identity $\sum_{i=0}^4 x_i \partial_i Q_s(x) = 0$ on
    $X$ to show that at every nonzero rational point $x \in X(\mathbb{Q})$, some nonvanishing
    $2 \times 2$ minor $M_{jk}(x) \ne 0$ is accompanied by a third nonzero coordinate $x_l \ne 0$
    ($l \notin \{j, k\}$), so $120$ coordinate permutations cover $U(\mathbb{Q})$.
  * `choose_lifts_dp4`: bounds each vertical fiber of the projection
    $\pi : [x_0 : \dots : x_4] \mapsto (x_0/x_4, x_1/x_4)$ on `ChartDP4` by $\le 25$ via planar
    Bézout ($q_1, q_2 \in \mathbb{Q}[U, V]$ of degree $\le 2$ cannot be proportional when
    $M_{23} \ne 0$, and line components meet $U(\mathbb{Q})$ in $\le 2$ points).
  * `hyperplane_nonproportional` and `SmoothPair.loss`: proves that $Q_1|_{X_r = 0}$ and
    $Q_2|_{X_r = 0}$ are $\mathbb{Q}$-linearly independent on any smooth $V(Q_1, Q_2) \subset \mathbb{P}^4$,
    and establishes the $5$-variable Nullstellensatz lower bound across the $10$ Jacobian $2 \times 2$
    minors $M_{jk}$ on the $v$-adic unit sphere of $V(Q_1, Q_2)$ at every place $v$ of $\mathbb{Q}$.
* [`CurveBound.lean`](CurveBound.lean):
  * Proves the uniform auxiliary plane-curve bound `curve_bound_dp4`: for every irreducible curve
    $p \in \mathbb{Q}[U, V]$ of total degree $\le d$ (crucially **including lines** $\deg p = 1$,
    since the preimage $\pi^{-1}(\ell) = X \cap H$ of a base line $\ell \subset \mathbb{A}^2$ is a
    hyperplane section $V(Q_1, Q_2, L) \subset \mathbb{P}^4$, generically a genus-$1$ curve rather
    than a union of lines), at most $O_{Q_1, Q_2, K, d}(X^{K + 3})$ points of `ChartDP4` at height
    $X^K$ project to $\{p = 0\}$.
  * Constructs an auxiliary complete-intersection determinant polynomial vanishing along lifts via the
    codimension-$2$ horizontal tangent vector
    $T = M_{23} \partial_0 + 0 \partial_1 - M_{03} \partial_2 + M_{02} \partial_3$ (`jet5`), and
    bounds singular/vertical mod-$q$ fibers polymorphically over $\mathbb{F}_q$ (`vertical_conics_card`,
    $\le 10$ mod-$q$ lifts wherever $M_{23} \not\equiv 0 \pmod q$).
* [`Balance.lean`](Balance.lean):
  * Passes to an ultraproduct of generic $n$-prime congruent $m$-tuples (`BatchDP4`), proves
    nonvanishing of both vertical algebraic coordinates $c_{1,j}, c_{2,j}$ in the ultraproduct via
    `hyperplane_nonproportional` + `OffLines5` (`ext1_ne_dp4`, `ext2_ne_dp4`), and verifies the
    transcendence basis property (`ModelDP4`) via Kähler derivations.
  * Defines the $10$ ordinary logarithmic coordinate charts `ordinaryDP4 α u`
    ($\alpha \in \mathrm{Fin}\;10$ indexing $0 \le j < k \le 4$ with retained triple
    $r_0 < r_1 < r_2$), proving the exact logarithmic Kähler determinant identity
    $\mathrm{area}(D_0, D_1, \mathrm{ordinaryDP4}\;\alpha\;u) = (-1)^{j+k+1} M_{jk}(u) / (u_{r_0} u_{r_1} u_{r_2} M_{23}(u))$
    (`ordinaryDP4_det`) via the $2 \times 4$ Plücker identity and Euler's quadratic relations.
  * Rescales placewise by $t = x_4 / x_{r_{\max}}$: because $\deg M_{jk} = 2$ while
    $\mathrm{denom} = A_{r_0} A_{r_1} A_{r_2}$ has degree $3$ in $t$, $t^3 / t^3$ cancels leaving the
    exact anticanonical factor $|t|_v$ (`-K_X = O_X(1)`) with `penalty + log |denom|_v ≤ 0` at
    **every** place $v$ of $\mathbb{Q}$ (`denom_penalty_dp4`, zero archimedean loss). Balancing
    against `relativeJacobianBound` across $n = r + 1$ primes proves `manin_degree_four_upper`.
* [`MinimalDiagonalSurface.lean`](MinimalDiagonalSurface.lean):
  * Formalizes $X_0 = V(\mathrm{diagQ}_1, \mathrm{diagQ}_2) \subset \mathbb{P}^4$ and proves
    `diagDP4_smooth`, `diagDP4_pencil_discriminants_nonsquare`, `diagWitness1_onDP4`,
    `diagWitness2_onDP4`, `diagWitness_not_proportional`, `diagDP4_coord_ne_zero`,
    `diagDP4_offLines`, `minimal_diagonal_dp4_upper`, and `card_minimal_diagonal_dp4_int_le`.
