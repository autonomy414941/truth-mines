# Characteristic-Free Local GRS Binary-Form Duality and Frobenius-Socle Slack for Chowdhury's Lifted Arc Matrix

## Mathematical Overview

Let $F$ be an arbitrary field, $k = b + 1 \ge 2$ the ambient vector dimension, $e \ge 0$ a lift
degree, and $v \in F^{m \times (b+1)}$ an $m$-point projective arc in $\mathrm{PG}(b, F)$
(`TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc v`). Chowdhury ([*Electron. J. Combin.* 23(4), #P4.29, 2016](https://doi.org/10.37236/5713);
preprint [*arXiv:1511.03623*](https://arxiv.org/abs/1511.03623)) introduced the lifted
determinant-inclusion matrix $M_v^{\uparrow e}$ (`TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury v e`), whose rows
are indexed by $b$-subsets $C \subseteq \{0, \dots, m-1\}$ and whose columns are indexed by
disjoint pairs $(U, S)$ with $|U| = e$ and $|S| = b - 1$:

$$(M_v^{\uparrow e})_{C, (U, S)} = \begin{cases} \prod_{u \in U} \det(v_u, v_C) & \text{if } S \subseteq C \text{ and } C \cap U = \varnothing, \\ 0 & \text{otherwise.} \end{cases}$$

Full row rank of $M_v^{\uparrow e}$ at $m = q + 2$ and $e = q - 2k + 5$ precludes the extension of a
$(q+1)$-arc to a $(q+2)$-arc in $\mathrm{PG}(k-1, \mathbb{F}_q)$. Building on Ball ([*J. Eur. Math. Soc.* 14, 733–748, 2012](https://doi.org/10.4171/JEMS/316)),
Xiang Fan ([*arXiv:2610.03740v2*, Oct 2026](https://arxiv.org/abs/2610.03740), Section 4.4,
Theorem 4.4) proved that over any field of positive characteristic $p > 0$, $M_v^{\uparrow e}$ has
full row rank on every $m$-arc in $\mathrm{PG}(b, F)$ ($b = k - 1 \ge 1$) whenever

$$b + e \le m \le b + e + \min\{b - 1, \, (e + 1)(p - 2)\}$$

(in local GRS dual-degree coordinates $d = m - b - e - 1 \ge 0$, whenever $b \ge d + 2$ and
$(e + 1)(p - 2) \ge d + 1$), establishing the MDS conjecture over odd prime-power fields
$\mathbb{F}_q$ in the linear range $2 \le k \le B(p, q)$ with
$B(p, q) = \lfloor ((p - 2)q + 6p - 10)/(2p - 3) \rfloor$ (while even characteristic was settled by
Chen and Huang, [*arXiv:2610.28208v1*, Oct 2026](https://arxiv.org/abs/2610.28208)).

Above Fan's threshold, `TruthMines.Results.ChowdhuryArcMatrixRankSeparation` showed that normal rational
subarcs force rank deficiency of $M_v^{\uparrow e}$ whenever $m > b + e + \min(b - 1, (e + 1)(p - 2))$.
Understanding whether **non-normal-rational** arcs can also lie in the left kernel of
$M_v^{\uparrow e}$ requires an exact, characteristic-free algebraic description of
$\ker((M_v^{\uparrow e})^\top)$ valid for **every** arc $v$ and **every** field $F$.

This package develops:
1. the exact characteristic-free local GRS quotient binary-form characterization of
   $\ker((M_v^{\uparrow e})^\top)$ across all fields, ambient dimensions, lift degrees, and dual
   degrees (`LocalBinaryFormDuality.lean`);
2. all-field rank-deficiency criteria for $b \ge 2, e \ge 0$ at dual degrees $d = 0$ and
   $d = 1$ (`DualDegreeZeroAndPlaneConic.lean`, `HigherDimDualDegreeOneRigidity.lean`), covering:
   - at $d = 1$ in characteristic $2$ (`(2 : F) = 0`), universal rank deficiency of dimension
     $\ge b + 1$ across **all** $b \ge 1$ and $e \ge 0$ (exact dimension $3$ at $b = 2$);
   - at $d = 1, b = 2, e \ge 0$ with $(2 : F) \ne 0$, the projective-plane conic criterion
     (`LiesOnPlaneConic v`);
   - at $d = 1, b \ge 3, e \ge 1$ with $(2 : F) \ne 0$, unconditional full row rank (extending Fan's
     odd-characteristic result to characteristic $0$);
   - at $d = 1, b \ge 3, e = 0$ with $(2 : F) \ne 0$, the exact dichotomy
     $(M_v^{\uparrow 0})^\top y = 0 \iff \exists \kappa \in F,\; 3\kappa = 0 \land y \equiv \kappa$
     (full row rank when $(3 : F) \ne 0$, and an exact $1$-dimensional constant left kernel in
     characteristic $3$);
3. explicit characteristic-free individual-arc sub-arc deletion and projective point-contraction
   left-kernel transfers, the universal all-field Gale–Plücker complement-determinant left kernel at
   $b = d + 1, e = 1, m = 2b + 1$ (proving universal sharpness of the dimension threshold
   $b \ge d + 2$ in every characteristic), a characteristic-$0$-inclusive zero-excess reduction for
   $b \ge d + 2$, and sign-free symmetric cubic reciprocity at $d = 3$
   (`SubArcTransferAndGeneralRigidity.lean`);
4. the Frobenius-socle slack invariant governing the first dimension beyond Fan's bound $k = B(p, q) + 1$
   (`FrobeniusSlackAndThresholdExcess.lean`).

## Relation to Prior Literature and Distinction from Fan Theorem 4.4

- **Xiang Fan ([*arXiv:2610.03740v2*](https://arxiv.org/html/2610.03740v2), Section 4.4, Theorem 4.4 & Lemma 4.6)**:
  Over an arbitrary field $F$ of **positive characteristic $p > 0$**, Fan's Theorem 4.4 proves that
  $M_v^{\uparrow e}$ ($k = b + 1 \ge 2$, $n = e \ge 0$) has full row rank whenever
  $b + e \le m \le b + e + \min\{b - 1, (e + 1)(p - 2)\}$, i.e., for $d = m - b - e - 1 \ge 0$,
  whenever **$p = \mathrm{char}(F) > 0$, $b \ge d + 2$, and $(e + 1)(p - 2) \ge d + 1$**. The table
  below compares Fan's range with the rank criteria and kernel descriptions formalized here.

| Regime $(d, b, e, \mathrm{char}(F))$ | Covered by Fan Thm. 4.4 (`arXiv:2610.03740v2`)? | Result & Lean Theorem in `ChowdhuryBinaryFormDuality` |
| --- | --- | --- |
| $d = 0$, $b \ge 2, e \ge 0$, odd $p \ge 3$ | **Yes** ($b \ge 2$, $(e+1)(p-2) \ge 1$) | Full row rank (`chowdhury_dualDegreeZero_fullRowRank_of_two_ne_zero`) |
| $d = 0$, $b \ge 2, e \ge 0$, $\mathrm{char}(F) = 0$ | **No** (Fan assumes $p > 0$) | Direct characteristic-zero proof of full row rank (`chowdhury_dualDegreeZero_fullRowRank_of_two_ne_zero`) |
| $d = 0$, $b \ge 1, e \ge 0$, $\mathrm{char}(F) = 2$ | **No** ($(e+1)(2-2) = 0 < 1$) | **New**: universal $1$-dimensional nowhere-zero left kernel (`chowdhury_dualDegreeZero_charTwo_leftKernel_iff`) |
| $d = 1$, $b \ge 3, e \ge 1$, odd $p \ge 3$ | **Yes** ($b \ge 3$, $(e+1)(p-2) \ge 2$) | Full row rank via quotient-$\mathrm{PG}(3)$ forms (`chowdhury_higherDim_dualDegreeOne_fullRowRank_of_two_ne_zero`) |
| $d = 1$, $b \ge 3, e \ge 1$, $\mathrm{char}(F) = 0$ | **No** (Fan assumes $p > 0$) | Direct characteristic-zero proof of full row rank (`chowdhury_higherDim_dualDegreeOne_fullRowRank_of_two_ne_zero`) |
| $d = 1$, $b \ge 3, e = 0$, $p \ge 5$ / $\mathrm{char}(F) = 0$ | **$p \ge 5$: Yes**; **$\mathrm{char}\,0$: No** | Full row rank (`chowdhury_higherDim_dualDegreeOne_zeroExcess_fullRowRank`) |
| $d = 1$, $b \ge 3, e = 0$, $\mathrm{char}(F) = 3$ | **No** ($(0+1)(3-2) = 1 < 2$) | Wilson inclusion-matrix specialization: exact $1$-dimensional constant left kernel (`chowdhury_higherDim_dualDegreeOne_zeroExcess_charThree_leftKernel_iff`) |
| $d = 1$, $b \ge 1, e \ge 0$, $\mathrm{char}(F) = 2$ | **No** ($(e+1)(2-2) = 0 < 2$) | **New**: universal rank deficiency with $\dim \ker \ge b + 1$ (`chowdhury_dualDegreeOne_charTwo_pointKernel_linearIndependent`; $\dim \ker = 3$ at $b = 2$) |
| $d = 1$, $b = 2, e \ge 0$, $\mathrm{char}(F) \ne 2$ | **No** ($b = 2 < d + 2 = 3$) | **New**: arc-dependent conic iff criterion `LiesOnPlaneConic v` (`chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_liesOnPlaneConic`) |
| Any $d \ge 0$, $b = d + 1, e = 1$, any field $F$ | **No** ($b = d + 1 < d + 2$) | Complementary-minor formula: universal nowhere-zero Gale–Plücker left kernel (`galeComplementKernelVec_in_leftKernel`) |
| General $d \ge 0$, $b \ge d + 2, e \ge 0$, $\mathrm{char}(F) = 0$ or $p \ge d + 3$ | **$p \ge d + 3$: Yes** (and Fan reaches smaller $p$ when $(e+1)(p-2) \ge d+1$); **$\mathrm{char}\,0$: No** | Full row rank via zero-excess reduction + individual-arc transfers (`chowdhury_general_fullRowRank_of_ge_dualDegree_add_two`) |
| Arbitrary $(m, b, e, d)$, arbitrary field $F$ | **No** (iff left-kernel structure & individual-arc maps) | **New**: iff local GRS binary-form duality (`chowdhury_leftKernel_iff_local_binaryForm`) & individual-arc sub-arc/quotient transfers (`subArc_leftKernel_transfer`, `contracted_leftKernel_transfer`) |
- **D. H. Gottlieb (*Proc. Amer. Math. Soc.* 17, 1233–1237, 1966) and [R. M. Wilson (*Europ. J. Combin.* 11, 609–615, 1990)](https://doi.org/10.1016/S0195-6698(13)80046-7)**:
  `chowdhury_zeroExcess_critical_fullRowRank` formalizes via an explicit bidiagonal shell-sum
  recurrence the critical middle-layer case ($(d+1)$-subsets vs. $(d+2)$-subsets of a $(2d+3)$-set
  when $1, \dots, d + 2$ are invertible in $F$) of the classical subset-incidence rank theorem. At $e=0$, $m=b+2$, taking complements gives the inclusion matrix of pairs versus triples. In characteristic three, Wilson’s diagonal form gives nullity one and the constant vector spans the kernel.
- **Related results in `TruthMines.ArcMatrixKernelRigidity`**:
  For characteristic-$3$ zero-slack rigidity (`H4*(k)` at $b = k - 1, e = k - 4, m = 3k - 7$), the
  base dimension $k = 5$ ($8$-arcs in $\mathrm{PG}(4, F)$) is settled in
  `TruthMines.ArcMatrixKernelRigidity.h4star5_char_three_iff`, so
  the open characteristic-$3$ zero-slack NRC rigidity frontier is scoped
  to $k \ge 6$ (starting with $H_4^*(6)$ on $11$-arcs in $\mathrm{PG}(5, F)$ at $d = 3$).

## Main Results

### 1. Frobenius-Socle Slack Invariant and Characteristic-Three Zero-Slack Boundary (`FrobeniusSlackAndThresholdExcess.lean`)

- **Frobenius-socle slack and Fan threshold excess** (`frobeniusSlack`, `fanGap`,
  `frobeniusSlack_at_fanSubarc_eq_fanGap_sub_one`, `frobeniusSlack_eq_grsDualDegreeInt_sub`):
  defines $\sigma_F(p, b, e, m) = m - b - (e + 1)(p - 1) = d - (e + 1)(p - 2)$ and
  $\Delta_{\mathrm{Fan}}(p, q, k) = (2p - 3)k - ((p - 2)q + 6p - 10)$, proving projection invariance
  under $(b, e, m) \mapsto (b - 1, e, m - 1)$ and the exact identity
  $\sigma_F(p, k - 1, q - 2k + 5, q + 2) = \Delta_{\mathrm{Fan}}(p, q, k) - 1$.
- **Characteristic-three uniqueness of the zero-slack boundary beyond Fan’s bound**
  (`firstOpen_frobeniusSlack_eq_zero_iff`, `firstOpen_frobeniusSlack_pos_of_prime_ge_five`):
  for every odd prime $p$ and exponent $h \ge 1$ ($q = p^h$), the first dimension beyond Fan’s bound
  $k = B(p, q) + 1$ satisfies $\sigma_F = 0$ if and only if $p = 3$ (whereas every prime
  $p \ge 5$ has strictly positive slack $\sigma_F \ge 1$ at $k = B(p, q) + 1$).
- **All-dimension characteristic-three zero-slack NRC rank deficiency**
  (`nonnegSlack_nrc_rank_deficient`, `charThree_firstOpen_level_nrc_rank_deficient`):
  over any field of characteristic $3$ and every ambient dimension $k \ge 5$, every $(3k - 7)$-point
  normal rational subarc in $\mathrm{PG}(k - 1, F)$ has rank-deficient `chowdhury v (k - 4)`.

### 2. Characteristic-Free Local GRS Binary-Form Duality and Plane Reciprocity (`LocalBinaryFormDuality.lean`)

- **Homogeneous Euler–Lagrange residue identity & projective GRS duality**
  (`homogeneous_euler_lagrange_sum_eq_zero`, `projective_grs_duality_iff`):
  proved over an arbitrary field $F$ without algebraic closure or characteristic restrictions via
  column-zero cofactor expansion of augmented projective Vandermonde determinants. On $d + e + 2$
  pairwise distinct points $(x_i : y_i) \in \mathrm{PG}(1, F)$, a vector $z$ annihilates all
  $e$-fold bracket products if and only if $z_i \prod_{j \ne i} (x_j y_i - x_i y_j) = f(x_i, y_i)$
  for a unique homogeneous degree-$d$ binary form $f$.
- **Lower-endpoint full row rank & exact local binary-form duality**
  (`chowdhury_fullRowRank_at_lower_endpoint`, `chowdhury_leftKernel_iff_local_binaryForm`):
  at $m = b + e$ ($b \ge 1$), `chowdhury v e` has trivial left kernel over every field. At
  $m = b + e + 1 + d$, define the full-complement-rescaled row weight
  $$Y(C) = y(C) \prod_{j \notin C} \mathrm{minor}(v, C, j)$$
  and alternating insertion sign $\varepsilon(S, i) = (-1)^{\#\{s \in S \mid s < i\}}$. Then
  $(M_v^{\uparrow e})^\top y = 0$ **if and only if** for every $(b - 1)$-subset $S$, there exists a
  unique coordinate-free homogeneous degree-$d$ quotient binary form $g_S$ on
  $F^{b+1} / \mathrm{span}(v_S)$ (`IsQuotientBinaryForm v hS d g_S`) such that
  $$Y(S \cup \{i\}) = \varepsilon(S, i)^{d+1} \, g_S(v_i) \qquad \forall i \notin S.$$
- **Overlapping-center plane reciprocity** (`local_binaryForm_plane_reciprocity`):
  for every $(b - 2)$-face $T$ and distinct $p \ne q$ outside $T$, the sign-normalized local forms
  $\tilde{g}_{T, p} = \varepsilon(T, p)^{d+1} g_{T \cup \{p\}}$ satisfy
  $$\tilde{g}_{T, p}(v_q) = (-1)^{d+1} \tilde{g}_{T, q}(v_p).$$

### 3. All-Field Rank-Deficiency Criteria for $b \ge 2, e \ge 0$ at Dual Degrees Zero and One (`DualDegreeZeroAndPlaneConic.lean`, `HigherDimDualDegreeOneRigidity.lean`)

- **Dual degree zero ($d = 0$, $m = b + e + 1$, all $e \ge 0$)**:
  - When $(2 : F) \ne 0$ and $b \ge 2$, $3$-point anti-symmetric plane reciprocity forces
    $2 \tilde{\kappa}_{T, p} = 0$, proving trivial left kernel on every arc
    (`chowdhury_dualDegreeZero_fullRowRank_of_two_ne_zero`; valid in characteristic $0$ and matching Fan
    Theorem 4.4 in odd characteristic $p \ge 3$).
  - When $\mathrm{char}(F) = 2$ and $b \ge 1$, Johnson-graph connectivity proves that the left
    kernel is $1$-dimensional on every arc and spanned by the nowhere-zero vector
    $C \mapsto (\prod_{j \notin C} \mathrm{minor}(v, C, j))^{-1}$
    (`chowdhury_dualDegreeZero_charTwo_leftKernel_iff`).
- **Dual degree one ($d = 1$, $m = b + e + 2$, all $b \ge 2$ and $e \ge 0$, packaged in `chowdhury_dualDegreeOne_all_fields_classification`)**:
  - Local degree-$1$ quotient binary forms along $S$ are exactly ambient linear forms
    $L_S \in (F^{b+1})^*$ vanishing on $\{v_s \mid s \in S\}$, and all insertion signs square to
    $+1$ (`isQuotientBinaryForm_one_iff`, `chowdhury_dualDegreeOne_leftKernel_iff_local_linearForms`).
  - **All-dimension characteristic $2$ (`(2 : F) = 0` / `[CharP F 2]`, all $b \ge 1$, all $e \ge 0$)**
    (`charTwoDualDegreeOnePointKernelVec_in_leftKernel`,
    `chowdhury_dualDegreeOne_charTwo_pointKernel_linearIndependent`,
    `chowdhury_dualDegreeOne_charTwo_nonzero_leftKernel`):
    because $\varepsilon(S, i) = 1$ in characteristic $2$, every arc point $u \in \mathrm{Fin}\,m$
    induces a left-kernel vector $C \mapsto \mathrm{minor}(v, C, u) (\prod_{j \notin C} \mathrm{minor}(v, C, j))^{-1}$,
    and any $(b + 1)$-subset $B \subseteq \mathrm{Fin}\,m$ yields $b + 1$ linearly independent
    left-kernel vectors ($\dim_F \ker((M_v^{\uparrow e})^\top) \ge b + 1$ on every arc).
  - **Projective plane ($b = 2$, $m = e + 4$, all $e \ge 0$) symmetric-bilinear isomorphism and conic dichotomy**
    (`chowdhury_plane_dualDegreeOne_conic_linearEquiv`,
    `chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_liesOnPlaneConic`):
    over **any** field $F$, $\ker((M_v^{\uparrow e})^\top)$ on any $(e + 4)$-arc $v \subset \mathrm{PG}(2, F)$
    is canonically $F$-linearly isomorphic to `arcConicSubmodule v` (symmetric $3 \times 3$ matrices
    $M$ satisfying $v_i^\top M v_i = 0$ for all $i$). This yields a sharp characteristic dichotomy:
    * **Characteristic $2$ (`[CharP F 2]`)**: cross terms $2 M_{jk} x_j x_k$ vanish in $x^\top M x$,
      so `arcConicSubmodule v` is the $3$-dimensional space of zero-diagonal symmetric (alternating)
      $3 \times 3$ bilinear forms (matching the $b + 1 = 3$ point-minor lower bound with equality:
      $\dim_F \ker((M_v^{\uparrow e})^\top) = 3$ on **every** planar $(e + 4)$-arc,
      `chowdhury_plane_dualDegreeOne_charTwo_linearEquiv`).
    * **Characteristic $\ne 2$ (`(2 : F) ≠ 0`)**: symmetric $3 \times 3$ matrices biject with
      $6$-coefficient homogeneous ternary quadratic forms (`evalTernaryQuadForm`), so `chowdhury v e`
      on a planar $(e + 4)$-arc has nontrivial left kernel **if and only if** all $e + 4$ arc points
      lie on a projective plane conic defined by a nonzero quadratic form (`LiesOnPlaneConic v`,
      `chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_liesOnPlaneConic`). In particular, for
      $e = 1$ ($5$-arcs in $\mathrm{PG}(2, F)$), $\dim_F \ker((M_v^{\uparrow 1})^\top) = 1$ on every
      $5$-arc (`chowdhury_plane_fiveArc_leftKernel_linearEquiv`), whereas for $e \ge 2$ ($m \ge 6$),
      non-conic planar arcs have full row rank even though $b = 2 < d + 2 = 3$.
  - **Higher dimensions with positive excess ($b \ge 3$, $e \ge 1$, $m = b + e + 2$, $(2 : F) \ne 0$)**
    (`chowdhury_higherDim_dualDegreeOne_fullRowRank_of_two_ne_zero`):
    above any $(b - 3)$-face $W$, $6$-point quotient-$\mathrm{PG}(3)$ quadratic compatibility forces
    every triple weight $Y(W \cup \{p_0, p_1, p_2\})$ to vanish over every field with $(2 : F) \ne 0$
    (also valid in characteristic $0$; in odd positive characteristic $p \ge 3$, including $p = 3$, full row
    rank is already established by Fan's Theorem 4.4).
  - **Higher dimensions at zero excess ($b \ge 3$, $e = 0$, $m = b + 2$, $(2 : F) \ne 0$)**
    (`chowdhury_higherDim_dualDegreeOne_zeroExcess_leftKernel_iff`,
    `chowdhury_higherDim_dualDegreeOne_zeroExcess_fullRowRank`,
    `chowdhury_higherDim_dualDegreeOne_zeroExcess_charThree_leftKernel_iff`):
    four-triangle cancellation on $(b - 2)$-faces and Johnson-graph connectivity prove
    $(M_v^{\uparrow 0})^\top y = 0 \iff \exists \kappa \in F,\; (3 : F)\kappa = 0 \land \forall C,\, y(C) = \kappa$.
    Hence `chowdhury v 0` has full row rank when $(3 : F) \ne 0$ ($\mathrm{char}(F) = 0$ or $p \ge 5$,
    where $p \ge 5$ matches Fan Theorem 4.4), and has an exact $1$-dimensional constant left kernel
    in characteristic $3$ (`[CharP F 3]`, proving sharpness of Fan's $(e + 1)(p - 2) \ge 2$ threshold
    at $e = 0, p = 3$).

### 4. Functorial Transfers, Universal Gale–Plücker Kernel, Zero-Excess Reduction ($b \ge d + 2$), and Sign-Free Cubic Reciprocity (`SubArcTransferAndGeneralRigidity.lean`)

- **Characteristic-free sub-arc deletion & point-contraction left-kernel transfers**
  (`subArc_leftKernel_transfer`, `chowdhury_fullRowRank_mono_excess`,
  `contracted_leftKernel_transfer`, `chowdhury_fullRowRank_mono_dim`):
  over **every** field $F$ (including characteristics $2$ and $3$), restricting `rescaledWeight v y`
  to any $(b + e' + 1 + d)$-point sub-arc $J \subseteq \mathrm{Fin}\,m$ yields an explicit
  left-kernel vector of $M_{v|_J}^{\uparrow e'}$, and projecting $F^{b+2} \to F^{b+1}$ modulo any
  pivot arc vector $v_w$ transfers left-kernel vectors from $(b + 1, e, d)$ to $(b, e, d)$.
- **Zero-excess subset-incidence inversion & characteristic-$0$ / large-characteristic reduction ($b \ge d + 2$)**
  (`chowdhury_zeroExcess_critical_fullRowRank`,
  `chowdhury_general_fullRowRank_of_ge_dualDegree_add_two`,
  `chowdhury_higherDim_dualDegreeTwo_fullRowRank`,
  `chowdhury_higherDim_dualDegreeThree_fullRowRank`):
  at $e = 0, b = d + 2, m = 2d + 3$, a bidiagonal shell-sum recurrence inverts $(M_v^{\uparrow 0})^\top$
  whenever $1, 2, \dots, d + 2$ are nonzero in $F$ (Gottlieb 1966; Wilson 1990). Combining both
  functorial transfers yields full row rank for all $d \ge 0$, $b \ge d + 2$, and $e \ge 0$ over
  every field of characteristic $0$ or $> d + 2$ (complementing Fan's positive-characteristic bound
  $(e + 1)(p - 2) \ge d + 1$, which for $e \ge 1$ reaches smaller positive primes such as $p = 5$ at
  $(b = 5, e = 2, m = 11, d = 3)$).
- **Universal Gale–Plücker complement-determinant left kernel & all-field sharpness of $b \ge d + 2$**
  (`galeComplementKernelVec_in_leftKernel`, `galeComplementKernelVec_ne_zero_of_isArc`,
  `chowdhury_excessOne_fullRowRank_threshold_sharp`):
  at $e = 1, m = 2b + 1$ ($b = d + 1$, immediately below $b \ge d + 2$), Cramer's identity applied
  to $\mathrm{quotientBracket}(v, S; v_u, v_u) = 0$ proves that
  $y_{\mathrm{Gale}}(C) = (-1)^{\#\{(x, y) \in C \times C^c \mid y < x\}} \det(v_{C^c})$ lies
  identically in $\ker((M_v^{\uparrow 1})^\top)$ over **every** field $F$ and is nowhere zero on
  every $(2b + 1)$-arc. At $e=1$ the linear relation space has dimension $b$. The maximal minors of a basis are proportional to the signed complementary arc minors, so this also specializes the odd-degree relation-minor construction in `TruthMines.ArcMatrixKernelRigidity.formRelation_minor_mem_chowdhuryLeftKernel`.
- **Dual-degree-two skew reciprocity & sign-free dual-degree-three symmetric cubic reciprocity**
  (`dualDegreeTwo_skew_plane_reciprocity`,
  `chowdhury_dualDegreeThree_leftKernel_iff_signFree_cubicForms`,
  `dualDegreeThree_symmetric_cubic_reciprocity`):
  at $d = 3$ ($m = b + e + 4$, the exact dual degree of $H_4^*(6)$ at $k = 6, b = 5, e = 2, m = 11$),
  fourth powers eliminate every insertion and swap sign over every field $F$, reducing
  $\ker((M_v^{\uparrow e})^\top)$ to sign-free local homogeneous cubic quotient forms satisfying
  $g_{T \cup \{p\}}(v_q) = g_{T \cup \{q\}}(v_p)$.

## Module Layout

| File | Role |
| --- | --- |
| `FrobeniusSlackAndThresholdExcess.lean` | Frobenius-socle slack $\sigma_F$, Fan threshold excess bridge, characteristic-$3$ uniqueness of the zero-slack boundary beyond Fan’s bound, and all-dimension nonnegative/zero-slack NRC rank deficiency |
| `LocalBinaryFormDuality.lean` | Homogeneous Euler–Lagrange residue identity, characteristic-free projective GRS duality, quotient frames, exact local binary-form duality for `chowdhury v e`, and overlapping-center plane reciprocity |
| `DualDegreeZeroAndPlaneConic.lean` | Complete $d = 0$ classification (all fields), sign-free $d = 1$ local linear-form duality, projective-plane ($b = 2$) symmetric-bilinear equivalence, char-$2$ $3$-dimensional alternating-form kernel, and $(2 : F) \ne 0$ `LiesOnPlaneConic` equivalence |
| `HigherDimDualDegreeOneRigidity.lean` | Rank-deficiency criteria at $d = 1$ across the remaining regimes: $(2 : F) \ne 0$ full row rank for $b \ge 3, e \ge 1$ (extending Fan Theorem 4.4 to char $0$), all-dimension char-$2$ $(b + 1)$-dimensional subspace of the left kernel spanned by point minors ($b \ge 1, e \ge 0$), zero-excess $b \ge 3, e = 0$ exact constant-kernel dichotomy (`3κ = 0`), and unified `chowdhury_dualDegreeOne_all_fields_classification` |
| `SubArcTransferAndGeneralRigidity.lean` | Characteristic-free sub-arc deletion and point-contraction left-kernel transfers, zero-excess subset-incidence reduction for $b \ge d + 2$, universal Gale–Plücker complement-determinant kernel at $m = 2b + 1$, and sign-free $d = 3$ cubic reciprocity |
| `Statement.lean` | Formal `Claim.*` specifications and coordinate-free definitions for local binary-form duality, dual-degree-one criteria, Gale–Plücker transfers, and Frobenius-socle slack |
| `Solution.lean` | Verified `public theorem` proofs matching every `Claim.*` in `Statement.lean` |
