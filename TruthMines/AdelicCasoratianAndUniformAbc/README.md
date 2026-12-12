# Adelic Casoratian Filtrations, Product-Grid Wronskians, and Conditional Galois-Splitting `EffectiveSubspace → EffectiveRoth`

Pure-kernel Lean 4 formalization (`TruthMines.AdelicCasoratianAndUniformAbc`, zero `sorry`, zero
`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) studying
multi-layer shifted Casoratian matrices, product-grid Wronskian filtrations, three-cusp $S_3$-orbit
proximity extraction, and the conditional Galois-splitting deduction of effective Roth bounds from
`EffectiveSubspaceStatement`.

## Mathematical Overview

Motivated by two multi-center and base-field obstructions proved in
`TruthMines.MultiCenterPadeDeterminantBarriers` (PR #204) — namely (i) linear dependencies and
additive base-row blowup of full Hasse–Schmidt Taylor cones across $k$ centers on the two-layer grid
`gridS`, and (ii) the $[K : \mathbb{Q}]$ rational-exponent collapse when embedding $(p, q) \in \mathbb{Z}^2$
into $K = \mathbb{Q}(\alpha)$ and matching only one real place — this package establishes three
pure-kernel module suites:

### 1. Multi-Layer Shifted Casoratian Non-Vanishing & Place-Dependent Adelic Contraction (`CasoratianMultiCenterFiltration.lean`)

* **Shifted Casoratian matrix (`casoratianMatrix`, `casoratianMatrix_vecMul_eq_zero`, `exists_nonsingular_casoratian_multicenter_minor`)**:
  Replaces full Hasse–Schmidt Taylor cones on `gridS` with a $(k + 1)$-layer shifted grid
  `casoratianGrid k m q v_vec` ($x$-shifts $0 \le r \le k$) pairing one shared polynomial base block
  `AIndex m q` against $k$ center-specific evaluation blocks `Bset j`. Iterated twisted difference
  operators `iterTwistedDiff k z` annihilate every center's exponential-polynomial eigenfunction
  layers (`iterTwistedDiff_eigenfunction_eq_zero`), while `iterCoeffTwisted_eq_zero_imp` proves
  injectivity on the remaining `AIndex m q` polynomial coefficients whenever $z_j \notin \{0, 1\}$,
  guaranteeing an unconditionally non-singular maximal minor over every characteristic-zero field $K$.
* **Place-dependent multi-center adelic determinant bound (`casoratian_placeDependent_adelic_determinant_bound`)**:
  At each active finite place $v \in T_{\mathrm{fin}}(j_{\mathrm{act}})$ (imposing unit conditions
  $v(z_{j_{\mathrm{act}}}) = 1$ and $v(\varpi_{j_{\mathrm{act}}, i}) = 1$ on the active center
  $j_{\mathrm{act}}$) and each active infinite place $w$ ($0 < g_{\mathrm{arch}}(j_{\mathrm{act}}, w)$),
  unimodular block row operations (`casoratianCenterReductionBlock`, $\det = 1$) subtract the
  truncated Hasse–Schmidt binomial expansion (`casoratianRowC_eq_binomial_sum`, with tail set
  cardinality bounded by `card_casoratianTailBinomSet_le` $\le 2^{4\,\mathrm{paramK}(m, q) + 6 + k}$)
  of the locally active center $j_{\mathrm{act}}$ against the shared `AIndex m q` base block. At
  every finite place $v$, the non-active center blocks contribute their local suprema
  (`casoratian_finitePlace_det_le_active_center`, `casoratian_finitePlace_det_le_general`), which
  assemble globally via the number-field Product Formula (`NumberField.prod_abs_eq_one`) into
  $\frac{1}{\mathrm{paramD}(m, q)} \sum_{j=1}^k \mathrm{logHeight}(\mathrm{casoratianPsi}\; k\; m\; q\; v_{\mathrm{vec}}\; z_j\; \varpi_j)$,
  contracting $\sum_{j=1}^k G_{\mathrm{center}}(j)$ against a **single** shared `AIndex m q`
  base-block exponential term $(m + 1) 2^m (9 + 2k / \mathrm{paramD}(m, q))$.

### 2. Product-Grid Wronskians, Adelic Multi-Weight Filtrations & Prime-Degree Shell Collapse (`GeneralizedWronskianSubspaceFiltration.lean`)

* **Simplex average-degree bound (`uniformSimplex_coord_sum_eq`, `uniformSimplex_average_degree_strict_bound`)**:
  Coordinate permutation symmetry on `uniformSimplexSet r D` ($\sum_i \alpha_i < D$, $D \ge 1$) gives
  $r \sum_{\alpha} \alpha_i \le (D - 1) \cdot \#(\text{uniformSimplexSet } r\, D)$, strictly below the
  box ratio $D / 2$ for every dimension $r \ge 2$.
* **Tensor-product Wronskian & full-box Hasse–Schmidt Taylor completeness (`det_productWronskianMatrix_ne_zero`, `det_shiftedProductWronskianMatrix_ne_zero`, `hasseJetEval_taylor_identity`, `exists_low_order_nonvanishing_jet_of_product_grid`)**:
  Proves by induction on dimension $r$ that any product of injective $1$-dimensional node grids has
  non-zero evaluation determinant on `ProductIndexBox d_cap`, and combines it with the multivariate
  Hasse–Schmidt Taylor identity around any basepoint $\xi \in K^r$ to show that every non-zero
  polynomial $c : \text{ProductIndexBox } d_{\mathrm{cap}} \to K$ (`[CharZero K]`) has a
  non-vanishing jet `hasseJetEval d_cap c ξ β ≠ 0` inside the full degree box `ProductIndexBox d_cap`.
* **Place-dependent adelic multi-weight filtration & Liouville floor (`adelic_multiweight_filtration_determinant_bound`, `det_localFrameMatrix_ne_zero_of_linearIndependent`, `unconditional_liouville_subspace_floor`)**:
  For any non-singular $N \times N$ matrix $M$ over a number field $K$, unimodular local filtration
  matrices $U_{\mathrm{arch}}(w)$ ($|{\det U_{\mathrm{arch}}(w)}|_w = 1$) and $U_{\mathrm{fin}}(v)$
  ($|{\det U_{\mathrm{fin}}(v)}|_v = 1$) bound
  $\sum_w m_w \sum_a \gamma_{\mathrm{arch}}(w, a) + \sum_{v \in T} \sum_a (-\log \delta_{\mathrm{fin}}(v, a))$
  by $[K : \mathbb{Q}] N \log N + N \sum_w m_w \log C_{\mathrm{arch}}(w) + N \sum_{v \in S_{\mathrm{pole}}} \log B_{\mathrm{fin}}(v)$.
* **Prime-degree Vandermonde discriminant shell collapse (`discr_le_of_primitive_integer_bound`, `prime_degree_small_shell_collapses_to_int`, `prime_degree_small_shell_card_le`)**:
  Proves via the Vandermonde power-basis discriminant formula that any primitive algebraic integer
  $\alpha \in \mathcal{O}_K$ (`ℚ⟮(α : K)⟯ = ⊤`) bounded by $w(\alpha) \le B_{\mathrm{arch}}$ at all
  infinite places satisfies $|\mathrm{discr}(K)| \le (2 B_{\mathrm{arch}})^{[K:\mathbb{Q}]([K:\mathbb{Q}]-1)}$;
  hence when $[K : \mathbb{Q}]$ is prime and $(2 B_{\mathrm{arch}})^{[K:\mathbb{Q}]([K:\mathbb{Q}]-1)} < |\mathrm{discr}(K)|$,
  every such $\alpha \in \mathcal{O}_K$ lies in $\mathbb{Z}$ and any non-zero shell
  $B_{\mathrm{shell}} \subseteq \mathcal{O}_K \setminus \{0\}$ has cardinality $\le 2 \lfloor B_{\mathrm{arch}} \rfloor$.

### 3. Three-Cusp `S₃`-Orbit Proximity Extraction, Conditional Casoratian Contraction & Conditional Galois-Splitting `EffectiveSubspace → EffectiveRoth` (`MultiCenterOrbitAbcAndRothSubspaceBridges.lean`)

* **Unconditional three-cusp `{0, 1, ∞}` proximity partition vs. conditional Casoratian height contraction (`finitePlace_trichotomy_disjoint`, `extract_sThreeOrbit_simultaneous_proximity`, `sThreeOrbit_three_cusp_casoratian_height_contraction`)**:
  - *Unconditional extraction*: For every $x \in K \setminus \{0, 1\}$, `sThreeSourceOrbit x = ![x⁻¹, (1 - x)⁻¹, x]`
    maps via `abcInvolution` to `sThreeOrbitCenters x = ![(1 - x)⁻¹, x⁻¹, x / (x - 1)]`, partitioning
    `abcFinSupport x` into the three pairwise-disjoint regimes $v(x) < 1$, $v(1 - x) < 1$, and
    $1 < v(x)$ (with pairwise-disjoint archimedean regimes $8 < w(u_j)$) and capturing
    $(2 h_1(x) + h_1(1 - x)) / d \ge (3 h_1(x) - [K : \mathbb{Q}] \log 2) / d$ at a single copy
    ($1 \times [K : \mathbb{Q}] W$) of the integer-division radical rounding loss.
  - *Conditional Casoratian contraction*: Under the distinct-center hypotheses $x \notin \{0, 1, -1\}$,
    $2x \neq 1$, $x^2 - x + 1 \neq 0$ (required by `sThreeOrbitCenters_valid_and_injective`; e.g. at
    $x = -1$ two orbit centers coincide) together with auxiliary multiplier/proximity data
    $(\varpi, \rho_*, \rho, B_{\mathrm{arch}})$, `sThreeOrbit_three_cusp_casoratian_height_contraction`
    contracts $(3 h_1(x) - [K : \mathbb{Q}] \log 2) / (2 q)$ inside one three-center Casoratian
    determinant.
* **Conditional Galois-splitting reduction `EffectiveSubspaceStatement → EffectiveRoth` (`exists_splittingField_root_matching_infinitePlace`, `cauchy_mahler_root_formHeight_le`, `splittingField_multiConjugate_subspace_leftHandSide`, `effectiveSubspace_implies_effective_roth_splittingField`)**:
  Lifts $f \in \mathbb{Z}[X]$ ($\deg f \ge 2$, real root $\alpha \in \mathbb{R}$) to its Galois
  splitting field $E = (f.\mathrm{map}(\mathbb{Z} \to \mathbb{Q})).\mathrm{SplittingField}$ and pairs
  every infinite place $w$ of $E$ with a root $r_w \in E$ satisfying $w.\mathrm{embedding}(r_w) = \alpha \in \mathbb{C}$.
  Under $L(f_I(w, 0)) = (0, 1)$ and $L(f_I(w, 1)) = (1, -r_w)$, `leftHandSide` on coprime $(p, q)$
  equals $(q |p - \alpha q| / \max(|p|, q)^2)^{[E : \mathbb{Q}]}$, cancelling $[E : \mathbb{Q}]$
  against the Subspace exponent, while Product-Formula leading-coefficient cancellation bounds
  `listHeight L ≤ log (∑ i ∈ f.support, |f.coeff i|)` and orthogonal hyperplane rigidity gives
  `affineHeight y = log max(|p|, q)` for non-zero $y \perp (p, q)$. **Conditionally on the open
  hypothesis `EffectiveSubspaceStatement`**, this yields
  $$q^{-2 - \frac{1}{n + 1}} < \left|\alpha - \frac{p}{q}\right|$$
  for all coprime $(p, q)$ satisfying
  $\mathrm{singleBound}(2, \deg f + 1, [E : \mathbb{Q}], 2n + 1) \cdot (1 + \log \|f\|_1 + \log |\mathrm{discr}(E)|) < \log q$.
* **Explicit threshold formula comparison (`galois_splitting_subspace_vs_roth_threshold_gap`)**:
  Proves the explicit closed-form inequality
  $(\mathrm{rothExplicitThreshold}(d, n))^{d^7} < \mathrm{singleBound}(2, d + 1, d, 2n + 1)$
  for all $d \ge 2$ and $n \in \mathbb{N}$, comparing `rothExplicitThreshold` with `singleBound`
  specialized at field degree $d$ (whereas $[E : \mathbb{Q}]$ can reach $d!$ in general).

## Module Structure

| File | Key Verified Declarations |
| :--- | :--- |
| `CasoratianMultiCenterFiltration.lean` | `casoratianMatrix`, `casoratianMatrix_vecMul_eq_zero`, `exists_nonsingular_casoratian_multicenter_minor`, `sThreeOrbitCenters_valid_and_injective`, `casoratianRowC_eq_binomial_sum`, `card_casoratianTailBinomSet_le`, `casoratian_placeDependent_adelic_determinant_bound` |
| `GeneralizedWronskianSubspaceFiltration.lean` | `uniformSimplex_average_degree_strict_bound`, `det_productWronskianMatrix_ne_zero`, `det_shiftedProductWronskianMatrix_ne_zero`, `exists_low_order_nonvanishing_jet_of_product_grid`, `adelic_multiweight_filtration_determinant_bound`, `unconditional_liouville_subspace_floor`, `discr_le_of_primitive_integer_bound`, `prime_degree_small_shell_collapses_to_int`, `prime_degree_small_shell_card_le` |
| `MultiCenterOrbitAbcAndRothSubspaceBridges.lean` | `finitePlace_trichotomy_disjoint`, `extract_sThreeOrbit_simultaneous_proximity`, `sThreeOrbit_three_cusp_casoratian_height_contraction`, `coprime_int_pair_affineHeight_and_orthogonal`, `exists_splittingField_root_matching_infinitePlace`, `cauchy_mahler_root_formHeight_le`, `splittingField_multiConjugate_subspace_leftHandSide`, `effectiveSubspace_implies_effective_roth_splittingField`, `galois_splitting_subspace_vs_roth_threshold_gap` |
| `Questions.lean` | Settled `@[open_question]` registrations and open frontier `UniformDegreeNormalizedNumberFieldAbcConjecture` |
