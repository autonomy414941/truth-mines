# Adelic Casoratian Filtrations, Generalized Wronskians, and `EffectiveSubspace → EffectiveRoth`

Pure-kernel Lean 4 formalization (`TruthMines.AdelicCasoratianAndUniformAbc`, zero `sorry`, zero
`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of the multi-layer
Casoratian, product-grid Wronskian, and place-dependent adelic filtration mechanisms unifying
Levent Alpöge's Diophantine frontier statements (`AbcInequality.lean`, `EffectiveSubspace.lean`,
and `EffectiveRoth.lean`, 2026-12-07).

## Mathematical Overview and Breakthroughs Over Prior Obstructions

In `TruthMines.MultiCenterPadeDeterminantBarriers` (PR #204), three structural obstructions were
proved against naive multi-center and single-field determinant strategies:

1. **Multi-center linear Padé cone annihilation & `gridS` rank drop**: full Hasse–Schmidt Taylor
   cones across $k$ centers force an additive exponential row budget on `MCGrid` and suffer explicit
   linear dependencies when restricted to the single-center evaluation grid `gridS`.
2. **Single-point Galois–Liouville jet barrier**: at a single rational point $p / q$, Galois
   divisibility $f^{M_{\mathrm{rem}}} \mid G$ forces $\deg G / M_{\mathrm{rem}} \ge \deg f$, blocking
   any exponent $< \deg f$.
3. **Base-field `[K : ℚ]` rational-exponent collapse**: diagonally embedding $(p, q) \in \mathbb{Z}^2$
   into $K = \mathbb{Q}(\alpha)$ and matching only one real place $w_0$ collapses
   `EffectiveSubspaceStatement` to exponent $-([K : \mathbb{Q}] \cdot (2 + \varepsilon))$ instead of
   Roth's $-(2 + \varepsilon)$.

This package constructs the explicit algebraic and adelic mechanisms that break all three barriers:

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
  At each active finite place $v \in T_{\mathrm{fin}}(j_{\mathrm{act}})$ and each active infinite
  place $w$ ($0 < g_{\mathrm{arch}}(j_{\mathrm{act}}, w)$), unimodular block row operations
  (`casoratianCenterReductionBlock`, $\det = 1$) subtract the truncated Hasse–Schmidt binomial
  expansion (`casoratianRowC_eq_binomial_sum`, tail cardinality bounded by
  `card_casoratianTailBinomSet_le` $\le k \cdot m \cdot q$) of ONLY the locally active center
  $j_{\mathrm{act}}$, leaving the remaining $k - 1$ center blocks integral without cross-center
  cancellation loss. Applying the number-field Product Formula (`NumberField.prod_abs_eq_one`)
  contracts $\sum_{j=1}^k G_{\mathrm{center}}(j)$ against a **single** shared `AIndex m q` base-block
  exponential term $(m + 1) 2^m (9 + 2k / D)$.

### 2. Generalized Product-Grid Wronskians, Adelic Multi-Weight Filtrations & Prime-Degree Shell Collapse (`GeneralizedWronskianSubspaceFiltration.lean`)

* **Simplex average-degree bound (`uniformSimplex_coord_sum_eq`, `uniformSimplex_average_degree_strict_bound`)**:
  Coordinate permutation symmetry on `uniformSimplexSet r D` ($\sum_i \alpha_i < D$, $D \ge 1$) gives
  $r \sum_{\alpha} \alpha_i \le (D - 1) \cdot \#(\text{uniformSimplexSet } r\, D)$, strictly below the
  naive box ratio $D / 2$ for every dimension $r \ge 2$.
* **Tensor-product Wronskian & algebraic Hasse-jet index non-vanishing (`det_productWronskianMatrix_ne_zero`, `det_shiftedProductWronskianMatrix_ne_zero`, `hasseJetEval_taylor_identity`, `exists_low_order_nonvanishing_jet_of_product_grid`)**:
  Proves by induction on dimension $r$ that any product of injective $1$-dimensional node grids has
  non-zero evaluation determinant on `ProductIndexBox d_cap`. Combined with the exact multivariate
  Hasse–Schmidt Taylor identity around any basepoint $\xi \in K^r$, every non-zero polynomial
  $c : \text{ProductIndexBox } d_{\mathrm{cap}} \to K$ (`[CharZero K]`) admits a non-vanishing jet
  `hasseJetEval d_cap c ξ β ≠ 0` inside `ProductIndexBox d_cap` purely algebraically (without
  non-effective Dyson or Faltings–Wüstholz product theorems).
* **Place-dependent adelic multi-weight filtration & Liouville floor (`adelic_multiweight_filtration_determinant_bound`, `det_localFrameMatrix_ne_zero_of_linearIndependent`, `unconditional_liouville_subspace_floor`)**:
  For any non-singular $N \times N$ matrix $M$ over a number field $K$, unimodular local filtration
  matrices $U_{\mathrm{arch}}(w)$ ($|{\det U_{\mathrm{arch}}(w)}|_w = 1$) and $U_{\mathrm{fin}}(v)$
  ($|{\det U_{\mathrm{fin}}(v)}|_v = 1$) contract the global sum of row-by-row filtration weights
  $\sum_w m_w \sum_a \gamma_{\mathrm{arch}}(w, a) + \sum_{v \in T} \sum_a (-\log \delta_{\mathrm{fin}}(v, a))$
  against $[K : \mathbb{Q}] N \log N + N \sum_w m_w \log C_{\mathrm{arch}}(w) + N \sum_{v \in S_{\mathrm{pole}}} \log B_{\mathrm{fin}}(v)$.
* **Prime-degree Vandermonde discriminant shell collapse (`discr_le_of_primitive_integer_bound`, `prime_degree_small_shell_collapses_to_int`, `prime_degree_small_shell_card_le`)**:
  Proves via the Vandermonde power-basis discriminant formula that any primitive algebraic integer
  $\alpha \in \mathcal{O}_K$ (`ℚ⟮(α : K)⟯ = ⊤`) bounded by $w(\alpha) \le B_{\mathrm{arch}}$ at all
  infinite places satisfies $|\mathrm{discr}(K)| \le (2 B_{\mathrm{arch}})^{[K:\mathbb{Q}]([K:\mathbb{Q}]-1)}$.
  Consequently, when $[K : \mathbb{Q}]$ is prime and
  $(2 B_{\mathrm{arch}})^{[K:\mathbb{Q}]([K:\mathbb{Q}]-1)} < |\mathrm{discr}(K)|$, every such
  $\alpha \in \mathcal{O}_K$ collapses strictly to $\mathbb{Z}$, forcing any non-zero shell
  $B_{\mathrm{shell}} \subseteq \mathcal{O}_K \setminus \{0\}$ to have cardinality $\le 2 \lfloor B_{\mathrm{arch}} \rfloor$.

### 3. Simultaneous Three-Cusp `S₃`-Orbit Contraction & Galois-Splitting `EffectiveSubspace → EffectiveRoth` (`MultiCenterOrbitAbcAndRothSubspaceBridges.lean`)

* **Three-cusp `{0, 1, ∞}` simultaneous proximity partition at single-radical cost (`finitePlace_trichotomy_disjoint`, `extract_sThreeOrbit_simultaneous_proximity`, `sThreeOrbit_three_cusp_casoratian_height_contraction`)**:
  Maps $x \in K \setminus \{0, 1\}$ along `sThreeSourceOrbit x = ![x⁻¹, (1 - x)⁻¹, x]` whose
  `abcInvolution` images are `sThreeOrbitCenters x = ![(1 - x)⁻¹, x⁻¹, x / (x - 1)]`. Because the
  three valuation regimes $v(x) < 1$, $v(1 - x) < 1$, and $1 < v(x)$ partition `abcFinSupport x`
  into three **pairwise-disjoint** subsets while the archimedean regimes $8 < w(u_j)$ are likewise
  pairwise disjoint, simultaneous extraction captures
  $(2 h_1(x) + h_1(1 - x)) / d \ge (3 h_1(x) - [K : \mathbb{Q}] \log 2) / d$ while losing **only one**
  copy ($1 \times [K : \mathbb{Q}] W$, not $3 \times$) of the logarithmic radical to integer-division
  rounding, and contracts all three cusps inside one Casoratian determinant.
* **Galois-splitting multi-conjugate reduction `EffectiveSubspaceStatement → EffectiveRoth` (`exists_splittingField_root_matching_infinitePlace`, `cauchy_mahler_root_formHeight_le`, `splittingField_multiConjugate_subspace_leftHandSide`, `effectiveSubspace_implies_effective_roth_splittingField`)**:
  Lifts $f \in \mathbb{Z}[X]$ ($\deg f \ge 2$, real root $\alpha \in \mathbb{R}$) to its Galois
  splitting field $E = (f.\mathrm{map}(\mathbb{Z} \to \mathbb{Q})).\mathrm{SplittingField}$ and pairs
  **every** infinite place $w$ of $E$ with a specific root $r_w \in E$ satisfying
  $w.\mathrm{embedding}(r_w) = \alpha \in \mathbb{C}$. Under the frame $L(f_I(w, 0)) = (0, 1)$ and
  $L(f_I(w, 1)) = (1, -r_w)$, `leftHandSide` on coprime $(p, q)$ equals
  $(q |p - \alpha q| / \max(|p|, q)^2)^{[E : \mathbb{Q}]}$, cancelling $[E : \mathbb{Q}]$ identically
  against the Subspace exponent! Leading-coefficient cancellation via the Product Formula gives
  `listHeight L ≤ log (∑ i ∈ f.support, |f.coeff i|)`, while orthogonal hyperplane rigidity forces
  `affineHeight y = log max(|p|, q)` for every non-zero $y \perp (p, q)$, proving unconditionally from
  `EffectiveSubspaceStatement` that
  $$q^{-2 - \frac{1}{n + 1}} < \left|\alpha - \frac{p}{q}\right|$$
  for all coprime $(p, q)$ with
  $\mathrm{singleBound}(2, \deg f + 1, [E : \mathbb{Q}], 2n + 1) \cdot (1 + \log \|f\|_1 + \log |\mathrm{discr}(E)|) < \log q$.
* **Quantitative degree-exponent gap (`galois_splitting_subspace_vs_roth_threshold_gap`)**:
  Proves that for all $d \ge 2$ and $n \in \mathbb{N}$, even when $[E : \mathbb{Q}] = d$,
  $(\mathrm{rothExplicitThreshold}(d, n))^{d^7} < \mathrm{singleBound}(2, d + 1, d, 2n + 1)$,
  demonstrating that Alpöge's polylogarithmic-in-$d$ threshold in `EffectiveRothStatement` cannot be
  obtained by black-box splitting-field lifting of `EffectiveSubspaceStatement`.

## Module Structure

| File | Key Verified Declarations |
| :--- | :--- |
| `CasoratianMultiCenterFiltration.lean` | `casoratianMatrix`, `casoratianMatrix_vecMul_eq_zero`, `exists_nonsingular_casoratian_multicenter_minor`, `sThreeOrbitCenters_valid_and_injective`, `casoratianRowC_eq_binomial_sum`, `casoratian_placeDependent_adelic_determinant_bound` |
| `GeneralizedWronskianSubspaceFiltration.lean` | `uniformSimplex_average_degree_strict_bound`, `det_productWronskianMatrix_ne_zero`, `det_shiftedProductWronskianMatrix_ne_zero`, `exists_low_order_nonvanishing_jet_of_product_grid`, `adelic_multiweight_filtration_determinant_bound`, `unconditional_liouville_subspace_floor`, `discr_le_of_primitive_integer_bound`, `prime_degree_small_shell_collapses_to_int`, `prime_degree_small_shell_card_le` |
| `MultiCenterOrbitAbcAndRothSubspaceBridges.lean` | `finitePlace_trichotomy_disjoint`, `extract_sThreeOrbit_simultaneous_proximity`, `sThreeOrbit_three_cusp_casoratian_height_contraction`, `coprime_int_pair_affineHeight_and_orthogonal`, `exists_splittingField_root_matching_infinitePlace`, `cauchy_mahler_root_formHeight_le`, `splittingField_multiConjugate_subspace_leftHandSide`, `effectiveSubspace_implies_effective_roth_splittingField`, `galois_splitting_subspace_vs_roth_threshold_gap` |
| `Questions.lean` | Settled `@[open_question]` registrations and open frontier `UniformDegreeNormalizedNumberFieldAbcConjecture` |
