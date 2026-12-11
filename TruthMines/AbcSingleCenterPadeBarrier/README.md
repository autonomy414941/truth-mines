# Single-Center Taylor–Padé Obstructions and Sparse-Valuation Reductions for Sub-Exponential `abc`

This package (`TruthMines.AbcSingleCenterPadeBarrier`) establishes two machine-checked structural
lower bounds for weighted torus partitions and cone-including, fixed-cost Pasten-type single-center
Taylor–Padé determinants in the sub-exponential
`abc` literature (R. Zhang, Nov 2026; H. Pasten, `arXiv:2612.02284`, Dec 2026; and its number-field
lift `TruthMines.NumberFieldSubexponentialAbc`), together with a strict non-weakening reduction of
`NumberFieldAbcLogDenominatorQuestion` over arbitrary algebraic number fields `K` (with zero
hypotheses on class number or unit rank).

## Main Formalized Results

1. **Measure-Free Simplicial Expansion & Weighted $\ell^1$ Torus Covering Entropy Barrier**
   (`SimplicialAndTorusGeometry.lean`):
   - `card_simplexLe_eq_choose`, `card_add_simplex_mul_choose_ge`, `card_add_simplex_mul_pow_ge`:
     exact simplex cardinality $\binom{B+m}{m}$ and multi-step simplicial sumset expansion lower
     bounds for arbitrary finite subsets $F \subseteq \Delta_m(B)$ without convexity or downward
     closure assumptions.
   - `weighted_torus_l1_partition_card_ge`, `weighted_torus_l1_partition_log_card_ge`:
     every partition $\Phi : [-1/2, 1/2)^r \to \mathrm{Fin}\, B$ (even non-measurable) whose fibers
     have $w$-weighted $\ell^1$-diameter $\le D_{\mathrm{diam}}$ ($w_i > 0$) satisfies
     $$(2 D_{\mathrm{diam}})^r B \ge r! \prod_{i=1}^r w_i,$$
     and when $w_i \ge w_0 > 0$,
     $$\log B \ge r \log\frac{r w_0}{2 e D_{\mathrm{diam}}}.$$
     (In particular, an $\Omega(W \log\log W / \log W)$ log-bucket cost follows when a bucketing
     regime combines $r \asymp W / \log W$ with per-coordinate resolution ratio
     $r w_0 / D_{\mathrm{diam}} \ge (\log W)^\delta$ for some $\delta > 0$—for example, uniform
     weights $w_0 = 1$ with total $\ell^1$-diameter $D_{\mathrm{diam}} = O(r / \mu)$ at
     $\mu \asymp \log W$ when rounding all $r$ coordinates simultaneously to $O(1 / \mu)$—whereas
     coarse diameters such as $w_i = 1, D_{\mathrm{diam}} = r$ permit $B = 1$ and $\log B = 0$.)

2. **Cone Inclusion on `gridV` & Conditional Saddle-Point $\Omega(W / \log W)$ Bound for Pasten-Type Single-Center Families**
   (`SingleCenterPadeBarrier.lean`):
   - `multiprojectiveBox_factorial_inflation`: for $m, q \ge 1$ and $D = \mathrm{paramD}(m, q) = (m + 1) q$,
     any $(\mathbb{P}^1)^{m+1}$ coordinate box $[0, R_0) \times [0, R_1)^m$ containing Pasten's
     weighted simplex `AIndex m q` satisfies $R_0 \ge m + 1$, $R_1 \ge D$, and the finite-parameter
     row-count bound
     $$m!\, D^m\, \#(\mathrm{AIndex}\; m\; q) \le \#\mathrm{Box} \cdot (D + m - 1)^m, \qquad
       \text{i.e.,} \quad \frac{\#\mathrm{Box}}{\#(\mathrm{AIndex}\; m\; q)} \ge m! \left(\frac{D}{D + m - 1}\right)^m.$$
     In regimes such as $q \ge m$, one has $(D / (D + m - 1))^m \ge e^{-1}$ and hence an $\Omega(m!)$
     row-count inflation, whereas for fixed small $q$ (e.g., $q = 2$, $D = 2(m + 1)$) the attenuation
     factor $(D / (D + m - 1))^m$ decays exponentially in $m$.
   - `minimalTaylorCone_subset_of_row_reduction`: over every characteristic-zero field $K$
     ($m \ge 2$, $q$ prime, $2 |v_i| \le m q$, $v_i \equiv i \pmod m$), if a base binomial row set
     `Aset ⊆ AIndex m q` spans an exact cancellation of the $< \mathrm{paramD}(m, q)$ Taylor
     truncation of `pastenRowC` across the full shift grid `gridV m q v` (at specialization
     $(2, 2, 1, 1)$) for every $\beta \in \mathrm{Bset}$, then weighted binomial invertibility
     (`weighted_binomial_eval_eq_zero`) implies `minimalTaylorCone m q Bset ⊆ Aset`.
   - `minimalTaylorCone_card_ratio_ge` and `single_center_saddle_point_barrier`:
     under the cone-inclusion hypothesis `minimalTaylorCone m q Bset ⊆ Aset`, Markov filtering on
     $\alpha = \mathrm{avgValuationGain}(m, q, \mathcal{B}) \in (0, 1]$ combined with
     `card_add_simplex_mul_pow_ge` yields
     $\#\mathcal{A} / \#\mathcal{B} \ge (\alpha / 4) e^{\alpha m / 3}$; consequently, for any
     configuration satisfying $W \le t + G_{\mathrm{net}}$ ($W \ge 16$) and the fixed-cost
     ($c_0 > 0$) determinantal balance
     $(t + G_{\mathrm{net}}) / (m + 1) + c_0 (\#\mathcal{A} / \#\mathcal{B}) \le \alpha G_{\mathrm{net}}$,
     one has
     $$\min\!\left(\frac{1}{6}, \frac{c_0}{4}\right) \frac{W}{\log W} \le G_{\mathrm{net}}.$$
     This bound applies specifically to the cone-including, fixed-$c_0$ Pasten-type determinant
     family above (it does not rule out single-center variants outside full-`gridV` cancellation or
     outside that balance inequality; multi-center simultaneous approximation across $\{0, 1, \infty\}$
     is one candidate route to explore beyond this family).

3. **Strict Sub-Quadratic Log-Valuation Reduction for Pure $W / \log W$ Number-Field `abc`**
   (`TrackedGenerators.lean`, `SparseShellPigeonhole.lean`, `SparseScaleBudgets.lean`,
   `SparseArcThreshold.lean`, `SparseValuationReduction.lean`, `Questions.lean`):
   - Defines the intrinsic finite-place valuation multiplicity
     `finitePlaceOrdAbs v y = |log (v y)| / log N(v)` on `y = abcInvolution x = x / (x - 1)` and
     `abcLogValuationSum hx0 hx1 = ∑_{v ∈ abcFinSupport x hx0 hx1} posLog (finitePlaceOrdAbs v y)`.
   - `unconditional_abcLogValuationSum_le`: proves the unconditional sub-exponential baseline
     $$\mathrm{abcLogValuationSum}(x) \le C_{\mathrm{uncond}}(K) \frac{W^2 \log\log W}{(\log W)^2}$$
     over every number field $K$.
   - `abcConjecture_implies_linear_abcLogValuationSum`: proves that `NumberFieldAbcConjecture`
     implies linear $O_K(W)$ growth of `abcLogValuationSum` (confirming zero hypothesis weakening).
   - `exists_sparse_shell_pigeonhole` and
     `number_field_abc_log_denominator_of_subquadratic_log_valuations`:
     restricting the shift window to $J = \lfloor \sqrt{A} / (4 m) \rfloor$ buckets only active
     generator coordinates (`μ ^ S_act.card`), where fundamental units contribute at most
     $\mathrm{rank}(\mathcal{O}_K^\times) \le [K : \mathbb{Q}]$ indices and every active finite place
     satisfies `finitePlaceOrdAbs v y ≥ A^{1/4}`. Self-boosting Markov concentration proves that
     **any** sub-quadratic bound
     $$\mathrm{abcLogValuationSum}(x) \le \kappa_K \frac{W^2}{(\log W)^2 \log\log W}$$
     (merely a $(\log\log W)^2$ saving over the unconditional baseline, and quadratically weaker
     than Pasten's $O(W)$ Shimura-curve bound over $\mathbb{Q}$) strictly implies
     `NumberFieldAbcLogDenominatorQuestion`:
     $$\log^+ h_K(x) \le C_K \frac{W}{\log W}.$$

## Prior Work and Attribution

- **Héctor Pasten**, *A bound related to the $abc$ conjecture*, `arXiv:2612.02284v1` (Dec 1, 2026),
  https://arxiv.org/abs/2612.02284: establishes $\log\log c \ll \log R / \log\log R$ over $\mathbb{Q}$
  by combining a single-center auxiliary evaluation determinant on $\mathbb{P}^N$ with his 2024
  Shimura-curve valuation-product bound.
- **Héctor Pasten**, *Shimura curves and the $abc$ conjecture*, *J. Number Theory* **254** (2024),
  214–335, https://arxiv.org/abs/1705.09251: proves unconditionally over $\mathbb{Q}$ that
  $\prod_{p \mid abc} v_p(abc) < K_\varepsilon \mathrm{rad}(abc)^{8/3+\varepsilon}$ (i.e., linear
  $O(W)$ growth of `abcLogValuationSum` over $\mathbb{Q}$).
- **Ruiyi Zhang**, *A subexponential upper bound for $\log c$ in the $abc$ conjecture*, Zenodo
  (Nov 20, 2026), https://doi.org/10.5281/zenodo.24407806: proposes the single-center sub-exponential
  determinantal approach over $\mathbb{Q}$.
- **Kálmán Győry and Kunrui Yu**, *Bounds for the solutions of $S$-unit equations and decomposable
  form equations*, *Acta Arith.* **123** (2006), 9–41, https://doi.org/10.4064/aa123-1-2: classical
  exponential $S$-unit height bounds over general algebraic number fields via $\mathfrak{p}$-adic
  linear forms in logarithms.
- **`TruthMines.NumberFieldSubexponentialAbc`** (in this repository, together with the audit notes in
  `experiments/pasten-abc-subexponential/`): proves the unconditional number-field bound
  $\log^+ h_K(x) \le C_K (W \log\log W / \log W)$ and registers `NumberFieldAbcLogDenominatorQuestion`
  and `NumberFieldAbcConjecture`.
