# Real Sum-Product Haar-Simplex Exponents (`TruthMines.RealSumProductHaarSimplexExponents`)

Machine-checked Lean 4 improvements over the explicit real sum-product exponent
$c \ge 87 / 100000000 = 0.00000087$ and the algebraic Balog–Wooley unit-box construction of
T. F. Bloom, W. Sawin, C. Schildkraut, and D. Zhelezov (*The sum-product conjecture is false for
real numbers*, `arXiv:2605.28781`, May 2026).

## Main Results and Exact Claim-to-Lean Parity

### 1. Unconditional General Lattice & Simplex Geometry (`HaarLatticeDoublingAndTraceSimplex.lean`)

- **Multi-Point Blichfeldt & Unimodular Trace-Zero Anisotropic Packing**
  (`zLattice_measure_toReal_le_card_sub_mul_covolume`,
  `card_unimodularRescaled_one_separated_le`):
  For any finite subset $S \subset \mathbb{R}^\iota$ with coordinatewise product separation
  $\prod_{i \in \iota} |x_i - y_i| \ge 1$ and anisotropic bounds $|x_i| \le R \cdot e^{u_i}$ where
  $\sum_{i \in \iota} u_i = 0$, unimodular rescaling $x_i \mapsto e^{-u_i} x_i$ cancels the shift
  determinant identically and gives $\#S \le (2R + 3)^{|\iota|}$.
- **Haar-Expectation Lattice Doubling via $2L$-Cosets**
  (`zLattice_exists_shift_card_ge_and_double_le`):
  For any $\mathbb{Z}$-lattice $L \subset E$ of dimension $n = \dim_{\mathbb{R}} E$ and bounded
  measurable body $\Omega \subset E$, decomposing $(t + L) \cap \Omega$ across the $2^n$ cosets of
  $2L$ and applying Markov averaging over a fundamental domain $\mathcal{F}$ of $L$ produces a
  single shift $t \in E$ such that $S_1 = (t + L) \cap \Omega$ and
  $S_2 = (2t + L) \cap (\Omega + \Omega)$ satisfy
  $$\operatorname{vol}(\Omega) \le 2 \cdot \#S_1 \cdot \operatorname{covol}(L), \qquad
    \#(S_1 + S_1) \le \#S_2 \le 2^{n + 1} \cdot \#S_1.$$
  This removes the regulator/covolume factor completely from the doubling ratio $\#(S_1 + S_1)/\#S_1$.
- **Exact Orthant-Simplex Volume & Base-$e$ Factorial Gain**
  (`volume_orthantPiSimplex_eq`, `pow_pred_div_factorial_ge_exp_div`):
  Evaluates $\operatorname{vol}(\{y \in [0, \infty)^\iota : \sum_i y_i \le S\}) = S^{|\iota|} / |\iota|!$
  and proves $e^{d - 1} / d \le d^{d - 1} / (d - 1)!$ for all $d \ge 1$.

### 2. Unconditional Linear-Regulator Haar-Simplex Balog–Wooley Theorem (`TotallyRealSimplexUnitsAndBalogWooley.lean`)

- **Total-Positivity $[5/13, 13/5]$ Unit Separation**
  (`totallyReal_pos_unit_eq_one_of_five_thirteenths_thirteen_fifths`):
  For elements of the shifted box $9M + B^+(K, 4M)$, every coordinate in every real embedding lies
  in $[5M, 13M]$, so any unit ratio $u = p_2 / p_1 \in (\mathcal{O}_K)^\times$ is automatically
  totally positive with $\sigma_w(u) \in [5/13, 13/5]$, trapping
  $0 \le \sigma_w(u + u^{-1} - 2) \le 64/65 < 1$ at all infinite places and forcing $u = 1$.
- **Unconditional All-Field Linear-Regulator Balog–Wooley Construction**
  (`exists_haarSimplex_balogWooley_set`, `exists_trimmed_haarSimplex_balogWooley_set`):
  Over **every** totally real number field $K$ of degree $d = [K : \mathbb{Q}]$, for every integer
  $M \ge 1$ and real $Y > 0$, constructs $G \subseteq (\mathcal{O}_K)^\times$ and $A \subseteq K$
  satisfying
  $$(4M)^d \cdot \frac{(dY)^{d - 1}}{(d - 1)!}
      \le \#A \cdot \sqrt{|\operatorname{discr} K|} \cdot R_K, \qquad
    \#(A \cdot A) \cdot \#G \le 2^d \cdot (\#A)^2, \qquad
    \#(A + A) \le (52 M e^Y + 3)^d,$$
  improving `arXiv:2605.28781` Lemma 4.1 unconditionally from quadratic $R_K^2$ productset loss to
  linear $R_K^1$ with multiplicative doubling $2^d$.
- **Sharpened Positive Non-Degenerate Unit-Sum Lower Bound**
  (`exists_positive_simplex_unit_solutions`):
  Constructs $x_0 > 0$ and a finite family $\mathrm{Sol} \subset (0, \infty)^k$ of embedded
  unit-ratio solutions $z_i = \sigma(u_i)/x_0 > 0$ to $z_1 + \dots + z_k = 1$ (every nonempty
  subsum strictly positive, hence non-degenerate) satisfying
  $$\left(\frac{(dY)^{d - 1}}{(d - 1)! \, R_K}\right)^k \le \#\mathrm{Sol} \cdot (2k e^Y + 3)^d.$$

### 3. Certified 2,517x and 5,000x Real Sum-Product Saving Exponents (`ImprovedRealSumProductExponents.lean`)

External unbounded-degree totally real field-tower inputs from Hajir–Maire–Ramakrishna (*Cutting
towers of number fields*, Ann. Math. Qué. **45** (2021), 321–345) and Lang (*Algebraic Number
Theory*, Chapter XIII, Theorem 3) are stated explicitly via `HasTotallyRealTower` and
`HasLangBoundedTower`:

- `HasTotallyRealTower R_base C_disc`: existence of totally real number fields $K$ of arbitrarily
  large degree $d = [K : \mathbb{Q}]$ with $|\operatorname{discr} K| \le C_{\mathrm{disc}}^d$ and
  $R_K \le R_{\mathrm{base}}^d$.
- `HasLangBoundedTower C_disc`: existence of totally real number fields $K$ of arbitrarily large
  degree $d = [K : \mathbb{Q}]$ with $|\operatorname{discr} K| \le C_{\mathrm{disc}}^d$ satisfying
  Lang's regulator bound (including the exact $2s(s - 1)$ prefactor) for all $s > 1$:
  $$R_K \le 2s(s - 1) \left(\frac{1}{2} \pi^{-s / 2} C_{\mathrm{disc}}^{s / 2}
    \Gamma(s / 2) \zeta(s)\right)^d.$$

| Theorem | Explicit Tower Hypothesis | Proved Conclusion | Gain over `arXiv:2605.28781` §5 ($c = \frac{87}{10^8}$) |
| :--- | :--- | :--- | :--- |
| `realSumProductSaving_of_bssz_baseline_tower` | `HasTotallyRealTower (857570 / 3819) (85757 / 100)` (exact BSSZ §5 baseline $c_1 = 3.819, C_2 = 857.57$) | `RealSumProductSaving (219 / 100000)` ($c = 0.00219$) | **$> 2{,}517\times$** (construction alone) |
| `langRegulatorBase_eleven_eighths_lt` | *(Unconditional analytic evaluation at $s = 11/8$)* | `langRegulatorBase (11 / 8) (85757 / 100) < 112` ($< 111.7116$) | Halves per-degree regulator base from $224.55$ to $< 112$ |
| `realSumProductSaving_five_thousand_times_bssz_of_lang_tower` | `HasLangBoundedTower (85757 / 100)` | `RealSumProductSaving (87 / 20000)` ($c = 0.00435$) | **Exact $5{,}000\times$** |
| `exists_exponential_positive_unitSum_solutions_of_lang_tower` | `HasLangBoundedTower (85757 / 100)` | $\ge 2^{[K:\mathbb{Q}]}$ positive non-degenerate embedded unit-ratio solutions to $z_1 + \dots + z_{120} = 1$ | Explicit $k = 120$ exponential threshold |

## Verification

```bash
lake build TruthMines.RealSumProductHaarSimplexExponents
python3 -E -B tools/verify_lean.py --compiled TruthMines/RealSumProductHaarSimplexExponents/*.lean
python3 -E -B tools/check_submission.py --diff upstream/main
```
