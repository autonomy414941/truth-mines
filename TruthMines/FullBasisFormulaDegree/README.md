# Sublinear Probabilistic Degree and Super-Quadratic Depth-3 Reductions for Full-Binary-Basis (`B₂`) Boolean Formulas

This package (`TruthMines/FullBasisFormulaDegree`) establishes sublinear probabilistic degree over arbitrary commutative rings for Boolean formulas over the **full binary basis** $B_2 = \{g : \{0, 1\}^2 \to \{0, 1\}\}$ of all $16$ binary Boolean gates (including $\mathrm{XOR}$ and $\mathrm{XNOR}$), and derives unconditional super-quadratic depth-3 $\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$ reductions and low-degree $\mathbb{F}_2$-polynomial Walsh correlation bounds as a main application, consuming the ring-universal probabilistic-polynomial engine distilled in `TruthMines/Core/Probability/ProbabilisticPolynomials.lean`.

## Headline Theorem and Main Depth-Reduction Application

1. **Headline Theorem — Sublinear Probabilistic Degree of $B_2$-Formulas Over Every Commutative Ring** (`ProbabilisticDegree.lean`, `Questions.lean`):
   - `B2Formula.probDegree_one_eighth_le`: For every commutative ring $R$, every $n \in \mathbb{N}$, and every $B_2$-formula $F : \mathrm{B2Formula}\ n$ of leaf size $s = F.\mathrm{size} \ge 1$, there exists a uniform probabilistic polynomial $P : \mathrm{ProbPoly}\ R\ n$ computing $F.\mathrm{eval}$ with worst-case error at most $1 / 8$ and degree
     $$\deg(P) \le 2^{1/8} \, s^{79/80}.$$
   - `B2Formula.probDegree_one_third_le_pow_99` (and `B2Formula.probDegree_F2_le_pow_99`, `fullBasisFormulaSublinearProbabilisticDegree_proved`): For every commutative ring $R$ (in particular $R = \mathbb{F}_2$ and $R = \mathbb{Z}$) and every $B_2$-formula $F$ of leaf size $s \ge 1$, there exists a probabilistic polynomial over $R$ computing $F.\mathrm{eval}$ with worst-case error at most $1 / 3$ and unit-constant degree
     $$\deg(P) \le s^{99/100}.$$

2. **Main Application — Unconditional Super-Quadratic $B_2$-Formula Depth-3 ($\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$) Reduction and Low-Degree $\mathbb{F}_2$-Polynomial Walsh Correlation** (`SuperQuadraticDepthReduction.lean`, `Questions.lean`):
   - Instantiating the formula-cutting depth-reduction framework of Golovnev, Kulikov, and Williams (`arXiv:1811.04828`) with Theorem 1 above—and replacing Reichardt's $O(\sqrt{s})$ De Morgan $\mathbb{R}$-approximate degree top-formula reduction (which fails for $B_2$) by an exact Boolean Walsh–Fourier top expansion and Hoeffding derandomization—yields:
   - `B2Formula.exists_paritySumApprox_of_cut` & `B2Formula.exists_f2PolyCorrelation_of_cut`: Exact non-asymptotic parameterized reductions valid for every $n \in \mathbb{N}$, every $B_2$-formula $F$, and every cut threshold $t > 1/2$.
   - `B2Formula.superquadratic_paritySumApprox` & `B2Formula.superquadratic_f2PolyCorrelation` (`superQuadraticFullBasisFormulaDepth3AndCorrelation_proved`): For every exponent $0 \le \alpha < 1 / 79$ (including the super-quadratic regime $0 < \alpha < 1 / 79$, e.g. $s \le n^{2.01}$), with explicit saving exponent $\gamma = \mathrm{superquadSaving}(\alpha) = \frac{1/79 - \alpha}{200} > 0$ and explicit threshold $n \ge \mathrm{superquadThreshold}(\alpha)$, every $B_2$-formula $F$ on $n$ variables of leaf size $F.\mathrm{size} \le n^{2 + \alpha}$ satisfies:
     1. There exists a deterministic depth-3 $\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$ representation $A : \mathrm{ParitySumApprox}\ n$ uniformly approximating $(-1)^{F(x)}$ within $\pm 1 / 3$ across all $x \in \{0, 1\}^n$ (hence approximating $F(x) \in \{0, 1\}$ within $\pm 1 / 6$ via `A.approximates_zeroOne`) using $A.m \le 2^{n^{1 - \gamma}}$ parity-of-AND characters, bottom $\mathbb{F}_2$-polynomial degree $A.\mathrm{maxDegree} \le n^{1 - \gamma}$, and top $\ell_1$-weight $A.\mathrm{l1Weight} \le 2^{n^{1 - \gamma}}$.
     2. There exists $q \in (\mathrm{ZMod}\ 2)[X_0, \dots, X_{n-1}]$ of total degree $\le n^{1 - \gamma}$ with normalized Walsh correlation
        $$\mathrm{f2PolyCorrelation}\ F.\mathrm{eval}\ q = \Bigl|\mathbb{E}_{x \in \{0, 1\}^n}\bigl[(-1)^{F(x)} (-1)^{q(x)}\bigr]\Bigr| \ge 2^{-n^{1 - \gamma}}.$$
   - `B2Formula.superquadratic_size_gt_of_low_f2PolyCorrelation`: Contrapositively, for every $0 \le \alpha < 1 / 79$, any $n$-variable Boolean function $f$ ($n \ge \mathrm{superquadThreshold}(\alpha)$) whose Walsh correlation with all $\mathbb{F}_2$-polynomials of degree $\le n^{1 - \gamma}$ is strictly below $2^{-n^{1 - \gamma}}$ requires super-quadratic $B_2$-formula leaf size $> n^{2 + \alpha}$.

## Context and Mathematical Innovation

* **Prior Art and Central Obstructions**:
  - **Golovnev, Kulikov, and Williams** (*Proc. 12th ITCS*, 2021, `arXiv:1811.04828`) posed **Open Problem 5.2** for *De Morgan* formulas over $\mathbb{F}_2$ (asking whether De Morgan formulas of size $s$ admit $\mathbb{F}_2$-probabilistic polynomials of sublinear degree $s^{0.99}$, and further $s^{1/2 + o(1)}$), and proved **Theorem 3.4** as a *conditional* depth-3 $\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$ reduction for super-cubic De Morgan formulas of size up to $n^{3 + \varepsilon}$ assuming the stronger $s^{1/2 + o(1)}$ hypothesis. Theorem 1 strengthens and generalizes the first half ($s^{0.99}$) of Open Problem 5.2 from De Morgan formulas over $\mathbb{F}_2$ to the full binary basis $B_2$ over arbitrary commutative rings (implying the De Morgan $\mathbb{F}_2$ statement at equal leaf size, whereas converting $B_2$ to De Morgan blows size up quadratically).
  - **Obuchi** (*Sublinear Probabilistic Degree of De Morgan Formulas*, Zenodo `10.5281/zenodo.24648575`, Nov 2026) proved the De Morgan case over commutative rings, explicitly noting that formulas with $\mathrm{XOR}$ gates are *not* covered because 1-hole De Morgan spine segments are monotone ($3$ values $\{0, 1, \mathrm{id}\}$, whose $\{0, 1\}$-indicators $1 - P_1, P_0, P_1 - P_0$ are linear in $(g_x(0), g_x(1))$).
  - Over the full binary basis $B_2$, 1-hole segments realize all $4$ unary functions $\{0, 1, \mathrm{id}, \neg\}$. Because every one-hot corner indicator on $\{0, 1\}^2$ satisfies $L(0,0) + L(1,1) - L(0,1) - L(1,0) = \pm 1 \ne 0$, *no* linear combination of $(g_x(0), g_x(1))$ over *any* nontrivial commutative ring (even $\mathbb{R}$ or $\mathbb{C}$) can express the $4$-letter indicators, while naive quadratic products $P_0 P_1$ double the degree and diverge ($\frac{3}{4} \cdot 2 = \frac{3}{2} > 1$).
  - Furthermore, because $n$-bit parity is computable by a linear-size $\mathrm{XOR}$ tree over $B_2$ (whereas De Morgan formulas require $\Theta(n^2)$ leaves by Khrapchenko 1971 and have $O(\sqrt{s})$ $\mathbb{R}$-approximate degree by Reichardt 2011), $B_2$-formulas have shrinkage exponent $\Gamma = 1$ and linear $\mathbb{R}$-approximate degree $\Theta(s)$. This blocks both random-restriction methods above Nechiporuk's 1966 $\Omega(n^2 / \log n)$ ($n^{2 - o(1)}$) lower-bound barrier (**Seto and Tamaki**, *Comput. Complex.* **22**(2):245–274, 2013, applies only to sub-quadratic $s \le n^{2 - \varepsilon}$) and Reichardt's $O(\sqrt{s})$ $\mathbb{R}$-polynomial top-formula reduction used for De Morgan formulas in Golovnev–Kulikov–Williams Theorem 3.4.

* **Key Proof Mechanisms**:
  - **Spine Multiplicative–Additive Factorization (`SpineFactorization.lean`)**: After leaf-nonincreasing pruning of degenerate binary gates (`B2Formula.prune`), every non-degenerate gate along a 1-hole spine is either **XOR-type** ($2$ gates: always a bijection $z \mapsto S(x) \oplus c \oplus z$) or **AND-type** ($8$ gates: a bijection $z \mapsto \mathrm{flip} \oplus z$ with *constant* flip independent of $x$ when $S(x) = s_{\mathrm{pass}}$, and constant $c_{\mathrm{kill}}$ otherwise). Consequently, a 1-hole segment of off-spine leaf budget $w$ factors into a bijectivity conjunction $\Delta(x)$ on AND-type off-spine leaves ($w_{\mathrm{and}}$), an orientation parity $\Phi(x)$ on **disjoint** XOR-type off-spine leaves ($w_{\mathrm{xor}}$, with $w_{\mathrm{and}} + w_{\mathrm{xor}} = w$), and $P_0(x) = g_x(0)$ ($\le w$ leaves). Over every commutative ring $R$, the integer polynomials $1 - P_0 - \Delta(1 - \Phi)$, $P_0 - \Delta\Phi$, $\Delta(1 - \Phi)$, $\Delta\Phi$ compute the exact $\{0, 1\}$ indicators of $\{0, 1, \mathrm{id}, \neg\}$ with concave degree blowup $(w_{\mathrm{and}}/w)^{79/80} + (w_{\mathrm{xor}}/w)^{79/80} \le 2^{1/80} < 4/3$, restoring strict step contraction ($\frac{3}{4} \cdot 2^{1/80} \approx 0.7565 < 1$).
  - **Direct Walsh–Fourier Super-Quadratic Depth-3 Reduction (`SuperQuadraticDepthReduction.lean`)**: Cutting a size-$n^{2+\alpha}$ ($0 \le \alpha < 1/79$) $B_2$-formula at $t = n^{1+\beta}$ ($\alpha < \beta < 1/79$) yields $K \le \max(1, 6 s / t) = O(n^{1 - (\beta - \alpha)})$ bottom $B_2$-subformulas of size $< 2t$, whose amplified $\mathbb{F}_2$-probabilistic polynomials have degree $O(t^{79/80} \log n) = o(n^{1 - \gamma})$. Expanding the top combiner $H : \{0, 1\}^K \to \{0, 1\}$ in the exact real Walsh–Fourier basis ($\sum_{S \subseteq [K]} |\widehat{H}(S)| \le 2^{K/2}$) converts each character $\chi_S(y)$ into a *sum* $\sum_{r \in S} Q_r$ in $\mathbb{F}_2[X_0, \dots, X_{n-1}]$ without multiplying polynomial degrees, and averaging $50(n + 1)$ independent samples via Hoeffding's inequality derandomizes the representation uniformly across all $2^n$ inputs.

## Module Structure & Verification

| File | Role |
| --- | --- |
| `TruthMines/Core/Probability/ProbabilisticPolynomials.lean` | Reusable ring-universal `ProbPoly`, alphabet-ball Möbius interpolation, Hoeffding counting bound, `RInd` composition, and odd-majority amplification (MIT, attributed in `TruthMines/Core/NOTICE`). |
| `Defs.lean` | `B2Formula`, `eval`, `size`, `neg`, exact ring polynomials `poly`, `ParitySumApprox`, and `f2PolyCorrelation`. |
| `SpineFactorization.lean` | Degenerate-gate pruning, `16`-gate spine classification, `(P₀, Δ, Φ)` factorization, `cutB2`, `cutB2_functions`, and `rind4_good`. |
| `CertData.lean` | Zero-Mathlib `180`-level integer contraction certificate verified via `decide +kernel`. |
| `ProbabilisticDegree.lean` | Inductive step `stepB2`, chain theorem `chain_main_b2`, `probDegree_one_eighth_le`, small-size leaf-ball closure ($s < 2^{50}$), and `probDegree_one_third_le_pow_99`. |
| `SuperQuadraticDepthReduction.lean` | Boolean Walsh–Fourier inversion and $\ell_1$ spectral bound, `exists_paritySumApprox_of_cut`, `exists_f2PolyCorrelation_of_cut`, and explicit super-quadratic theorems for $0 \le \alpha < 1 / 79$. |
| `Questions.lean` | `@[open_question]` registrations for settled theorems and remaining open frontier problems. |
| `experiments/full-basis-formula-degree/verify_full_basis_formula_degree.py` | Standalone exact-arithmetic Python verifier checking `16`-gate spine factorization, `CertData.lean` integer inequalities, small-$s$ exact binomial tails ($2 \le s \le 64$) and rational seam inequalities ($64 < s < 2^{50}$), and concrete depth-3 Walsh–Fourier expansions. |

```bash
lake build TruthMines.FullBasisFormulaDegree
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Core/Probability/ProbabilisticPolynomials.lean \
  TruthMines/FullBasisFormulaDegree/Defs.lean \
  TruthMines/FullBasisFormulaDegree/SpineFactorization.lean \
  TruthMines/FullBasisFormulaDegree/CertData.lean \
  TruthMines/FullBasisFormulaDegree/ProbabilisticDegree.lean \
  TruthMines/FullBasisFormulaDegree/SuperQuadraticDepthReduction.lean \
  TruthMines/FullBasisFormulaDegree/Questions.lean \
  TruthMines/FullBasisFormulaDegree.lean
python3 -E -B -O experiments/full-basis-formula-degree/verify_full_basis_formula_degree.py
```
