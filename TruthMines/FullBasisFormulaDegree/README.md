# General-Ring `2 · s^(14/15)` Probabilistic Degree, Sublinear `L^(1/15)` Confidence Tradeoff, and Super-Quadratic Depth-3 Reductions for Full-Binary-Basis (`B₂`) Boolean Formulas

This package (`TruthMines/FullBasisFormulaDegree`) establishes `O(s^{14/15})` probabilistic degree and a sublinear $L^{1/15}$ confidence–degree tradeoff over arbitrary commutative rings for Boolean formulas over the **full binary basis** $B_2 = \{g : \{0, 1\}^2 \to \{0, 1\}\}$ of all $16$ binary Boolean gates (including $\mathrm{XOR}$ and $\mathrm{XNOR}$), and derives unconditional super-quadratic depth-3 $\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$ reductions and low-degree $\mathbb{F}_2$-polynomial Walsh correlation bounds for all $0 \le \alpha < 1 / 14$, consuming the ring-universal probabilistic-polynomial engine in `TruthMines/Core/Probability/ProbabilisticPolynomials.lean`.

## Headline Theorems and Main Depth-Reduction Application

1. **Headline Theorem — General-Ring $2 \cdot s^{14/15}$ Probabilistic Degree and Uniform $64 \cdot s^{14/15} \cdot L^{1/15}$ Confidence–Degree Tradeoff** (`TelescopingCert.lean`, `UniformDegreeError.lean`, `Questions.lean`):
   - `B2Formula.probDegree_inv1024_le_pow_14_15` (and `B2Formula.probDegree_one_eighth_le_pow_14_15`): For every commutative ring $R$, every $n \in \mathbb{N}$, and every $B_2$-formula $F : \mathrm{B2Formula}\ n$ of leaf size $s = F.\mathrm{size} \ge 1$, there exists a uniform probabilistic polynomial $P : \mathrm{ProbPoly}\ R\ n$ computing $F.\mathrm{eval}$ with worst-case error at most $1 / 1024$ and degree
     $$\deg(P) \le 2 \, s^{14/15}.$$
   - `B2Formula.probDegree_two_pow_neg_le_pow_14_15` (`fullBasisFormulaFourteenFifteenthsProbabilisticDegree_proved`): For every commutative ring $R$, every $B_2$-formula $F$ of leaf size $s \ge 1$, and every confidence parameter $L \ge 1$, there exists a uniform probabilistic polynomial $Q : \mathrm{ProbPoly}\ R\ n$ computing $F.\mathrm{eval}$ with worst-case error at most $(1 / 2)^L$ and degree
     $$\deg(Q) \le \min\bigl(s,\; 64 \, s^{14/15} \, L^{1/15}\bigr),$$
     replacing the linear majority-amplification factor $O(s^\theta \cdot L)$ by sublinear $L^{1/15}$.
   - Retained baseline bounds (`ProbabilisticDegree.lean`): `B2Formula.probDegree_one_eighth_le` ($\le 2^{1/8} s^{79/80}$ at error $1/8$) and `B2Formula.probDegree_one_third_le_pow_99` ($\le s^{99/100}$ with unit constant $1$ at error $1/3$).

2. **Main Application — Unconditional Super-Quadratic $B_2$-Formula Depth-3 ($\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$) Reduction and Low-Degree $\mathbb{F}_2$-Polynomial Walsh Correlation for $0 \le \alpha < 1 / 14$** (`SuperQuadraticDepthReduction.lean`, `Questions.lean`):
   - `B2Formula.exists_paritySumApprox_of_cut_pow_14_15` & `B2Formula.exists_f2PolyCorrelation_of_cut_pow_14_15`: Exact non-asymptotic parameterized reductions valid for every $n \in \mathbb{N}$, every $B_2$-formula $F$, and every cut threshold $t > 1/2$, with bottom $\mathbb{F}_2$-degree $\le (2u + 1) \cdot 2 \cdot (2t)^{14/15}$.
   - `B2Formula.superquadratic_paritySumApprox_pow_14_15` & `B2Formula.superquadratic_f2PolyCorrelation_pow_14_15` (`superQuadraticFullBasisFormulaDepth3AndCorrelation14_proved`): For every exponent $0 \le \alpha < 1 / 14$ (expanding the super-quadratic regime from $0 \le \alpha < 1 / 79$ by a factor of $79 / 14 > 5.64\times$, e.g. up to $s \le n^{2.071}$), with explicit saving exponent $\gamma = \mathrm{superquadSaving14}(\alpha) = \frac{1/14 - \alpha}{60} > 0$ and explicit threshold $n \ge \mathrm{superquadThreshold14}(\alpha)$, every $B_2$-formula $F$ on $n$ variables of leaf size $F.\mathrm{size} \le n^{2 + \alpha}$ satisfies:
     1. There exists a deterministic depth-3 $\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$ representation $A : \mathrm{ParitySumApprox}\ n$ uniformly approximating $(-1)^{F(x)}$ within $\pm 1 / 3$ across all $x \in \{0, 1\}^n$ (hence approximating $F(x) \in \{0, 1\}$ within $\pm 1 / 6$ via `A.approximates_zeroOne`) using $A.m \le 2^{n^{1 - \gamma}}$ parity-of-AND characters, bottom $\mathbb{F}_2$-polynomial degree $A.\mathrm{maxDegree} \le n^{1 - \gamma}$, and top $\ell_1$-weight $A.\mathrm{l1Weight} \le 2^{n^{1 - \gamma}}$.
     2. There exists $q \in (\mathrm{ZMod}\ 2)[X_0, \dots, X_{n-1}]$ of total degree $\le n^{1 - \gamma}$ with normalized Walsh correlation
        $$\mathrm{f2PolyCorrelation}\ F.\mathrm{eval}\ q = \Bigl|\mathbb{E}_{x \in \{0, 1\}^n}\bigl[(-1)^{F(x)} (-1)^{q(x)}\bigr]\Bigr| \ge 2^{-n^{1 - \gamma}}.$$
   - `B2Formula.superquadratic_size_gt_of_low_f2PolyCorrelation_pow_14_15`: Contrapositively, for every $0 \le \alpha < 1 / 14$, any $n$-variable Boolean function $f$ ($n \ge \mathrm{superquadThreshold14}(\alpha)$) whose Walsh correlation with all $\mathbb{F}_2$-polynomials of degree $\le n^{1 - \gamma}$ is strictly below $2^{-n^{1 - \gamma}}$ requires super-quadratic $B_2$-formula leaf size $> n^{2 + \alpha}$.

## Context and Mathematical Innovation

* **Prior Art and Exponent Comparison**:
  - **Golovnev, Kulikov, and Williams** (*Proc. 12th ITCS*, 2021, `arXiv:1811.04828`) posed **Open Problem 5.2** for *De Morgan* formulas over $\mathbb{F}_2$ (asking for sublinear probabilistic degree $s^{0.99}$, and further $s^{1/2 + o(1)}$), and proved **Theorem 3.4** conditionally for super-cubic De Morgan formulas assuming $s^{1/2 + o(1)}$.
  - **Obuchi** (*Sublinear Probabilistic Degree of De Morgan Formulas*, Zenodo v1.0.1 `10.5281/zenodo.24648964`, Nov 2026) obtained $O(s^{49/50})$ ($49/50 = 0.9800$, saving $1/50 = 0.0200$) for *De Morgan* formulas over $\mathbb{F}_2$ via $O(\log r)$-majority amplification and Braverman–Razborov–Smolensky random centering, explicitly leaving formulas with $\mathrm{XOR}$ gates uncovered.
  - Our earlier $B_2$ bound established $2^{1/8} s^{79/80}$ ($79/80 = 0.9875$, saving $1/80 = 0.0125$) over every commutative ring $R$.
  - Theorem 1 improves the exponent to $\theta = 14 / 15 \approx 0.9333$ (saving $1 / 15 \approx 0.0667$, more than $5.3\times$ the previous $B_2$ saving $1/80$ and more than $3.3\times$ Obuchi's De-Morgan-only saving $1/50$) over **every** commutative ring $R$ and the **full binary basis** $B_2$.

* **Three Structural Mechanisms Behind $14 / 15$ and $L^{1/15}$**:
  1. **Tree-Preserving Heavy Cut (`HeavyTree`, `UniformDegreeError.lean`)**: At cut arity $r = 256$ and threshold $T = s / 256$, heavy nodes ($\ge T$ leaves) form a binary skeleton with $B$ terminals in $[T, 2T)$ (total leaf mass $m T$, $1 \le B \le m \le 256$) and $2B - 1$ unary spine chains. Greedy packing along each chain with threshold $T / 8$ merges consecutive small steps into 1-hole segments of leaf budget $\le T / 8$ while keeping steps $> T / 8$ as binary scalar gates, guaranteeing combined size $> T / 8$ on every consecutive chain pair (`AdjHeavy`) and bounding total chain items by $J \le 16(256 - m) + 2B$.
  2. **Uncentered Small-Segment Intercepts (`WPoly.smallSegW`, `TelescopingCert.lean`)**: On a packed small 1-hole segment $g_x(z) = b \oplus (\Delta(x) \wedge (\Phi(x) \oplus z))$ of off-spine weight $x = w / T \le 1 / 8$ where $b = g_x(0)$ (`segBuild seg false`), leaving $b$ *uncentered* in the ring identity
     $$g_x(z) = b \cdot (1 - \Delta) + (1 - b) \cdot \Delta \Phi + \Delta (1 - 2\Phi) \cdot z$$
     multiplies $b$ only by $(1 - \Delta)$ and $-\Delta\Phi$—never by the descendant subtree $z$—while the descendant subtree $z$ carries a deterministic charge floor $\ge b_0 = 18 / 125 = 0.144 \ge (1/8)^{14/15} \ge x^{14/15}$. Thus $\max(\text{charge}(b), \text{charge}(z)) = \text{charge}(z) + \text{extra}(b)$, eliminating the base $x^{14/15}$ degree of $b$ completely instead of paying $\frac{1}{2} x^{14/15}$ via random centering.
  3. **3-Level Active Majority Telescoping (`WPoly.centeredLeaf`, `WPoly.interceptLeaf`, `TopLevelPkg`)**: Replacing $(2t + 1)$-majority pre-amplification (which deterministically multiplies every wire's degree by $\Theta(\log r)$) with the telescoping decomposition $c + (P_1 - c) + (P_3 - P_1) + (P_5 - P_3)$ at fixed base error $p = 1 / 1024$ charges degree $3a$ or $5a$ *only* on the rare events $P_1(x) \ne y$ ($\le 2^{-10}$) or $P_3(x) \ne y$ ($\le 3 \cdot 2^{-20}$), closing the recursion at fixed error $1 / 1024$ in a single exponential-moment truncation (`WPoly.trunc`) without an outer 180-level amplification chain. Applying the same active telescoping through level $2L$ across $K \le 6L$ wires of size $< 2s / L$ yields the sublinear $L^{1/15}$ confidence–degree tradeoff.

## Module Structure & Verification

| File | Role |
| --- | --- |
| `TruthMines/Core/Probability/ProbabilisticPolynomials.lean` | Reusable ring-universal `ProbPoly`, alphabet-ball Möbius interpolation, Hoeffding counting bound, `RInd` composition, and odd-majority amplification. |
| `Defs.lean` | `B2Formula`, `eval`, `size`, `neg`, exact ring polynomials `poly`, `ParitySumApprox`, and `f2PolyCorrelation`. |
| `SpineFactorization.lean` | Degenerate-gate pruning, `16`-gate spine classification, `(P₀, Δ, Φ)` factorization, `cutB2`, `cutB2_functions`, and `rind4_good`. |
| `CertData.lean` | Zero-Mathlib `180`-level integer contraction certificate (`79 / 80` baseline) verified via `decide +kernel`. |
| `ProbabilisticDegree.lean` | Baseline `79 / 80` inductive step `stepB2`, `probDegree_one_eighth_le`, and unit-constant `probDegree_one_third_le_pow_99`. |
| `TelescopingCert.lean` | Formal weighted polynomial engine `WPoly` (`trunc`, `DominatedBy`, `DegBounded`, `smallSegW`, 3-level telescoping leaves) and certified MGF / rational tail inequalities for $\theta = 14 / 15$ at $r = 256, p = 1 / 1024$. |
| `UniformDegreeError.lean` | Tree-preserving heavy cut (`HeavyTree`, `consChain`, `buildHeavyTree`), recursive product-space `SubtreePkg` and `TopLevelPkg` compilation, `probDegree_inv1024_le_pow_14_15`, and `probDegree_two_pow_neg_le_pow_14_15`. |
| `SuperQuadraticDepthReduction.lean` | Boolean Walsh–Fourier inversion and $\ell_1$ spectral bound, parameterized non-asymptotic cut reductions, and explicit super-quadratic depth-3 & correlation theorems up to $0 \le \alpha < 1 / 14$. |
| `Questions.lean` | Named `Prop` specifications and `*_proved` witnesses for settled theorems together with remaining open frontier problems (`1/2 + \varepsilon` degree and $0 \le \alpha < 1$ near-cubic depth-3 reduction). |

```bash
lake build TruthMines.FullBasisFormulaDegree
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/FullBasisFormulaDegree/Defs.lean \
  TruthMines/FullBasisFormulaDegree/SpineFactorization.lean \
  TruthMines/FullBasisFormulaDegree/CertData.lean \
  TruthMines/FullBasisFormulaDegree/ProbabilisticDegree.lean \
  TruthMines/FullBasisFormulaDegree/TelescopingCert.lean \
  TruthMines/FullBasisFormulaDegree/UniformDegreeError.lean \
  TruthMines/FullBasisFormulaDegree/SuperQuadraticDepthReduction.lean \
  TruthMines/FullBasisFormulaDegree/Questions.lean \
  TruthMines/FullBasisFormulaDegree.lean
```
