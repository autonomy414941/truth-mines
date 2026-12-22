# General-Ring `2 · s^(14/15)` Probabilistic Degree and Super-Quadratic Depth-3 Reductions for Full-Binary-Basis (`B₂`) Boolean Formulas

This package (`TruthMines/FullBasisFormulaDegree`) establishes `2 · s^(14/15)` probabilistic degree over arbitrary commutative rings for Boolean formulas over the **full binary basis** $B_2 = \{g : \{0, 1\}^2 \to \{0, 1\}\}$ of all $16$ binary Boolean gates (including $\mathrm{XOR}$ and $\mathrm{XNOR}$), alongside unconditional super-quadratic depth-3 $\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$ reductions and low-degree $\mathbb{F}_2$-polynomial Walsh correlation bounds, consuming the ring-universal probabilistic-polynomial engine in `TruthMines/Core/Probability/ProbabilisticPolynomials.lean`.

## Headline Theorem and Depth-Reduction Application

1. **Headline Theorem — General-Ring $2 \cdot s^{14/15}$ Probabilistic Degree of $B_2$-Formulas** (`TelescopingCert.lean`, `UniformDegreeError.lean`, `Questions.lean`):
   - `B2Formula.probDegree_inv1024_le_pow_14_15` (`fullBasisFormulaFourteenFifteenthsProbabilisticDegree_proved`): For every commutative ring $R$, every $n \in \mathbb{N}$, and every $B_2$-formula $F : \mathrm{B2Formula}\ n$ of leaf size $s = F.\mathrm{size} \ge 1$, there exists a uniform probabilistic polynomial $P : \mathrm{ProbPoly}\ R\ n$ computing $F.\mathrm{eval}$ with worst-case error at most $1 / 1024$ and degree
     $$\deg(P) \le 2 \, s^{14/15}.$$
   - Retained baseline bounds (`ProbabilisticDegree.lean`): `B2Formula.probDegree_one_eighth_le` ($\le 2^{1/8} s^{79/80}$ at error $1/8$) and `B2Formula.probDegree_one_third_le_pow_99` ($\le s^{99/100}$ with unit constant $1$ at error $1/3$, `fullBasisFormulaSublinearProbabilisticDegree_proved`).

2. **Depth-Reduction Application — Unconditional Super-Quadratic $B_2$-Formula Depth-3 ($\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$) Reduction and Low-Degree $\mathbb{F}_2$-Polynomial Walsh Correlation** (`SuperQuadraticDepthReduction.lean`, `Questions.lean`):
   - `B2Formula.exists_paritySumApprox_of_cut` & `B2Formula.exists_f2PolyCorrelation_of_cut`: Exact non-asymptotic parameterized reductions valid for every $n \in \mathbb{N}$, every $B_2$-formula $F$, and every cut threshold $t > 1/2$.
   - `B2Formula.superquadratic_paritySumApprox` & `B2Formula.superquadratic_f2PolyCorrelation` (`superQuadraticFullBasisFormulaDepth3AndCorrelation_proved`): For every exponent $0 \le \alpha < 1 / 79$, with explicit saving exponent $\gamma = \mathrm{superquadSaving}(\alpha) = \frac{1/79 - \alpha}{200} > 0$ and explicit threshold $n \ge \mathrm{superquadThreshold}(\alpha)$, every $B_2$-formula $F$ on $n$ variables of leaf size $F.\mathrm{size} \le n^{2 + \alpha}$ admits a deterministic depth-3 $\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$ representation $A : \mathrm{ParitySumApprox}\ n$ uniformly approximating $(-1)^{F(x)}$ within $\pm 1 / 3$ across all $x \in \{0, 1\}^n$ using $A.m \le 2^{n^{1 - \gamma}}$ parity-of-AND characters, bottom $\mathbb{F}_2$-polynomial degree $A.\mathrm{maxDegree} \le n^{1 - \gamma}$, and top $\ell_1$-weight $A.\mathrm{l1Weight} \le 2^{n^{1 - \gamma}}$, and correlates at least $2^{-n^{1 - \gamma}}$ with some $q \in (\mathrm{ZMod}\ 2)[X_0, \dots, X_{n-1}]$ of total degree $\le n^{1 - \gamma}$.

## Context and Mathematical Innovation

* **Prior Art and Exponent Comparison**:
  - **Golovnev, Kulikov, and Williams** (*Proc. 12th ITCS*, 2021, `arXiv:1811.04828`) posed **Open Problem 5.2** for *De Morgan* formulas over $\mathbb{F}_2$—asking whether De Morgan formulas of size $s$ admit $\mathbb{F}_2$-probabilistic polynomials of sublinear degree $s^{0.99}$ and conjecturing $O(\sqrt{s})$—and proved **Theorem 3.4**: assuming De Morgan formulas of size $s$ admit $\mathbb{F}_2$-probabilistic polynomials of degree $s^{1 - \delta}$ for a fixed saving $\delta \in (0, 1/2]$, De Morgan formulas of size $n^{2 + \alpha}$ admit subexponential depth-3 $\mathrm{SUM} \circ \mathrm{MOD}_2 \circ \mathrm{AND}$ approximations for every $\alpha < \delta / (1 - \delta)$.
  - **Obuchi** (*Sublinear Probabilistic Degree of De Morgan Formulas*, Zenodo `10.5281/zenodo.24648575` / v1.0.1 `10.5281/zenodo.24648964`, Nov 2026) proved $O(s^{49/50})$ ($49/50 = 0.9800$, saving $1/50 = 0.0200$) over **every commutative ring** for *De Morgan* formulas via ball interpolation around a uniformly random center and $O(\log r)$-majority amplification, while explicitly leaving formulas with $\mathrm{XOR}$ gates uncovered because 1-hole De Morgan spine segments realize only the $3$ monotone unary functions $\{0, 1, \mathrm{id}\}$.
  - This repository's earlier $B_2$ bound established $2^{1/8} s^{79/80}$ ($79/80 = 0.9875$, saving $1/80 = 0.0125$) over every commutative ring $R$.
  - `B2Formula.probDegree_inv1024_le_pow_14_15` advances both the **exponent** and the **gate basis**: it improves Obuchi's $49/50$ De-Morgan-only exponent and the previous $79/80$ $B_2$ exponent to $\theta = 14 / 15 \approx 0.9333$ (saving $1 / 15 \approx 0.0667$, more than $3.3\times$ Obuchi's saving $1/50$ and more than $5.3\times$ the previous $B_2$ saving $1/80$) across the **full binary basis** $B_2$ (which includes De Morgan formulas at equal leaf size, whereas converting $B_2$ to De Morgan blows leaf size up quadratically), over every commutative ring $R$.

* **Three Structural Mechanisms Behind $14 / 15$**:
  1. **Tree-Preserving Heavy Cut (`HeavyTree`, `UniformDegreeError.lean`)**: At cut arity $r = 256$ and threshold $T = s / 256$, heavy nodes ($\ge T$ leaves) form a binary skeleton with $B$ terminals in $[T, 2T)$ (total leaf mass $m T$, $1 \le B \le m \le 256$) and $2B - 1$ unary spine chains. Greedy packing along each chain with threshold $T / 8$ merges consecutive small steps into 1-hole segments of leaf budget $\le T / 8$ while keeping steps $> T / 8$ as binary scalar gates, guaranteeing combined size $> T / 8$ on every consecutive chain pair (`AdjHeavy`) and bounding total chain items by $J \le 16(256 - m) + 2B$.
  2. **Uncentered Small-Segment Intercepts (`WPoly.smallSegW`, `TelescopingCert.lean`)**: On a packed small 1-hole segment $g_x(z)$ of off-spine weight $x = w / T \le 1 / 8$, `segEval_factorization` shows that $g_x(z) = b$ whenever $\Delta(x) = 0$ or $z = 0$, and $g_x(1) = \neg\Phi(x)$ with $b = \Phi(x)$ whenever $\Delta(x) = 1$, where $b = g_x(0)$ (`segBuild seg false`). Over every commutative ring $R$, leaving $b$ *uncentered* gives the exact ring identity (`eval_evalSum_smallSegW`)
     $$g_x(z) = b + \Delta(x) \cdot \bigl(1 - 2\Phi(x)\bigr) \cdot z$$
     for all $x \in \{0, 1\}^n$ and $z \in \{0, 1\}$, decoupling $b$ completely from the descendant subtree $z$. Because the descendant subtree $z$ carries a deterministic charge floor $\ge b_0 = 18 / 125 = 0.144 \ge (1/8)^{14/15} \ge x^{14/15} = \mathrm{base}(b)$, the pointwise weight domination bound (`dominatedBy_smallSegW`) satisfies
     $$\mathrm{charge}\bigl(g_x(z)\bigr) \le \max\bigl(\mathrm{charge}(b),\; \mathrm{charge}(\Delta) + \mathrm{charge}(\Phi) + \mathrm{charge}(z)\bigr) \le \mathrm{extra}(b) + \mathrm{charge}(\Delta) + \mathrm{charge}(\Phi) + \mathrm{charge}(z),$$
     absorbing $\mathrm{base}(b)$ into $\mathrm{charge}(z)$ instead of paying $\frac{1}{2} x^{14/15}$ via random centering.
  3. **3-Level Active Majority Telescoping (`WPoly.centeredLeaf`, `WPoly.interceptLeaf`, `TelescopingCert.lean`)**: Replacing $(2t + 1)$-majority pre-amplification (which deterministically multiplies every wire's degree by $\Theta(\log r)$) with the telescoping decomposition $c + (P_1 - c) + (P_3 - P_1) + (P_5 - P_3)$ at fixed base error $p = 1 / 1024$ charges degree $3a$ or $5a$ *only* on the rare events $P_1(x) \ne y$ ($\le 2^{-10}$) or $P_3(x) \ne y$ ($\le 3 \cdot 2^{-20}$), closing the recursion at fixed error $1 / 1024$ in a single exponential-moment truncation (`WPoly.trunc`) without an outer 180-level amplification chain.

## Module Structure & Verification

| File | Role |
| --- | --- |
| `TruthMines/Core/Probability/ProbabilisticPolynomials.lean` | Reusable ring-universal `ProbPoly`, alphabet-ball Möbius interpolation, Hoeffding counting bound, `RInd` composition, and odd-majority amplification (MIT, attributed in `TruthMines/Core/NOTICE`). |
| `Defs.lean` | `B2Formula`, `eval`, `size`, `neg`, exact ring polynomials `poly`, `ParitySumApprox`, and `f2PolyCorrelation`. |
| `SpineFactorization.lean` | Degenerate-gate pruning, `16`-gate spine classification, `(P₀, Δ, Φ)` factorization, `cutB2`, `cutB2_functions`, and `rind4_good`. |
| `CertData.lean` | Zero-Mathlib `180`-level integer contraction certificate (`79 / 80` baseline) verified via `decide +kernel`. |
| `ProbabilisticDegree.lean` | Baseline `79 / 80` inductive step `stepB2`, `probDegree_one_eighth_le`, and unit-constant `probDegree_one_third_le_pow_99`. |
| `TelescopingCert.lean` | Formal weighted polynomial engine `WPoly` (`trunc`, `DominatedBy`, `DegBounded`, `smallSegW`, 3-level telescoping leaves) and certified MGF / rational tail inequalities for $\theta = 14 / 15$ at $r = 256, p = 1 / 1024$. |
| `UniformDegreeError.lean` | Tree-preserving heavy cut (`HeavyTree`, `consChain`, `buildHeavyTree`), recursive product-space `SubtreePkg` compilation, and `probDegree_inv1024_le_pow_14_15`. |
| `SuperQuadraticDepthReduction.lean` | Boolean Walsh–Fourier inversion and $\ell_1$ spectral bound, `exists_paritySumApprox_of_cut`, `exists_f2PolyCorrelation_of_cut`, and explicit super-quadratic depth-3 & correlation theorems for $0 \le \alpha < 1 / 79$. |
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
