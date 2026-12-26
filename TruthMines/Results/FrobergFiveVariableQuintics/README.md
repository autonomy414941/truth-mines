# Fröberg's Conjecture for Five-Variable Quintics (`TruthMines.Results.FrobergFiveVariableQuintics`)

## Overview and Mathematical Advance

**Fröberg's Conjecture** (Ralf Fröberg, [1985](https://doi.org/10.7146/math.scand.a-12092)) asserts that for any $r$ generic homogeneous polynomials $F_1, \dots, F_r \in K[X_0, \dots, X_{n-1}]$ of degrees $d_1, \dots, d_r \ge 1$ over an infinite field $K$ of characteristic zero, the Hilbert series of the graded quotient $K[X_0, \dots, X_{n-1}] / (F_1, \dots, F_r)$ equals the non-negative truncation

$$\left[\frac{\prod_{i=1}^r (1 - t^{d_i})}{(1 - t)^n}\right]_+,$$

meaning its degree-$j$ coefficient equals the untruncated power-series coefficient up to the first degree where that coefficient becomes $\le 0$, and $0$ in every higher degree.

Prior to this package, known cases of Fröberg's Conjecture included:

- $n \le 2$ (Fröberg, [*Math. Scand.* **56** (1985), 117–144](https://doi.org/10.7146/math.scand.a-12092)), $n = 3$ (David Anick, [*J. Algebra* **100** (1986), 235–259](https://doi.org/10.1016/0021-8693(86)90076-1)), and $r = n + 1$ in characteristic zero (Richard P. Stanley, [*Adv. Math.* **28** (1978), 57–83](https://doi.org/10.1016/0001-8708(78)90045-2));
- Equal-degree quadrics $d = 2$ for $n \le 11$ and cubics $d = 3$ for $n \le 8$ (Ralf Fröberg and Joachim Hollman, [*J. Symbolic Comput.* **17** (1994), 149–157](https://doi.org/10.1006/jsco.1994.1008));
- Equal-degree $(n, d) \in \{(4, 4), (4, 6), (4, 8), (4, 9), (5, 4)\}$ (Lisa Nicklasson, [*Comm. Algebra* **45**(8) (2017), 3390–3395](https://doi.org/10.1080/00927872.2016.1236932), [`arXiv:1502.06762`](https://arxiv.org/abs/1502.06762));
- Equal-degree $d > 2$ up to degree $d + 2$ in arbitrary $n$ (Mats Boij, Eric Dannetun, and Samuel Lundqvist, [`arXiv:2605.03872`](https://arxiv.org/abs/2605.03872), May 2026);
- Four-variable quintics $(4, 5)$ and septics $(4, 7)$ (Dongming Zhang and Qihang Wang, [`arXiv:2608.24797v2`](https://arxiv.org/abs/2608.24797), August 2026) and general $n = 4$ ([`hexagon:2612.00504v3`](https://hexagonmath.org/2612.00504v3), December 2026);
- One-example specialization criteria for generic Hilbert functions (Momonari Kudo and Kazuhiro Yokoyama, [`arXiv:2611.39419v1`](https://arxiv.org/abs/2611.39419), Proposition 2.11, November 2026).

In five variables ($n = 5$), equal-degree quintics **$(n, d) = (5, 5)$** was the **first open equal-degree case**. This package proves **Fröberg's Conjecture for five-variable quintics across every generator count $r \ge 0$ over every field $K$ of characteristic $0$ or $2$**—purely inside the Lean 4 kernel (`decide` only, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Main Verified Results

1. **Characteristic-Free Koszul Second-Syzygy Fröberg Lexicographic Lower Bound (`froberg_lex_lower_bound_five_quintics`)**:
   Because every five-variable quintic tuple with $r \ge 6$ vanishes in Fröberg's predicted series by degree $13 < 3d = 15$, only first-order generators ($j \ge 5$) and second-order Koszul syzygies $F_a e_b - F_b e_a$ ($10 \le j \le 12$) appear before truncation. Proving injectivity of the Koszul second-syzygy map $\bigoplus_{a < b} S_{j - 10} \to S_{j - 5}^r$ whenever the Macaulay multiplication map is injective in degree $j - 5$ yields Fröberg's lexicographic lower bound **unconditionally in every characteristic $\operatorname{char}(K) \ge 0$** (without characteristic-zero representation theory or Hochster–Laksov).
2. **Artinian Monomial Quotient Compression & Odd-Determinant `GF(2)` Certificates (`quotientHilbertFunc_le_of_verifyMinorCert`)**:
   Fixing the first five generators as the regular sequence $(X_0^5, \dots, X_4^5)$ projects every Macaulay matrix onto the Artinian monomial quotient $A = K[X_0, \dots, X_4] / (X_0^5, \dots, X_4^5)$, compressing peak degree-$10$ dimension from $\binom{14}{4} = 1001$ down to $|A_{10}| = 381$. A balanced binary-search-tree / divide-and-conquer `GF(2)` left-inverse verifier (`verifyMinorCert`) certifies $B \cdot N_{\mathbb{F}_2} = I_m$ for an $m \times m$ `{0, 1}`-coefficient Macaulay submatrix $N_{\mathbb{Z}}$, proving $\det_{\mathbb{Z}}(N_{\mathbb{Z}}) \equiv 1 \pmod{2}$, hence $\det_K(N_K) \ne 0$ over every field $K$ with $\operatorname{char}(K) \in \{0, 2\}$.
3. **19 Endpoint & Koszul-Window Certificates Covering All $6 \le r \le 125$ (`exists_five_variable_quintic_froberg_witness`)**:
   Combining downward/prefix Macaulay injectivity propagation ($5 \le q \le 9$) and upward/extension surjectivity propagation ($q + 1$) reduces all $120$ intermediate generator counts $6 \le r \le 125$ to $19$ kernel-checked `GF(2)` minor certificates across seven nested witness blocks (`r = 6`, `{7, 8}`, `{9, 10}`, `[11..14]`, `[15..21]`, `[22..41]`, `[42..125]`), joined with characteristic-free proofs for $0 \le r \le 5$ and $r \ge 126$.
4. **Principal Zariski-Open Locus Theorem (`froberg_conjecture_five_variable_quintics_zariski_open`)**:
   Via Schur-complement maximal-minor extraction (`Matrix.det_fromBlocks₁₁`) on the universal Macaulay matrix over $K[c_{i, m}]$, proves for every $r \ge 6$ and every field $K$ of characteristic $0$ or $2$ the existence of a nonzero universal polynomial $P_r \in K[c_{i, m}]$ ($P_r \ne 0$) on the $126r$-dimensional parameter space of $r$-tuples of five-variable quintics such that **every** tuple $c \in D(P_r)$ attains Fröberg's predicted Hilbert function in all degrees $j \ge 0$.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [Core/Algebra/ArtinianMinorEngine.lean](../../Core/Algebra/ArtinianMinorEngine.lean) | Shared `BTree`, Fröberg coefficients, exponent enumeration, Koszul pairs, rank and determinant lemmas. |
| `GradedPolynomialHilbert.lean` | Graded pieces `HomogSpace K j`, Macaulay & Koszul second-syzygy maps, endpoint propagation, and characteristic-free `froberg_lex_lower_bound_five_quintics`. |
| `MinorCertChecker.lean` | `Mon5`, `RowBST`, `ColTree`, and $O(m \log m)$ depth-1 `verifyMinorCert` over `GF(2)`. |
| `Quintic6To8Certificates.lean` | 9 pure-kernel `decide` certificates for $r = 6$ ($q = 12$) and $r \in \{7, 8\}$ ($q = 10$). |
| `Quintic9To14Certificates.lean` | 4 pure-kernel `decide` endpoint certificates for $r \in \{9, 10\}$ (including the peak $381 \times 381$ minor at $j = 10$) and $11 \le r \le 14$. |
| `HighCountQuinticCertificates.lean` | 6 pure-kernel `decide` endpoint certificates covering $15 \le r \le 21$, $22 \le r \le 41$, and $42 \le r \le 125$. |
| `ArtinianMinorEngine.lean` | Complete-intersection ($r \le 5$) and full-span ($r \ge 126$) theorems, soundness of `verifyMinorCert` via `ZMod 2` lifting, and `zariski_open_froberg_of_witness`. |
| `FiveVariableQuinticTheorem.lean` | Block-propagation assembly proving `exists_five_variable_quintic_froberg_witness` (all $r \ge 0$) and `froberg_conjecture_five_variable_quintics_zariski_open` (all $r \ge 6$). |
| `Statement.lean` / `Solution.lean` | Public `Claim.*` specifications (`Claim.frobergConjectureFiveVariableQuinticsCharZeroAndTwo`, `Claim.frobergLexicographicBoundAndBoundaryQuinticsAllChar`) and kernel-checked proofs. |
