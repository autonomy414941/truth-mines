# shannon-capacity-computability

Status: open
Last-Worker: w-9a2d
Updated-At: 2026-12-18T22:46:00Z

## Problem Statement & Scope (`reference/open-problems.md`, value 49)
1. **Primary open questions:** Computability of Shannon capacity $\Theta(G)$ on finite graphs (Alon & Lubetzky 2006 `cs/0608021`), and Chen, Chen, Liang, Mao, & Zuoning's `PrimeQuestion` (`arXiv:2612.24294v1`, Dec 15, 2026, Section 27 / Theorem 27.2(iv)): does $\Lambda(\mathrm{Circ}(p, S)) = \alpha_{\mathrm{f}}(\mathrm{Circ}(p, S))$ hold for every prime-order circulant graph?
   - By Theorem 27.2 of `arXiv:2612.24294v1`, `PrimeQuestion` is equivalent to all four universal-multiplicativity conjectures: (i) $\Lambda(G) = \Theta(G) \iff \Theta(G) = \alpha_{\mathrm{f}}(G)$; (ii) $\Lambda(G) = \alpha_{\mathrm{f}}(G)$ for all $G$ (Acín et al. 2016 `arXiv:1505.01265`); (iii) universal + $\Theta = \alpha \implies \Theta = \alpha_{\mathrm{f}}$; (v) $\lim_{n \to \infty} \Theta(F^{\lor n})^{1/n} = \alpha(F)$ for all $F$ (Lavi & Sason 2026 `arXiv:2509.24600`, §8 Question 4).
2. **Existing repository coverage (`upstream/main` `3d1ca9d4eb`):**
   - `Core/Combinatorics/StrongProductCapacity.lean` (`PR #779`), `ShannonCapacityComputability/OrderedFitFactor.lean` (`PR #805`), `MatchingSplitFactor.lean` & `GrotzschAuxiliaryFactor.lean` (`PR #822`).
   - Do **not** submit partial degree-4 subfamilies excluding $(13, 5)$ (`PR #830` closed unmerged) or finite numerical lower bounds on $G_{13}^*$ alone (`REVIEW.md` Item 2). Next Ready PR must settle **all prime-order circulants of degree $\le 4$** in 100% pure Lean 4 (`0 sorry`, `0 native_decide`).

## Verified Mathematical Results

### 1. Complete Solution for All Degree-$\le 4$ Prime Circulants Except $G_{13}^* = \mathrm{Circ}(13, \{\pm 1, \pm 5\})$
For every prime $p$ and symmetric loopless $S \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|S| \le 4$:
- $|S| = 0 \implies \Lambda = \alpha_{\mathrm{f}} = p$; $|S| = 2 \implies C_p$ ($\Lambda = \alpha_{\mathrm{f}} = p/2$).
- $|S| = 4$ scales by $a^{-1} \pmod p$ to $\{\pm 1, \pm s\}$ with $2 \le s \le (p-1)/2$:
  - $s = 2$ and $s = (p-1)/2$ ($\times 2 \pmod p \implies \mathrm{nearGraph}(p, 2)$): $p = 5 \implies K_5$ ($\Lambda = \alpha_{\mathrm{f}} = 1$); $p \ge 7$ has $\omega = 3$, $\alpha_{\mathrm{f}} = p/3 = \Lambda$ via rank-3 `OrderedFit`.
  - $3 \le s \le (p-3)/2$ ($p \ge 11$): triangle-free ($\omega = 2, \alpha_{\mathrm{f}} = p/2$). For **every** $(p, s) \ne (13, 5)$, $\chi_c(\mathrm{Circ}(p, \{\pm 1, \pm s\})) < 3$ ($\implies \Lambda = p/2 = \alpha_{\mathrm{f}}$) via closed-form multiplier `explicit_u(p, s)` mapping both $u \bmod p$ and $u s \bmod p$ into $[p/3, 2p/3]$:
    - $p \equiv 2 \pmod 3$: $s \equiv 1 \implies 1$; $s \equiv 0 \implies 3(\lfloor (p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $4$; $s \equiv 2 \implies 3(\lfloor (2p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $6(\lfloor s/(3(p-2s)) \rfloor + 1) + 1$.
    - $p \equiv 1 \pmod 3$: $s \equiv 1 \implies 2$; $s \equiv 0 \implies 3(\lfloor (p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $5$ if $5s < 2p$, else $6(\lfloor (2p-r)/(3r) \rfloor + 1) + 2$ ($r = p - 2s$); $s \equiv 2 \implies 3(\lfloor (2p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $8$ if $8s < 3p$, else $14$ if $5s < 2p$, else $5$.

### 2. Exact Invariants, Cyclotomic Cube Bound, and Verified Lower Bounds on $G_{13}^*$
- **Structure:** $5^2 \equiv -1 \pmod{13}$, so $G_{13}^* = \mathrm{Cay}(\mathbb{F}_{13}, H_4)$ where $H_4 = \{1, 5, 8, 12\} = (\mathbb{F}_{13}^\times)^3$ (arc-transitive, diameter 2). Non-trivial eigenvalues solve $x^3 + x^2 - 4x + 1 = 0$ ($\lambda_{\min} \approx -2.6510934$); $\vartheta(G_{13}^*) \approx 5.181734$, $\vartheta(\overline{G_{13}^*}) \approx 2.508812$, $\alpha = 4$, $\omega = 2$, $\chi = 4$, $\chi_{\mathrm{f}} = 13/4 = 3.25 > 2.9 = \chi_{\mathrm{f}}(\mu(C_5))$, $\alpha_{\mathrm{f}} = 13/2 = 6.5$.
- **Exact Cyclotomic 13-Clique in $(G_{13}^*)^{\lor 3}$ ($\Theta(\overline{G_{13}^*}) \ge 13^{1/3} \approx 2.351335 > 2$):**
  Since $\mathbb{F}_{13}^\times = H_4 \sqcup 2 H_4 \sqcup 4 H_4$, the 13-element subgroup $S_{13} = \{(x, 7x, 10x) \pmod{13} : x \in \mathbb{F}_{13}\}$ is an independent set of size $13$ in $(\overline{G_{13}^*})^{\boxtimes 3}$ (= 13-clique in $(G_{13}^*)^{\lor 3}$), proving $\Theta(\overline{G_{13}^*}) \ge 13^{1/3} \approx 2.351335 > 2$.
- **Best Verified Asymptotic Bound ($\Lambda(G_{13}^*) \in [130/21, \; 13/2]$):**
  Pairwise-verified $\mathbb{F}_2$ `OrderedFit` certificates of rank $r = 2m + 1$ for every $1 \le m \le 10$ prove:
  $$\frac{130}{21} \approx 6.190476 \le \Lambda(G_{13}^*) \le 6.5, \qquad 2.0 \le \lim_{n \to \infty} \Theta\bigl((\overline{G_{13}^*})^{\lor n}\bigr)^{1/n} \le 2.1 < 13^{1/3} \approx 2.351335.$$
  - `MODE 0` ($E = \{e_0..e_{m-1}\}$, $F = \{f_0..f_{m-1}\}$, slack $e_m$): $V(6)=E$, $V(1,5,7,11)=F$, $V(0)=V(4)=\{e_0+f_0, e_1..e_{m-1}\}$, $W_A=\{e_i+f_i, e_m\}$ (`h10=0x2, h3=0x3, h12=0x5`), $W_B=\{f_0, e_1, e_{i+1}+f_i\}$ (`h2=0x1, h9=0x7`).
  - $m = 7, r = 15$ $V(8)$: `[f0+e6, f1+e2, f2+e5, f3+e0, f4+e7, f5+e4, f6+e1]`.
  - $m = 10, r = 21$ $V(8)$: `[f0+e2, f1+e2+e3, f2+e4, f3+e0, f4+e2+e7+e8, f5+e0+e4+e5, f6+e0+e6, f7+e2+e6+e9, f8+e1+e10, f9+e1]`.
  - Exact minimum `OrderedFit` ranks for small $m$: $r^*(1) = 3$ (all fields); $r^*(2) = 5$ (exhaustively proved over $\mathbb{F}_2$ across all `27,950,592` Grassmannian leaves, `0` hits at $r = 4$).

### 3. Canonical Equivalences & Eight Proven Obstructions on $G_{13}^*$
1. **Canonical Algebraic Equivalences for Single-Tensor Rank Bounds:**
   - **Tarski Peeling Equivalence:** `lexProd G m` admits an `OrderedFit` of dimension $r$ over $F$ iff there exist $m$-subspaces $V(v) \subseteq F^r$ with $R_{t+1}[v] = R_t[v] \cap \sum_{w \sim v} R_t[w] \to \{0\}$ (forcing $V(u) \cap V(v) = \{0\}$ on every edge $u \sim v$).
   - **Laurent & Circulation Equivalence:** Over the DVR $F[[z]]$, rank-$r$ `LaurentFit` $\iff$ rank-$r$ `OrderedFit`; by Euler directed-circulation decomposition, even slicing $M^{\otimes n}$ by full empirical vertex histogram `type(x)` vanishes on all equal-type $G^{\boxtimes n}$-edges iff $\{(u, v) \in \vec{E}(G) : M_{u, v} \ne 0\}$ is a DAG $\iff$ `OrderedFit`.
   - **Zariski Specialization of $c = 0$ Function-Field Fits:** Over an infinite field $F$, $k$-subspaces $L_v \subset F(t)^{2k}$ peel to $\{0\}$ iff constant $k$-subspaces $V(v) \subset F^{2k}$ ($c = 0$) peel to $\{0\}$.
2. **Eight Proven Obstructions Explaining Why All Standard $2m + O(1)$ Families Fail on $G_{13}^*$:**
   - (i) $\chi_{\mathrm{f}}(G_{13}^*) = 3.25 > 3 > 2.9 = \chi_{\mathrm{f}}(\mu(C_5))$ (no homomorphisms to odd cycles or Grötzsch).
   - (ii) Exhaustive `MonoCrossSplitCert` census across all $4,096$ two-block splits $A \sqcup B$ (even allowing `M1 + M2` Grötzsch edge peeling on both $G[A]$ and $G[B]$): `0 / 4,096` hits (`quot_valid = 78`, 6 orbits).
   - (iii) Exhaustive proper-coloring census across all `586,106` proper $k$-colorings ($4 \le k \le 13$): `0 / 586,106` hits for `M1 + M2` and `M1 + M2 + P3` (`min_rem = 9`).
   - (iv) **No-$P_3$-Gadget Theorem (All Fields & All Constant $c$):** On any proper coloring where $u - v - w$ sees pairwise-disjoint external $m$-subspaces $W_0, W_1, W_3$ in $F^{2m + c}$ ($W_0 \oplus W_3 = E \oplus F$, $W_1 = \Gamma(\phi)$), any codimension-$c$ subspace $H_1 \subseteq E$ ($R_1[v] \cap (E \oplus F) = \{(x, \phi(Tx)) : x \in H_1\}$) satisfies $x = (x - Tx) + Tx \in (I - T)(H_1) + T(H_1)$, trapping $R_t[v]$ at dimension $\ge m - 2c$ forever (ruling out all `1,378` `TREE4` proper-coloring hits including `HIT #1`/`#2`, both for $k=1$ and $M_2$).
   - (v) Function-field $F(t)^2$ 1-channel line obstruction: every 1-channel Toeplitz polynomial shift $(P_v(t)t^i, Q_v(t)t^i)$ stalls at the 10-vertex core $H_{10}$ for $m \gg d$.
   - (vi) **Topological `cross_sum = 5 > 4` Obstruction on $(C_4, H_9)$:** Decoupling $C_4 = \{5, 6, 10, 11\}$ from $H_9 = G_{13}^* \setminus C_4$ via `OrderedFit.of_twoBlock` (or Stage 1 peeling) in $F^{2m + c}$ forces each of the 4 cross-neighbor pairs $\{0,4\}, \{1,7\}, \{2,9\}, \{3,12\}$ in $H_9$ to span $\le m + c$ dimensions (`cross_sum = 4`), whereas across all `563` `M1 + M2`-peeling proper colorings of $H_9$ (e.g. `[[0,2,4],[1,7],[3,9,12],[8]]`), the minimum cross-color sum is `5` (`cross_sum = 4` collapses $H_9$ to $K_5$).
   - (vii) In `MODE 0` (and all tested $m$-dependent hyperplane / shifted-$W_C$ / $\mathbb{F}_3$ / $\mathbb{F}_{101}$ variants), Stage 1 wipes $C_4 = \{5,6,10,11\}$ in $2m-1$ steps for all $m$, while Stage 2 on $H_9$ achieves $\max \dim V(8) = \lfloor (m-1)/3 \rfloor + 6 + c$ (empirical solvable curve: $(m=10,r=21)$, $(11,24)$, $(12,27)$, $(13,29)$, $(14,32)$, $(15,34)$, $(16,36)$).
   - (viii) Single-slack triangular block chaining across $q$ blocks fails because `{2,3,7,12}` require $U_z \ne 0$ on $\ge 4$ vertices while at most 2 closed neighborhoods (`{5,6}`) in Block 0 avoid $e_z$.

## Next Concrete Research Steps (Next Turn)
1. **Decide $\Lambda(G_{13}^*) < 6.5$ vs. $\Lambda(G_{13}^*) = 6.5$ via Dual Tracks:**
   - **Track 1 (Disproof of `PrimeQuestion` / Theorem 27.2(i)–(v) via $\Lambda(G_{13}^*) < 13/2$):**
     - Measure $\alpha\bigl(((\overline{G_{13}^*})^{\lor 2})^{\boxtimes k}\bigr)$ ($k = 2, 3$) vs. $C_5$ ($n = 2, k = 2$), and test fiber-multiplicity / asymptotic-spectrum / convex-corner / LP-hierarchy upper bounds on $\Theta(G_{13}^* \boxtimes H) / \Theta(H)$ exploiting $\Theta(\overline{G_{13}^*}) \ge 13^{1/3} > 2$ on singleton-dominated fibers $J(h) = \{u\}$ vs. $|J(h)| \le 4 < 6.5$ on multi-fibers.
   - **Track 2 (Affirmative Proof of $\Lambda(G_{13}^*) = 13/2$ via Strong-Square Blowups):**
     - Test `OrderedFit` on $(G_{13}^*)^{\boxtimes 2} \circ K_m$ ($169 m$ vertices, $m = 2, 3, 4$, target rank $r < 4.41 m$, i.e. $\sqrt{r/m} < 2.1$): earlier tests only checked $(G_{13}^*)^{\boxtimes 2}$ at $m = 1$, never with blowup $m \ge 2$ where strong-product cross-fibers break the 1-letter `(C_4, H_9)` `cross_sum = 5` bottleneck.
2. **Pure Lean 4 Formalization & Ready PR:**
   - Once Track 1 or Track 2 settles $G_{13}^*$, formalize the complete theorem for all degree-$\le 4$ prime circulants (or the refutation of `PrimeQuestion` on $G_{13}^*$) in a dedicated feature branch, pass all pure Lean 4 verification gates (`0 sorry`, `0 native_decide`), and open a Ready PR while maintaining active worker lease.
