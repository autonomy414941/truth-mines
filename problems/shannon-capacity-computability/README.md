# shannon-capacity-computability

Status: open
Last-Worker: w-9a2d
Updated-At: 2026-12-18T23:41:00Z

## Problem Statement & Scope (value 49)
1. **Primary open questions:** Computability of Shannon capacity $\Theta(G)$ on finite graphs (Alon & Lubetzky 2006 `cs/0608021`), and Chen, Chen, Liang, Mao, & Zuoning's `PrimeQuestion` (`arXiv:2612.24294v1`, Dec 15, 2026, Section 27 / Theorem 27.2(iv)): does $\Lambda(\mathrm{Circ}(p, S)) = \alpha_{\mathrm{f}}(\mathrm{Circ}(p, S))$ hold for every prime-order circulant graph?
   - By Theorem 27.2 of `arXiv:2612.24294v1`, `PrimeQuestion` is equivalent to all four universal-multiplicativity conjectures: (i) $\Lambda(G) = \Theta(G) \iff \Theta(G) = \alpha_{\mathrm{f}}(G)$; (ii) $\Lambda(G) = \alpha_{\mathrm{f}}(G)$ for all $G$ (Acín et al. 2016 `arXiv:1505.01265`); (iii) universal + $\Theta = \alpha \implies \Theta = \alpha_{\mathrm{f}}$; (v) $\lim_{n \to \infty} \Theta(F^{\lor n})^{1/n} = \alpha(F)$ for all $F$ (Lavi & Sason 2026 `arXiv:2509.24600`, §8 Question 4).
2. **Existing repository coverage (`upstream/main`):**
   - `StrongProductCapacity` (`PR #779`), `OrderedFitFactor` & `FourChromaticAuxiliaryFactor` (`PR #805`), `MatchingSplitFactor` & `GrotzschAuxiliaryFactor` (`PR #822`).
   - Do **not** submit partial degree-4 subfamilies excluding $(13, 5)$ (`PR #830` closed unmerged) or finite numerical lower bounds on $G_{13}^*$ alone. Next Ready PR must settle **all prime-order circulants of degree $\le 4$** (either proving $\Lambda(G_{13}^*) = 13/2$ or refuting `PrimeQuestion` via $\Lambda(G_{13}^*) < 13/2$) in 100% pure Lean 4 (`0 sorry`, `0 native_decide`).

## Verified Mathematical Results

### 1. Complete Solution for All Degree-$\le 4$ Prime Circulants Except $G_{13}^* = \mathrm{Circ}(13, \{\pm 1, \pm 5\})$
For every prime $p$ and symmetric loopless $S \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|S| \le 4$:
- $|S| = 0 \implies \Lambda = \alpha_{\mathrm{f}} = p$; $|S| = 2 \implies C_p$ ($\Lambda = \alpha_{\mathrm{f}} = p/2$; note $C_5$ admits an explicit non-equivariant rank-2 `OrderedFit` already at $m = 1$ over $\mathbb{F}_2$).
- $|S| = 4$ scales by $a^{-1} \pmod p$ to $\{\pm 1, \pm s\}$ with $2 \le s \le (p-1)/2$:
  - $s = 2$ and $s = (p-1)/2$ ($\times 2 \pmod p \implies \mathrm{nearGraph}(p, 2)$): $p = 5 \implies K_5$ ($\Lambda = \alpha_{\mathrm{f}} = 1$); $p \ge 7$ has $\omega = 3$, $\alpha_{\mathrm{f}} = p/3 = \Lambda$ via rank-3 `OrderedFit`.
  - $3 \le s \le (p-3)/2$ ($p \ge 11$): triangle-free ($\omega = 2, \alpha_{\mathrm{f}} = p/2$). For **every** $(p, s) \ne (13, 5)$, $\chi_c(\mathrm{Circ}(p, \{\pm 1, \pm s\})) < 3$ ($\implies \Lambda = p/2 = \alpha_{\mathrm{f}}$) via closed-form multiplier `explicit_u(p, s)` mapping both $u \bmod p$ and $u s \bmod p$ into $[p/3, 2p/3]$:
    - $p \equiv 2 \pmod 3$: $s \equiv 1 \implies 1$; $s \equiv 0 \implies 3(\lfloor (p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $4$; $s \equiv 2 \implies 3(\lfloor (2p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $6(\lfloor s/(3(p-2s)) \rfloor + 1) + 1$.
    - $p \equiv 1 \pmod 3$: $s \equiv 1 \implies 2$; $s \equiv 0 \implies 3(\lfloor (p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $5$ if $5s < 2p$, else $6(\lfloor (2p-r)/(3r) \rfloor + 1) + 2$ ($r = p - 2s$); $s \equiv 2 \implies 3(\lfloor (2p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $8$ if $8s < 3p$, else $14$ if $5s < 2p$, else $5$.

### 2. Algebraic Geometry, Modulo-8 Folding, and Verified Bounds on $G_{13}^*$
- **Greenwood–Gleason Cubic Paley Identification:** $5^2 \equiv -1 \pmod{13}$, so $G_{13}^* = \mathrm{Cay}(\mathbb{F}_{13}, H_4)$ where $H_4 = \{1, 5, 8, 12\} = (\mathbb{F}_{13}^\times)^3$ is the unique triangle-free 3-color Ramsey decomposition $K_{13} = G_{13}^* \sqcup (2 \cdot G_{13}^*) \sqcup (4 \cdot G_{13}^*)$ (Greenwood & Gleason 1955). $\vartheta(G_{13}^*) \approx 5.181734$, $\vartheta(\overline{G_{13}^*}) \approx 2.508812$, $\alpha = 4$, $\omega = 2$, $\chi = 4$, $\chi_{\mathrm{f}} = 13/4 = 3.25 > 3 > 2.9 = \chi_{\mathrm{f}}(\mu(C_5))$, $\alpha_{\mathrm{f}} = 13/2 = 6.5$. Deleting any single vertex yields a 12-vertex 3-colorable graph $G_{12}$ partitioned into three size-4 independent sets ($\{0,1,6,7\} \sqcup \{2,3,8,9\} \sqcup \{4,5,10,11\}$ in $\mathrm{Circ}(13, \{\pm 2, \pm 3\})$).
- **Analytic Rank-3 `OrderedFit` at $m = 1$ via Modulo-8 Folding:**
  Under $\times 2 \pmod{13}$, $G_{13}^* \cong \mathrm{Circ}(13, \{\pm 2, \pm 3\})$. Every oriented forward edge $0 \le x < y \le 12$ satisfies $y - x \in \{2, 3, 10, 11\}$, which folds modulo $8$ into **only two residues** $(y - x) \bmod 8 \in \{2, 3\}$ while $8 \notin \{2, 3, 10, 11\}$. Evaluating $P_x(X) = (X - ((x+2)\bmod 8))(X - ((x+3)\bmod 8))$ at $X = y \bmod 8$ gives a closed-form rank-3 `OrderedFit` at $m = 1$ ($r^*(1) = 3$, and $r^*((G_{13}^*)^{\boxtimes k}) \le 3^k$).
- **Cyclotomic 13-Clique in $(G_{13}^*)^{\lor 3}$ & OR-Power Benchmarks:**
  $S_{13} = \{(x, 7x, 10x) \pmod{13} : x \in \mathbb{F}_{13}\}$ is a 13-clique in $(G_{13}^*)^{\lor 3}$ (verified best across 3M Tomita-MCQ BnB nodes), proving $\Theta(\overline{G_{13}^*}) \ge 13^{1/3} \approx 2.351335 > 2$. At $n = 2$, $S_{13} \times S_{13}$ collapses on cross-coset differences $(\delta_1 \in H_4, \delta_2 \in 2 H_4)$ to $13 \times 2^3 = 104$ at $k = 3$ ($104^{1/6} \approx 2.1689$) and $5 \times 2^2 = 20$ at $k = 2$ ($20^{1/4} \approx 2.1147$), mirroring $C_5$'s decay from $\sqrt{5}$ to $20^{1/4}$.
- **Best Verified Asymptotic Bound ($\Lambda(G_{13}^*) \in [130/21, \; 13/2]$):**
  Pairwise-verified $\mathbb{F}_2$ `OrderedFit` certificates of rank $r = 2m + 1$ for $1 \le m \le 10$ prove:
  $$\frac{130}{21} \approx 6.190476 \le \Lambda(G_{13}^*) \le 6.5, \qquad 2.0 \le \lim_{n \to \infty} \Theta\bigl((\overline{G_{13}^*})^{\lor n}\bigr)^{1/n} \le 2.1 < 13^{1/3}.$$
  - `MODE 0` ($m = 10, r = 21$) $V(8)$: `[f0+e2, f1+e2+e3, f2+e4, f3+e0, f4+e2+e7+e8, f5+e0+e4+e5, f6+e0+e6, f7+e2+e6+e9, f8+e1+e10, f9+e1]`.

### 3. Twelve Proven Equivalences & Obstructions on 1-Letter $G_{13}^* \circ K_m$
1. **Exact Dual Hyperplane-Slicing Equivalence:** `OrderedFit` of rank $r$ on $G \circ K_m$ over $F$ is equivalent to maintaining dual subspaces $H_t(v) \subseteq F^r$ ($H_0(v) = \{0\}$, $\mathrm{slack}_t(v) = r - m + \mathrm{cnt}_t(v) - \dim H_t(v) \ge 0$) over $13m$ steps, where playing $u_t \notin H_t(v_t)$ saves a subset $S \subseteq N_{\mathrm{unf}}(v_t)$ iff $u_t \in (\bigcap_{w \in S} H_t(w)) \setminus H_t(v_t)$ (requiring $\ge 13m - 13c + \sum_{e \in E} k_e$ saves out of $26m + \sum_{e \in E} k_e$ threats).
2. **Tarski / Laurent / Circulation / Zariski Equivalences:** Tarski simultaneous peeling $\iff$ `OrderedFit`; DVR `LaurentFit` $\iff$ `OrderedFit`; histogram-sliced $M^{\otimes n}$ $\iff$ `OrderedFit`; $c = 0$ function-field fits over $F(t)^{2k}$ specialize to $F^{2k}$.
3. **Obstructions Ruling Out All Known 1-Letter $2m + O(1)$ Families:**
   - (i) $\chi_{\mathrm{f}}(G_{13}^*) = 3.25 > 3$ (blocks all homomorphisms to circular $\chi_c < 3$, odd cycles, Petersen, Chvátal, Schrijver, and Grötzsch $\mu(C_5)$).
   - (ii) Exhaustive `MonoCrossSplitCert + M2` census: `0 / 4,096` vertex splits.
   - (iii) Exhaustive proper-coloring census (`M1 + M2 + P3`): `0 / 586,106` proper $k$-colorings.
   - (iv) **No-$P_3$-Gadget Theorem (All Fields & All Constant $c$):** Any proper-coloring vertex seeing 3 pairwise-disjoint $m$-subspaces traps $\dim R_t[v] \ge m - 2c$ (explaining why Grötzsch's `(B, C)` $(1-t)^k$ waterfall works on $\mu(C_5)$ by wiping $Y_1, Y_3$ in 2-color alternating blocks before $X_2$, whereas no such ordering exists on $G_{13}^*$).
   - (v) **Multi-Root Polynomial-Module Obstruction Over Large Fields:** 1-channel polynomial modules $\{(A_v(t)f(t), B_v(t)f(t)) : \deg f < m\} \subset \mathbb{F}_{251}[t]_{<m+d_1} \oplus \mathbb{F}_{251}[t]_{<m+d_2}$ ($d_1+d_2 \le 3$) stall at the exact same 10-vertex core $H_{10}$ (`rem = 55..60 / 104` at $m = 8$) as over $\mathbb{F}_2[t]$.
   - (vi) **Transversal Obstruction on $(C_4, H_9)$:** $N(8) = \{0, 7, 9, 3\}$ is an exact transversal across the four $C_4$-neighbor pairs $\{0,4\}, \{1,7\}, \{2,9\}, \{3,12\}$, forcing `cross_sum >= 5 > 4` and capping `MODE 0` at $\max \dim V(8) = \lfloor (m-1)/3 \rfloor + 6 + c$ ($m \le 10$ for $c = 1$).
   - (vii) **Automorphism-Rotated Slack-Sharing & Time-Multiplexed Cascade Obstruction:** Using $(A_1 + A_2) \cap (U_1 \oplus \langle z_1 \rangle) = A_1 + (A_2 \cap \langle z_1 \rangle)$, exhaustively verified `0 / 52` hits for $q = 2, d = 1$ ($m_0 \in \{1,4,7,10\}$), `0` hits for $q = 3, d = 2$, and `0 / 26,572` hits across all $52$ automorphisms $\times$ $511$ vectors $z_1 \in U_2$ at $m_0 = 4, r = 17$ (`best_rem = 33 / 104`).
   - (viii) **Unfrozen $m = 11, r = 23$ & Zuiddam/Schrijver Audit:** 300k-step targeted unfrozen $\mathbb{F}_2$ SA from `(m=10, r=21) (+) (m=1, r=2)` (`rem = 8 / 143`) hits a hard wall at `rem = 6 / 143` (and $r^*(2) = 5 > 4$ over $\mathbb{F}_2, \mathbb{F}_{251}, \mathbb{R}$); conversely, $\alpha_{\mathrm{f}}$ is the unique maximum of Zuiddam's spectrum $\Delta(\text{Graphs})$ and $\vartheta^-((\overline{G_{13}^*})^{\lor n})^{1/n} = \vartheta(\overline{G_{13}^*}) \approx 2.50881$ for $n = 1, 2, 3$.

## Next Concrete Research Steps (Next Turn)
1. **Multi-Letter Non-Separable Haemers Rank on $(\overline{G_{13}^*})^{\lor n}$ via Modulo-8 Degree-Truncated Polynomials:**
   - Every 1-letter `OrderedFit` forces separable tensor-sliced matrices $\Pi_{\mathrm{totScore}}(M^{\otimes n})$. Using our new modulo-8 folding $P_x(Y) = (Y - ((x+2)\bmod 8))(Y - ((x+3)\bmod 8))$ (degree 2 per coordinate on $\mathrm{Circ}(13, \{\pm 2, \pm 3\})$), test **non-separable multivariate degree-truncated / weight-sliced Haemers matrices** directly on $(\overline{G_{13}^*})^{\lor n}$ for $n = 2, 3, 4$ (truncating $\mathrm{span}\{1, Y_i, Y_i^2\}^{\otimes n}$ from $3^n$ down toward $2^n$ across forward/backward orientation slices!) and compute the exact minimum unordered Haemers rank $\mathrm{rk}_F((\overline{G_{13}^*})^{\lor 2})$ ($169 \times 169$ matrix completion, no `score` ordering!).
2. **Pure Lean 4 Formalization & Ready PR:**
   - Once the multi-letter degree-truncated modulo-8 polynomial bound (or an exact multi-letter rank/capacity obstruction) settles $\Lambda(G_{13}^*)$, formalize the complete degree-$\le 4$ prime-circulant theorem in pure Lean 4 (`0 sorry`, `0 native_decide`), pass all verification gates, and submit a Ready PR.
