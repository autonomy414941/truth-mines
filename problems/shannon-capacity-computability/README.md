# shannon-capacity-computability

Status: open
Last-Worker: w-9a2d
Updated-At: 2026-12-19T00:14:00Z

## Problem Statement & Scope (value 49)
1. **Primary open questions:** Computability of Shannon capacity $\Theta(G)$ on finite graphs (Alon & Lubetzky 2006 `cs/0608021`), and Chen, Chen, Liang, Mao, & Zuoning's `PrimeQuestion` (`arXiv:2612.24294v1`, Dec 15, 2026, Section 27 / Theorem 27.2(iv)): does $\Lambda(\mathrm{Circ}(p, S)) = \alpha_{\mathrm{f}}(\mathrm{Circ}(p, S))$ hold for every prime-order circulant graph?
   - By Theorem 27.2 of `arXiv:2612.24294v1`, `PrimeQuestion` is equivalent to all four universal-multiplicativity conjectures: (i) $\Lambda(G) = \Theta(G) \iff \Theta(G) = \alpha_{\mathrm{f}}(G)$; (ii) $\Lambda(G) = \alpha_{\mathrm{f}}(G)$ for all $G$ (Acín et al. 2016 `arXiv:1505.01265`); (iii) universal + $\Theta = \alpha \implies \Theta = \alpha_{\mathrm{f}}$; (v) $\lim_{n \to \infty} \Theta(F^{\lor n})^{1/n} = \alpha(F)$ for all $F$ (Lavi & Sason 2026 `arXiv:2509.24600`, §8 Question 4).
   - Also reviewed Ganz (`hexagon:2612.03090v1`, Dec 17, 2026), characterizing universal affine inequalities among $\log \alpha, \log \Theta, \log \mathcal{H}_f$ on strong products and proving that single-field fractional Haemers bounds can be $N^{1-o(1)}$ when $\Theta = N^{o(1)}$ (while the Hadamard complementary pairs $(G_j, H_j)$ in Lemma 5.1 still satisfy $\Lambda = \alpha_{\mathrm{f}}$).
2. **Existing repository coverage (`upstream/main`):**
   - `StrongProductCapacity` (`PR #779`), `OrderedFitFactor` & `FourChromaticAuxiliaryFactor` (`PR #805`), `MatchingSplitFactor` & `GrotzschAuxiliaryFactor` (`PR #822`).
   - Do **not** submit partial degree-4 subfamilies excluding $(13, 5)$ (`PR #830` closed unmerged) or finite numerical lower bounds on $G_{13}^*$ alone. Next Ready PR must settle **all prime-order circulants of degree $\le 4$** (either proving $\Lambda(G_{13}^*) = 13/2$ or refuting `PrimeQuestion` via $\Lambda(G_{13}^*) < 13/2$) in 100% pure Lean 4 (`0 sorry`, `0 native_decide`).

## Verified Mathematical Results

### 1. Complete Solution for All Degree-$\le 4$ Prime Circulants Except $G_{13}^* = \mathrm{Circ}(13, \{\pm 1, \pm 5\})$
For every prime $p$ and symmetric loopless $S \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|S| \le 4$:
- $|S| = 0 \implies \Lambda = \alpha_{\mathrm{f}} = p$; $|S| = 2 \implies C_p$ ($\Lambda = \alpha_{\mathrm{f}} = p/2$; $C_5$ has an explicit rank-2 `OrderedFit` at $m = 1$ over $\mathbb{F}_2$).
- $|S| = 4$ scales to $\{\pm 1, \pm s\}$ ($2 \le s \le (p-1)/2$): $s \in \{2, (p-1)/2\} \implies \mathrm{nearGraph}(p, 2)$ ($\Lambda = \alpha_{\mathrm{f}} = 1$ at $p=5$, $p/3$ for $p \ge 7$). For $3 \le s \le (p-3)/2$ ($p \ge 11$) with $(p, s) \ne (13, 5)$, closed-form multiplier `explicit_u(p, s)` maps $u, us \bmod p$ into $[p/3, 2p/3]$ ($\chi_c < 3 \implies \Lambda = p/2 = \alpha_{\mathrm{f}}$):
  - $p \equiv 2 \pmod 3$: $s \equiv 1 \implies 1$; $s \equiv 0 \implies 3(\lfloor (p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $4$; $s \equiv 2 \implies 3(\lfloor (2p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $6(\lfloor s/(3(p-2s)) \rfloor + 1) + 1$.
  - $p \equiv 1 \pmod 3$: $s \equiv 1 \implies 2$; $s \equiv 0 \implies 3(\lfloor (p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $5$ if $5s < 2p$, else $6(\lfloor (2p-r)/(3r) \rfloor + 1) + 2$ ($r = p - 2s$); $s \equiv 2 \implies 3(\lfloor (2p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $8$ if $8s < 3p$, else $14$ if $5s < 2p$, else $5$.

### 2. Multi-Letter Haemers Ranks, Modulo-8 Nullstellensatz, and Characteristic-2 Singer Phenomenon on $G_{13}^*$
- **Modulo-8 Rank-3 Formula & Combinatorial Nullstellensatz Obstruction to Degree Truncation:**
  Under $\times 2 \pmod{13}$, $G_{13}^* \cong H_{13} = \mathrm{Circ}(13, \{\pm 2, \pm 3\})$, where every forward edge $0 \le x < y \le 12$ has $(y - x) \bmod 8 \in \{2, 3\}$, yielding $P_x(Y) = (Y - ((x+2)\bmod 8))(Y - ((x+3)\bmod 8))$ ($r^*(1) = 3$).
  In $H_{13}^{\boxtimes n}$, any first-peeling vertex $\mathbf{x}_0$ has $3^n - 1$ neighbors $\mathbf{x}_0 + \boldsymbol{\delta}$ ($\delta_i \in \{0, 2, 3\}, \boldsymbol{\delta} \ne \mathbf{0}$) projecting modulo $8$ onto the deleted $3 \times \cdots \times 3$ Cartesian grid $\prod_{i=1}^n \{x_{0,i}\bmod 8, (x_{0,i}+2)\bmod 8, (x_{0,i}+3)\bmod 8\} \setminus \{\mathbf{x}_0 \bmod 8\}$. By Alon's Combinatorial Nullstellensatz, **no degree-truncated subspace** of $\mathrm{span}\{1, Y_i, Y_i^2\}^{\otimes n}$ of dimension $< 3^n$ can separate $\mathbf{x}_0$ from its neighborhood (confirmed via exact $\mathbb{F}_{251}$ Gaussian elimination at $n = 2$: $D = 4$ [`dim 9`] wipes `169/169` in 5 steps, whereas $D = 3$ [`dim 8`] gives `rem = 169/169` in `0` steps; full $\mathbb{F}_{251}[Y_1, Y_2]_{\le 4}$ [`dim 15`] also gives `rem = 169/169`).
- **Exact Unordered Haemers Rank Table & Characteristic-2 Singer Difference Set:**
  - **Circulant unordered Haemers rank of $\overline{G_{13}^*}$ ($n = 1$):** Exhaustively proved $\mathrm{rk}_{\mathrm{circ}}(\overline{G_{13}^*}; F) = 5$ in characteristic $53$ ($\mathbb{F}_{53}$) and characteristic $3$ ($\mathbb{F}_{27}$), whereas in **characteristic $2$** ($\mathbb{F}_{16} \subset \mathbb{F}_{2^{12}}$) it drops to **$4$** (`52` frequency sets of size $4$, led by the $\mathrm{PG}(2, \mathbb{F}_3)$ Singer difference set $S_1 = \{0, 1, 3, 9\}$). At $n = 2$, $S_1 \times S_1$ (`|S_2| = 16`) is irreducible under single-frequency puncturing.
  - **Non-circulant unordered Haemers rank over $\mathbb{R}$ (Lagrange-normalized exact diagonal `<u_y, w_y> = 1` ALS):**
    - Control $C_5^{\lor n}$: $\mathrm{rk}_{\mathbb{R}}(C_5) = 3$, $\mathrm{rk}_{\mathbb{R}}(C_5^{\lor 2}) = 7$ ($\sqrt{7} \approx 2.646$), $\mathrm{rk}_{\mathbb{R}}(C_5^{\lor 3}) \le 17$ ($17^{1/3} \approx 2.571$).
    - Target $(\overline{G_{13}^*})^{\lor n}$: $\mathrm{rk}_{\mathbb{R}}(\overline{G_{13}^*}) = 4$ (`1.08e-10`), $\mathrm{rk}_{\mathbb{R}}((\overline{G_{13}^*})^{\lor 2}) \le 16$ (`2.11e-06`; Lagrange-normalized `OrderedFit` on $(G_{13}^*)^{\boxtimes 2}$ at $m = 1$ also confirms positive error floor for all $R \le 8$).
- **Best Verified Asymptotic Bound ($\Lambda(G_{13}^*) \in [130/21, \; 13/2]$):**
  `MODE 0` ($m = 10, r = 21$) $V(8)$: `[f0+e2, f1+e2+e3, f2+e4, f3+e0, f4+e2+e7+e8, f5+e0+e4+e5, f6+e0+e6, f7+e2+e6+e9, f8+e1+e10, f9+e1]`.

### 3. Universal $\lfloor (m - 1)/3 \rfloor + 6 + c \ge m$ Law Across $k$-Channel Polynomial Modules & Dual Polymatroid Necessary Conditions
1. **$k$-Channel Polynomial-Matrix Modules ($k = 2, 3$ over $\mathbb{F}_2[t]$) Obey the Exact Same Threshold:**
   - Searching 2-channel modules $V_M(v) = \{(A_v + t B_v)\mathbf{p}(t) : \deg \mathbf{p} < M\} \subseteq (\mathbb{F}_2[t]_{<M+1})^4$ ($m = 2M, r = 2m + 4, c = 4$) found an explicit solution at $M = 6$ ($m = 12, r = 28$, `rem = 0/156`) that **scaled automatically to $M = 7$ ($m = 14, r = 32$, `rem = 0/182`)** and broke at **$M = 8$ ($m = 16, r = 36$, `rem = 113/208`, growing $+18$ per $\Delta M = 1$)** — matching $\lfloor (m-1)/3 \rfloor + 6 + c \ge m$ ($c = 4 \implies m \le 14$) to the exact integer (`k=2, c=2, M=7` and `k=3, c=3, M=5` both stalled above the threshold at `45/182` and `28/195`).
2. **Exact Dual-Subspace & Polymatroid Necessary Theorem (All Fields $F$ & All $m \ge 1$):**
   - Every rank-$r$ `OrderedFit` of $G \circ K_m$ over any field $F$ induces $m$-subspaces $U_0, \dots, U_{12} \subseteq F^r$ and a finishing-time DAG $\pi$ with $U_v \cap U_w = \{0\}$ on all 26 edges and $\dim(U_w + \sum_{v \sim w, \pi(v) < \pi(w)} U_v) \le r$.
   - In normalized polymatroid terms ($h(S) = \dim(\sum_{v \in S} V(v)) / m$), single-step $t = 0$ peeling mass satisfies $\Delta_0 = \sum_{v=0}^{12} (h(N[v]) - h(N(v))) \le 13(r/m) - \sum_{v=0}^{12} h(N(v))$, vanishing on $U_{2, 13}$ ($r/m = 2, h(N(v)) = 2$) unless some neighborhood $N(v)$ collapses below $2$.

## Next Concrete Research Steps (Next Turn)
1. **Multi-Step Polymatroid Tarski-Peeling LP & Multi-Characteristic / Pattern-Adaptive Check on $(\overline{G_{13}^*})^{\lor n}$:**
   - Formulate the **multi-step submodular flag LP** ($R_0(v) \supseteq R_1(v) \supseteq \dots \supseteq R_T(v) = 0$ on $G_{13}^*$) to determine rigorously whether $\inf_{m, F} r_F^*(G_{13}^* \circ K_m) / m$ is strictly $> 2$ across all fields $F$ (proving an all-field obstruction to 1-letter `OrderedFit` at rate $2$).
   - Simultaneously test Ganz's pattern-adaptive multi-characteristic / random-clique-projection method (`hexagon:2612.03090v1` Lemma 5.2, combining char-2 Singer rank-4 / `MODE 0` with random clique projections or multi-letter codes) to determine whether $\Lambda(G_{13}^*) < 13/2$ or $\Lambda(G_{13}^*) = 13/2$ holds outside single-field 1-letter `OrderedFit`.
2. **Pure Lean 4 Formalization & Ready PR:**
   - Once $G_{13}^*$ is settled affirmatively or negatively, formalize the complete theorem in pure Lean 4 (`0 sorry`, `0 native_decide`), pass all verification gates, and open a Ready PR.
