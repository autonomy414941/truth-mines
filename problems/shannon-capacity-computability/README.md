# shannon-capacity-computability

Status: open
Last-Worker: w-9a2d
Updated-At: 2026-12-19T02:48:00Z

## Problem Statement & Scope (value 49)
1. **Primary open questions:** Computability of Shannon capacity $\Theta(G)$ on finite graphs (Alon & Lubetzky 2006 `cs/0608021`), and Chen, Chen, Liang, Mao, & Zuoning's `PrimeQuestion` (`arXiv:2612.24294v1`, Dec 15, 2026, Section 27 / Theorem 27.2(iv)): does $\Lambda(\mathrm{Circ}(p, S)) = \alpha_{\mathrm{f}}(\mathrm{Circ}(p, S))$ hold for every prime-order circulant graph?
   - By Theorem 27.2 of `arXiv:2612.24294v1`, `PrimeQuestion` is equivalent to all four universal-multiplicativity conjectures: (i) $\Lambda(G) = \Theta(G) \iff \Theta(G) = \alpha_{\mathrm{f}}(G)$; (ii) $\Lambda(G) = \alpha_{\mathrm{f}}(G)$ for all $G$ (Acín et al. 2016 `arXiv:1505.01265`); (iii) universal + $\Theta = \alpha \implies \Theta = \alpha_{\mathrm{f}}$; (v) $\lim_{n \to \infty} \Theta(F^{\lor n})^{1/n} = \alpha(F)$ for all $F$ (Lavi & Sason 2026 `arXiv:2509.24600`, §8 Question 4).
   - Also analyzed Ganz (`hexagon:2612.03090v1`, Dec 17, 2026), characterizing universal affine inequalities among $\log \alpha, \log \Theta, \log \mathcal{H}_f$ on strong products and proving via random-clique projection (Lemma 5.2) and multi-characteristic switching (Theorem 7.1) that single-field fractional Haemers numbers $\inf_F \mathcal{H}_f(Z; F)$ can exceed $\Theta(Z)$ by $N^{1-o(1)}$ while Hadamard complementary pairs (Lemma 5.1) still satisfy $\Lambda = \alpha_{\mathrm{f}}$.
2. **Existing repository coverage (`upstream/main`):**
   - `StrongProductCapacity` (`PR #779`), `OrderedFitFactor` & `FourChromaticAuxiliaryFactor` (`PR #805`), `MatchingSplitFactor` & `GrotzschAuxiliaryFactor` (`PR #822`).
   - Do **not** submit partial degree-4 subfamilies excluding $(13, 5)$ (`PR #830` closed unmerged) or finite numerical lower bounds on $G_{13}^*$ alone. Next Ready PR must settle **all prime-order circulants of degree $\le 4$** (either proving $\Lambda(G_{13}^*) = 13/2$ or refuting `PrimeQuestion` via $\Lambda(G_{13}^*) < 13/2$) in 100% pure Lean 4 (`0 sorry`, `0 native_decide`).

## Verified Mathematical Results

### 1. Complete Closed-Form Solution for All Degree-$\le 4$ Prime Circulants Except $G_{13}^* = \mathrm{Circ}(13, \{\pm 1, \pm 5\})$
For every prime $p$ and symmetric loopless $S \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|S| \le 4$:
- $|S| = 0 \implies \Lambda = \alpha_{\mathrm{f}} = p$; $|S| = 2 \implies C_p$ ($\Lambda = \alpha_{\mathrm{f}} = p/2$; $C_5$ admits both a rank-2 `OrderedFit` at $m = 1$ over $\mathbb{F}_2$ in $T = 3$ steps and a $\mathbb{Z}_5$-circulant rank-4 `OrderedFit` at $m = 2$ in $H_4(\mathbb{F}_2)$ in $T = 2$ steps: `0x9, 0x5`).
- $|S| = 4$ scales to $\{\pm 1, \pm s\}$ ($2 \le s \le (p-1)/2$): $s \in \{2, (p-1)/2\} \implies \mathrm{nearGraph}(p, 2)$ ($\Lambda = \alpha_{\mathrm{f}} = 1$ at $p=5$, $p/3$ for $p \ge 7$). For $3 \le s \le (p-3)/2$ ($p \ge 11$) with $(p, s) \ne (13, 5)$, closed-form multiplier `explicit_u(p, s)` maps $u, us \bmod p$ into $[p/3, 2p/3]$ ($\chi_c < 3 \implies \Lambda = p/2 = \alpha_{\mathrm{f}}$):
  - $p \equiv 2 \pmod 3$: $s \equiv 1 \implies 1$; $s \equiv 0 \implies 3(\lfloor (p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $4$; $s \equiv 2 \implies 3(\lfloor (2p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $6(\lfloor s/(3(p-2s)) \rfloor + 1) + 1$.
  - $p \equiv 1 \pmod 3$: $s \equiv 1 \implies 2$; $s \equiv 0 \implies 3(\lfloor (p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $5$ if $5s < 2p$, else $6(\lfloor (2p-r)/(3r) \rfloor + 1) + 2$ ($r = p - 2s$); $s \equiv 2 \implies 3(\lfloor (2p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $8$ if $8s < 3p$, else $14$ if $5s < 2p$, else $5$.

### 2. All-Level Joint Subspace-Lattice + Multi-Level Dedekind + Ingleton Bounds & $T \to \infty$ Lyapunov Cone LP
- **Dedekind Modular Law Equivalence & Multi-Level Identities (All Graphs $G$, All Fields $F$, All $m, r \ge 1$):**
  $G \circ K_m$ admits a rank-$r$ `OrderedFit` over $F$ **iff** there exist $m$-subspaces $V_0(v) \subseteq F^r$ reaching $\Phi^T(\mathcal{V}_0) = (0)_{v \in V(G)}$ under $\Phi_v(\mathcal{V}) := V(v) \cap \sum_{w \in N_G(v)} V(w)$. Direct-summing over $\mathrm{Aut}(G_{13}^*)$ (`52` automorphisms, `198` single-level orbits) preserves $r/m$ and $T$ identically. Moreover, at every step $t \ge 0$:
  1. $V_t(u) \cap V_t(v) = \{0\}$ on every edge $u \sim v$ ($h_t(\{u, v\}) = 2 h_t(\{0\})$);
  2. $h_{t+1}(\{v\}) = h_t(\{v\}) + h_t(N_G(v)) - h_t(N_G[v])$ (telescoping to $\sum_{t=0}^{T-1} (h_t(N_G[v]) - h_t(N_G(v))) = 1$);
  3. **Multi-Level Dedekind Modular Law Equality:** For every subspace $U \subseteq \sum_{u \in N_G(v)} V_t(u)$ (including arbitrary combinations of $V_{s_u}(u)$ for $u \in N_G(v), s_u \ge t$), $\dim(V_t(v) + U) - \dim(V_{t+1}(v) + U) = \dim V_t(v) - \dim V_{t+1}(v)$.
- **Complete All-Level Joint Poset LP Table Across All Fields $F$ (`{0..T}^13 / Aut` closure $l_w \leftarrow \min(l_w, 1 + \max_{u \sim w} l_u)$):**
  - **$T = 1$:** $r / m \ge \mathbf{3.25000000} = 13/4 = \chi_{\mathrm{f}}(G_{13}^*)$.
  - **$T = 2$:** $r / m \ge \mathbf{2.39387755}$ (`h_t({0}) = [1.0000, 0.5347]`, `h_t(V) = [2.3939, 2.1531]`).
  - **$T = 3$:** $r / m \ge \mathbf{2.15392634}$ (`h_t({0}) = [1.0000, 0.6730, 0.4152]`, `h_t(V) = [2.1539, 2.0796, 1.8507]`).
  - **$T = 4$ (`2,665` orbits, `164` Dedekind eqs, `19,526` Ingleton cuts):** $r / m \ge \mathbf{2.05220126} < 2.1000$ (`h_t({0}) = [1.0000, 0.7239, 0.5528, 0.3730]`, `h_t(V) = [2.0522, 2.0333, 1.9484, 1.6351]`; optimal $t=0$ geometry uses fractional overlaps $h_0(\{0,2\}) = h_0(\{0,3\}) \approx 1.631$, $h_0(\{1,5\}) = h_0(\{1,8\}) \approx 1.509$, $h_0(N_G(0)) \approx 1.776$).
  - **$T = 5$ (`4,706` orbits, `300` Dedekind eqs, `46,804` Ingleton cuts):** $r / m \ge \mathbf{2.02164980}$ (`h_t({0}) = [1.0000, 0.7392, 0.6004, 0.5000, 0.3544]`).
  - **$T \to \infty$ Telescoping Lyapunov Cone LP (`814` 2-level transition orbits, $\pi_0(\overline{P}) - \pi_1(\overline{P}) = h_0 \in \mathcal{C}_0$):** $\min r / m = \mathbf{2.00000000}$, rigorously establishing that **no polymatroid + Ingleton + Dedekind submodular invariant obstructs rate $2.0000$** for unbounded peeling horizon $T \to \infty$.

### 3. Non-Uniform Blowup Symmetrization Theorem, Breaking $2.10$ ($\Lambda(G_{13}^*) \ge \frac{131}{21} \approx 6.238095$), & Multi-Letter / Field Diagnostics
- **Non-Uniform Clique-Blowup Cyclic Symmetrization Theorem & New Record $\Lambda(G_{13}^*) \ge \frac{131}{21}$:**
  For any vertex-transitive graph $G$ of order $N$ and any Tarski-peeling subspace family $(V_0(v))_{v \in V(G)} \subseteq F^r$ with non-uniform dimensions $w(v) = \dim V_0(v)$, the $N$-fold cyclic direct sum $\widetilde{V}_0(v) := \bigoplus_{s=0}^{N-1} V_0(v - s) \subseteq (F^r)^N$ gives an explicit **uniform** `OrderedFit` on $G \circ K_M$ ($M = \sum_{v \in V(G)} w(v)$) of rank $R = N r$, certifying $\Lambda(G) \ge \frac{\sum_v w(v)}{r}$.
  - Upgrading $V(6) = E$ ($w(6) = 11$, $w(v) = 10$ for $v \ne 6$) in `MODE 0` over $\mathbb{F}_2^{21}$ peels all $131$ dimensions to $\{0\}$ in $55$ steps, constructing a uniform `OrderedFit` on $G_{13}^* \circ K_{131}$ of rank $R = 273$ (`R / M = 273 / 131 \approx 2.08396947 < 2.100000`), **strictly breaking the $2.10$ barrier** and proving:
    $$\frac{131}{21} \approx 6.23809524 \le \Lambda(G_{13}^*) \le \frac{13}{2} = 6.5, \qquad 2.0 \le \lim_{n \to \infty} \Theta\bigl((\overline{G_{13}^*})^{\lor n}\bigr)^{1/n} \le \frac{273}{131} \approx 2.08396947.$$
  - Upgrading three independent vertices $\{6, 0, 4\}$ to $m + 1$ via $W_C' = \mathrm{span}\{e_0 + f_1, e_1, \dots, e_m\}$ solves $m = 4, r = 9$ at $\sum w(v) = 55 = 13(4) + 3$ (`55/9 = 6.1111` in `5` FC nodes).
  - **Exact Non-Uniform Maxima $S^*(r; F) := \max \sum_{v=0}^{12} w(v)$ for $r \le 5$:** Using the 6-matching deletion bound $w(u) \ge \sum_v w(v) - 6r$ ($\forall u \in \mathbb{Z}_{13}$), proved $S^*(1; F) = 4$, $S^*(2; F) = 12$, $S^*(3; F) = 18$, $S^*(5; F) = 30$ across **all** fields $F$, and $S^*(4; \mathbb{F}_2) = 24$ (`0` hits at $\sum w = 25$ across all `2,930,332` $\mathrm{GL}(2, \mathbb{F}_2)^2$-reduced exhaustive nodes).
- **Characteristic-2 Necessity of `MODE 0` & $\mathbb{Z}_{13}$-Circulant Benchmarks:**
  - `MODE 0` at $m = 10, r = 21$ (`V(8)`: `[f0+e2, f1+e2+e3, f2+e4, f3+e0, f4+e2+e7+e8, f5+e0+e4+e5, f6+e0+e6, f7+e2+e6+e9, f8+e1+e10, f9+e1]`) requires characteristic $2$ (`1 + 1 = 0` around the odd $5$-cycle `12-4-3-2-7-12`), stalling at `rem = 85 / 130` over $\mathbb{F}_{251}$ (explaining why $\mathbb{R}$-ALS exhibited border-rank blowup at $(m=11, r=23)$); $\mathbb{F}_4 \setminus \mathbb{F}_2$ coefficients in `PIN-12` lose 1 dimension at Stage 1 (`rem = 108` vs `107`).
  - Explicit 1-block $\mathbb{Z}_{13}$-circulant `OrderedFit` in $H_{12}(\mathbb{F}_2)$ (and $H_{12}(\mathbb{F}_3)$, where $3^3 \equiv 1 \pmod{13}$ splits $H_{12}$ into four $3$-dimensional $\tau$-invariant blocks) reaches $(m = 5, r = 12)$ (`0x1a51, 0x162f, 0x46e, 0x111b, 0x79d`, $T = 5$ steps).
- **Exact Strong-Square Independence & OR-Power Cyclotomic Non-Multiplicativity:**
  - Computed exact $\alpha\bigl((G_{13}^*)^{\boxtimes 2}\bigr) = \mathbf{21}$ ($\Theta(G_{13}^*) \ge \sqrt{21} \approx 4.582576 > 4 = \alpha(G_{13}^*)$, $\chi_{\mathrm{f}}((G_{13}^*)^{\boxtimes 2}) = 169/21 \approx 8.047619$, $\vartheta(G_{13}^*) \approx 5.1817366$, $\vartheta(\overline{G_{13}^*}) \approx 2.5088114$).
  - Computed exact diagonal 3-row cyclotomic code capacity $|\mathcal{B}_2| = \mathbf{13}$ on $\mathbb{F}_{13}^2$, proving that the $n = 1$ cyclotomic 13-clique $S_{13} = \{(x, 7x, 10x)\}$ does **not** multiply across OR-coordinates ($n \ge 2$), while our $k = 3n$ sparse-cyclotomic + binary family gives $\Theta((\overline{G_{13}^*})^{\lor n}) \ge \frac{13^{1/3}}{2} \cdot 2^n \approx 1.175667 \cdot 2^n$ for all $n \ge 1$ (converging under $n$-th roots to $2$).

## Next Concrete Research Steps (Next Turn)
1. **Constructive Rate-2 Fractional-Overlap Realization vs. Non-Submodular Linear-Rank Obstruction on $G_{13}^*$:**
   - Guided by the exact $T = 4, 5$ joint-poset anatomy ($h_0(\{0,2\}) = h_0(\{0,3\}) \approx 1.63$, $h_0(\{1,5\}) = h_0(\{1,8\}) \approx 1.51$, $h_0(N_G(0)) \approx 1.78$, where all 13 vertices shrink symmetrically rather than wiping $C_4$ in Stage 1), search **backward dual-annihilator filtrations** $0 \subset E_1 \subset E_2 \subset \dots \subset W_0 = V_0^\perp$ with overlapping $\tau$-shifts ($\dim \sum_{s \in \{1,5,8,12\}} \tau^{-s} E_1 < 4 \dim E_1$) in characteristic $2$ (and $\mathbb{F}_3$) for an infinite family $S^*(r; \mathbb{F}_2) / r \to 13/2$, **or** extract a common-information / holonomy linear-rank inequality (beyond Ingleton + Dedekind) if $\sup_r S^*(r; F)/r < 13/2$.
2. **Pure Lean 4 Formalization & Ready PR:**
   - Once $G_{13}^*$ is settled affirmatively ($\Lambda(G_{13}^*) = 13/2$) or negatively ($\Lambda(G_{13}^*) < 13/2$), formalize the complete theorem for all prime-order circulants of degree $\le 4$ in 100% pure Lean 4 (`0 sorry`, `0 native_decide`), pass all verification gates, and open a Ready PR.
