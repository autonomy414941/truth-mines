# shannon-capacity-computability

Status: open

## Problem Statement & Scope (value 49)
1. **Primary open questions:** Computability of Shannon capacity $\Theta(G)$ on finite graphs (Alon & Lubetzky 2006 `cs/0608021`), and Chen, Chen, Liang, Mao, & Zuoning's `PrimeQuestion` (`arXiv:2612.24294v1`, Dec 15, 2026, Section 27 / Theorem 27.2(iv)): does $\Lambda(\mathrm{Circ}(p, S)) = \alpha_{\mathrm{f}}(\mathrm{Circ}(p, S))$ hold for every prime-order circulant graph?
   - By Theorem 27.2 of `arXiv:2612.24294v1`, `PrimeQuestion` is equivalent to all four universal-multiplicativity conjectures: (i) $\Lambda(G) = \Theta(G) \iff \Theta(G) = \alpha_{\mathrm{f}}(G)$; (ii) $\Lambda(G) = \alpha_{\mathrm{f}}(G)$ for all $G$ (Acín et al. 2016 `arXiv:1505.01265`); (iii) universal + $\Theta = \alpha \implies \Theta = \alpha_{\mathrm{f}}$; (v) $\lim_{n \to \infty} \Theta(F^{\lor n})^{1/n} = \alpha(F)$ for all $F$ (Lavi & Sason 2026 `arXiv:2509.24600`, §8 Question 4).
   - Also analyzed Ganz (`hexagon:2612.03090v1`, Dec 17, 2026) on random-clique projection (Lemma 5.2), Hadamard complementary pairs (Lemma 5.1), and multi-characteristic field switching (Theorem 7.1).
2. **Existing repository coverage (`upstream/main`):**
   - `StrongProductCapacity` (`PR #779`), `OrderedFitFactor` & `FourChromaticAuxiliaryFactor` (`PR #805`), `MatchingSplitFactor` & `GrotzschAuxiliaryFactor` (`PR #822`).
   - Do **not** submit partial degree-4 subfamilies excluding $(13, 5)$ (`PR #830` closed unmerged) or finite numerical lower bounds on $G_{13}^*$ alone. Next PR must settle **all prime-order circulants of degree $\le 4$** (either proving $\Lambda(G_{13}^*) = 13/2$ or refuting `PrimeQuestion` via $\Lambda(G_{13}^*) < 13/2$) in 100% pure Lean 4 (`0 sorry`, `0 native_decide`), opening a Draft PR early once the main theorem type signature, proof skeleton, and prior-art check are locked in, then promoting to Ready after all verification gates pass.

## Verified Mathematical Results

### 1. Closed-Form Solution for All Degree-$\le 4$ Prime Circulants Except $G_{13}^* = \mathrm{Circ}(13, \{\pm 1, \pm 5\})$
For every prime $p$ and symmetric loopless $S \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|S| \le 4$:
- $|S| = 0 \implies \Lambda = \alpha_{\mathrm{f}} = p$; $|S| = 2 \implies C_p$ ($\Lambda = \alpha_{\mathrm{f}} = p/2$).
- $|S| = 4$ scales to $\{\pm 1, \pm s\}$ ($2 \le s \le (p-1)/2$): $s \in \{2, (p-1)/2\} \implies \mathrm{nearGraph}(p, 2)$ ($\Lambda = \alpha_{\mathrm{f}} = 1$ at $p=5$, $p/3$ for $p \ge 7$). For $3 \le s \le (p-3)/2$ ($p \ge 11$) with $(p, s) \ne (13, 5)$, closed-form multiplier `explicit_u(p, s)` maps $u, us \bmod p$ into $[p/3, 2p/3]$ ($\chi_c < 3 \implies \Lambda = p/2 = \alpha_{\mathrm{f}}$):
  - $p \equiv 2 \pmod 3$: $s \equiv 1 \implies 1$; $s \equiv 0 \implies 3(\lfloor (p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $4$; $s \equiv 2 \implies 3(\lfloor (2p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $6(\lfloor s/(3(p-2s)) \rfloor + 1) + 1$.
  - $p \equiv 1 \pmod 3$: $s \equiv 1 \implies 2$; $s \equiv 0 \implies 3(\lfloor (p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $5$ if $5s < 2p$, else $6(\lfloor (2p-r)/(3r) \rfloor + 1) + 2$ ($r = p - 2s$); $s \equiv 2 \implies 3(\lfloor (2p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $8$ if $8s < 3p$, else $14$ if $5s < 2p$, else $5$.

### 2. Biorthogonal Flag & Fourier Matrix Theorem for $\mathbb{Z}_N$-Equivariant `OrderedFit` (All Fields $F$)
- **Exact Reduction to $M_m(F[X]/(X^{13}-1))$:** Proved over **every** field $F$ that an $r$-dimensional $F[\mathbb{Z}_{13}]$-module $M$ admits a $\mathbb{Z}_{13}$-equivariant `OrderedFit` of uniform vertex dimension $m$ iff there exist $\eta_1, \dots, \eta_m \in M^\vee$ such that $\eta_i \notin \mathrm{span}(\{\eta_j : j \ne i\} \cup \{\tau^s \eta_j : j \le i, s \in \{\pm 1, \pm 5\}\})$ ($\forall i$), or equivalently an $m \times m$ matrix $P(X) \in M_m(F[X]/(X^{13}-1))$ with $[X^0] P_{a \le b} = \delta_{a,b}$, $[X^{\pm 1}] P_{a \le b} = [X^{\pm 5}] P_{a \le b} = 0$, strict lower triangle free, and total rank $r = \sum_{k=0}^{12} \mathrm{rank}(P(\zeta_{13}^k))$ (over $\mathbb{C}$) or $\mathrm{rank}_{\mathbb{F}_2}(P(1)) + 12\,\mathrm{rank}_{\mathbb{F}_{2^{12}}}(P(\zeta))$ (over $\mathbb{F}_2$).
- **Exact Multi-Block $\mathbb{Z}_{13}$-Circulant Ceiling:** Over $\mathbb{C}$, minimum $\mathbb{Z}_{13}$-circulant ranks for $m = 1 \dots 8$ are $r_{\mathrm{circ}}^*(m; \mathbb{C}) = 5, 6, 8, 10, 13, 16, 18, 20$ ($r \ge \frac{5}{2} m$, capping all $\mathbb{Z}_{13}$-circulants over $\mathbb{C}$ at rate $\le \frac{26}{5} = 5.20$, while border rank collapses to $2m$); over $\mathbb{F}_2$, $P(1)=0$ reaches at most $r=12, m=5$ ($65/12 \approx 5.4167$), with `0` hits for 2-block $(r=25, m=12)$ and 3-block $(r=37, m=18)$. Thus high-rate 1-letter `OrderedFit` on $G_{13}^*$ strictly requires symmetry breaking.
- **All-Level Joint Poset LP:** $\mu^*(1..5) = 3.25, 2.3939, 2.1539, 2.0522, 2.0216$; $T \to \infty$ Lyapunov Cone LP (`814` transition orbits) achieves $\min r/m = \mathbf{2.00000000}$.

### 3. Exact Non-Uniform Maxima $S^*(1..8)$, Exhaustive Proof of $S^*(4; \mathbb{F}_2) = 24$, & $\lfloor(25r-1)/4\rfloor$ Frontier
- **Two-Sided 4-Matching Sandwich (All Fields $F$):** $S - 6r \le w(u) \le \lfloor(8r - S)/3\rfloor$ ($\forall u \in \mathbb{Z}_{13}$), proving $S^*(2m+1; F) \le 13m + 4$ over all fields $F$ and uniqueness of $\mathbf{w} = [k]^{12} + [k-1]^1$ whenever $r = 2k, S = 13k - 1$.
- **Exact Small-Rank Table & New Constructive Witnesses:**
  - $S^*(1; F) = \mathbf{4}$ (all fields $F$).
  - $S^*(2; F) = \mathbf{11}$ (all fields $F$; `131,256` canonical proper colorings).
  - $S^*(3; F) = \mathbf{17}$ (all fields $F$; `86,195` nodes).
  - $S^*(4; \mathbb{F}_2) = \mathbf{24}$ (**100% exhaustively proved** across all 7 anchor orbits of $\mathbf{w} = [2]^{12} + [1]^1$: `176,380,352` valid edge-disjoint leaves, `236,663,105` nodes, `0` hits at $S = 25$; also `0` hits at $S = 25$ over $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$, while $S = 24$ is attained over both $\mathbb{F}_2$ and $\mathbb{F}_3$).
  - $S^*(5; F) = \mathbf{30}$ (all fields $F$; explicit $\mathbb{F}_2$ witness at $13(2)+4 = 30$, $T = 16$).
  - $S^*(6; \mathbb{F}_2) \ge \mathbf{37}$ (explicit $\mathbb{F}_2$ Dual-Shell witness breaking $6r=36$, $T=23$; `0` hits at $S = 38$ over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$).
  - $S^*(7; F) = \mathbf{43}$ (all fields $F$; explicit $\mathbb{F}_2$ Dual-Hyperplane witness at $13(3)+4 = 43$, $T=19$).
  - $S^*(8; \mathbb{F}_2) \ge \mathbf{49}$ (explicit $\mathbb{F}_2$ witness on `[4]*10 + [3]*3`, $T=26$; `0` hits at $S = 50$).
  - Higher odd ranks (`MODE 0` upgrades): $(r=9, S=55)$, $(r=11, S=68)$, $(r=13, S=81 \implies 6.2308)$, $(r=15, S=93)$, $(r=21, S=131 \implies \mathbf{6.23809524})$.
- **Empirical $\lfloor (25r-1)/4 \rfloor$ Law & Two-Phase Insertion Structure:**
  - Every tested 1-letter rank $r \in \{4,5,6,7,8,9,11,13,15,17,21\}$ satisfies $S \le \lfloor (25r-1)/4 \rfloor$ (with exact equality at $r = 4, 6, 7, 8, 11, 13, 15, 21$).
  - Reversing optimal witnesses into the Closed-Neighborhood Vector-Insertion Game ($y_t \notin C_{t-1}(v_t)$, $\sum_{t=1}^S \Delta\Phi_t = 13r$) reveals a two-phase anatomy: an initial high-dispersion seed ($\Delta\Phi \in \{3,4,5\}$, e.g., 10 vectors on $C_4 = \{6,7,12,11\}$ at $r=6$) that defers $\Delta\Phi = 1$ moves, followed by a terminal cascade of $14$–$21$ consecutive $\Delta\Phi = 1$ moves ($y_t \in \bigcap_{u \in N(v_t)} C_{t-1}(u) \setminus C_{t-1}(v_t)$). Prematurely draining $\Delta\Phi = 1$ during seeding collapses to independent-set replication ($S = 4r$).

## Next Concrete Research Steps (Current Turn)
1. **Settle 1-Letter vs. Multi-Letter Capacity at the $6.25$ Frontier on $G_{13}^*$:**
   - Test two-phase deferred-$\Delta\Phi=1$ seeding ($C_4$-seed + controlled $\Delta\Phi \in \{2,3\}$ priming before terminal $\Delta\Phi=1$ drain) at $r = 8, 9, 12, 16, 25$, **and** test 2-letter `OrderedFit` on $(G_{13}^*)^{\boxtimes 2}$ ($169$ vertices, $\alpha = 21 > 16$) and OR-power codes in $((\overline{G_{13}^*})^{\lor n})^{\boxtimes k}$ using the $\mathbb{Z}_{13}^\times = A_0 \sqcup 3 A_0 \sqcup 9 A_0$ ($A_0 = \{\pm 1, \pm 5\}$) ternary coset partition ($n = 2, 3$).
   - Decide whether $\Lambda(G_{13}^*) = 13/2$ (via deferred-seed or 2-letter `OrderedFit`) or $\Lambda(G_{13}^*) \le 25/4 < 13/2$ (via asymptotic OR-power codes of rate $\ge (52/25)^n$ or auxiliary-product upper bound).
2. **Draft PR Early Review & Pure Lean 4 Formalization:**
   - Once settled, push main theorem type signature, proof skeleton, and prior-art check as a Draft PR for automated early review, complete 100% pure Lean 4 (`0 sorry`, `0 native_decide`) formalization across all gates, and promote to Ready PR.
