# shannon-capacity-computability

Status: open

## Problem Statement & Scope (value 49)
1. **Primary open questions:** Computability of Shannon capacity $\Theta(G)$ on finite graphs (Alon & Lubetzky 2006 `cs/0608021`), and Chen, Chen, Liang, Mao, & Zuoning's `PrimeQuestion` (`arXiv:2612.24294v1`, Dec 15, 2026, Section 27 / Theorem 27.2(iv)): does $\Lambda(\mathrm{Circ}(p, S)) = \alpha_{\mathrm{f}}(\mathrm{Circ}(p, S))$ hold for every prime-order circulant graph?
   - By Theorem 27.2 of `arXiv:2612.24294v1`, `PrimeQuestion` is equivalent to all four universal-multiplicativity conjectures: (i) $\Lambda(G) = \Theta(G) \iff \Theta(G) = \alpha_{\mathrm{f}}(G)$; (ii) $\Lambda(G) = \alpha_{\mathrm{f}}(G)$ for all $G$ (Acín et al. 2016 `arXiv:1505.01265`); (iii) universal + $\Theta = \alpha \implies \Theta = \alpha_{\mathrm{f}}$; (v) $\lim_{n \to \infty} \Theta(F^{\lor n})^{1/n} = \alpha(F)$ for all $F$ (Lavi & Sason 2026 `arXiv:2509.24600`, §8 Question 4).
   - Audited `arXiv:2612.24294v1` Sections 25–28 (List test Thm 25.1, Join factor Thm 25.2, Transitive limit Thm 27.1, Witsenhausen mixed-product law Thm 28.2) and Ganz (`hexagon:2612.03090v1`, Dec 17, 2026, §§1–11) in full.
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

### 2. Universal Upper-Triangular Circulant Matrix Equivalence & Characteristic-2 Singer Rank Theorem
- **Universal Equivalence to $M_S(F[X]/(X^{13}-1))$:** For every field $F$ (with primitive $13$-th root $\zeta_{13}$ when $\mathrm{char}(F) \ne 13$), embedding any non-equivariant $(r, S)$ `OrderedFit` via block-shifted basis vectors $u_a = e_{-w_a} \otimes p_a \in (F^r)^{13}$ with $\mathbb{Z}_{13}$-invariant score $\mathrm{score}(x, a) = a$ proves:
  $$\sup_{m, r} \frac{13 m}{r_F^*(G_{13}^* \circ K_m)} \;=\; \sup_{r \ge 1} \frac{S^*(r; F)}{r} \;=\; \sup_{S \ge 1} \frac{13 S}{r_{\mathrm{circ}}^*(S; F)},$$
  where $r_{\mathrm{circ}}^*(S; F) = \min \sum_{k=0}^{12} \mathrm{rank}(P(\zeta_{13}^k))$ over $P(X) \in M_S(F[X]/(X^{13}-1))$ satisfying $[X^0] P_{a \le b} = \delta_{a,b}$ and $[X^{\pm 1}] P_{a \le b} = [X^{\pm 5}] P_{a \le b} = 0$ (strict lower triangle $a > b$ unconstrained).
- **Exact Small-$S$ Circulant Ranks Across Characteristics:**
  - Over $\mathbb{C}$: $r_{\mathrm{circ}}^*(1..8; \mathbb{C}) = 5, 6, 8, 10, 13, 16, 18, 20$ (and $r_{\mathrm{circ}}^*(11) \le 26$, $r_{\mathrm{circ}}^*(17) \le 39$, $r_{\mathrm{circ}}^*(24) \le 52$).
  - Over $\mathbb{F}_{2^{12}}$ ($\mathbb{F}_{16}$ subfield, $2^4 \equiv 3 \pmod{13}$): $r_{\mathrm{circ}}^*(1; \mathbb{F}_{2^{12}}) = 4$ (`52` $\mathrm{PG}(2, \mathbb{F}_3)$ Singer $4$-sets led by $\{0, 1, 3, 9\}$), while exhaustive check across all `715` diagonal supports of size $\le 5$ and `755` off-diagonal supports of size $\le 6$ proves **$r_{\mathrm{circ}}^*(2; \mathbb{F}_{2^{12}}) = 6$** (attained on $A = \{0,1,3,9\}, D = \{3,4,7,9\}, B = A \cup D = \{0,1,3,4,7,9\}$ because none of the `156` size-$5$ off-diagonal supports contains a Singer $4$-set). Over $\mathbb{F}_2$ (where Frobenius forces equal rank on $k = 1..12$), $P(1)=0$ reaches $R = 12, S = 5$ ($65/12 \approx 5.4167$).
- **All-Level Joint Subspace-Lattice + Dedekind + Ingleton LP:** $\mu^*(1..5) = 3.25, 2.3939, 2.1539, 2.0522, 2.0216$ (already giving $13 / 2.0522 = 6.3347 > 6.25$ at $T = 4$ and $6.4304 > 6.25$ at $T = 5$, decaying toward $2.0000$ via symmetric fractional overlaps $h_0(\{0,2\}) \approx 1.631, h_0(\{1,5\}) \approx 1.509, h_0(N_G(0)) \approx 1.776$).

### 3. Dual Bootstrap Percolation Duality, Exact $S^*(1..8)$ Table, & Analytical Resolution of the $m \le 11$ `MODE 0` Curve
- **Dual Bootstrap Percolation Theorem (All Graphs $G$, All Fields $F$):** Setting $W_t(v) := V_t(v)^\perp \subseteq (F^r)^\vee$ transforms synchronous Tarski peeling into threshold-$d$ linear-algebraic bootstrap percolation:
  $$W_{t+1}(v) = W_t(v) + \bigcap_{u \in N_G(v)} W_t(u), \qquad W_T(v) = (F^r)^\vee \;\; (\forall v \in V(G)),$$
  with total seed dimension $D = \sum_v \dim W_0(v) = |V(G)| r - S$ and edge-disjointness $|W_0(u) \cap W_0(v)| = q^{\mathrm{dw}[u]+\mathrm{dw}[v]-r}$ implied automatically by $W_T = ((F^r)^\vee)^V$. In the primal Vector-Insertion Game ($2 S = \sum_v \dim C_S(v) + n_1 - (n_3 + 2 n_4 + 3 n_5)$), terminal $\Delta\Phi = 1$ cascades are confluent, whereas playing $(v, y)$ ($\Delta\Phi = 1$) before $(v, c + y)$ ($c \in C(v) \setminus C(u)$) blocks pumping $c$ to $N(v)$ and collapses greedy $\min$-$\Delta\Phi$ policies to $\alpha(G) r$.
- **Verified 1-Letter Table & Explicit Dual-Bootstrap Witnesses on $G_{13}^*$:**
  - $S^*(1; F) = 4$ ($D^* = 9$); $S^*(2; F) = 11$ ($D^* = 15$); $S^*(3; F) = 17$ ($D^* = 22$).
  - $S^*(4; \mathbb{F}_2) = 24$ ($D^* = 28$; 100% exhaustive across `176,380,352` leaves; also attained over $\mathbb{F}_3$; explicit Dual-Bootstrap witness $T = 12$).
  - $S^*(5; F) = 30$ ($D^* = 35$; all fields $F$; explicit $\mathbb{F}_2$ Dual-Bootstrap witness $T = 13$).
  - $S^*(6; \mathbb{F}_2) \ge 37$ ($D \le 41$; explicit $\mathbb{F}_2$ witness `v0:[0x2f,0x15,0x22]..`, $T = 24$; `0` hits at $S = 38$).
  - $S^*(7; F) = 43$ ($D^* = 48$; all fields $F$; explicit $\mathbb{F}_2$ Dual-Bootstrap witness `v0:[0x27,0x62,0x18]..`, $T = 25$).
  - $S^*(8; \mathbb{F}_2) \ge 49$ (`0` hits at $S = 50$ across Dual-Shell, Dual-Bootstrap, and warm-started coupled $6+2$ block upgrades); $(r=9, S=55)$ (`0` hits at $56$); $(r=11, S=68)$; $(r=13, S=81)$; $(r=15, S=93)$; $(r=21, S=131 \implies \Lambda(G_{13}^*) \ge 131/21 \approx 6.23809524$).
- **Why `MODE 0` Matched $\lfloor (25r-1)/4 \rfloor$ on $5 \le m \le 11$:** `MODE 0`'s $(C_4, H_9)$ transversal slack $8 - \lceil (2m+1)/3 \rceil$ equals $\lfloor (25(2m+1)-1)/4 \rfloor - 13m = 6 - \lceil m/2 \rceil$ identically at $m = 5, 6, 8, 9, 10, 11$ before decaying to $39/8 = 4.875$ for $m \ge 12$.
- **2-Letter $(G_{13}^*)^{\boxtimes 2}$ & Higher-Power Linear Geometry:** On $Q = (G_{13}^*)^{\boxtimes 2}$ ($169$ vertices, $\omega = 4, \alpha = 21$), proved the 4-clique sandwich $S_Q^*(4k+1; F) \le 169 k + 21$ ($\min w \ge k$) and showed that the $8$ non-edge slopes $y = k x$ ($k \in \{2,3,4,6,7,9,10,11\}$) are $13$-element linear independent sets partitioning $Q$, whereas $(G_{13}^*)^{\boxtimes 3}$ has `0` linear $169$-planes and $(G_{13}^*)^{\boxtimes 4}$ has `0` linear $2197$-hyperplanes. Also confirmed submultiplicativity $\Theta((\overline{G_{13}^*})^{\lor n})^{1/n} \downarrow 13/\Lambda(G_{13}^*)$ from above, so proving $\Lambda < 6.5$ requires an asymptotic code family for all $n \to \infty$.

## Next Concrete Research Steps (Next Turn)
1. **Close the Gap Between the $T = 4, 5$ Joint-Poset LP ($2.0216$) and Polynomial Matrix Rank $r_{\mathrm{circ}}^*(S; F)$:**
   - Compute exact $r_{\mathrm{circ}}^*(S; F)$ ($F = \mathbb{F}_{2^{12}}, \mathbb{F}_{53}$) for $S = 3 \dots 12$ via multi-step backward dual-bootstrap filtration $W_{t+1} = W_t + \bigcap_{s \in \{\pm 1, \pm 5\}} \tau^s W_t$ on $M_J$ (allowing rank-$2$ frequencies and symmetric fractional-overlap configurations matching $h_0(\{1,5\}) \approx 1.51, h_0(N_G(0)) \approx 1.78$), **or** extract an algebraic rank/determinant lower bound on $P(X) \in M_S(F[X]/(X^{13}-1))$ + asymptotic OR-power code construction in $((\overline{G_{13}^*})^{\lor n})^{\boxtimes k_n}$ if $\Lambda(G_{13}^*) < 13/2$.
2. **Draft PR Early Review & 100% Pure Lean 4 Formalization:**
   - Immediately upon mathematical resolution of $G_{13}^*$, open an early Draft PR with the exact main theorem signature, proof skeleton, and `check_prior_art.py --markdown`, complete 100% pure Lean 4 verification (`0 sorry`, `0 native_decide`), and promote to Ready PR.
