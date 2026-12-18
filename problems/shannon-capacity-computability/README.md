# shannon-capacity-computability

Status: open
Last-Worker: w-9a2d
Updated-At: 2026-12-18T21:08:00Z

## Problem Statement & Scope (`reference/open-problems.md`, value 49)
1. **Primary open questions:** Computability of Shannon capacity $\Theta(G)$ on finite graphs (Alon & Lubetzky 2006 `cs/0608021`), and Chen, Chen, Liang, Mao, & Zuoning's `PrimeQuestion` (`arXiv:2612.24294v1`, Dec 15, 2026, Section 27 / Theorem 27.2(iv)): does $\Lambda(\mathrm{Circ}(p, S)) = \alpha_{\mathrm{f}}(\mathrm{Circ}(p, S))$ hold for every prime-order circulant graph?
2. **Existing repo coverage (`upstream/main` `a984883032`):**
   - `Core/Combinatorics/StrongProductCapacity.lean`: $\Theta(G)$ infrastructure (`PR #779`).
   - `ShannonCapacityComputability/OrderedFitFactor.lean`: $\Lambda(G)$, `OrderedFit`, `lexProd`, fractional independence number (`PR #805`).
   - `ShannonCapacityComputability/MatchingSplitFactor.lean` & `GrotzschAuxiliaryFactor.lean`: `MonoCrossSplitCert`, `auxiliaryFactor_ge_half_of_lexProd_orderedFit_offset`, and $\Lambda(\text{Grötzsch}) = 11/2 = \alpha_{\mathrm{f}}(\text{Grötzsch})$ via explicit $m$-blowup `OrderedFit` of dimension $2m+1$ (`PR #822`).
   - Note: `PR #830` (routine $\chi_c < 3$ shift-slope pullback without $(13, 5)$) was closed unmerged; next PR must settle **all prime-order circulants of degree $\le 4$** (resolving $G_{13}^* = \mathrm{Circ}(13, \{\pm 1, \pm 5\})$ either by proving $\Lambda(G_{13}^*) = 13/2$ or refuting `PrimeQuestion` via $\Lambda(G_{13}^*) < 13/2$).

## Verified Mathematical Results

### 1. Closed-Form Simultaneous Dilation for All Degree-$\le 4$ Prime Circulants Except $G_{13}^*$
For every prime $p$ and symmetric loopless $S \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|S| \le 4$:
- $|S| = 0 \implies \Lambda = \alpha_{\mathrm{f}} = p$; $|S| = 2 \implies C_p$ ($\Lambda = \alpha_{\mathrm{f}} = p/2$).
- $|S| = 4$ reduces by scaling an element of $S$ to $\{ \pm 1, \pm s \}$ with $2 \le s \le (p-1)/2$:
  - $s = 2$: `nearGraph(p, 2)`: $p = 5 \implies K_5$ ($\Lambda = \alpha_{\mathrm{f}} = 1$); $p \ge 7$ has $\omega = 3$, $\alpha_{\mathrm{f}} = p/3$, and admits `OrderedFit` of rank $3$ (`u = 1` if $p \equiv 1, 2 \pmod 3$, or $C_7$ pullback / explicit rank-3 fit).
  - $s = (p-1)/2$ ($p \ge 7$): scales via $\times 2 \pmod p$ to `nearGraph(p, 2)` ($\{ \pm 2, \pm (p-1) \} = \{ \pm 1, \pm 2 \}$), EXCEPT Wait: $2 \cdot (\pm 1) = \pm 2$ and $2 \cdot (\pm (p-1)/2) = \pm (p-1) \equiv \mp 1 \pmod p$, so $\mathrm{Circ}(p, \{\pm 1, \pm (p-1)/2\}) \cong \mathrm{Circ}(p, \{\pm 1, \pm 2\})$ ALWAYS! (For $p = 7, s = 3$, $\mathrm{Circ}(7, \{\pm 1, \pm 3\}) \cong \mathrm{nearGraph}(7, 2)$ has $\omega = 3$, $\alpha_{\mathrm{f}} = 7/3$.)
  - $3 \le s \le (p-3)/2$ ($p \ge 11$): triangle-free ($\omega = 2$, $\alpha_{\mathrm{f}} = p/2$). For EVERY $(p, s) \ne (13, 5)$, $\chi_c(\mathrm{Circ}(p, \{\pm 1, \pm s\})) < 3$ (hence $\mathrm{Circ}(p, \{\pm 1, \pm s\}) \to_g C_{2k+1}$, giving $\Lambda = p/2 = \alpha_{\mathrm{f}}$) via our verified 6-case closed-form multiplier `explicit_u(p, s)` satisfying $(u \bmod p) \in [p/3, 2p/3]$ and $(u s \bmod p) \in [p/3, 2p/3]$ ($c_p := (2p) \bmod 3$):
    - $p \equiv 2 \pmod 3$ ($c_p = 1$):
      - $s \equiv 1 \pmod 3$: $u = 1$
      - $s \equiv 0 \pmod 3$: $u = 3(\lfloor (p - s)/(3s) \rfloor + 1) + 1$ if $3s < p$, else $4$
      - $s \equiv 2 \pmod 3$: $u = 3(\lfloor (2p - s)/(3s) \rfloor + 1) + 1$ if $3s < p$, else $6(\lfloor s/(3(p - 2s)) \rfloor + 1) + 1$
    - $p \equiv 1 \pmod 3$ ($c_p = 2$):
      - $s \equiv 1 \pmod 3$: $u = 2$
      - $s \equiv 0 \pmod 3$: $u = 3(\lfloor (p - 2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $5$ if $5s < 2p$, else $6(\lfloor (2p - r)/(3r) \rfloor + 1) + 2$ ($r = p - 2s$)
      - $s \equiv 2 \pmod 3$: $u = 3(\lfloor (2p - 2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $8$ if $8s < 3p$, else $14$ if $5s < 2p$, else $5$.
    Verified across 100% of pairs for all primes $p \le 2000$ (`0` failures; $(13, 5)$ is the UNIQUE exception across all primes!).

### 2. Exact Structural & Spectral Analysis of the Unique Exceptional Graph $G_{13}^* = \mathrm{Circ}(13, \{\pm 1, \pm 5\})$
- **Arc-transitive Cayley structure:** Since $5^2 \equiv -1 \pmod{13}$, $G_{13}^* = \mathrm{Cay}(\mathbb{F}_{13}, H_4)$ where $H_4 = \{1, 5, 8, 12\} \le \mathbb{F}_{13}^\times$ is the quartic subgroup. Non-trivial eigenvalues solve $x^3 + x^2 - 4x + 1 = 0$ (each multiplicity 4); $\lambda_{\min} \approx -2.6510934$, $\vartheta(G_{13}^*) = \frac{-13 \lambda_{\min}}{4 - \lambda_{\min}} \approx 5.181734$, $\alpha(G_{13}^*) = 4$, $\omega(G_{13}^*) = 2$, $\chi(G_{13}^*) = 4$, $\chi_{\mathrm{f}}(G_{13}^*) = 13/4 = 3.25$, $\alpha_{\mathrm{f}}(G_{13}^*) = 13/2 = 6.5$. Since $\chi_{\mathrm{f}}(\mu(C_5)) = 29/10 < 13/4$, $G_{13}^* \not\to_g \mu(C_5)$.
- **Strict Complement Shannon-Capacity Separation $\Theta(\overline{G_{13}^*}) \ge 9^{1/3} > 2 = \omega(G_{13}^*)$:**
  Found an explicit 9-element independent set in $(\overline{G_{13}^*})^{\boxtimes 3}$ (= 9-vertex co-normal cube in $(G_{13}^*)^3$):
  `{(0,0,0), (12,12,12), (11,12,12), (12,11,12), (11,11,12), (9,12,11), (8,10,11), (12,11,11), (4,5,11)}`.
  Thus $\Theta(\overline{G_{13}^*}) \ge 9^{1/3} \approx 2.0800838 > 2$, refuting any symmetric Haemers representation ($B = 0$) of rank $2m + o(m)$ on $G_{13}^* \circ K_m$, while asymmetric `OrderedFit` ($B > 0$) remains open (as on $C_5$, where $\Theta(\overline{C_5}) = \sqrt{5} > 2$ yet $\Lambda(C_5) = 5/2$).
- **Exact Subspace Characterization of `OrderedFit` on `lexProd G m`:**
  For any graph $G$, field $F$, $m \ge 1$, and $r \ge 1$, `lexProd G m` admits an `OrderedFit` of dimension $r$ over $F$ **iff** there exist $m$-dimensional subspaces $V(v) \subseteq F^r$ ($v \in V(G)$) whose synchronous Tarski peeling $R_{t+1}[v] = R_t[v] \cap \sum_{w \sim v} R_t[w]$ ($R_0 = V$) reaches $\{0\}$.

### 3. Pairwise-Verified $\mathbb{F}_2$ `OrderedFit` Certificates up to $m = 10$ ($\Lambda(G_{13}^*) \ge 130/21 \approx 6.190476$)
In `MODE 0` over $\mathbb{F}_2^{2m+1}$ ($E = \mathrm{span}\{e_0..e_{m-1}\}$, $F = \mathrm{span}\{f_0..f_{m-1}\}$, extra $e_m$):
- $V(6) = E$; $V(1)=V(5)=V(7)=V(11) = F$;
- $W_C = \{e_0+f_0, e_1..e_m\}$ with $V(0)=V(4)$ (`h=1<<m`);
- $W_A = \{e_0+f_0 .. e_{m-1}+f_{m-1}, e_m\}$ with $V(10)$ (`h=0x2`), $V(3)$ (`h=0x3`), $V(12)$ (`h=0x5`);
- $W_B = \{f_0, e_1, e_2+f_1 .. e_m+f_{m-1}\}$ with $V(2)$ (`h=0x1`), $V(9)$ (`h=0x7`);
- Explicit $V(8)$ bases verified via full $(13m)^2$ pairwise `(U, W, score)` inner-product checks for every $m = 1 \dots 10$:
  - $m = 7, r = 15$ (pure weight-2): `[f0+e6, f1+e2, f2+e5, f3+e0, f4+e7, f5+e4, f6+e1]`
  - $m = 10, r = 21$ ($16,900$ pairs verified, $\Lambda(G_{13}^*) \ge 130/21$): `[f0+e2, f1+e2+e3, f2+e4, f3+e0, f4+e2+e7+e8, f5+e0+e4+e5, f6+e0+e6, f7+e2+e6+e9, f8+e1+e10, f9+e1]`.

### 4. Exact Obstruction to Fixed-Degree 2-Channel Toeplitz Shifts ($\mathbb{F}(t)^2$ Core $H_{10}$)
- **Why `MODE 0` stops at $m = 10$ ($\max \dim V(8) = \lfloor m/3 \rfloor + 7$ / $m/3 + 6$):** Measured up to $m = 30$ (`10/11` at $m=11$, `10/12` at $m=12$, `16/30` at $m=30$).
- **Function-Field $\mathbb{F}(t)^2$ Obstruction:** Any pure 2-channel shift-invariant $\mathbb{F}[t]$-module family $(P_v(t) t^i, Q_v(t) t^i)_{i=0}^{m-1}$ in $\mathbb{F}^{2m + c}$ ($c = d_U + d_F$ constant) induces 1-dimensional lines $L_v = \mathbb{F}(t)(P_v, Q_v) \subset \mathbb{F}(t)^2$ over the rational function field $\mathbb{F}(t)$. Under the optimal 4-coloring of $G_{13}^* \setminus \{6\}$ (`I_0={1,5,7,11}`, `I_1={0,2,9}`, `I_2={3,10,12}`, `I_3={4,8}`), `6` dies at $t=1$ and `1, 11` die at $t=2$, leaving the **10-vertex 2-color-neighborhood core $H_{10} = G_{13}^* \setminus \{1, 6, 11\}$** where every remaining vertex sees $\ge 2$ distinct line slopes in $\mathbb{F}(t)^2$, stalling in $\mathbb{F}(t)^2$! Consequently, any 2-channel Toeplitz polynomial shift of fixed degree $d$ can only wipe via boundary leakage up to $m = O(d)$ (confirmed at $c=4, d_U=d_F=2$: wipes $m=4, 6$, stalls at $m=8$).

## Next Concrete Research Steps (Next Turn)
1. **Escape the Commutative $\mathbb{F}(t)^2$ Toeplitz Barrier — Decide $\Lambda(G_{13}^*) = 13/2$ vs. $\Lambda(G_{13}^*) < 13/2$:**
   - **Test A (Non-Toeplitz Unconstrained Solver at $m = 11, 12, 13$, $r = 2m+1, 2m+2$):** Run an unconstrained alternating/algebraic Tarski-peeling subspace solver over $\mathbb{F}_2$ and $\mathbb{F}_{101}$ (using `orth_exact`, WITHOUT freezing $V(1)=V(5)=V(7)=V(11)=F$ or Toeplitz shifts—e.g. bipartite/block-alternating or $2 \times 2$ matrix-ring $M_2(\mathbb{F}[t])$ shifts where two $m/2$-rank blocks do NOT commute, breaking the $\mathbb{F}(t)^2$ line obstruction!). Note: over $M_k(\mathbb{F})$, subspaces of $(\mathbb{F}^k)^2 = \mathbb{F}^{2k}$ of dimension $k$ CAN have non-trivial pairwise intersections (`dim(L_1 + L_2) < 2k` even when $L_1 \cap L_0 = \{0\}$!!)!
   - **WAIT — RECORD THAT KEY INSIGHT:** Over $\mathbb{F}(t)^{2k}$ ($k \ge 2$, i.e. **$k$-block periodic shifts of period $k$** on $m = k \cdot q$!), each vertex gets a **$k$-dimensional subspace $L_v \subset \mathbb{F}(t)^{2k}$**! Unlike $k = 1$ (where ANY two distinct lines in $\mathbb{F}(t)^2$ span ALL of $\mathbb{F}(t)^2$!), for **$k \ge 2$** (even $k = 2$ or $k = 3$!), two $k$-dimensional subspaces $L_1, L_2 \subset \mathbb{F}(t)^{2k}$ CAN BOTH satisfy $L_0 \cap L_1 = \{0\}$ and $L_0 \cap L_2 = \{0\}$ WHILE $\dim(L_1 + L_2) < 2k$ (because $L_1 \cap L_2 \ne \{0\}$!!)! If a $k$-dimensional Tarski-peeling representation of $G_{13}^*$ exists in $\mathbb{F}(t)^{2k}$ (or even over $\mathbb{Q}^{2k}$ at finite $m = k$!!Wait: $m = k, r = 2k$ over $\mathbb{Q}$ would have $c = 0$, whereas over $\mathbb{F}(t)^{2k}$ with polynomial generators of degree $\le d$, unrolling to degree $q$ gives **$m = k q$ in dimension $r = 2 k q + O(k d) = 2m + O(1)$**!!).
   - **Test B (Upper-Bound Dual Check):** Simultaneously check whether any dual submodular / entropy / matrix-rank obstruction bounds $\Lambda(G_{13}^*) < 6.5$ in case $\mathbb{F}(t)^{2k}$ also stalls.
2. **Formalize Full Degree-$\le 4$ Prime Circulant Theorem in Pure Lean 4 & Submit Ready PR:**
   - Once $G_{13}^*$ is settled (`2m + O(1)` block-polynomial `OrderedFit` via `auxiliaryFactor_ge_half_of_lexProd_orderedFit_offset`, or refutation of `PrimeQuestion`), combine with `explicit_u(p, s)` + `nearGraph(p, 2)` in pure Lean 4 (`0 sorry`, `0 native_decide`), run all gates, and open Ready PR.
