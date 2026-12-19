# shannon-capacity-computability

Status: open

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
- $|S| = 0 \implies \Lambda = \alpha_{\mathrm{f}} = p$; $|S| = 2 \implies C_p$ ($\Lambda = \alpha_{\mathrm{f}} = p/2$).
- $|S| = 4$ scales to $\{\pm 1, \pm s\}$ ($2 \le s \le (p-1)/2$): $s \in \{2, (p-1)/2\} \implies \mathrm{nearGraph}(p, 2)$ ($\Lambda = \alpha_{\mathrm{f}} = 1$ at $p=5$, $p/3$ for $p \ge 7$). For $3 \le s \le (p-3)/2$ ($p \ge 11$) with $(p, s) \ne (13, 5)$, closed-form multiplier `explicit_u(p, s)` maps $u, us \bmod p$ into $[p/3, 2p/3]$ ($\chi_c < 3 \implies \Lambda = p/2 = \alpha_{\mathrm{f}}$):
  - $p \equiv 2 \pmod 3$: $s \equiv 1 \implies 1$; $s \equiv 0 \implies 3(\lfloor (p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $4$; $s \equiv 2 \implies 3(\lfloor (2p-s)/(3s) \rfloor + 1) + 1$ if $3s < p$ else $6(\lfloor s/(3(p-2s)) \rfloor + 1) + 1$.
  - $p \equiv 1 \pmod 3$: $s \equiv 1 \implies 2$; $s \equiv 0 \implies 3(\lfloor (p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $5$ if $5s < 2p$, else $6(\lfloor (2p-r)/(3r) \rfloor + 1) + 2$ ($r = p - 2s$); $s \equiv 2 \implies 3(\lfloor (2p-2s)/(3s) \rfloor + 1) + 2$ if $3s < p$, else $8$ if $8s < 3p$, else $14$ if $5s < 2p$, else $5$.

### 2. All-Level Joint Subspace-Lattice + Multi-Level Dedekind + Ingleton LP & $\mathbb{Z}_{13}$-Equivariant Step Bound
- **All-Level Joint Poset LP Across All Fields $F$ (`{0..T}^13 / Aut` closure $l_w \leftarrow \min(l_w, 1 + \max_{u \sim w} l_u)$):**
  - $T = 1$: $r / m \ge \mathbf{3.25000000}$; $T = 2$: $r / m \ge \mathbf{2.39387755}$; $T = 3$: $r / m \ge \mathbf{2.15392634}$; $T = 4$: $r / m \ge \mathbf{2.05220126}$; $T = 5$: $r / m \ge \mathbf{2.02164980}$; $T \to \infty$ Lyapunov Cone LP (`814` transition orbits): $\min r / m = \mathbf{2.00000000}$ (proving no submodular + Ingleton + Dedekind invariant obstructs rate $2.0$ as $T \to \infty$).
- **$\mathbb{Z}_{13}$-Equivariant Step-Bound Theorem & Multi-Characteristic Exclusions:**
  In any $\mathbb{Z}_{13}$-equivariant `OrderedFit` of vertex dimension $m$ over any field $F$, every peeling step drops $\dim V_t(0) \in \mathbb{Z}_{\ge 0}$ equally across all 13 vertices, forcing $T \le m$ and $r / m \ge \mu^*(m)$. Verified 100% exhaustively:
  - Over $\mathbb{F}_2$: no 1-block $\mathbb{Z}_{13}$-circulant `OrderedFit` exists at $m = 6$ in $H_{12}(\mathbb{F}_2)$ (`228,928` leaves, `0` hits) or $\mathbb{F}_2[\mathbb{Z}_{13}]$ (`6,511,120` candidates, `0` hits); max solvable 1-block $m$ in $r \in \{12, 13\}$ is $m = 5$ (`0x1a51, 0x162f, 0x46e, 0x111b, 0x79d`, $T = 5$).
  - Over $\mathbb{F}_5$ ($5^4 \equiv 1 \pmod{13}$, splitting $(X^{13}-1)/(X-1)$ into three 4D irreducibles invariant under the $\mathbb{Z}_4$-automorphism $\times 5$): `0` hits at $(r=4, m=2)$, $(r=4, m=1)$, $(r=5, m=2)$ across all irreducible modules.
  - Over $\mathbb{F}_3$ ($3^3 \equiv 1 \pmod{13}$, four 3D irreducibles): `0` hits at $(r=3, m=1)$, $(r=6, m=3)$, $(r=7, m=3)$ across all cyclic module pairs (`338` hits at $r=6, m=2$, $T=2$).
  - Over $\mathbb{F}_{13}$ (unipotent Jordan blocks $\mathbb{F}_{13}[X]/((X-1)^r)$): `0` hits at $(r=4, m=2)$ and $(r=4, m=1)$.

### 3. Two-Sided Matching Sandwich, Exact Non-Uniform Maxima $S^*(r)$, & Vector-Insertion Game Duality
- **Neighborhood-Complement 4-Matching Sandwich & Universal Odd-Rank Ceiling (All Fields $F$):**
  For every $u \in \mathbb{Z}_{13}$, both $V(G_{13}^*) \setminus \{u\}$ (6-matching) and $V(G_{13}^*) \setminus N[u]$ (4-matching $\{(u+2,u+7),(u+3,u+4),(u+6,u+11),(u+9,u+10)\}$) admit perfect matchings, proving for every rank-$r$ `OrderedFit` of total blowup $S = \sum_{v=0}^{12} w(v)$ over any field $F$:
  $$S - 6r \le w(u) \le \left\lfloor \frac{8r - S}{3} \right\rfloor \qquad (\forall u \in \mathbb{Z}_{13}).$$
  Consequently:
  1. At even rank $r = 2k$, $S = 13k$ forces $w(u) = k$ uniformly on all 13 vertices, while $\max_u w(u) \ge k + 1$ forces $S \le 13k - 3$.
  2. At odd rank $r = 2m + 1$, $\{v : w(v) \ge m + 1\}$ is an independent set ($\le 4$ vertices), proving the universal all-field ceiling $S^*(2m + 1; F) \le 13m + 4$ ($\forall m \ge 0$).
- **Exact Verified Non-Uniform Maxima & New Constructive Families:**
  - $S^*(1; F) = \mathbf{4}$ (all fields $F$; $4 = 13(0) + 4$).
  - $S^*(2; F) = \mathbf{11}$ across **all fields $F$** (`0` peeling solutions among all `131,256` canonical proper colorings of $G_{13}^* \setminus \{12\}$ over arbitrary $F$; $S = 11$ attained over $\mathbb{F}_2$ on $G_{13}^* \setminus \{9, 11\}$ in $T = 6$ steps).
  - $S^*(3; \mathbb{F}_2) = S^*(3; F) = \mathbf{17}$ (100% exhaustive over $\mathbb{F}_2$ in `86,195` nodes, attaining the universal ceiling $13(1) + 4 = 17$ in $T = 7$ steps: `0x33,0x5,0xc3,0x11,0xa5,0x9,0xc3,0x21,0x9,0x3,0x5,0x21,0x9`, and via rank-$+2$ extension `0xf,0x11,0xf,0x41,0xf,0x11,0xf,0x21,0x11,0x41,0x81,0x21,0x11`).
  - $S^*(4; \mathbb{F}_2) = \mathbf{24}$ (attained via gentle $T = 15$ rank-$+2$ subspace extension $U(v) \le V(v)$ of $S^*(2; \mathbb{F}_2) = 11 \to 11 + 13 = 24$ on `dims = [2,2,2,2,2,2,2,2,2,1,2,1,2]`, dropping $1$–$2$ dims/step without wiping any vertex in Step 1).
  - **3-Upgraded `MODE 0` Family ($V(6)=E$, $V(0)=V(4)=\widetilde{W}_C = \mathrm{span}\{e_0+f_0, e_1..e_{m-1}, e_m+f_0\}$ over $\mathbb{F}_2^{2m+1}$):** Achieves $S = 13m + 3$ across all $m = 2 \dots 6$:
    $(r=5, S=29)$, $(r=7, S=42)$, $(r=9, S=55)$, $(r=11, S=68)$, $(r=13, S=81 \implies \Lambda \ge 81/13 \approx 6.230769, R/M \approx 2.086420 < 2.10)$, while 1-upgraded `MODE 0` ($V(6)=E$) at $(m=10, r=21)$ gives $S = 131 \implies \Lambda(G_{13}^*) \ge \mathbf{131/21 \approx 6.23809524}$ ($R/M = 273/131 \approx 2.08396947$).
  - Also established $\alpha((G_{13}^*)^{\boxtimes 2}) = 21$ and exact Closed-Neighborhood Vector-Insertion Game equivalence ($y_t \notin C_{t-1}(v_t) := \sum_{w \in N[v_t]} U_{t-1}(w)$, potential $\sum_{t=1}^S \Delta\Phi_t \le 13r$, with unconditional optimality of all $\Delta\Phi = 1$ moves).

## Next Concrete Research Steps (Next Turn)
1. **General Gentle-Peeling Rank-$+2$ Extension vs. Asymptotic Upper-Bound Obstruction on $G_{13}^*$:**
   - Test general non-`MODE-0` gentle-peeling architectures extending the $r = 2 \to 4$ (`11 -> 24`, $T = 15$, `dims = (k,...,k,k-1,k,k-1,k)`) pattern to $r = 6, 8, 10, \dots$ (where unrestricted high-weight/quotient extensions avoid pinning $N(6) = F$) and 2-block $\mathbb{Z}_{13}$-circulants in $H_{12}(\mathbb{F}_2)^2 \oplus \mathbb{F}_2$ ($r = 24, 25$, $T \le 12$), **and** determine exact $S^*(5; \mathbb{F}_2) \in \{29, 30\}$ and $S^*(6; \mathbb{F}_2) \in \{36, 37, 38, 39\}$.
   - In parallel, test whether the 2-color neighborhood-core invariant blocking $S = 12$ at $r = 2$ over all fields $F$ lifts to an asymptotic entropy / rank-ratio upper bound $\Lambda(G_{13}^*) < 13/2$ on $(G_{13}^*)^{\boxtimes n} \boxtimes H$.
2. **Pure Lean 4 Formalization & Ready PR:**
   - Once $G_{13}^*$ is settled ($\Lambda(G_{13}^*) = 13/2$ or $\Lambda(G_{13}^*) < 13/2$), formalize the complete theorem for all degree-$\le 4$ prime-order circulants in 100% pure Lean 4 (`0 sorry`, `0 native_decide`), pass all verification gates, and open a Ready PR.
