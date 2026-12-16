# Computability of the Shannon Capacity of Finite Graphs

Status: open

## Target
Determine whether the Shannon capacity of finite simple undirected graphs,
$$\Theta(G) = \sup_{n \ge 1} \alpha(G^{\boxtimes n})^{1/n} = \lim_{n \to \infty} \alpha(G^{\boxtimes n})^{1/n},$$
is Turing-computable to within any prescribed rational tolerance $\varepsilon > 0$ given the exact adjacency matrix of $G$ (Alon & Lubetzky 2006, Question 6; Boche & Deppe 2025). Equivalently, since $\{(G, q) : \Theta(G) > q\} \in \Sigma_1^0$, determine whether $\Theta(G)$ is upper-semicomputable ($\{(G, q) : \Theta(G) < q\} \in \Sigma_1^0$) or prove Turing uncomputability.

## Central gap
1. **$\Pi_1^0$-Class & Vrana Antiblocker Convex-Corner Characterization (Proved):**
   - Inside the computably compact box $\Omega = \prod_{H \in \mathcal{G}} [1, |V(H)|]$, the asymptotic spectrum $\Delta(\mathcal{G})$ is a nonempty $\Pi_1^0$ class cut out by recursive semiring equations and decidable cohomomorphism inequalities; finite-prefix Tarski-Seidenberg truncations $\Theta_{\mathrm{Strassen}}^{(N)}(G)$ converge monotonically upward from below to $\Theta(G)$.
   - Dualizing Vrana's convex-corner theorem via antiblockers $D_f(G) = C_f(G)^* \subseteq \mathbb{R}_{\ge 0}^{V(G)}$ characterizes $\Theta(G) = \min_{D \in \mathcal{D}} \max_{b \in D(G)} \sum_{v \in V(G)} b_v$ over families satisfying $D(K_1) = [0,1]$, $D(G \sqcup H) = D(G) \times D(H)$, pushforward cohomomorphism monotonicity $\varphi_*(D(H)) \subseteq D(G)$, and $D(G) \otimes D(H) \subseteq D(G \boxtimes H) \subseteq (D(G)^* \otimes D(H)^*)^*$ (the sole axiom violated by $\mathrm{VP}(G)$).
   - $\Theta(G)$ is Turing-computable if and only if there exists a recursively enumerable sequence of uniformly upper-semicomputable upper bounds $\{U_k\}_{k \in \mathbb{N}}$ with $\Theta(G) = \inf_k U_k(G)$ for every $G$; in particular, every known spectral family ($\vartheta$, $\overline{\xi}_f$, $\{O_q\}_{q \in \mathbb{Q}_{\ge 1}}$, $\mathcal{H}_f(\cdot; \mathbb{C})$, $\{\mathcal{H}_f(\cdot; \mathbb{F}_p)\}_p$, $\overline{\chi}_f$) and its full Vrana convex hull $U_{\mathrm{spec}}(G)$ is unconditionally upper-semicomputable, so uncomputability of $\Theta$ requires infinitely many graphs where $\min_{f \in \Delta(\mathcal{G})} f(G)$ is attained strictly below $U_{\mathrm{spec}}(G)$ at non-upper-semicomputable spectral points.
2. **Effective Reduction to Symmetric-Group Cayley Graphs (Proved):**
   - Pulling back $n$-type subgraphs $G^{\boxtimes n}[T_Q^n]$ ($n > 2|V(G)|$) along $S_n \to S_n / \prod_u S_{n Q(u)}$ gives $\Theta(\mathrm{Cay}(S_n, \Sigma_{G, n, Q})) = \Theta(G^{\boxtimes n}[T_Q^n])$ with explicit $O(|V(G)| \frac{\log n}{n})$ rate, making general computability of $\Theta$ equivalent to computability on Cayley graphs of $S_n$.
3. **Van Lint-Schrijver $\mathrm{SRG}(81, 30, 9, 12)$ Identification & Characteristic-2 Window on $G_{\mathrm{Tao}, 81}$:**
   - Proved $S = (B_5 - B_5)\setminus\{0\}$ is the set of all $30$ Hamming-weight-$4$ vectors in the zero-sum hyperplane $H_0 \subset \mathbb{F}_3^5$, identifying $G_{\mathrm{Tao}, 81}$ with the van Lint-Schrijver partial-geometry point graph $\mathrm{pg}(5, 5, 2) = \mathrm{SRG}(81, 30, 9, 12)$ ($\alpha = 11$, $\omega = 6$, spectrum $\{30^{(1)}, 3^{(50)}, (-6)^{(30)}\}$).
   - Proved universal block-Hadamard duality $\mathcal{H}_f(G; \mathbb{F}) \cdot \mathcal{H}_f(\overline{G}; \mathbb{F}) \ge |V(G)|$ over every field $\mathbb{F}$: rank-$6$ complement representations in $\operatorname{char}(\mathbb{F}) = 3$ and $\operatorname{char}(\mathbb{F}) \notin \{2, 3\}$ pin $\mathcal{H}_f(G_{\mathrm{Tao}, 81}; \mathbb{F}) = 13.5$ for all $\operatorname{char}(\mathbb{F}) \ne 2$.
   - In $\operatorname{char}(\mathbb{F}) = 2$, $6 \equiv 0 \pmod 2$ kills the rank-$6$ spectral projector diagonal: zero-symmetry SAT proves $\mathcal{H}(\overline{G_{\mathrm{Tao}, 81}}; \mathbb{F}_2) \ge 7$ (and $\mathbb{F}_4$-circulant minrank $= 9 = \chi(G_{\mathrm{Tao}, 81})$), while on $G_{\mathrm{Tao}, 81}$ itself zero-symmetry SAT proves $\mathcal{H}(G_{\mathrm{Tao}, 81}; \mathbb{F}_2) \ge 13$, $\mathbb{Z}_5$-invariant $r \in \{1, 2\}$ block-circulants over $\mathbb{F}_4$ have exact minimum ratio $15$, and the $r = 6$ line-cover monomial representation achieves $81/6 = 13.5$. Strong-power audits up to $G_{\mathrm{Tao}, 81}^{\boxtimes 3}$ find exact orbit-invariant $\alpha = 11^k$.

## Ruled out
- **Finite-dimensional unmixed quantum NPO (Meiburg 2025):** Merged in PR #491 (`TruthMines.ShannonCapacityComputability`); evaluates to $1$ on $K_k$ in finite dimensions vs. $\ge \sqrt{k}$ in infinite dimensions, while tracial $II_1$-factor NPA collapses to $\infty$.
- **Finite-prefix Strassen spectrum truncations, higher Lasserre SOS levels, and commuting tracial relaxations:** Finite-prefix Strassen truncations approach $\Theta(G)$ from below rather than above; $\mathrm{Las}_r$ ($r \ge 2$) crosses below $\Theta(C_5) = \sqrt{5}$; tracial Haemers $\mathcal{H}_{tr}$ stays at $2.5$ on $C_5$; exact SAT confirms $\mathcal{H}(C_5^{\boxtimes 2}; \mathbb{F}_2) = 8 = \overline{\chi}(C_5^{\boxtimes 2})$.
- **Direct $\mathrm{MIP}^* = \mathrm{RE}$ transfer, Post's theorem & $\mathbf{NP} = \mathbf{coNP}$ double pinch, univariate semiring bounds, $p$-adic Schatten-$q$ norms, and fixed-order tensor reductions:** All ruled out as recorded earlier.

## Next
Test whether non-circulant / monomial characteristic-$2$ representations at $r \ge 1$ can push $\mathcal{H}_f(G_{\mathrm{Tao}, 81}; \mathbb{F}_{2^k})$ to $13$ (strictly below $13.5$), and analyze whether Vrana's antiblocker tensor-product cap $D(G \boxtimes H) \subseteq (D(G)^* \otimes D(H)^*)^*$ admits an effective outer hierarchy or encodes non-upper-semicomputable $\Pi_1^0$-class minima.

## Branch / PR
PR #491 (`shannon-capacity-computability`) merged; no active branch or open PR while core computability problem remains open.
