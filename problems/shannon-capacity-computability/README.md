# Computability of the Shannon Capacity of Finite Graphs

Status: open

## Target
Determine whether the Shannon capacity of finite simple undirected graphs,
$$\Theta(G) = \sup_{n \ge 1} \alpha(G^{\boxtimes n})^{1/n} = \lim_{n \to \infty} \alpha(G^{\boxtimes n})^{1/n},$$
is Turing-computable to within any prescribed rational tolerance $\varepsilon > 0$ given the exact adjacency matrix of $G$ (Alon & Lubetzky 2006, Question 6; Boche & Deppe 2025). Equivalently, since $\{(G, q) : \Theta(G) > q\} \in \Sigma_1^0$, determine whether $\Theta(G)$ is upper-semicomputable ($\{(G, q) : \Theta(G) < q\} \in \Sigma_1^0$) or prove Turing uncomputability.

## Central gap
1. **Effective Reduction to Symmetric-Group Cayley Graphs (Proved):**
   - For every $v$-vertex graph $G$ and $n > 2v$, pulling back each $n$-type induced subgraph $G^{\boxtimes n}[T_Q^n]$ along $S_n \to S_n / \prod_u S_{n Q(u)}$ gives a symmetric-group Cayley graph $\mathrm{Cay}(S_n, \Sigma_{G, n, Q})$ with exact capacity $\Theta(\mathrm{Cay}(S_n, \Sigma_{G, n, Q})) = \Theta(G^{\boxtimes n}[T_Q^n])$ and explicit finitary rate
     $$0 \le \log_2 \Theta(G) - \max_{Q \in \mathcal{P}_n(V(G))} \frac{1}{n}\log_2 \Theta\bigl(\mathrm{Cay}(S_n, \Sigma_{G, n, Q})\bigr) \le \frac{v}{n}\log_2(n+1) + \frac{2v}{n}\log_2 v + h\left(\frac{v}{n}\right).$$
   - Thus general computability of $\Theta$ is unconditionally equivalent to computability of $\Theta$ on Cayley graphs of $S_n$.
2. **Upper-Semicomputability of the Full Known Asymptotic Spectrum Envelope $U_{\mathrm{spec}}(G)$ (Proved):**
   - Even though computability and attainment from below of individual fractional Haemers bounds $\mathcal{H}_f(G; \mathbb{F})$ and equality with regularized integer minrank $\mathcal{H}_\infty(G; \mathbb{F}) = \lim_{m \to \infty} \mathcal{H}(G^{\boxtimes m}; \mathbb{F})^{1/m}$ remain open (Bukh & Cox 2019, Section 6), every $\mathcal{H}_f(G; \mathbb{F}_p)$ (by enumerating $r \ge 1$ and $r$-representations over $\mathbb{F}_p$), $\mathcal{H}_f(G; \mathbb{C}) = \mathcal{H}_f(G; \mathbb{Q})$ (by Tarski-Seidenberg quantifier elimination at each $r \ge 1$), $\vartheta(G)$, $O_q(G)$ ($q \in \mathbb{Q}_{\ge 1}$), $\overline{\xi}_f(G)$, and their entire Vrana probabilistic convex hull $U_{\mathrm{spec}}(G)$ are unconditionally upper-semicomputable ($\{(G, q) : U_{\mathrm{spec}}(G) < q\} \in \Sigma_1^0$).
   - Consequently, if $\Theta(G) = U_{\mathrm{spec}}(G)$ for all finite graphs $G$, then $\Theta(G)$ is Turing-computable; conversely, Turing uncomputability of $\Theta$ requires infinitely many graphs with a strict spectral gap $\Theta(G) < U_{\mathrm{spec}}(G)$ below every known spectral point and Vrana interpolation.
3. **81-Vertex Abelian Fuglede Spectral Non-Tile Testbed ($G_{\mathrm{Tao}, 81}$):**
   - Projecting the $6 \times 6$ Butson-Hadamard $BH(6, 3)$ core onto the zero-sum hyperplane $\mathbb{F}_3^4$ gives $G_{\mathrm{Tao}, 81} = \mathrm{Cay}(\mathbb{F}_3^4, (B_4 - B_4)\setminus\{0\})$ ($30$-regular, $\alpha = 11$) where $\vartheta, \vartheta^+, \overline{\xi}_f, O_p, \mathcal{H}_f(\cdot; \mathbb{C}), \overline{\chi}_f$, and $\mathcal{H}_f(\cdot; \mathbb{F}_p)$ ($\forall p \ge 3$) all coincide at $27/2 = 13.5$ (while group-algebra fits give $\mathcal{H}_f(\cdot; \mathbb{F}_2) \le \mathcal{H}_f(\cdot; \mathbb{F}_4) \le 15$).
   - Exact symmetry-orbit MaxSAT and local-search audits up to $k = 3$ show zero jump above $11^k$:
     - On $G_{\mathrm{Tao}, 81}^{\boxtimes 2}$ ($6{,}561$ vertices): $\mathbb{F}_3$-subspace translation quotients cap at $3^4 = 81$; exact MaxSAT over $\mathbb{Z}_{10} = \langle(\rho, \rho), (-I, -I)\rangle$ ($273$ independent orbits), skew $\mathbb{Z}_{10} = \langle(\rho, \rho^2), (-I, -I)\rangle$ ($273$ independent orbits), $D_5 \times \mathbb{Z}_2$ ($65$ orbits), and $\mathbb{Z}_5 \times \mathrm{Swap} \times \mathbb{Z}_2$ ($20$ orbits) all give exact orbit-invariant $\alpha = 121 = 11^2$; unrestricted plateau + $(1, 2)$-swap local search finds $\le 119$.
     - On $G_{\mathrm{Tao}, 81}^{\boxtimes 3}$ ($531{,}441$ vertices): exact MaxSAT over $S_3 \times D_5 \times \mathbb{Z}_2$ ($4{,}841$ total orbits, $54$ independent orbits) gives exact orbit-invariant $\alpha = 1331 = 11^3$.

## Ruled out
- **Finite-dimensional unmixed quantum NPO (Meiburg 2025):** Merged in PR #491 (`TruthMines.ShannonCapacityComputability`); evaluates to $1$ on $K_k$ in finite dimensions vs. $\ge \sqrt{k}$ in infinite dimensions, while tracial $II_1$-factor NPA collapses to $\infty$.
- **Higher Lasserre / SOS inner hierarchies & commuting tracial relaxations:** $\mathrm{Las}_1(G^{\boxtimes m})^{1/m} = \vartheta(G)$, while for $r \ge 2$, $\mathrm{Las}_r$ crosses below $\Theta(G)$ already on $C_5$ ($\mathrm{Las}_2(C_5) = 2 < \sqrt{5} = \Theta(C_5)$); commuting-operator tracial bounds $\Theta_{qc}(G) \le \mathcal{H}_{tr}(G) \le \overline{\xi}_{tr}(G)$ (Gao, Gribling & Li 2022) sit above $\Theta(G)$ and agree with $5/2$ on $C_5$. Exact SAT also confirms $\mathcal{H}(C_5^{\boxtimes 2}; \mathbb{F}_2) = 8 = \overline{\chi}(C_5^{\boxtimes 2})$.
- **Direct $\mathrm{MIP}^* = \mathrm{RE}$ binary linear-system graph transfer, Post's theorem & $\mathbf{NP} = \mathbf{coNP}$ double pinch:** Flipped halting reductions are ruled out by Post's theorem; direct halting reductions require $\Theta(G_M) < U_{\mathrm{spec}}(G_M)$ on infinitely many non-halting instances; flipped $\mathbf{NP}$-hardness gadgets require super-logarithmic first-witness delay $q^{N^*(G_\varphi, q)} = |V|^{\omega(1)}$ unless $\mathbf{NP} = \mathbf{coNP}$ (whereas at $q = 2$, $N^*(G, 2) \le \exp(O((\log v)^2))$ universally).
- **Univariate semiring inequalities, $p$-adic Schatten-$q$ norms $\Phi_{p,q}$, clique-fitting tensor ranks, and fixed-order bounded-coefficient tensor reductions:** $\mathbf{X}(\mathbb{N}[G]) = [\Theta(G), \overline{\chi}_f(G)]$ is connected; $\Phi_{p,q}$ is dominated by Vrana binomial-slice interpolation; clique-fitting tensor ranks collapse to regularized scalar minrank $\mathcal{H}_\infty$; and well-ordering of fixed-order bounded-coefficient asymptotic tensor parameters rules out representing $\Theta(\overline{C_{2m+1}} \sqcup E_{q-2}) \downarrow q^+$.

## Next
Investigate whether $\mathcal{H}_f(G_{\mathrm{Tao}, 81}; \mathbb{F}_{2^k})$ can drop below $13.5$ via non-circulant rank-$r$ representations in characteristic $2$, or whether a non-spectral upper bound (beyond $U_{\mathrm{spec}}$) exists on $G_{\mathrm{Tao}, 81}$ or smaller Paley/circulant graphs.

## Branch / PR
PR #491 (`shannon-capacity-computability`) merged; no active branch or open PR while core computability problem remains open.
