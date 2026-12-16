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
   - Thus general computability of $\Theta$ is unconditionally equivalent to computability of $\Theta$ on Cayley graphs of $S_n$ (where all asymptotic spectrum points evaluate at the uniform measure and behave log-affinely under Vrana convex combinations).
2. **81-Vertex Abelian Fuglede Spectral Non-Tile Testbed ($G_{\mathrm{Tao}, 81}$):**
   - Projecting the $6 \times 6$ Butson-Hadamard $BH(6, 3)$ core onto the zero-sum hyperplane $\mathbb{F}_3^4$ yields a $6$-element spectral non-tile $B_4 \subset \mathbb{F}_3^4$ and $30$-regular Cayley graph $G_{\mathrm{Tao}, 81} = \mathrm{Cay}(\mathbb{F}_3^4, (B_4 - B_4)\setminus\{0\})$ with $\alpha(G_{\mathrm{Tao}, 81}) = 11$, while $P(x,y) = 1 - \sum_{k=1}^5 (x_k - y_k)^2 \bmod 3$ has exact $\mathbb{F}_3$-rank $6$ on $\overline{G_{\mathrm{Tao}, 81}}$, pinning $\vartheta, \vartheta^+, \overline{\xi}_f, O_p, \mathcal{H}_f(\cdot; \mathbb{C}), \overline{\chi}_f$, and $\mathcal{H}_f(\cdot; \mathbb{F}_p)$ for all odd primes $p \ge 3$ to the half-integer $27/2 = 13.5$.
   - Testing whether non-linear / symmetry-orbit codes in $G_{\mathrm{Tao}, 81}^{\boxtimes k}$ jump strictly above $11^k$ toward $13.5^k$, or whether $\Theta(G_{\mathrm{Tao}, 81}) < 13.5$ breaks the known spectral envelope.

## Ruled out
- **Finite-dimensional unmixed quantum NPO (Meiburg 2025):** Merged in PR #491 (`TruthMines.ShannonCapacityComputability`); evaluates to $1$ on $K_k$ in finite dimensions vs. $\ge \sqrt{k}$ in infinite dimensions, while tracial $II_1$-factor NPA collapses to $\infty$.
- **Direct $\mathrm{MIP}^* = \mathrm{RE}$ binary linear-system graph transfer:** Quantum perfection ($\alpha_* = k$) does not lift classical $\Theta$ ($E_7$: $\Theta = 7 < 9 = \Theta_*$; $E_8$: $\Theta \le 9 < 15 = \Theta_*$), and non-halting instances remain pinned by $\vartheta = m_{\mathrm{cl}} \in \mathbf{P}$.
- **Post's theorem & $\mathbf{NP} = \mathbf{coNP}$ double pinch:** Flipped halting reductions ($M \downarrow \implies \Theta(G_M) \le q_M$) are impossible by Post's theorem; direct halting reductions require infinitely many non-halting graphs with $\Theta(G_M) < U_{\mathrm{all}}(G_M)$; flipped $\mathbf{NP}$-hardness gadgets (such as $E_7 + (H_\varphi \sqcup E_4)$ via Peeters' $\mathbb{F}_2$-minrank) require super-logarithmic first-witness delay $q^{N^*(G_\varphi, q)} = |V|^{\omega(1)}$ unless $\mathbf{NP} = \mathbf{coNP}$ (whereas at $q = 2$, $N^*(G, 2) \le \exp(O((\log v)^2))$ universally via induced odd anti-holes and Zhu 2025).
- **Univariate semiring inequalities, $p$-adic Schatten-$q$ norms $\Phi_{p,q}$, clique-fitting 3-tensor slice rank, and fixed-order tensor reductions:** $\mathbf{X}(\mathbb{N}[G]) = [\Theta(G), \overline{\chi}_f(G)]$ is always a connected interval (no univariate $P(G) \le_{\mathcal{G}} Q(G)$ beats $\overline{\chi}_f(G)$); $\Phi_{p,q} \in \Delta$-subadditive/submultiplicative bridges $\operatorname{char} 0$ and $\operatorname{char} p$ but is dominated by Vrana binomial-slice interpolation on disjoint unions and stays at $\mathcal{H}_f$ on $C_{2k+1}$ and $F_4$; clique-fitting 3-tensor asymptotic slice rank fails to beat $\mathcal{H}_f$; and well-ordering of fixed-order bounded-coefficient asymptotic tensor rank/slice-rank/subrank (`arXiv:2411.15789`) rules out representing $\Theta(G)$ via fixed-order bounded-coefficient tensors since $\Theta(\overline{C_{2m+1}} \sqcup E_{q-2}) \downarrow q^+$ strictly from above.

## Next
Run exact symmetry-orbit MaxSAT (`RC2`) on $G_{\mathrm{Tao}, 81}^{\boxtimes 2}$ and analyze characteristic-$2$ fractional Haemers / outer dual hierarchy convergence criteria on symmetric-group and abelian Cayley graphs.

## Branch / PR
PR #491 (`shannon-capacity-computability`) merged; no active branch or open PR while core computability problem remains open.
