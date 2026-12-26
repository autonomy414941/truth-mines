# Sub-Half Domination Upper Bound `505 / 1024 < 1 / 2` for `5`-Token Graphs of Stars

This directory contains a pure-kernel Lean 4 formalization establishing an explicit all-$n$ polynomial upper bound and the improved asymptotic domination density upper bound

$$\frac{\gamma\big(F_5(S_n)\big)}{\binom{n}{4}} \le \frac{505}{1024} + o(1) = 0.4931640625 + o(1) < \frac{1}{2}$$

for the $5$-token graph $F_5(S_n)$ of the $(n + 1)$-vertex star $S_n = K_{1, n}$ (equivalently, the consecutive-levels hypercube subgraph $B(n; 4, 5) = G_{5, 4}$), strictly improving both the $\frac{1}{2}$ threshold (for every $n \ge 9859$) and the $\frac{5}{16} + \frac{1}{5} = \frac{41}{80} = 0.5125$ baseline obtained by combining the best-known hypergraph Turán upper bound $t(5, 4) \le \frac{5}{16}$ with an independent modulo-$n$ zero-sum $5$-set cover.

## Mathematical Context and Prior Benchmarks

For a simple graph $G = (V, E)$ and integer $k \ge 1$, the $k$-token graph $F_k(G)$ (Fabila-Monroy et al., *Graphs and Combinatorics* **28**(3), 2012, 365–380) has the $k$-element subsets of $V$ as vertices, with two $k$-subsets $A, B$ adjacent whenever $|A \triangle B| = 2$ and $A \triangle B \in E(G)$. When $G = S_n = K_{1, n}$ (`Option (Fin n)` with center `none`), Acosta Troncoso, Hernández-Cruz, and Trujillo-Negrete (*Token graphs of stars*, `arXiv:2611.11191v1`, Theorem 3.1, 2026) showed for $1 \le k \le n$ that $F_k(S_n)$ is isomorphic to the bipartite inclusion graph $B(n; k - 1, k)$ between $(k - 1)$-subsets and $k$-subsets of $[n]$, which is the middle-levels cube subgraph $G_{k, k - 1}$ studied by Kalinowski and Leck (*Discrete Applied Mathematics* **357**, 2024, 161–172; `arXiv:2311.05327v2`).

- **Status for $k = 3$ and $k = 4$**: For $k = 3$, Kalinowski and Leck (2024, Theorem 1) determined the exact domination number $\gamma(G_{3, 2}) = \binom{n}{2} - \lfloor (n + 1)^2 / 8 \rfloor = (\frac{3}{4} + o(1))\binom{n}{2}$ (settling Conjecture 7.2 of `arXiv:2611.11191v1`). The case $k = 4$ is not addressed here: Acosta Troncoso, Hernández-Cruz, and Trujillo-Negrete (`arXiv:2611.11191v1`, Theorem 4.11) proved $\gamma(F_4(S_n)) \le (\frac{17}{27} + o(1))\binom{n}{3}$, matching the lower bound conditionally on Turán's tetrahedron conjecture $\pi_4 = \frac{5}{9}$.
- **Open Problem at $k = 5$ and Prior Upper Bounds**: Closing the gap between lower and upper bounds on $\gamma(G_{k, k - 1}) = \gamma(F_k(S_n))$ for $k \ge 4$ was posed as Problem 1 in Section 4 of Kalinowski and Leck (2024); see also Section 4.5 and Conjecture 7.3 of `arXiv:2611.11191v1` (which predicts $\lim_{n \to \infty} \gamma(F_k(S_n)) / \binom{n}{k - 1} = 1 - \frac{k - 2}{k - 1}\pi_k$, equal to $1 - \frac{3}{4}\cdot\frac{11}{16} = \frac{31}{64} = \frac{496}{1024} = 0.484375$ at Giraud's conjectured $\pi_5 = \frac{11}{16}$). Prior explicit and decoupled upper bounds on $\limsup_{n \to \infty} \gamma(F_5(S_n)) / \binom{n}{4}$ are:

| Source / Method | Asymptotic Upper Coefficient for $\gamma(F_5(S_n)) / \binom{n}{4}$ | Decimal Value |
| :--- | :--- | :--- |
| Acosta Troncoso–Hernández-Cruz–Trujillo-Negrete (`arXiv:2611.11191v1`, Theorem 4.5, $k = 5$) | $1 - \frac{1}{2}\left(\frac{3}{4}\right)^3 = \frac{101}{128}$ | $0.7890625$ |
| Kalinowski–Leck (2024, Theorem 3, $r = 4$: $3\alpha^4 - 4\alpha + 1 = 0$, $\alpha \in (0, 1/2)$) | $1 - \frac{9\alpha(1 - \alpha)^2}{4}$ | $\approx 0.6823278$ |
| Fabila-Monroy–Gómez-Galicia (`arXiv:2509.16448v1`, Theorem 3.2, $k = 5 \equiv 1 \pmod 4$) | $\frac{1}{2} + \frac{1}{5 + 3} = \frac{5}{8}$ | $0.6250000$ |
| Decoupled Giraud–Sidorenko Turán system ($t(5, 4) \le \frac{5}{16}$, Sidorenko 1997, Eq. (4)) + modulo-$n$ zero-sum $5$-set cover ($\frac{1}{5}$) | $\frac{5}{16} + \frac{1}{5} = \frac{41}{80}$ | $0.5125000$ |
| **Coupled Walsh–Hadamard + $\mathrm{AGL}_1(\mathbb{F}_{16})$ zero-sum templates (this formalization)** | **$\frac{505}{1024} < \frac{1}{2}$** | **$0.4931641$** |

As noted in Section 1 of Gao, Kuang, Pikhurko, and Wang (`arXiv:2608.23967v1`, 2026), Giraud's construction $t(5, 4) \le \frac{5}{16} = 0.3125$ (Giraud 1979; Sidorenko 1995, 1997 Eq. (4)) remains the best-known upper bound on the Turán density $t(5, 4)$ of $(5, 4)$-Turán systems (against the lower bound $t(5, 4) \ge 807 / \binom{18}{4} > 0.2637$ of Markström 2009 / Sidorenko `arXiv:2009.12955`). Consequently, any decoupled argument combining a known $K_5^{(4)}$-free $4$-graph $\mathcal{H}$ with a global modulo-$n$ zero-sum cover $\mathcal{D}_5$ of all $5$-sets pays the full $\frac{1}{5}\binom{n}{4}$ covering term and cannot drop below $\frac{5}{16} + \frac{1}{5} = \frac{41}{80} = 0.5125$.

## Summary of Main Formalized Theorems

1. **Exact all-$n$ polynomial upper bound (`dominationNumber_tokenGraph_star_5_add_le`, `dominationNumber_tokenGraph_star_5_le`)**:
   For every $n \in \mathbb{N}$ (unconditionally, with $q = \lfloor n / 32 \rfloor$),
   $$\gamma\big(F_5(S_n)\big) + 816\binom{q}{4} + 720 q\binom{q}{3} + 360\binom{q}{2}^2 + 10800 q^2\binom{q}{2} + 16500 q^4 \le \binom{n}{4}.$$
2. **Standalone pure-Mathlib `Finset` all-$n$ existence theorem (`exists_star_5_token_dominating_finset_le`)**:
   For every $n \in \mathbb{N}$, there exists a $5$-uniform family $\mathcal{D}$ of subsets of `Option (Fin n)` of cardinality at most the subtracted right-hand side above such that every $5$-subset $T \subseteq \mathrm{Option}(\mathrm{Fin}\, n)$ either lies in $\mathcal{D}$ or differs from some $S \in \mathcal{D}$ by a single star-edge swap (`(symmDiff T S).card = 2 ∧ none ∈ symmDiff T S`).
3. **Asymptotic $\frac{505}{1024}$ upper bound (`eventually_dominationNumber_tokenGraph_star_5_le`)**:
   For every real $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that for all $n \ge N$,
   $$\gamma\big(F_5(S_n)\big) \le \left(\frac{505}{1024} + \varepsilon\right)\binom{n}{4}.$$
4. **Effective and standalone sub-half domination theorems (`two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge`, `eventually_two_mul_dominationNumber_tokenGraph_star_5_lt`, `eventually_exists_star_5_token_dominating_finset_lt_half`)**:
   For every $n \ge 9859$,
   $$2\,\gamma\big(F_5(S_n)\big) < \binom{n}{4}.$$

## Proof Architecture

1. **General-$k$ Isomorphism and Embedded Hypergraph Covering Reduction (`Basic.lean`)**:
   - `tokenGraphStarIso` ($1 \le k \le n$) constructs the graph isomorphism $F_k(S_n) \simeq_g B(n; k - 1, k)$, and `dominationNumber_tokenGraph_star_eq` ($1 \le k$) equates their domination numbers for all $n \in \mathbb{N}$ (handling $n < k$ directly via vacuous or singleton token configurations).
   - `dominationNumber_bipartiteInclusion_add_le_of_cliqueFree_cover` and `dominationNumber_tokenGraph_star_add_le_of_embedded_cover` ($2 \le k$) prove that for any embedding $\iota : \alpha \hookrightarrow \mathrm{Fin}\, n$, any $K_k^{(k - 1)}$-free $(k - 1)$-uniform hypergraph $\mathcal{H}$ on $\alpha$ covered by a $k$-uniform family $\mathcal{D}_k$ on $\alpha$ yields $\gamma(F_k(S_n)) + |\mathcal{H}| \le \binom{n}{k - 1} + |\mathcal{D}_k|$.
   - `gridToFinEmbedding` ($m q \le n$) embeds $\mathrm{Fin}\, m \times \mathrm{Fin}\, q \hookrightarrow \mathrm{Fin}\, n$, and `exists_star_token_dominating_finset_le` translates any upper bound $\gamma(F_k(S_n)) \le B$ into a standalone pure-Mathlib `Finset` statement.
2. **Coupled `32`-Part Walsh–Hadamard Hypergraph and `AGL_1(𝔽_{16})` Zero-Sum Templates (`WalshZeroSumDomination.lean`)**:
   - **Grid zero-sum templates (`card_templateSet`, `card_coveredFaceSetAt`)**: On $\mathrm{Fin}\, 32 \times \mathrm{Fin}\, q$ ($q \ge 1$), an occupation vector $w : \mathrm{Fin}\, 32 \to \mathbb{N}$ with $\sum_i w_i = 5$ and a singleton part $w(i_0) = 1$ defines `templateSet q w` ($5$-subsets $A$ with occupation $w$ and second-coordinate sum $\equiv 0 \pmod q$) of exact size $\prod_{i \neq i_0} \binom{q}{w_i}$, covering $w_j |\mathrm{templateSet}(q, w)|$ $4$-subsets along each active face `faceVec w j` ($j \neq i_0$, $w_j \ge 1$) for a total of $4 |\mathrm{templateSet}(q, w)|$ covered $4$-edges per template family.
   - **Symbolic $K_5^{(4)}$-freeness (`exists_face_not_isGiraudVec`)**: Partitioning $\mathrm{Fin}\, 32$ into $A = \{0, \dots, 15\}$ and $B = \{16, \dots, 31\}$ ($\mathbb{F}_2^4 \sqcup \mathbb{F}_2^4$), `isGiraudVec` selects $(3, 1)$-edges, $(1, 3)$-edges, and odd-Walsh-dot-product $(2, 2)$-edges. Rather than brute-forcing $\binom{36}{5} = 376{,}992$ occupation multisets, `exists_face_not_isGiraudVec` proves symbolically for every $u : \mathrm{Fin}\, 32 \to \mathbb{N}$ with $\sum_i u_i = 5$ that at least one occupied part $j$ satisfies `isGiraudVec (faceVec u j) = false` via the exact parity identity $\sum_{x \in A} u(x)\,\mathrm{walshDot}(\mathrm{faceVec}(u, x)) = 2\,\mathrm{walshDot}(u) \equiv 0 \pmod 2$ on $(3, 2)$-vectors (and symmetrically on $(2, 3)$-vectors).
   - **$\mathrm{AGL}_1(\mathbb{F}_{16})$-equivariant certificate engine (`isGiraudVec_actVec`, `validCerts_all`, `exists_giraud_walsh_cover_grid`)**: The $240$-element affine group $\mathrm{AGL}_1(\mathbb{F}_{16})$ acts by $u \mapsto L_1^k u \oplus a$ on $A$ and contragrediently by $v \mapsto R_1^k v$ on $B$, preserving `isGiraudVec` (`isGiraudVec_actVec`). Using carry-free base-$8$ multiset codes (`octCodeList`, `octCodeVec_eq_iff`) and depth-$8$ binary-tree group lookup tables, pure-kernel `decide` theorems (with zero `maxHeartbeats` or `maxRecDepth` overrides) certify `63` canonical orbit generators (`giraud63Certs`, `9,732` templates total: `272` of shape $(4, 1)$, `240` of shape $(3, 1, 1)$, `120` of shape $(2, 2, 1)$, `3,600` of shape $(2, 1, 1, 1)$, and `5,500` of shape $(1, 1, 1, 1, 1)$) whose active faces partition all `176` Walsh–Giraud face orbits without collision. Thus $|\mathcal{H}| = 4|\mathcal{D}_5|$ and $|\mathcal{H}| - |\mathcal{D}_5| = 3|\mathcal{D}_5| = 22{,}144\, q^4 - O(q^3) = (\frac{519}{1024} - o(1))\binom{32q}{4}$, leaving $\gamma(F_5(S_n)) \le (\frac{505}{1024} + o(1))\binom{n}{4}$.

## Module Structure and Key Declarations

| Module | Key Declarations | Mathematical Role |
| :--- | :--- | :--- |
| `Statement.lean` | `IsDominatingSet`, `dominationNumber`, `tokenGraph`, `starGraph`, `Claim.*` | Core graph/domination definitions and all seven headline `Claim.*` propositions. |
| `Solution.lean` | `dominationNumber_tokenGraph_star_5_add_le`, `dominationNumber_tokenGraph_star_5_le`, `exists_star_5_token_dominating_finset_le`, `eventually_dominationNumber_tokenGraph_star_5_le`, `two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge`, `eventually_two_mul_dominationNumber_tokenGraph_star_5_lt`, `eventually_exists_star_5_token_dominating_finset_lt_half` | Public theorem entry points matching `Claim.*` (proved in `WalshZeroSumDomination.lean`). |
| `Basic.lean` | `IsDominatingSet`, `dominationNumber`, `tokenGraph`, `starGraph`, `bipartiteInclusionGraph`, `tokenGraphStarIso`, `dominationNumber_tokenGraph_star_eq`, `dominationNumber_bipartiteInclusion_add_le_of_cliqueFree_cover`, `dominationNumber_tokenGraph_star_add_le_of_embedded_cover`, `gridToFinEmbedding`, `starToken_adj_iff_symmDiff`, `exists_star_token_dominating_finset_le` | Isomorphism $F_k(S_n) \simeq_g B(n; k - 1, k)$, general-$k$ embedded $K_k^{(k - 1)}$-free hypergraph covering bound, grid embedding, and pure-Mathlib `Finset` translation. |
| `WalshZeroSumDomination.lean` | `templateSet`, `card_templateSet`, `coveredFaceSetAt`, `card_coveredFaceSetAt`, `isGiraudVec`, `exists_face_not_isGiraudVec`, `isGiraudVec_actVec`, `giraud63Certs`, `validCerts_all`, `exists_giraud_walsh_cover_grid`, `dominationNumber_tokenGraph_star_5_add_le`, `dominationNumber_tokenGraph_star_5_le`, `exists_star_5_token_dominating_finset_le`, `eventually_dominationNumber_tokenGraph_star_5_le`, `two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge`, `eventually_two_mul_dominationNumber_tokenGraph_star_5_lt`, `eventually_exists_star_5_token_dominating_finset_lt_half` | $32$-part Walsh–Hadamard $K_5^{(4)}$-freeness, $\mathrm{AGL}_1(\mathbb{F}_{16})$-equivariant `63`-orbit zero-sum cover, exact all-$n$ polynomial upper bound, $\frac{505}{1024}$ asymptotic bound, and strict $< \frac{1}{2}$ domination for $n \ge 9859$. |

## References

1. Emmanuel Acosta Troncoso, César Hernández-Cruz, and Ana Trujillo-Negrete, *Token graphs of stars*, `arXiv:2611.11191v1` (2026), <https://arxiv.org/abs/2611.11191>.
2. Thomas Kalinowski and Uwe Leck, *Independent domination in the graph defined by two consecutive levels of the $n$-cube*, Discrete Applied Mathematics **357** (2024), 161–172, <https://doi.org/10.1016/j.dam.2024.05.028> (`arXiv:2311.05327v2`).
3. Ruy Fabila-Monroy and Sergio Gerardo Gómez-Galicia, *Domination number of Token Graphs*, `arXiv:2509.16448v1` (2025), <https://arxiv.org/abs/2509.16448>.
4. Guy Giraud, *Sur le problème de Goodman pour les quadrangles et la majoration des nombres de Ramsey*, C. R. Acad. Sci. Paris Sér. A–B **289** (1979), A85–A87.
5. Alexander Sidorenko, *What we know and what we do not know about Turán numbers*, Graphs and Combinatorics **11**(2) (1995), 179–199, <https://doi.org/10.1007/BF01929486>.
6. Alexander Sidorenko, *Upper Bounds for Turán Numbers*, Journal of Combinatorial Theory, Series A **77**(1) (1997), 134–147, <https://doi.org/10.1006/jcta.1996.2727>.
7. Jun Gao, Peiru Kuang, Oleg Pikhurko, and Yan Wang, *An improved bound on the minimum size of Turán $(r + 1, r)$-systems*, `arXiv:2608.23967v1` (2026), <https://arxiv.org/abs/2608.23967>.
8. Ruy Fabila-Monroy, David Flores-Peñaloza, Clemens Huemer, Ferran Hurtado, Jorge Urrutia, and David R. Wood, *Token graphs*, Graphs and Combinatorics **28**(3) (2012), 365–380, <https://doi.org/10.1007/s00373-011-1055-9>.
