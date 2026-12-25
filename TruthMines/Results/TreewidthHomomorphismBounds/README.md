# `log n`-Free `2^{O_k(n^{k-1})}` Witness-Order Upper Bounds for Bounded-Treewidth Homomorphism Distinguishability

Machine-checked, self-contained Lean 4 formalization establishing `log n`-free exponential upper bounds $|V(H)| \le k^{12 n^{k-1}} = 2^{(12 \log_2 k) n^{k-1}} = 2^{O_k(n^{k-1})}$ across all dimensions $k \ge 2$ on the minimum order of a graph $H$ of treewidth at most $k$ witnessing $k$-dimensional Weisfeiler–Leman ($k$-WL) distinguishability (`TruthMines.Results.TreewidthHomomorphismBounds`).

## Background and Closest Prior Results

By the qualitative equivalence of Zdeněk Dvořák (*Journal of Graph Theory* **64**(4):330–342, 2010) and Holger Dell, Martin Grohe, and Gaurav Rattan (*ICALP 2018*, LIPIcs vol. 107, Art. 40), two finite simple graphs (or vertex-colored simple graphs) $G_1, G_2$ are distinguished by $k$-WL if and only if $\operatorname{hom}(H, G_1) \neq \operatorname{hom}(H, G_2)$ for some graph $H$ of treewidth at most $k$.

Prior quantitative bounds on the minimum witnessing graph order $|V(H)|$ for input graphs of order at most $n$ are:

- **Tim Seppelt** (*MFCS 2024*, LIPIcs vol. 306, Art. 82, Theorem 13; `arXiv:2402.08989`): stabilized linear spans of $(k + 1)$-labelled homomorphism tensors in $\mathbb{R}^{V(G_1)^{k+1} \cup V(G_2)^{k+1}}$ across states of a finite $(k + 1)$-recognizability index $C$ (depending only on $k$) to prove $|V(H)| \le \max\{(k + 1)^{2 C n^{k+1}}, 2 C n^{k+1}\} = 2^{O_k(n^{k+1})}$.
- **Moritz Lichter and Harry Vinall-Smeeth** (`arXiv:2611.03579`, November 2, 2026, Theorems 1 and 85): proved an exponential lower bound of $2^{\Omega(n^{k/2})}$ (across infinitely many graph orders $\Theta(n)$) for **uncolored** simple graphs for every fixed $k \ge 3$.
- **Radu Curticapean, Mingjun Liu, Daniel Neuen, and Tim Seppelt** (*"Lower Bounds for the Weisfeiler–Leman Algorithm via Implicit Parity Systems"*, Lax Lean Archive `lax-119563`, draft, November 21, 2026): combined the $O_k(n^{k-1})$ $k$-WL stabilization bound of Simon Döring and Daniel Neuen (`arXiv:2609.17364`, September 2026) with per-round polynomial indicator interpolation (`Lax119563.WitnessFromRounds`) to prove $|V(H)| \le 2^{O_k(n^{k-1} \log n)}$ for both **vertex-colored** (`Lax119563.WitnessUpperBound`) and **uncolored** (`Lax119563.UncoloredWitnessUpperBound`) graphs for all $k \ge 2$, alongside a $2^{\Omega_k(n^{k-1})}$ lower bound across arbitrarily large orders $n$ (`∀ n₀, ∃ n ≥ n₀`) for **vertex-colored** graphs for every fixed $k \ge 3$ (`Lax119563.WitnessLowerBound`), with a $\log n$ factor separating the stated upper- and lower-bound exponents.

## Main Results

In `Statement.lean` / `Solution.lean` (proved via `TreewidthHomEquivalence.lean`), we remove the $\log n$ factor in the exponent completely across all dimensions $k \ge 2$ for both vertex-colored (`ColoredGraph`) and uncolored (`SimpleGraph`) finite simple graphs $G_1, G_2$ with $|V(G_1)|, |V(G_2)| \le n$, proving `twLogFreeWitnessBound n k = k ^ (12 * n ^ (k - 1))`:

1. **Vertex-Colored Graphs ($k \ge 2$)** (`coloredKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le`, `coloredPureKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le`):
   $$k\text{-WL distinguishes } G_1, G_2 \iff \exists H \text{ of treewidth } \le k \text{ with } |V(H)| \le k^{12 n^{k-1}} \text{ and } \operatorname{hom}_{\mathrm{col}}(H, G_1) \neq \operatorname{hom}_{\mathrm{col}}(H, G_2).$$
   - For every fixed $k \ge 3$, $|V(H)| \le k^{12 n^{k-1}} = 2^{O_k(n^{k-1})}$ removes the $\log n$ factor of `Lax119563.WitnessUpperBound` and matches the $2^{\Omega_k(n^{k-1})}$ colored lower bound of `Lax119563.WitnessLowerBound` up to a $k$-dependent constant factor in the exponent across infinitely many graph orders $n$.
   - At $k = 2$ (where `Lax119563.WitnessLowerBound` does not apply), this improves the colored upper bound from $2^{O(n \log n)}$ to $|V(H)| \le 2^{12 n} = 2^{O(n)}$.
2. **Uncolored Simple Graphs ($k \ge 2$)** (`kwlDistinguishable_iff_exists_treewidth_hom_ne_le`, `pureKwlDistinguishable_iff_exists_treewidth_hom_ne_le`):
   $$k\text{-WL distinguishes } G_1, G_2 \iff \exists H \text{ of treewidth } \le k \text{ with } |V(H)| \le k^{12 n^{k-1}} \text{ and } \operatorname{hom}(H, G_1) \neq \operatorname{hom}(H, G_2).$$
   - Improves both `Lax119563.UncoloredWitnessUpperBound` ($2^{O_k(n^{k-1} \log n)}$) and Seppelt (*MFCS 2024*, Theorem 13: $2^{O_k(n^{k+1})}$) to $k^{12 n^{k-1}} = 2^{O_k(n^{k-1})}$ (giving $2^{12 n} = 2^{O(n)}$ at $k = 2$).
   - Relative to the uncolored lower bounds of Lichter and Vinall-Smeeth (`arXiv:2611.03579`, Theorems 1 and 85: $2^{\Omega(n^{k/2})}$ for every fixed $k \ge 3$ on infinitely many orders), this narrows the uncolored exponent range for every fixed $k \ge 3$ from $[n^{k/2},\, n^{k-1} \log n]$ to $[n^{k/2},\, n^{k-1}]$.
3. **`k`-WL Model Fidelity**:
   Both the $(k + 1)$-extension-augmented formulation (`coloredKwlColor` / `kwlColor`) and the standard pure tuple-replacement formulation (`coloredPureKwlColor` / `pureKwlColor`, as in Immerman–Lander 1990, Simon Döring & Daniel Neuen `arXiv:2609.17364`, and `lax-119563`) are formalized with exact round-by-round distinguishability equivalence for all $k \ge 2$.

## Key Proof Idea: Direct $C^*$-Subspace Closure Bypass

The two prior upper-bound mechanisms incur complementary overheads: Seppelt (*MFCS 2024*, Theorem 13) stabilizes linear spans of $(k + 1)$-labelled homomorphism tensors directly (avoiding an $n$-dependent base), but bounds the chain length by the ambient vector-space dimension $2 C n^{k+1}$, yielding $2^{O_k(n^{k+1})}$; conversely, Curticapean, Liu, Neuen, and Seppelt (`lax-119563`) reduce the step count to $O_k(n^{k-1})$ via combinatorial $k$-WL stabilization rounds, but apply polynomial indicator interpolation (`Lax119563.WitnessFromRounds`, $\nu_{r+1} = (M - 1)(1 + k \nu_r)$ with $M = |V(G_1)|^k + |V(G_2)|^k \le 2 n^k$) at **every intermediate round**, multiplying witness order by $\Theta_k(n^k)$ per round and incurring the $\log n$ factor in $2^{O_k(n^{k-1} \log n)}$.

Instead, for equal-order graphs $|V_1| = |V_2| = m_0 \ge 2$ (with unequal-order and $m_0 \le 1$ pairs separated by $1$-vertex graphs), `SubspaceClosureBound.lean` evolves a chain of $\mathbb{C}$-linear subspaces $W(0) \subset W(1) \subset \dots \subset W(\ell) \subseteq \mathbb{C}^{V_1^k \sqcup V_2^k}$ realized by $\mathbb{C}$-linear combinations of $k$-labelled width-$\le k$ colored graphs with unlabelled internal vertex budget $U(0) = U(1) = 0$ and $U(s + 1) = k \cdot U(s) + 1$ (so $k + U(s) \le k^s$ for $s \ge 1$, with base $k$ independent of $n$):

1. Each step closes simultaneously under parallel boundary gluing (Hadamard multiplication, $U \mapsto 2U \le kU + 1$), 2D slice matrix multiplication on the last two coordinates $(k - 2, k - 1)$ ($U \mapsto 2U + 1 \le kU + 1$), $k$-multilinear WL neighbor aggregation ($U \mapsto kU + 1$), and last-two-coordinate conjugate transposition ($U \mapsto U$).
2. Under currying into $\operatorname{Fin}(2 m_0^{k-2}) \to \operatorname{Mat}_{m_0}(\mathbb{C})$, $W(0), \dots, W(\ell)$ up to the least stabilization step $W(\ell + 1) = W(\ell)$ forms a strict $*$-subspace squaring sequence (`IsStarSubspaceSeq`). By `CStarSequenceBound.lean` (`starLambda_pi_add_one_le` and `starLambda_matrix_le`), $\ell + 1 \le 2 m_0^{k-2}(6(m_0 - 1) + 1) \le 12 m_0^{k-1}$, hence $\ell \le 12 n^{k-1}$.
3. Only **after** stabilization $W(\ell + 1) = W(\ell)$ — where $W(\ell)$ is already a unital Hadamard subalgebra closed under $k$-ary neighbor aggregation — degree-$m_0$ univariate Lagrange polynomials over $\{0, \dots, m_0\}$ recover every round-$t$ pure $k$-WL color-class indicator inside $W(\ell)$ at **zero** extra cost in $\ell$ or $U(\ell)$. Linearity of $\operatorname{hom}_{\mathrm{col}}(\cdot, G_1) - \operatorname{hom}_{\mathrm{col}}(\cdot, G_2)$ extracts a single witnessing graph of treewidth $\le k$ and order $\le k + U(\ell) \le k^\ell \le k^{12 n^{k-1}}$.

## Module Map

- `Statement.lean`: Public graph, treewidth, and `k`-WL definitions together with closed `Claim.*` propositions.
- `Solution.lean`: Public theorems discharging every `Claim.*` proposition in `Statement.lean`.

- `Defs.lean`: `homCount`, `coloredHomCount`, `TreeDecomposition`, `HasTreewidthAtMost`, `kwlColor` / `pureKwlColor`, `coloredKwlColor` / `coloredPureKwlColor`, round-by-round equivalences ($k \ge 2$), uncolored-to-colored embedding `ColoredGraph.ofSimpleGraph`, and `twLogFreeWitnessBound`.
- `CStarSequenceBound.lean`: self-contained complex matrix $*$-subalgebra Wedderburn block embedding, finite direct-product subadditivity (`starLambda_prod_le`, `starLambda_pi_add_one_le` for nonempty `Fin q`), and the linear matrix $*$-subspace length bound `starLambda_matrix_le : starLambda (Matrix (Fin m) (Fin m) ℂ) ≤ 6 * (m - 1)` following Simon Döring and Daniel Neuen (`arXiv:2609.17364`).
- `SubspaceClosureBound.lean`: $m$-labelled width-$\le k$ colored graphs (`ColoredRootedTWGraph`), boundary gluing, coordinate lifting, last-label forgetting, the direct $C^*$-subspace closure chain `wlChain`, post-stabilization Lagrange indicator recovery (`pureColorInd_mem_of_closed`), and the forward witness theorems `exists_colored_treewidth_witness_of_pureDistinguishable`, `exists_colored_treewidth_witness_of_distinguishable`, and `exists_uncolored_treewidth_witness_of_distinguishable`.
- `HomomorphismSoundness.lean`: converse soundness theorems `coloredHomCount_eq_of_not_coloredKwlDistinguishable` and `homCount_eq_of_not_kwlDistinguishable` ($k \ge 1$) via well-founded tree-decomposition leaf pruning and single-bag vertex elimination.
- `TreewidthHomEquivalence.lean`: public entry point combining forward witness extraction and converse soundness into the main $\log n$-free `↔` theorems.
