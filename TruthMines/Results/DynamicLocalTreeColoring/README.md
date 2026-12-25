# Impossibility of $O(1)$-Locality `dynamic-LOCAL` 3-Coloring of Unrooted Trees

This module negatively resolves Jukka Suomela's open problem on incremental `dynamic-LOCAL`
vertex coloring of unrestricted-degree unrooted trees
([*Open problems related to locality in distributed graph algorithms*](https://jukkasuomela.fi/open/),
section *Dynamic-LOCAL and online-LOCAL models — Vertex coloring*, updated October 9, 2026:
*"Can we find a 3-coloring in unrooted trees with locality $O(1)$ in `dynamic-LOCAL`?"*),
establishing an explicit $\Omega(\log^* n)$ iterated-exponential tower lower bound on the
locality radius $T$ (`n < exp2Tower (T + 2)`). Because the adversarial pairing construction
attaches up to $\operatorname{exp2Tower}(T) + 1$ children to a root, the constructed trees have
maximum degree growing with $T$; bounded-degree unrooted trees (such as $\Delta = 3$) and the
gap between $\Omega(\log^* n)$ and $O(\log n)$ remain open.

## Model and Statement Fidelity

Following [Akbari, Eslami, Lievonen, Melnyk, Särkijärvi, and Suomela, *ICALP 2023*, §2, pp. 7–8 (`arXiv:2109.06593v4`)](https://doi.org/10.4230/LIPIcs.ICALP.2023.10)
and [Bourreau, Casagrande, Göttlicher, and Karunattillam, `arXiv:2610.19710` (Oct 2026), §2](https://arxiv.org/abs/2610.19710),
an execution of an incremental `dynamic-LOCAL` algorithm of locality $T \in \mathbb{N}$ on an
$n$-vertex universe `Fin n` starts from the empty graph $G_0 = (\emptyset, \emptyset)$
([`DynamicForestState.empty`](Statement.lean)) and proceeds through single-element adversarial
additions $G_0, G_1, \dots, G_m$ ([`ForestStep`](Statement.lean), [`ForestHistory`](Statement.lean)):

* **`addVertex v`**: activates one new isolated vertex $v \notin V(G_{i-1})$.
* **`addEdge u w`**: inserts one new undirected edge $\{u, w\}$ between existing active
  vertices $u, w \in V(G_{i-1})$ preserving acyclicity (`IsAcyclic`).

At each step $i$, the algorithm maintains a proper 3-coloring $L_i : V(G_i) \to \operatorname{Fin} 3$
([`IsProperThreeColoring`](Statement.lean)) using **centralized global knowledge** of $n$, all vertex
identifiers, and the entire causal modification history $G_0, \dots, G_i$, subject only to the
`dynamic-LOCAL` stability rule: every previously active vertex $v \in V(G_{i-1})$ whose
radius-$T$ induced neighborhood is unchanged ($G_i[B_{G_i}(v, T)] = G_{i-1}[B_{G_{i-1}}(v, T)]$,
formalized by [`NeighborhoodUnchanged`](Statement.lean)) must keep its previous color
$L_i(v) = L_{i-1}(v)$. Because $G_{i-1} \subseteq G_i$ is a subgraph on a finite vertex set with
$B_{G_{i-1}}(v, T) \subseteq B_{G_i}(v, T)$ and
$E(G_{i-1}[B_{G_{i-1}}(v, T)]) \subseteq E(G_i[B_{G_i}(v, T)])$, labeled induced-subgraph
equality $G_i[B_{G_i}(v, T)] = G_{i-1}[B_{G_{i-1}}(v, T)]$ and abstract rooted-ball isomorphism
$G_i[B_{G_i}(v, T)] \cong G_{i-1}[B_{G_{i-1}}(v, T)]$ coincide identically (equal finite vertex
and edge counts force subgraph equality).

To guarantee full fidelity to connected unrooted trees (rather than merely disconnected forests),
[`DynamicLocalConnectedTreeAlg`](Statement.lean) restricts the algorithm's obligation exclusively to
causal histories `P` satisfying [`ForestHistory.ExtendsToUnrootedTree`](Statement.lean)—those
completable via further valid vertex and edge additions to a single connected $n$-vertex
unrooted tree (`Q.state.verts = Finset.univ ∧ Q.state.graph.IsTree`).

## Main Theorems

Define the iterated base-$2$ exponential tower ([`exp2Tower`](Statement.lean)) by
$\operatorname{exp2Tower}(0) = 8$ and
$\operatorname{exp2Tower}(k + 1) = 2^{\operatorname{exp2Tower}(k)}$.

* [`exists_tree_completion`](Solution.lean): for every $n > 0$, every valid incremental forest
  history `P : ForestHistory n` satisfies `P.ExtendsToUnrootedTree` (activating all remaining
  vertices in `Fin n` and linking disconnected tree components into a single spanning unrooted
  tree). Thus causal prefixes of connected $n$-vertex unrooted trees coincide with arbitrary
  incremental forest histories on `Fin n`.
* [`nonempty_dynamicLocalThreeColorAlg_self`](Solution.lean): **model satisfiability / non-vacuity
  witness** proving that for every $n \in \mathbb{N}$, locality radius $T = n$ admits a valid
  `dynamic-LOCAL` 3-coloring (in fact `{0, 1}` component-flipping 2-coloring) algorithm on all
  $n$-vertex dynamic forests and connected unrooted trees.
* [`dynamic_tree_three_coloring_tower_lower_bound`](Solution.lean): for all $n > 0$ and $T \in \mathbb{N}$,
  if `Nonempty (DynamicLocalConnectedTreeAlg n T)`, then
  $$n < \operatorname{exp2Tower}(T + 2),$$
  yielding an explicit $T \ge \Omega(\log^* n)$ locality lower bound on connected $n$-vertex
  unrooted trees.
* [`no_constant_locality_dynamic_tree_three_coloring`](Solution.lean): for every constant locality
  radius $T \in \mathbb{N}$, setting $N = \operatorname{exp2Tower}(T + 2) > 0$, both
  `DynamicLocalConnectedTreeAlg n T` and `DynamicLocalThreeColorAlg n T` are empty for all
  $n \ge N$.

## Comparison with Existing Results and Scope

* **Akbari et al. (*ICALP 2023*) and Bourreau et al. (`arXiv:2610.19710`, Oct 2026):**
  Akbari et al. (§3) showed that `online-LOCAL` can simulate `dynamic-LOCAL`
  ($\text{dynamic-LOCAL} \subseteq \text{online-LOCAL}$, so `online-LOCAL` lower bounds carry
  over to `dynamic-LOCAL`, whereas `online-LOCAL` upper bounds do not automatically lift to
  `dynamic-LOCAL`). They established $O(1)$-locality 3-coloring in `dynamic-LOCAL` for paths
  and cycles (§5), $O(1)$-locality 3-coloring in `online-LOCAL` for *rooted* regular trees, and
  $O(\log n)$-locality 3-coloring in `online-LOCAL` for bipartite graphs (including unrooted
  trees). Bourreau et al. recently proved a matching $O(\log n)$-locality `dynamic-LOCAL`
  3-coloring upper bound for arbitrary bipartite graphs without degree bounds. Neither work
  established any super-constant lower bound on acyclic graphs in `dynamic-LOCAL`.
* **Chang et al. (*PODC 2024*, `arXiv:2312.01384`) and Dhar et al. (*OPODIS 2024*, `arXiv:2409.13795`):**
  Chang et al. proved an $\Omega(\log n)$ `online-LOCAL` (hence `dynamic-LOCAL`) lower bound for
  3-coloring 2D grids via topological winding around grid cycles, which does not apply to
  acyclic trees. Dhar et al. classified LCL problems on trees across distributed models while
  leaving the sub-logarithmic vs. logarithmic complexity of 3-coloring unrooted trees in
  `dynamic-LOCAL` and `online-LOCAL` open.
* **Coiteux-Roy et al. (*STOC 2024*) and Fraigniaud, Magniez, and Ziccardi (`arXiv:2607.04852`, Jul 2026):**
  Coiteux-Roy et al. proved an $\Omega(\log n)$ lower bound for 3-coloring unrooted trees in the
  `non-signaling` / `quantum-LOCAL` model, which is incomparable with `dynamic-LOCAL` (for
  example, 3-coloring 2D grids takes $O(\log n)$ in `dynamic-LOCAL` vs. $\Omega(\sqrt{n})$ in
  `non-signaling`). Fraigniaud et al. used growing-degree $\Delta$-ary trees to obtain an
  $\Omega(\log^* n)$ bound for quantum 3-coloring of *rooted* trees; in contrast, in
  `dynamic-LOCAL` with root-to-root edge insertions between unrooted tree components, our lower
  bound rules out $O(1)$ locality on general (unrestricted-degree) unrooted trees.
* **Remaining open refinements:** Because the adversarial pairing below attaches up to
  $|\mathrm{RawProfile}(T)| + 1 \le \operatorname{exp2Tower}(T) + 1$ children to a root, the
  constructed unrooted trees have maximum degree growing with $T$. Whether bounded-degree
  unrooted trees (such as subcubic trees with $\Delta = 3$) admit $O(1)$-locality 3-coloring in
  `dynamic-LOCAL`, and whether the true asymptotic locality on general unrooted trees is
  $\Theta(\log^* n)$ or $\Theta(\log n)$, remain open.

## Proof Architecture ([`ForestLemmas.lean`](ForestLemmas.lean), [`DiagonalShift.lean`](DiagonalShift.lean))

1. **Forest-to-Tree Reduction and Locality Stability (`ForestLemmas.lean`):**
   Adding an edge $\{u, w\}$ between unreachable active vertices preserves acyclicity
   (`sup_singleEdgeGraph_isAcyclic`, `addEdgeOfNotReach`), and every active vertex $v$ outside
   $B_S(u, T) \cup B_S(w, T)$ satisfies `NeighborhoodUnchanged T S s.apply v`
   (`neighborhoodUnchanged_addEdge`) because any walk in $S \cup \{\{u, w\}\}$ traversing
   $\{u, w\}$ yields a strictly shorter prefix walk in $S$ reaching $u$ or $w$. Given any
   `DynamicLocalConnectedTreeAlg n T` ($n > 0$), `exists_tree_completionImpl` lifts it directly
   to a total `DynamicLocalThreeColorAlg n T`.

2. **Recursive Colorless-Interior Profiles and Self-Referential Non-Membership (`DiagonalShift.lean`):**
   Define `RawProfile 0 := Fin 3` ($|\mathrm{RawProfile}(0)| = 3 \le 8 = \operatorname{exp2Tower}(0)$)
   and `RawProfile (k + 1) := Finset (RawProfile k)` ($|\mathrm{RawProfile}(k)| \le \operatorname{exp2Tower}(k)$).
   On an inductively constructed rooted tree `t : RTree n` (`single r` or `attach t₁ t₂`, rooted
   at `t₁.root`), define its depth-$k$ colorless-interior profile $P_k(\mathrm{col}, t) \in \mathrm{RawProfile}(k)$
   (`RTree.profile`) by:
   * $P_0(\mathrm{col}, t) = \mathrm{col}(t.\mathrm{root})$,
   * $P_{k+1}(\mathrm{col}, \mathrm{single}(r)) = \emptyset$,
   * $P_{k+1}(\mathrm{col}, \mathrm{attach}(t_1, t_2)) = \{P_k(\mathrm{col}, t_2)\} \cup P_{k+1}(\mathrm{col}, t_1)$.

   Thus $x \in P_{m+1}(\mathrm{col}, t)$ holds if and only if $x = P_m(\mathrm{col}, u)$ for
   some direct child subtree $u$ attached to $t$'s root (`RTree.mem_profileSet_iff`).
   **Diagonal Shift Theorem (`RTree.profile_not_mem_succ`)**: for every depth $k \in \mathbb{N}$
   and every properly 3-colored tree $t$,
   $$P_k(\mathrm{col}, t) \notin P_{k+1}(\mathrm{col}, t).$$
   * *Base $k = 0$*: every direct child $u$ of $t$ is adjacent to $t.\mathrm{root}$, so
     $\mathrm{col}(t.\mathrm{root}) \neq \mathrm{col}(u.\mathrm{root})$.
   * *Step $k + 1$*: if $P_{k+1}(\mathrm{col}, t) \in P_{k+2}(\mathrm{col}, t)$, some direct
     child subtree $u$ of $t$ satisfies $P_{k+1}(\mathrm{col}, u) = P_{k+1}(\mathrm{col}, t)$.
     Since $u$ is a direct child of $t$, $P_k(\mathrm{col}, u) \in P_{k+1}(\mathrm{col}, t) = P_{k+1}(\mathrm{col}, u)$,
     contradicting the inductive hypothesis on $u$.

3. **Pairwise-Disjoint Component Round Invariant (`pair_same_profile_batch`, `execute_pairing_rounds`):**
   Set $R = T + 1$. When two disjoint closed tree components $t_1, t_2$ in a common history $P$
   satisfy $P_{T+1}(\mathrm{col}, t_1) = P_{T+1}(\mathrm{col}, t_2)$ and are linked by
   $\{t_1.\mathrm{root}, t_2.\mathrm{root}\}$ to form $P' = P.\mathrm{snoc}(s)$ with coloring
   $\mathrm{col}'$:
   * Every vertex in `atDepth tᵢ (T + 1)` has unique acyclic path distance $T + 1 > T$ from
     $t_i.\mathrm{root}$ and is unreachable from the other root (`not_withinDist_root_of_atDepth_succ`),
     so its color is frozen and $P_{T+1}(\mathrm{col}', t_i) = P_{T+1}(\mathrm{col}, t_i)$ for
     $i \in \{1, 2\}$.
   * Applying `profile_not_mem_succ` to $t_2$ under $\mathrm{col}'$ gives
     $P_T(\mathrm{col}', t_2) \notin P_{T+1}(\mathrm{col}', t_2) = P_{T+1}(\mathrm{col}', t_1)$,
     so $|P_{T+1}(\mathrm{col}', \mathrm{attach}(t_1, t_2))| = |P_{T+1}(\mathrm{col}, t_1)| + 1$
     (`merge_matching_components`).
   * Every other disjoint closed component $t$ is unreachable from both $t_1.\mathrm{root}$ and
     $t_2.\mathrm{root}$, keeping its `ComponentEmb` structure and depth-$(T + 1)$ profile
     unchanged (`preserve_untouched_component`).

   Initializing $N_0 = (2 |\mathrm{RawProfile}(T + 1)|)^{|\mathrm{RawProfile}(T)| + 1} < \operatorname{exp2Tower}(T + 2)$
   isolated single-vertex components (`init_isolated_trees`) and executing
   $S_{\max} = |\mathrm{RawProfile}(T)| + 1$ pigeonhole-filter and sequential-pairing rounds
   produces a component $t_{\mathrm{fin}}$ with
   $|P_{T+1}(\mathrm{col}_{\mathrm{fin}}, t_{\mathrm{fin}})| \ge |\mathrm{RawProfile}(T)| + 1 > |\mathrm{RawProfile}(T)|$,
   contradiction.
