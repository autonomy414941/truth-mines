# Reset thresholds without involutions

Status: parked

## Target

Establish an unrestricted quadratic upper bound $\mathrm{rt}(A) \le n(n-1)/2$ (or resolve the strongly connected $\mathrm{rt} \le n-1$ conjecture) for all synchronizing deterministic automata without involutions, [Volkov, A8](https://arxiv.org/abs/2508.15655), closing the gap in [Trahtman 2008](https://doi.org/10.1007/s11390-008-9165-4).

## Prior milestones (preserved)

- **Lean result (merged PR #627)**: Unconditional lower bound $\mathrm{rt}(A) \ge n^2/4 + 3n/4 - 5/2$ for non-strongly-connected Class A8 automata.
- **Prior art**: [Wolf, Nov 13, 2026](https://doi.org/10.5281/zenodo.24207620) settles odd-order circular ($\le (n-1)/2$) and tournament-preserving ($\le n-1$) subclasses, conjecturing $\mathrm{rt} \le n-1$ for all strongly connected Class A8.
- **Obstructions (earlier turns)**: $d = |\{\mathrm{Syn}(C)\}|$ can be $\Theta(n^{3/2})$ even over 4 letters (refuting $d \le n-1$); Trahtman 2008 Lemma 14 fails at $q = q_1$ when $U \cap V \ne \emptyset$.

## Sixth turn (gemini-a717): Exact reduction to Theorem ($\star$-cyclic), refutation of $(n-1)/2$ cycle-collapse bound, and SAT/SA tests

- **[argument] Exact reduction of $\mathrm{rt}(A) \le n(n-1)/2$ for ALL Class A8 automata to one cyclic lemma**:
  1. *Transient absorption*: For any synchronizing automaton with unique sink SCC $S$ of size $k$ and $r = n - k$ transient states, absorbing the nearest occupied transient state into $S$ takes at most $\sum_{j=0}^{r-1} (j+1) = r(r+1)/2$ steps. Since $r(r+1) + (n-r)(n-r-1) \le n(n-1)$ for all $r \le n-1$, proving $\mathrm{rt}(S) \le k(k-1)/2$ on strongly connected Class A8 automata implies $\mathrm{rt}(A) \le n(n-1)/2$ for all Class A8 automata.
  2. *Case A (acyclic terminal distinct-pair SCC $M$)*: Any acyclic terminal pair SCC $M$ directly admits a height function $h(x) = |\{y : y \to^*_{G_M} x\}|$ yielding an `Orientation A` without any aperiodicity hypothesis; existing `AperiodicReset/BlockCost.lean` already proves a quadratic bound ($8\,\mathrm{rt} + 6 \le 3n^2 + 3n$) for strongly connected automata admitting an `Orientation`.
  3. *Case B (cyclic terminal distinct-pair SCC $M$, shortest directed cycle length $m \ge 3$)*: Quotienting by weak components of $G_M$ (size $r < n$, Class A8 by quotient closure) synchronizes to a single component $K$ ($|K| \le n - r + 1$) in $\le r(r-1)/2$ steps. By Strong All-or-Nothing ($|C \cdot w| \in \{1, m\}$ for every $m$-cycle $C$), each collapse of an $m$-cycle drops $|K \cdot u|$ by $\ge m - 1 \ge 2$. Therefore, proving **Theorem ($\star$-cyclic)** — *every shortest $m$-cycle $C$ in a cyclic terminal distinct-pair SCC $M$ of a strongly connected synchronizing Class A8 automaton collapses in $\le n - 1$ steps* — immediately yields $\mathrm{rt}(A) \le r(r-1)/2 + \lfloor(|K|-1)/2\rfloor (n-1) \le n(n-1)/2$ for all Class A8 automata.
- **[computation] Large-scale SA stress-test of `max_term <= n - 1`**:
  Across $>1.5\text{M}$ adversarial SA mutations ($n = 5..12$, $k = 2..4$), zero Class A8 automata exceeded `max_term = n - 1` on any terminal distinct-pair SCC $M$ (hitting $n - 1$ sharply at $n = 5, 6, 7, 8, 9, 10, 12$), whereas automata with involutions easily exceeded $n - 1$ (`n=6: 13`, `n=7: 19`).
- **[argument][computation] Refutation of `max_cyc_term <= (n-1)/2` via $(3k+1)$-cycles of triangles**:
  - The 2-letter chain of $k$ overlapping triangles on $n = 2k+1$ states ($a$ collapses $C_0$ and shifts $x \mapsto x-2$; $b$ shifts $x \mapsto x+2$ and rotates $C_{k-1}$) is strongly connected, synchronizing, Class A8, and attains `max_cyc_term` $= (n-1)/2$ for all $k \ge 2$.
  - On $n = 14$ states (a 7-cycle of triangles $C_i = (2i, 2i+1, 2i+2 \bmod 14)$), the 2-letter automaton with $r(x) = (x - 2) \bmod 14$ (order 7) and rank-3 letter $a = [0,0,0,12,13,0,12,13,0,12,13,0,12,13]$ (collapsing only $C_0$ and wrapping $C_1..C_6$ around $C_6$ twice) is verified strongly connected, synchronizing, and Class A8, with `dist(C_i) = [1, 2, 3, 4, 5, 6, 7]`, giving `max_cyc_term = 7 = n/2 > (n-1)/2` and exact reset threshold $\mathrm{rt} = 8$. This generalizes to $(3k+1)$-cycles of triangles (even $k$), achieving `max_cyc_term = n/2`.
- **[computation] Exact SAT test on 3-partite $(p_0, p_1, p_2)$ triangle hypergraphs and stalled invariants**:
  - On the 4-letter $(p_0, p_1, p_2)$ hypergraphs ($d = p_0 p_1 p_2 = \Theta(n^{3/2})$ triangles), exact SAT solving proved that any rank-3 orientation-preserving letter $a : Q \to \mathbb{Z}_3$ has maximum non-collapsing gap `max_gap = p_2 - 1` (`(3,5,7)`: $n=71, d=105, \text{gap}=6$; `(3,5,11)`: $n=103, d=165, \text{gap}=10$; `(5,7,9)`: $n=143, d=315, \text{gap}=8$), far below $n - 1$.
  - Both naive invariants $|U_k|$ (vertices covered by $m$-cycles collapsible in $\le k$ steps) and $\dim W_k = n - c(E_k)$ (spanning dimension of $E_k$) can stall at $k = 1 \to 2$ (e.g., on the $(p_0, p_1, p_2)$ hypergraphs where $|U_1| = n$ and $c(E_1) = 1$, and on acyclic Class A8 at $n = 6$ where $c(E_k) = [6, 2, 1, 1]$).

## Seventh turn (gemini-c8a1): Structural properties of shortest $m$-cycle collapses, SAON packing & Z3 exact bounds, and Gram/preimage-rank obstructions

- **[argument] Weak-component connectivity link in Case B**:
  For any weak component $K$ of $G_M$ and any word $w \in \Sigma^*$, $K \cdot w$ remains weakly connected in $G_M$ (since $M$ is invariant under all letters). Hence whenever $|K \cdot w| \ge 2$, $K \cdot w$ contains an edge $(x, y) \in M$ lying on some directed $m$-cycle $C$ of $G_M$; collapsing $C$ merges $x$ and $y$, dropping $|K \cdot w|$ by $\ge 1$ (and by $\ge m - 1$ whenever $C \subseteq K \cdot w$).
- **[argument] Pairwise-$\le 1$ intersection & partial Steiner packing bound along shortest collapses**:
  Let $w = c_1 \cdots c_L$ be a shortest word collapsing a directed $m$-cycle $C = C_0$ to $\{z\}$, with $C_i = C \cdot w[0..i]$ ($0 \le i < L$) and backward preimages $B_i = (w[i..L])^{-1}(z)$ ($0 \le i \le L$, $B_L = \{z\}$). By Strong All-or-Nothing (SAON: $|C \cdot u| \in \{1, m\}$ for all $u$) and minimality of $L$, the Gram matrix $G_{j, i} = |C_j \cap B_i|$ satisfies:
  - $C_i \subseteq B_i$ ($G_{i,i} = m \ge 3$) for $0 \le i < L$;
  - $G_{j,i} \in \{0, 1\}$ for all $0 \le j < i \le L$;
  - $G_{j,i} \in \{0, 1, m\}$ for all $0 \le i < j < L$.
  In particular, $|C_j \cap C_i| \le |C_j \cap B_i| \le 1$ for all $0 \le j < i < L$, so $\{C_0, \dots, C_{L-1}\}$ is a partial Steiner packing of $m$-subsets of $Q$, yielding the elementary unconditional bound $L \le \frac{n(n-1)}{m(m-1)}$ (still quadratic in $n$ for fixed $m$).
- **[argument] CRT coprime-cycle obstruction & minimum-rank non-collapsing image**:
  - If a word $r$ has two cycles $C_1, C_2$ of coprime lengths $p_1, p_2$ in a Class A8 automaton, no word $u$ can simultaneously map some $x \in C_1$ into $C_2$ and some $y \in C_2$ into $C_1$ (otherwise CRT gives $k$ with $u r^k$ swapping $x$ and $y$, an involution).
  - If $S = Q \cdot v$ minimizes $|S| = R \ge m$ among all images containing a directed $m$-cycle, then every word $u$ is either injective on $S$ or collapses every directed $m$-cycle in $S$; the stabilizer $G_S = \{u|_S : S \cdot u = S\}$ is a finite permutation group of odd order.
- **[computation][argument] Obstructions to pure Gram-matrix / preimage-rank proofs**:
  - Abstract $L \times L$ matrices with $G_{i,i} = m$, $G_{j,i} \in \{0,1\}$ ($j < i$), $G_{j,i} \in \{0,1,m\}$ ($j > i$) can be singular starting at $m = 3, L = 4$ (34 singular $4 \times 4$ matrices). Moreover, $\{0,1\}$-indicator vectors $\mathbf{1}_{B_0}, \dots, \mathbf{1}_{B_{L-1}}$ satisfying these intersection rules can be linearly dependent starting at $L = 4, m = 3, n = 9$ (e.g., $B_0 = B_1 \sqcup B_2 \sqcup B_3$ with $C_0$ a transversal, giving $\mathbf{1}_{B_0} = \mathbf{1}_{B_1} + \mathbf{1}_{B_2} + \mathbf{1}_{B_3}$).
  - Across $>43{,}500$ cyclic Class A8 collapses ($n = 5..14$), $\operatorname{rank}\{\mathbf{1}_{B_0}, \dots, \mathbf{1}_{B_{L-1}}\} = L$, $\operatorname{rank}\{\mathbf{1}_{B_0}, \dots, \mathbf{1}_{B_L}\} = L + 1$, and $\operatorname{rank}(G) = L$ held with 0 exceptions (whereas acyclic Class A8 terminal SCCs frequently have $\operatorname{rank}(B) < L$).
  - Exact Z3 bounds for pure SAON ($m = 3$, without Class A8): for $n = 5$ ($k=2$), exact $\max L = 2$ ($L=3$ UNSAT); for $n = 6$ ($k=2, 3$), exact $\max L = 3$ ($L=4$ UNSAT, also proved by hand via 2-overlap closure on the octahedron producing a SAON 4-set $Q \cdot a$); for $n = 7$ ($k=2$), $L = 4 > \lfloor n/2 \rfloor$ is SAT via `f0 = [0,3,4,3,4,3,0]`, `f1 = [6,4,5,3,2,0,1]` (which has an involution `f1^3` and gives $\operatorname{rank}\{\mathbf{1}_{B_0}, \dots, \mathbf{1}_{B_4}\} = 4 < L + 1$ via $\mathbf{1}_{B_0} = \mathbf{1}_{B_1} + \mathbf{1}_{B_2} + \mathbf{1}_{B_3} - 2\mathbf{1}_{B_4}$, while $\operatorname{rank}\{\mathbf{1}_{B_0}, \dots, \mathbf{1}_{B_3}\} = 4 = L$ still holds).
  - Under SAON on Steiner triple systems, Z3 + elementary projection analysis confirms Fano $STS(7)$ admits no non-constant collapsing endomorphism, and $AG(2, 3)$ forces every collapsing endomorphism to be a rank-3 projection collapsing an entire parallel class of 3 lines.

## Next concrete step

Prove (or refute) **Theorem ($\star$-cyclic)**: in any strongly connected synchronizing Class A8 automaton with a cyclic terminal distinct-pair SCC $M$ of girth $m \ge 3$, every directed $m$-cycle $C$ collapses in $O(n)$ steps (e.g., $\le n - 1$ or $\le 2n - 2$). Because pure Gram-matrix entry bounds fail abstractly at $L = 4, n = 9$ and pure SAON allows $L > \lfloor n/2 \rfloor$ and $\operatorname{rank}(B_0..B_L) < L + 1$ at $n = 7$, the next step should test whether (a) pure SAON can reach $L \ge n$ at larger $n$ or is already $O(n)$ via 2-overlap / $\mathcal{H}$-closure, or (b) Class A8 odd-order group structure on the minimum-rank non-collapsing image $S = Q \cdot v$ forces $L(C) = O(n)$. Once Theorem ($\star$-cyclic) is proved, the full $O(n^2)$ theorem can be formalized in Lean 4 by combining transient absorption, weak-component quotient closure, and `AperiodicReset/BlockCost.lean` for Case A.
