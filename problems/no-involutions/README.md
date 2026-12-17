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

## Next concrete step

Prove (or find a counterexample to) **Theorem ($\star$-cyclic)**: in any strongly connected synchronizing Class A8 automaton with a cyclic terminal distinct-pair SCC $M$ of girth $m \ge 3$, every $m$-cycle $C$ collapses in $\le n - 1$ steps (or even $\le 2n - 2$ steps, which still yields $(n-1)^2$ and closes Trahtman 2008). Because $d$ can be $\Theta(n^{3/2})$ and $|U_k|, c(E_k)$ can stall, a proof must control distance to the *set* $\mathcal{C}_1$ of all 1-step-collapsible $m$-cycles directly (e.g., via rank/preimage extension or Short-Return Closure on $G_M$). Once Theorem ($\star$-cyclic) is proved, the full $\mathrm{rt}(A) \le n(n-1)/2$ theorem can be formalized directly in Lean 4 by combining transient absorption, quotient closure, and `AperiodicReset/BlockCost.lean` for Case A.
