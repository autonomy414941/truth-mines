# Reset thresholds without involutions

Status: open

## Target

Improve the lower bound for automata without involutions, [Volkov, A8](https://arxiv.org/abs/2508.15655). For all words w and states q, qww=q must imply qw=q. The survey records n+floor(n/2)−2 via aperiodic examples and no strongly connected example reaching n.

## Central gap

The general lower bound is quadratic even under a logarithmic common period restriction. Strong connectivity is a separate open question.

## Ruled out

**Computation.** A scan for a strongly connected example reaching n failed for binary n=4 through 8 and ternary n=4 through 6. The log describes filters and counts. A separate circular scan confirms the proposed prime-power bound through nine states.

**Argument.** A first quadratic construction using a simple odd cycle and a tail matches a lower bound implicit in [Pribavkina](https://arxiv.org/abs/0907.4576). Her examples at odd p have p levels on living paths, all reaching a common root within p steps. On any nonempty word cycle points have distinct levels, so their period divides p. Proposition 4 gives n²/4+n/2−1 on 2p states. Every constant letter has a p-cycle. Thus quadratic growth alone is already implicit there.

**Argument.** The higher binary sink bound in [Ananichev and Vorel](https://jalc.de/issues/2019/issue_24_2-4/abs-153.pdf) does not give A8 examples, since appending the tail exchanges the pre-sink and old sink. This is a forbidden two-cycle.

## Lean result

Take d=3^r, p=3^d, n=2p. Use positions indexed by ternary vectors of dimension d. A rotates coordinates and advances a path of length p at the zero vector, B translates by a basis vector e and resets progress to zero. The end of the path is a sink. The induced position actions have exponent dividing 3d. Ordering the points at zero by progress and placing the sink above all states lifts this bound to periodic points, since no distinct comparable points can be successive on a cycle of an order-preserving map.

Lean proves threshold ≥ n²/4+3n/4−5/2, above the unbordered-word series by (p−3)/2. Start a point at each position. In addition to two units per remaining path step and two to enter the path, charge one for every position outside the span of e. Rotate this span with progress at position zero, reverting to the original axis when the path empties. At most two units can be lost per letter. All eight Lean files passed compiled verification.

## Second question

Does a strongly connected example reach n? The first target for arbitrary automata is solved. In a search for a strong example, filter out any generator with an even cycle or just one cyclic point. Any surviving generator set can be tested for involutions by checking whether an ordered pair of distinct states lies in the same strongly connected component as its reverse. Also examine terminal components of the ordered pair graph using the orientation approach from [PR #642](https://github.com/tomato414941/truth-mines/pull/642).

## Prime powers, paper proof

If n=p^r and the permutation words include a full cycle, I obtain rt ≤ (n−1)/(p−1). This is unformalized. See the second-turn log for the full argument and a candidate matching series. Identify states with a cyclic group. A terminal component of ordered distinct pairs gives a translation-invariant oriented graph with directions D. Every edge is on a shortest directed cycle, and every word maps that cycle to another shortest cycle or to a point. Once a cycle collapses, compare its translations by the outgoing step and the negative incoming step at a vertex. The two translated edges at their common corner would map to opposite edges unless both also collapse. Iterating shows that merging a d-edge collapses its entire coset of ⟨d⟩. The direction subgroups are nested, so counting their cosets bounds the length of a shortest merger of an edge generating a weak component. Induct on the quotient.

## Next

First check the prime-power proof and prove sharpness of the proposed recursive series. Then try to reach n for strongly connected examples outside this class. A useful test is that no ordered pair of distinct states reaches its reverse under any word, equivalent to A8. A different direction is an absolute common period bound of 3.

## Branch / PR

The first target was solved by [merged PR #627](https://github.com/tomato414941/truth-mines/pull/627) on `odd-period-reset`. The strong-connectivity question is parked at the second checkpoint. No new submission for the paper proof.

## Third turn: Prior-art screen, strongly connected threshold stress-test, and Class A8 upper-bound reduction

* **Prior art (circular & tournament subclasses settled externally).** [Wolf, Nov 13, 2026](https://doi.org/10.5281/zenodo.24207620) already determines the exact maximum reset threshold of odd-order circular synchronizing automata without involutions as $1 + p_1 + p_1 p_2 + \dots + p_1 \cdots p_{s-1} \le (n-1)/2$ (for prime factors $p_1 \ge \dots \ge p_s$ of $n$, subsuming the prime-power circular bound $(n-1)/(p-1)$ above) and proves $\mathrm{rt} \le n-1$ for tournament-preserving automata ($\le n-3$ when strongly connected with a directed $3$-cycle and $n \ge 4$), while conjecturing $\mathrm{rt} \le n-1$ for all strongly connected synchronizing automata without involutions. Do not submit a standalone PR on circular or tournament-preserving subclasses.
* **Computation (strongly connected $n-1$ stress-test).** Simulated-annealing / MCMC exploration across 468,786 valid strongly connected involution-free synchronizing automata ($n = 5..12$, $k = 2, 3, 4$ letters, including non-aperiodic automata with odd cycles) found zero examples with $\mathrm{rt} \ge n$ (attaining $n - 1$ at $n = 5, 6, 7, 8$).
* **Argument (fibered monotone linear-order extensions).** Blowing up each state $b$ of an involution-free base automaton into a finite linear order $L_b$ with fiberwise monotone maps $f_{a,b} : L_b \to L_{b \cdot a}$ preserves involution-freeness unconditionally (if $(b, i) \cdot w^2 = (b, i)$, base involution-freeness forces $b \cdot w = b$, so $w$ induces a monotone self-map of the linear order $L_b$, forcing $i \cdot w = i$). Over an aperiodic base this remains aperiodic.
* **Argument (exact gap in Trahtman 2008 [64] and Class A8 upper-bound reduction).** The standing upper bound for general and strongly connected Class A8 automata in [Volkov, A8](https://arxiv.org/abs/2508.15655) is $(n-1)^2$ from [Trahtman 2008, Theorems 5–6](https://doi.org/10.1007/s11390-008-9165-4), where Volkov notes unclear points. Specifically, Trahtman's Lemma 14 fails at the degenerate incidence $q = q_1$ (or $p = p_1$) when $U \cap V \ne \emptyset$, since $q \cdot u = q_1 \cdot u$ holds trivially without merging two distinct states of $C_q \cdot u$, invalidating the envelope-overlap division in Lemma 17.
* **Argument (quotient closure and minimal-rank dichotomy for Class A8).**
  1. Class A8 is closed under subautomata and quotients: if $[q] \cdot w^2 = [q]$ for a congruence $\sim$, $w^2$ maps $[q]$ into itself, yielding a periodic point $y \in [q]$ with $y \cdot w^{2m} = y$; peeling factors of $2$ via involution-freeness gives $y \cdot w^t = y$ for odd $t$, forcing $[q] \cdot w = [y] \cdot w^t = [y] = [q]$. Since synchronizing automata with a sink satisfy $\mathrm{rt} \le n(n-1)/2$, proving $\mathrm{rt} \le n(n-1)/2$ for strongly connected Class A8 slashes the general Class A8 upper bound from $(n-1)^2$ to $n(n-1)/2$ with a complete machine-checked proof.
  2. For a minimal distinct-pair SCC $M$ and minimal-rank separating word $v$ ($I = Q \cdot v$), $(I, E(D))$ is edge-transitive under an odd-order permutation group $H \le \mathrm{Sym}(I)$. If its non-isolated component size is $c = 2$, oddness of $|H|$ forbids $\sigma_1(y_0) = \sigma_2(x_0)$, yielding an invariant cut (`Orientation A`) so $(Q, M)$ is acyclic and `AperiodicReset` gives $8\,\mathrm{rt} + 6 \le 3n^2 + 3n$ on the step. If $c \ge 3$, $(Q, M)$ has shortest odd directed cycle length $m \ge 3$, every $m$-cycle $C$ is all-or-nothing ($|C \cdot u| \in \{1, m\}$), any intersection-independent basis of $\{\mathrm{Syn}(C)\}$ has size $\le \lfloor (n-1)/(m-1) \rfloor$, and steering in $Q / \sim_M$ (size $r$) to the fiber $R_0$ of a $1$-step-collapsible $m$-cycle bounds the fiber reset cost by $(r - 1) + 1 + d \lfloor (|R_0| - m)/(m - 1) \rfloor$, where $d = |\{\mathrm{Syn}(C) : C \in \mathcal{C}\}|$.
* **Computation ($d(m-1) \le n-1$ test).** Adversarial SA maximization of $d(m-1) - (n-1)$ across $n = 5..9$, $k = 2..4$ gave maximum $0$ ($d(m-1) \le n-1$ in every instance), and selective line/plane collapses on $\mathbb{Z}_3^2$ ($n = 9$) and $\mathbb{Z}_3^3$ ($n = 27$ with coordinate rotation and translation) all forced involutions (e.g. `TRC` swapping $(0,1,0) \leftrightarrow (1,0,1)$). Proving $d \le n - 1$ (or $d(m-1) \le n - 1$) closes the gap in Trahtman 2008 and establishes $\mathrm{rt}(A) \le n(n-1)/2$ for all synchronizing automata without involutions.

