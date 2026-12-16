# Reset thresholds without involutions

Status: parked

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
