# Binary reset thresholds with a sink

For every \(n\ge14\), there is a complete binary synchronizing DFA with
\(n\) states, a state fixed by both letters, and reset threshold at least

\[
 \frac{n^2+10n-127}{4}.
\]

The theorem is `TruthMines.Results.BinarySinkReset.binary_sink_threshold` in
[Statement.lean](Statement.lean) / [Solution.lean](Solution.lean). The binary lower bound in
[Volkov, item B1](https://arxiv.org/abs/2508.15655) is \(n^2/4+2n-9\),
attained for \(n\equiv4\pmod{12}\), \(n\ge16\), by
[Ananichev and Vorel](https://jalc.de/issues/2019/issue_24_2-4/abs-153.pdf).
The new bound increases the linear coefficient from 2 to \(5/2\) and
applies at all sufficiently large orders. The leading coefficient remains
\(1/4\). The general upper bound \(n(n-1)/2\) is sharp for growing alphabets.

## Construction

The idea of appending a path to an almost permutation automaton is from
Vorel, as presented in [Ananichev, Lemma 2.1](https://arxiv.org/abs/1701.07954).
We construct a different almost permutation automaton. Its reset threshold
on \(N\) states is at least \(5N-34\), compared with \(4N-13\) in
Theorem 3.1 of that preprint.

Use eight control states \(0,\ldots,7\), a corridor of \(m+1\) places
\(c_0,\ldots,c_m\), and an entrance \(e\), giving \(N=m+10\) positions.
The two permutations in [Statement.lean](Statement.lean) act as follows,
fixing unlisted positions.

* A acts by \((e\ 0)(2\ 6)(4\ 7\ c_0\ \cdots\ c_m)\).
* B acts by \((0\ 3\ 2\ 1)(4\ 5\ 7\ 6)\) and reverses the corridor.

In the small automaton, stop a point when it reaches \(e\). In the
large one, replace \(e\) by a path with \(k\) steps, with \(4\mid k\).
B advances along this path. A sends every path state except its endpoint
to 0. The endpoint is fixed by both letters. Each state can reach it,
hence the automaton synchronizes, as proved in [Reach.lean](Reach.lean)
and [Access.lean](Access.lean).

[Compression.lean](Compression.lean) proves that a reset word yields a
word shorter by at least \(Nk\) taking every ordinary position through
the entrance. Indeed, start one point at every position. A block of \(k\)
consecutive B's fixes the ordinary positions and removes at most one
point. Shorter runs followed by A act as permutations on the positions
and return all the surviving path progress to zero.

## The new lower bound on the small automaton

Track the set of occupied positions, removing points as they reach the
entrance. Run two copies of the following accounting rule with opposite
initial signs. B costs one and reverses the sign. A costs zero with
positive sign, two with negative sign. In both cases each deletion is
worth four units. [Potential.lean](Potential.lean) supplies a potential
\(P\) between 0 and 16 depending on the eight occupation bits and the
sign, satisfying

\[
 P_{\rm after} + 4\,(\text{number deleted})
 \ \le\ P_{\rm before} + \text{cost}.
\]

Lean checks all local inequalities by kernel reduction for both possible
occupancies at the returning end of the corridor. Switching only the sign
changes \(P\) by at most five. [Occupancy.lean](Occupancy.lean) links the
eight bits and the deletion count to the actual dynamics.

Define \(D\) to start at zero and change on each A by \(+1\) or \(-1\)
according to whether the number of preceding B's is even or odd.
Between any two prefix lengths, the two costs equal elapsed length
minus or plus the change in \(D\). Use the cheaper account on a segment
between a minimum and a maximum of \(D\), and the average account before
and after it. The initial allowance is at most 16. At each join the
chosen potential and the average differ by at most \(5/2\). Thus a word
removing all \(N-1\) points satisfies

\[
 |w|+21\ \ge\ 4(N-1)+\max D-\min D .
\]

[Walk.lean](Walk.lean) proves this for any two prefixes. The range must
be at least \(m+1\). Otherwise the point starting at corridor index
\(-\min D\) never leaves the corridor, since its index measured from
the end specified by the sign is always \(D-\min D\). This is
[Range.lean](Range.lean). The resulting bound is \(5N-34\).

Finally take \(k=4\lfloor(n-2)/8\rfloor\) and \(N=n-k\). Then
\(|N-k-5|\le4\), so \(Nk+5N-34\) gives the claimed inequality.
