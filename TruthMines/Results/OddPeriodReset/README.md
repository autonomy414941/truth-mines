# Quadratic reset lengths without involutions

[Volkov, A8](https://arxiv.org/abs/2508.15655) asks how large reset thresholds can be when
\(q w^2=q\) implies \(q w=q\) for every state and word. The survey records a
linear lower bound from aperiodic automata.

There is already an implicit quadratic lower bound. In [Pribavkina,
Proposition 4](https://arxiv.org/abs/0907.4576), the threshold at \(n=2p\)
is \(p^2+p-1\). On live paths, letters advance through \(p\) levels
cyclically. Paths starting at the same level and surviving \(p\) letters
have coalesced at the common root. Thus on a cycle of a nonempty word,
its \(p\)-th power fixes every point, since it returns to the same level
and acts injectively on the cycle. This gives examples without involutions
for odd \(p\). A constant letter still has a cycle of length \(p\), since a
constant word cannot match the forbidden unbordered word of length \(p>1\).

## Result

`TruthMines.Results.OddPeriodReset.involution_free_reset` in [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean)
constructs a binary synchronizing DFA for every \(r\ge 0\). Put
\(d=3^r\), \(p=3^d\), \(n=2p\). It has \(n\) states and

\[
  \operatorname{rt} \ \ge\ p^2+(3p-5)/2
    = n^2/4+3n/4-5/2 .
\]

Every cycle length of every word divides **the same odd integer**
\(3d=3\log_3(n/2)\). In particular there are no involutions. The examples
beat the implicit bound above by \((p-3)/2\) while allowing only powers of
three as periods, with a logarithmic common bound.

There is a sink, so the strongly connected question in A8 remains open.
The restriction on word cycles matters here. For general binary automata
with a sink, [Ananichev and Vorel](https://jalc.de/issues/2019/issue_24_2-4/abs-153.pdf)
obtain \(n^2/4+2n-9\) on their progression. We use a related path idea.
The tail in [Ananichev's preprint, Lemma 2.1](https://arxiv.org/abs/1701.07954)
exchanges the pre-sink with the old sink under one letter. That two-cycle
is forbidden in A8.

## Construction and proof

* [Positions.lean](Positions.lean) and [Machine.lean](Machine.lean).
  Use the \(p\) ternary vectors of dimension \(d\) as positions.
  At zero attach a path of \(k=p\) steps ending at an absorbing sink.
  A rotates coordinates, advancing a point at zero one step down the path.
  B adds the first basis vector \(e\) and resets path progress to zero.
  Both rules leave the sink fixed.
* [Synchronizes.lean](Synchronizes.lean) and [Period.lean](Period.lean).
  Clear one coordinate at a time and finish with A's. Repeat to send
  every state to the sink. On positions each word acts by a rotation
  followed by a translation. Its \(d\)-th power is a translation and
  its \(3d\)-th power is the identity. To lift this to periodic points,
  order states at a common position by their progress and put the sink
  above everything. The letters preserve this partial order. After
  \(3d\) repetitions a point is comparable to its image. Distinct
  comparable points cannot follow each other on a cycle of a monotone map.
* [Cost.lean](Cost.lean). Start a point at each position with zero progress.
  Live points stay at distinct positions. Charge \(k\) minus progress,
  plus one unit outside zero. Each step reduces the sum by at most one.
  A cannot reduce it when no live point is at zero. B cannot reduce it
  when a live point is at zero, since moving that point out costs at least
  one unit.
* [Axis.lean](Axis.lean) and [Charge.lean](Charge.lean).
  Double this charge and add one for every point outside
  \(\{0,v,-v\}\). Use \(v=e\) when the path is empty and rotate \(e\)
  by the current progress otherwise. A with a live point at zero rotates
  the axis and preserves the extra charge, even on completion since
  \(d\mid k\). B on an empty path preserves it by translation. In the
  other two cases changing the axis can save at most two units, since
  at most two new nonzero positions lie on it. The original charge
  cannot drop in either case. The combined charge starts at
  \(2p(k+1)-2+p-3\), ends at zero, and drops by at most two per letter.
