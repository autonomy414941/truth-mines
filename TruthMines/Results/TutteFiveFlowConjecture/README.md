# 5-flows for cyclically 6-edge-connected cubic graphs of weak oddness at most four

Let $G$ be a finite loopless cubic multigraph in which every cut separating
two cycles has size at least six. Suppose $G$ has a spanning subgraph with
all degrees zero or two and at most four components of odd order, where an
isolated vertex is an odd component. Then **$G$ has a nowhere-zero integer
5-flow**.

The [main theorem](Solution.lean) (specified in [Statement.lean](Statement.lean)) is
`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hasWeakOddnessLe_four`
(proved via [WeakOddnessFourFiveFlow.lean](WeakOddnessFourFiveFlow.lean)).
Its hypothesis is weak oddness $\omega'\le4$ in the notation below. This is
a partial result on
[Tutte's 5-flow conjecture](https://arxiv.org/pdf/1412.5398#page=1).
Kochol's reduction places a smallest counterexample among cyclically
6-edge-connected cubic graphs, so such a counterexample has weak oddness at
least six.
[Mazzuoccolo and Steffen, Theorem 1.2](https://arxiv.org/pdf/1412.5398#page=2)
prove the statement for ordinary oddness $\omega\le4$, where the subgraph is
a 2-factor. Always $\omega'\le\omega$, and
[Lukoťka and Mazák](https://doi.org/10.1016/j.dam.2018.02.021) study the
difference. The theorem leaves open graphs of weak oddness at least six.

## A 4-flow whose zeros all meet one vertex

Suppose instead that $G$ has an integer circulation $f$ with $|f(e)|<4$ on
every edge, and every zero of $f$ is incident to one vertex $h$. Then again
$G$ has a nowhere-zero integer 5-flow. This
[earlier theorem](Solution.lean) (proved in [UnconditionalHubClawFiveFlow.lean](UnconditionalHubClawFiveFlow.lean)) is
`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow`.
It allows either orientation on each edge. In particular, if deleting $h$
leaves a graph with a nowhere-zero 4-flow, extend that flow by zero on the
three deleted edges.

Its hypothesis implies $\omega'\le4$. Pass to a Klein-four circulation and
take the edges whose value has nonzero first coordinate. Away from $h$ and
its neighbours this subgraph has degree two and its two edges at a vertex
have different values, so a circuit avoiding the neighbours of $h$ is even.
Every odd component is therefore $\{h\}$ or contains a neighbour of $h$, and
there are at most four. There can be fewer, and $h$ need not be isolated. So
the main theorem contains the hub theorem. When this even factor has four
odd components, they are the isolated vertex $h$ and the components of its
three neighbours. The main theorem puts no condition on the position of the
odd components. This implication is a remark and is not formalized. The two
Lean proofs are independent.

## Where the hypotheses reach

Write $r_f$ for the minimum number of zeros of a 4-flow, $\omega$ for the
minimum number of odd components in a 2-factor, and $\omega'$ for the
corresponding minimum over spanning even subgraphs, counting isolated
vertices. See [the definitions](Statement.lean) (with supporting lemmas in [Defs.lean](Defs.lean) and [SnarkStrictDefs.lean](SnarkStrictDefs.lean)).

For every $m\ge5$, `cycSixFlowSnark (2 * m)` satisfies the hub hypothesis
with all three edges at the hub zero, hence also the hypothesis of the main
theorem, and

$$
r_f=3,\qquad \omega'=4,\qquad \omega\ge m.
$$

The [existence theorem](Solution.lean) (proved in [CycSixSnarkOddness.lean](CycSixSnarkOddness.lean))
`exists_cyclicallySixConnected_hubClaw_flowResistance_three_oddness_ge`
takes $m=\max(B,6)$ to give oddness at least six and at least any requested
bound $B$. Its conclusion includes the 5-flow obtained from the hub theorem.
So the main theorem reaches cyclically 6-edge-connected graphs outside
$\omega\le4$. These witnesses satisfy the hub hypothesis too. No graph with
$\omega'\le4<\omega$ outside the hub hypothesis is exhibited here.

* [Mazzuoccolo and Steffen, Theorem 1.2](https://arxiv.org/pdf/1412.5398#page=2)
  covers $\omega\le4$. The examples also exceed $\omega'\le2$.
* [Fiol, Mazzuoccolo and Steffen, §4.1](https://arxiv.org/pdf/1702.07156#page=23)
  discuss Jaeger's single-edge deletion condition and Steffen's two
  perfect matchings with at most two common edges. The former gives
  $r_f\le1$ by extending by zero. The latter is a special case of
  [Li, Hou, Hong and Ding, Theorem 1.3](https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao01_Paritysub-5-flow_GC2015.pdf#page=3)
  on two parity subgraphs. Their complements are even, so their two
  indicator functions give a Klein-four flow whose zeros are precisely the
  common edges of the parity subgraphs. This implies $r_f\le2$ by
  [the flow equivalence](KleinFourFlow.lean).
* Ordinary resistance $r$ counts edge deletions to obtain a proper
  3-edge-coloring. Neither parameter bounds the other in general.
  The Petersen graph has $(r,r_f)=(2,1)$ by the same survey, while
  [Allie, Máčajová and Škoviera](https://doi.org/10.37236/10633)
  construct examples with $(r,r_f)=(n,2n)$. A proper edge coloring
  after vertex deletion is a different condition from flow conservation
  at the remaining degree-two vertices.

[Problems 5.4 and 5.5 in the survey](https://arxiv.org/pdf/1702.07156#page=27)
ask, respectively, whether weak oddness four can coexist with oddness
at least six and for which $k\ge3$ a cyclically $k$-edge-connected
cubic class 2 graph can have unequal oddness and weak oddness.
[Allie's earlier construction](https://arxiv.org/pdf/2611.32276#page=2)
already gives the first property with unbounded oddness. The family here
realizes both properties together at $k=6$. Positive oddness precludes
a 3-edge-coloring, since any two color classes would give an even-cycle
2-factor. These literature comparisons explain the scope of the Lean
statements, which use flows and factors directly.

## Proof for weak oddness four

Assume there is no 2-factor with at most four odd circuits and no even
factor with at most two odd components. The
[oddness-four proof](OddnessFourFiveFlow.lean) and the existing result for
$\omega'\le2$ cover those cases. Take an even factor $F$ with four odd
components and the fewest isolated vertices, and mark one vertex in each odd
component.

1. A [parity subgraph argument](WeakFourJoin.lean) gives a matching
   $N\subseteq F$ along the circuits that misses exactly the marks. Let $M$ be
   the complement of $F$. The marks are the vertices of odd degree in
   $M\cup N$. [Hakimi's orientation theorem](WeakFourOrient.lean) therefore
   orients $M\cup N$ with divergence $\pm1$ at the marks, two of each sign,
   and zero elsewhere, unless a vertex set closed under $M\cup N$ contains
   exactly the two positive marks. Reversing $N$ gives
   [a signed unit function](WeakFourMarks.lean) with divergence a sign at
   the marks and twice a sign elsewhere.
2. By the [balanced valuation criterion](HakimiSignBalance.lean), without a
   5-flow every such function has
   [a cut of six edges](WeakFourAssignment.lean) saturated in one direction.
   Its positive shore has four more positive than negative vertices,
   contains the two positive marks and no negative mark, and has four or at
   least eight vertices. Take two such functions with nested supports and
   different splits of the marks into pairs.
   [Cut submodularity](WeakFourIntersection.lean), applied to their two
   saturated cuts, forces one of the four shores to have exactly four
   vertices. It therefore [suffices](WeakFourCut.lean) to find such
   functions in which no four vertices of one sign have six boundary edges:
   either two of them with nested supports and different splits, or one in
   which a mark meets two edges to marks of the opposite sign.
3. Call a mark isolated if it is an isolated vertex of $F$. For an
   assignment as in step 1, four vertices of one sign with six boundary
   edges contain the two marks of that sign in
   [one of three positions](WeakFourShores.lean).
   * *Adjacent.* The two marks are joined by an edge and at least one of
     them is isolated.
   * *Path.* Both marks are isolated. A path of length three through two
     unmarked vertices joins them, its middle edge lies in $F\setminus N$,
     and both end incidences disagree with the signs.
   * *Attachment.* One mark is isolated and the other lies on a circuit. An
     incidence at the first that disagrees with the sign leads to an
     unmarked vertex, which an edge of $F\setminus N$ joins to the second.

   No orientation removes the adjacent position. It is avoided by never
   pairing two such marks. The path position is excluded by
   [demanding](WeakFourDemand.lean) that one of its two end incidences
   agrees with the signs, and the attachment position by demanding that its
   single incidence agrees. A demand at a mark amounts to deleting that edge
   and moving the mark to its other end. A single demand can therefore fail,
   and a failure is certified by a vertex set closed under the remaining
   edges. When the marks are linked in $M\cup N$, a split is
   [realised](WeakFourMarks.lean) with one such requirement on each pair,
   provided no single demand fails alone and the two requirements are not
   both single demands. [Marks that are not linked](WeakFourChoices.lean)
   give a 5-flow directly.
4. One requirement excludes every four-vertex shore on a pair once the path,
   or the attachment, of the pair is unique. Take two paths of length three
   as in the path position between the same two isolated marks. If they
   share an edge they coincide, because an unmarked vertex meets one edge of
   $M$, one of $N$ and one of $F\setminus N$. Otherwise their six edges are
   distinct, the two middle ones in $F$, and
   [an exchange](WeakFourExchange.lean) gives an even factor with fewer
   isolated vertices and at most four odd components, against the choice of
   $F$. Petersen's theorem gives at least
   fifteen vertices, so
   [five or fewer vertices span a forest](WeakFourGirth.lean), which makes
   the attachment unique. Call a [pair](WeakFourPairs.lean) of marks apart
   if the two are not adjacent isolated marks and an isolated one is not
   adjacent to the other mark or to its two neighbours on a circuit. A pair
   that is apart has no adjacent and no attachment position, and needs at
   most a demand on two incidences.
5. The [case analysis](WeakOddnessFourFiveFlow.lean) follows the edges
   between isolated marks.
   * An isolated mark adjacent to the three others, all isolated, is
     [treated separately](WeakFourStar.lean) with an assignment supported on
     $F$ and the three edges.
   * Otherwise, if an isolated mark $c$ is adjacent to two isolated marks,
     the fourth mark is [moved along its circuit](WeakFourCycle.lean), when
     it lies on one, away from $c$. The split pairing $c$ with the fourth
     mark then consists of pairs that are apart, and $c$ is joined to both
     marks of the opposite pair.
   * Otherwise, if two isolated marks $x$, $y$ are adjacent, neither is
     adjacent to another isolated mark. The other two marks are moved along
     their circuits, when they lie on circuits, away from both $x$ and $y$.
     An odd circuit near two adjacent isolated marks needs a parity
     argument. The two splits separating $x$ from $y$ then consist of pairs
     that are apart.
   * No edge, and two isolated marks adjacent to the odd circuits of two
     different marks: there is a 2-factor with at most four odd circuits.
   * No edge, and two isolated marks adjacent to the odd circuit of the same
     mark $z$: pair $z$ with another mark. Such a pair may be adjacent, or
     its single demand may fail alone. Either obstruction arises for
     [at most one](WeakFourBlocked.lean) of the three partners. A single
     demand that does not fail is allowed, and the opposite pair is apart,
     which leaves two splits.
   * In the remaining case the marks on circuits are moved away from the
     isolated marks, and all pairs are apart.

## Proof of the hub theorem

1. [Two or fewer zeros](FlowResistanceTwoBound.lean) give a 2-factor
   with at most four odd components. The [oddness-four proof](OddnessFourFiveFlow.lean)
   yields a 5-flow. In a counterexample all three edges at $h$ must be
   zero and the flow must minimize the number of zeros.
2. Pass to a Klein-four circulation. If the opposite endpoints of two zero
   edges are joined using just two nonzero colors, add the third color along
   that trail and the two edges. This [removes both zeros](MinimalZeroKempeSep.lean).
   The empty trail excludes coincident endpoints. Component switches
   [align the colors](CubicHubClawThreeArms.lean) at the three neighbors.
3. The other two colors form alternating cycles off the four special
   vertices. Give their bipartition signs and choose two of the special
   vertices to be positive. By the [balanced valuation criterion](HakimiSignBalance.lean),
   failure forces a cut violating $5|\sum_{v\in S}\operatorname{sign}(v)|\le3|\partial S|$.
   [Cut counting](HubClawBipartiteCut.lean) forces a six-edge cut with
   exactly four edges of the alternating cycles crossing in the same
   direction and no edge of the aligned color. Three choices of signs
   yield three cuts. Counting edges between their eight membership
   regions gives incompatible integer inequalities.
4. The [examples](CycSixSnarkGraph.lean) use Allie's base layout and the
   flower-snark superposition of
   [Lukoťka, Máčajová, Mazák and Škoviera, §9](https://arxiv.org/pdf/1212.3641).
   Three disjoint tracks and local cut bounds give
   [cyclic connectivity](CycSixSnarkConn.lean). In any 2-factor,
   cut parity selects a chain in which every successive disjoint pair
   of blocks contains an odd component. The
   [local checks and propagation proof](CycSixSnarkOddness.lean)
   also exclude weak oddness at most two. An explicit even factor
   and an explicit circulation give the matching upper bounds on
   weak oddness and flow resistance.
