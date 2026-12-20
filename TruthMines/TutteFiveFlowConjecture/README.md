# A 5-flow from a 4-flow whose zeros all meet one vertex

Let $G$ be a finite loopless cubic multigraph in which every cut separating
two cycles has size at least six. Suppose $G$ has an integer circulation
$f$ with $|f(e)|<4$ on every edge, and every zero of $f$ is incident to one
vertex $h$. Then **$G$ has a nowhere-zero integer 5-flow**.

The [main theorem](UnconditionalHubClawFiveFlow.lean) is
`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow`.
It allows either orientation on each edge. In particular, if deleting $h$
leaves a graph with a nowhere-zero 4-flow, extend that flow by zero on the
three deleted edges. This is a partial result on
[Tutte's 5-flow conjecture](https://arxiv.org/pdf/1412.5398#page=1).
Kochol's reduction places a smallest counterexample among cyclically
6-edge-connected cubic graphs. The theorem leaves open graphs with no
such vertex and flow.

## Where the hypothesis reaches

Write $r_f$ for the minimum number of zeros of a 4-flow, $\omega$ for the
minimum number of odd components in a 2-factor, and $\omega'$ for the
corresponding minimum over spanning even subgraphs, counting isolated
vertices. See [the definitions](Defs.lean) and [the cut condition](SnarkStrictDefs.lean).

For every $m\ge5$, `cycSixFlowSnark (2 * m)` satisfies the hypothesis with
all three edges at the hub zero, and

$$
r_f=3,\qquad \omega'=4,\qquad \omega\ge m.
$$

The [existence theorem](CycSixSnarkOddness.lean)
`exists_cyclicallySixConnected_hubClaw_flowResistance_three_oddness_ge`
takes $m=\max(B,6)$ to give oddness at least six and at least any requested
bound $B$. Its conclusion includes the 5-flow obtained from the main theorem.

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

## Proof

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
