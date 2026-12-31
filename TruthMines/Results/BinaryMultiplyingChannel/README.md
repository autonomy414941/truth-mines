# Sending 0.631837 bits each way on Blackwell's binary multiplying channel

In one channel use the two terminals simultaneously choose bits, and both
observe their AND. Each can use its own message and the previous outputs.
How fast can they exchange independent messages at equal rates?

[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves `TruthMines.Results.BinaryMultiplyingChannel.symmetric_rate`.
For every $\varepsilon>0$ and all sufficiently large $m$, two independent
uniform $m$-bit messages can be exchanged in a fixed number $k$ of uses
with

$$
0.631837\,k \le m,\qquad
\Pr[\text{either decoder errs}]\le\varepsilon.
$$

[Core BinaryMultiplyingChannel](../../Core/InformationTheory/BinaryMultiplyingChannel.lean) defines `Talk` by induction on $k$. At
each node the inputs depend only on the respective messages. The AND
selects the next node. At a leaf each terminal decodes locally. [Statement.lean](Statement.lean) defines `Code`
using the joint error indicator over both messages.

## Comparison

[Schalkwijk, Meeuwissen and Bloemen (1995), §V](https://ris.utwente.nl/ws/portalfiles/portal/265803473/60_03_1995.pdf#page=13)
gave the equal-rate point **0.63072** by combining save-up strategies
with bootstrapping. See also [Bloemen's 1996 thesis](https://doi.org/10.6100/IR463500),
chapter 6, Table 6.1 and equation (6.42), for the comparison with the
1983 rate 0.6305552557. The [problem survey](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html)
lists 0.63072 as the best lower bound found through November 2026.
The new bound concerns symmetric capacity with vanishing average error.
The exact value and the converse remain open. No zero-error claim is made.

## Where the gain comes from

Use symbols of three kinds, central, thin and heavy, with $u,t,d$ possible
values respectively. For the final choice these counts are $54,37,84$.

1. Both terminals send one for a noncentral symbol. After output zero the
   support is an L. At most one symbol is noncentral. Call a position with
   no heavy symbol a *gap*. A standard way to continue is to disclose heavy
   positions by compression, then in each gap ask whether both symbols are
   central. The new strategy keeps some of the positions hidden.
2. In a long block of L's, the left terminal discloses a grouping with
   one left heavy in each triple. It does **not** identify which of the
   three positions this is. Remaining positions have no left heavy.
   In each triple the right terminal discloses its number of heavy symbols.
   With none, disclose the left heavy position and use two ordinary gap
   queries. With two there is no gap. In the leftovers the right terminal
   discloses its heavy flag and each gap gets the ordinary query.
3. With one heavy on each side, write $i,j$ for their positions. They
   differ. The unique gap is the third position. Each terminal sends one
   iff it sees **no thin symbol anywhere in the triple**. This tests whether
   both gap symbols are central, even though neither terminal needs to
   locate the gap. It earns at least the ordinary gap gain. On success
   all four nonheavy symbols are central. The six pairs $i\ne j$ still
   form a cycle in the bipartite graph of possible positions.
4. Use this cycle for a further query. The left terminal discloses a
   distinguished position $m$ chosen by its heavy symbol. Of the $d=p+2r$
   possible values, $p$ select its own position and $r$ select each of
   the others. The right terminal discloses a retention flag. Keep all
   cases with $j\ne m$ and $s$ of its $d$ values when $j=m$. On retained
   cases ask by AND whether both positions avoid $m$. Use
   $(p,r,s)=(20,32,60)$. For a fixed $m$ the counts are

   | Left position | Right position | Count |
   | --- | --- | ---: |
   | off $m$ | off $m$ | $2rd$ |
   | off $m$ | at $m$ | $2rs$ |
   | at $m$ | off $m$ | $2dp$ |

All unexploited branches finish by direct compression. The following
accounting explains the cost of disclosures and why the grouping is legal.

## Accounting in channel uses

Let $B$ be the infimum of asymptotically achievable times per bit in
each direction divided by $\log 2$, using natural logarithms. A source
consists of uniform edges $(X,Y)$ of a finite bipartite graph. Pair it
with an independent copy with roles reversed. Let $D$ be the infimum
time per pair to recover both edges at both terminals from many i.i.d.
pairs. Define its credit by

$$
\Phi=B\big(H(X\mid Y)+H(Y\mid X)\big)-D.
$$

- **Direct compression** gives $\Phi\ge0$. Use conditional typical lists
  and independent bin assignments, then fix good assignments by averaging.
  Pairing ensures the two directions have equal rates. A complete
  rectangle has $\Phi=0$ since a code for it would convert back into a
  binary code at the corresponding rate. These arguments use infima
  over actual codes, so there is no assumption of a particular rate.
- **Disclosure** of a local function by conditional compression earns at
  least the average child credit. Its time cost cancels the drop in the
  entropy term. The opposite copy carries the corresponding disclosure
  in the other direction.
- **Query** by AND with common output $F$ earns at least the average
  child credit plus $B(H(F\mid X)+H(F\mid Y))-2$. The two uses are one
  in each copy. One can lower-bound these entropies by giving the
  observer additional side information. [Information.lean](Information.lean)
  proves the requisite inequality by counting alternatives with the same
  local observation.
- **Fixed lengths** suffice at every branch. Allocate slightly more than
  the mean number of occurrences. Swap selected symbols into independent
  uniform padding words on the branch alphabet. This is an involution
  preserving the uniform law because the branch flags do not change.
  Overflow has vanishing probability, and averaging fixes the padding.
- **Grouping** works conditionally on the left heavy count $a$ among
  $n$ positions. When $3a\le n$, use all permutations putting exactly
  one left heavy in each of $a$ triples and none elsewhere. Each
  admissible pattern has equally many such permutations by symmetry.
  Index them by an extra independent left message label and disclose
  the selected permutation. For a fixed permutation each compatible
  word occurs exactly once, with its label determined by the left word.
  Consequently the reordered source splits into independent uniform
  triples and leftovers. The labels are genuine message data to recover.
  The opening rectangle permits arbitrary such labels, and reblocking
  transfers a credit bound back to single positions. The left heavy
  fraction is $du/(u^2+2ut+2du)<1/3$, so the overflow case vanishes.

## The rate inequality

Write $E(a,b)=a\log((a+b)/a)+b\log((a+b)/b)$ and
$\ell=u^2+2ut+ud$. Use **total credit**, the credit multiplied by the
number of edges. For the ordinary gap, a fixed distinguished position on
the cycle, and the opening rectangle, respectively, use

$$
\begin{aligned}
V &= 2\big(Bu E(u,t)-(u^2+2ut)\big),\\
C &= B\big(2r E(d,s)+2d E(r,p)\big)-4(rd+rs+dp),\\
A &= 2\big((d+t+u)^2-B(d+t)E(d+t,u)\big).
\end{aligned}
$$

The opening query caps the total credit on the L at $A$ per extra
left label. A leftover has credit at least $V/\ell$. A triple has
$3du\ell^2$ edges and total credit at least $6du\ell V+3u^4 C$.
The factor $u^4$ counts the four central symbols after success in the
one-heavy-each case. Weighting by the grouping frequencies gives

$$
\ell^2 V+u^4 C \le \ell^2 A.
$$

[Numbers.lean](Numbers.lean) bounds the four entropy terms from below by
finite positive series and uses an upper bound on $\log 2$. The resulting
strict inequality $B\log 2 < 1000000/631837$ yields the stated fixed
lengths for all sufficiently large message sizes.

## Reading the proof

| Step | Lean files |
| --- | --- |
| Operational rates and compression | [Statement](Statement.lean), [Binning](Binning.lean), [Conditional](Conditional.lean), [Rates](Rates.lean) |
| Credit and independent inputs | [Exchange](Exchange.lean), [Rectangle](Rectangle.lean) |
| Conditional subblocks and queries | [Padding](Padding.lean), [Selection](Selection.lean), [Partition](Partition.lean), [Moves](Moves.lean), [Accounting](Accounting.lean) |
| Reordering with private labels | [Labels](Labels.lean), [Cover](Cover.lean), [Rearrange](Rearrange.lean), [Grouping](Grouping.lean), [GroupedRate](GroupedRate.lean) |
| Opening and triples | [Opening](Opening.lean), [Leftovers](Leftovers.lean), [RightCount](RightCount.lean), [Meeting](Meeting.lean), [GapQuery](GapQuery.lean) |
| Cycle and final estimate | [Pole](Pole.lean), [CycleRate](CycleRate.lean), [Synthesis](Synthesis.lean), [Numbers](Numbers.lean), [Solution](Solution.lean) |
