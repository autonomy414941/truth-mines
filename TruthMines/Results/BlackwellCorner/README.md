# Feedback gain near a one-way corner of Blackwell's binary multiplying channel

At each channel use the two terminals simultaneously send bits and both
observe their AND. Let $F(d)$ be the largest forward rate in the closed
capacity region when the reverse rate is at least $1-d$. Use bits per
channel use and let $h_2$ denote binary entropy in bits.

[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves

$$
\liminf_{d\downarrow 0}
\frac{F(d)-h_2(d)/2}{d^{3/2}} \ge \frac{1}{8\ln 2}.
$$

More precisely, `TruthMines.Results.BlackwellCorner.corner_lower` gives achievable
rate pairs for every sufficiently small positive $d$ and every fixed
coefficient strictly below this one. The Lean statement uses natural
logarithms, so the coefficient there is $1/8$.
[Core operational rates](../../Core/InformationTheory/BinaryMultiplyingChannel/RateDefinitions.lean) uses independent uniform messages, vanishing
joint error and fixed lengths. Its `Rates a b t` asks for all large
block sizes $n$, at least $n(a-\varepsilon)$ and $n(b-\varepsilon)$
nats of messages and at most $n(t+\varepsilon)$ channel uses for
arbitrarily small slack and error. The protocols use the original
[Talk](../../Core/InformationTheory/BinaryMultiplyingChannel.lean) model.

## External comparison

The open problem is the capacity region of Blackwell's two-way channel,
introduced by Shannon in *Two-way communication channels* (1961).
[Schalkwijk, Meeuwissen and Bloemen (1995), §V](https://ris.utwente.nl/ws/portalfiles/portal/265803473/60_03_1995.pdf#page=13)
combine save-up strategies with bootstrapping near equal rates.
[Bloemen (1996), chapter 6](https://doi.org/10.6100/IR463500)
reviews the constructive and converse bounds.

The December 3, 6 and 8 write-ups on the
[Agentic Information Theory problem page](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html)
specifically distinguish two possible orders of the corner correction.
They report an independent-input correction of order $d^2\log(1/d)$,
a feedback improvement over independent inputs of size
$d^{\Theta(\log(1/d))}$ from a rare-history strategy, and a
Hekstra–Willems outer correction of $d^{3/2}/\ln 2+o(d^{3/2})$.
Those unrefereed comparisons are external to this proof. The new
operational lower bound reaches the larger order. The optimal coefficient
and the exact capacity region remain open.

## A group with two silences

Use natural logarithms below. Open with silence (input zero) of
probability $p$ on the left and a fair bit on the right. This gives
$h(p)/2$ forward and $(1-p)\ln 2$ reverse. In the positions with output
zero, right ones lie among the left silences. Given the left word and
the opening outputs, the right bits at those silences are independent
fair bits.

The left discloses a permutation placing almost all silences in pairs.
Each pair occupies two places in a group with two distinguished positions
and $m$ other positions called poles. The allowed pairs are

* the two distinguished positions, or
* a distinguished position and a pole.

The order hides the pair within each group. All $2m+1$ pairs are equally
likely. The left can select the permutation by using extra independent
message data because every word of the given weight admits the same
number of orders. The proof in [Arrange.lean](Arrange.lean) uses the
regular covers of the earlier symmetric argument. The new
[Grouping.lean](Grouping.lean) and [Frequency.lean](Frequency.lean)
allow two marks and keep both directional rates.

The right discloses whether the group contains exactly one right one.
This happens half the time. In such a group, use one additional AND.
The left sends one if it has a pole. The right sends one if its one
is at a distinguished position. Write $q=1/(2m+1)$.

* On an ordinary pair the left sees a fair output. On the exceptional
  pair it knows the output. The reverse information is $(1-q)\ln 2$.
* For each distinguished right position, the right sees $m$ possibilities
  with output one and one with output zero. A pole gives no uncertainty.
  The forward information is
  $q\,[m\ln(1+1/m)+\ln(m+1)]$.

[Pairs.lean](Pairs.lean), [RightMark.lean](RightMark.lean) and
[Pattern.lean](Pattern.lean) check this count with all private labels
retained. [Opening.lean](Opening.lean) combines the two phases.
There are $p/4$ extra queries per opening in the limit.
[Achieve.lean](Achieve.lean) proves that, for $2(m+2)p<1$, the two
information totals divided by $1+p/4$ are achievable.

## Why the disclosures work at unequal rates

Fix a positive target pair $(a,b)$ in nats. Write $B$ for the least
asymptotic time to exchange a unit of that pair. For a uniform source
edge with observations $X,Y$, a gain $(t,r,s)$ means that for some
$q'\ge0$ one can recover the edge in time $t+q'B$ while carrying extra
independent messages of at least

$$
q'a+r-H(X\mid Y),\qquad q'b+s-H(Y\mid X)
$$

nats per sample, up to arbitrary slack. The multiplier can depend on
the slack. [Batch.lean](Batch.lean) through [Deal.lean](Deal.lean)
track the supplementary messages in composition. Conditional binning
in [Compression.lean](Compression.lean) fills both directions when only
one terminal has a disclosure to send. Its cost cancels the entropy
drop. A channel query earns the conditional information at each receiver
and costs one use. [Sampling.lean](Sampling.lean) and
[Branches.lean](Branches.lean) handle random branch counts by a fixed
allocation and padding, with overflow probability tending to zero.

On a rectangle the original data are independent messages too.
A gain $(t,ta,tb)$ for $t>0$ would send $(q'+t)$ units in time
$q'B+t$. Minimality forces $B\le1$, even with arbitrarily small
slack and unbounded $q'$, as proved in [Rectangle.lean](Rectangle.lean).
Thus the coding argument makes no free side channel available.

## Balancing the rates

Take $x=\sqrt d$, $m=\lceil1/x\rceil$, $p=d/(1+q/4)$.
The reverse rate suffices. By entropy concavity, replacing $d$ with $p$
costs at most $(d-p)\ln(1/p)/2$ forward. Since $(m+1)^2p\ge1$,
the $\ln(m+1)$ term in the additional forward information pays for
this loss. The remaining term gives $d^{3/2}/8+o(d^{3/2})$ nats.
[Balance.lean](Balance.lean) and [Solution.lean](Solution.lean)
give an explicit finite-$d$ estimate for $0<d\le1/64$.
