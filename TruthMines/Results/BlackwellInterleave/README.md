# Interleaving pairs and singletons on Blackwell's binary multiplying channel

In [Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)), `TruthMines.Results.BlackwellInterleave.le_symmetricCapacity` proves

$$
0.6331358 \le C_{\rm sym}.
$$

More explicitly, `interleaving_codes` gives, for every $\epsilon>0$ and all
sufficiently large $n$, two independent uniform messages each of rate at least
$0.6331358-\epsilon$ bits per use, with probability of either decoder erring
at most $\epsilon$. The two terminals see the same AND of their inputs.
[The code definition](../../Core/InformationTheory/BinaryMultiplyingChannel.lean) allows
deterministic dependence on the local message and all earlier outputs.
The length is fixed in advance.

## Comparison

[Schalkwijk, Meeuwissen and Bloemen (1995), §V](https://ris.utwente.nl/ws/portalfiles/portal/265803473/60_03_1995.pdf#page=13)
gave **0.63072**. See also [Bloemen (1996), Table 6.1 and (6.42)](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf)
and the [problem survey](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html).
The earlier [six-cycle construction](../BinaryMultiplyingChannel/README.md)
here gives **0.631837**. It forms triples first and takes advantage of those
that happen to have one heavy letter from each side. The present construction
lets the second terminal match two lists using its own observations. The matched combinations
use over 99.999% of the nominal supply of left heavies.

The [exponential converse](../BlackwellConverse/Capacity.lean) bounds the
same capacity by 0.639083. The exact value remains open.

## The two rearrangements

Each alphabet consists of 9 central, 6 thin and 14 heavy letters. First test
whether both letters are noncentral. In a block of zero outputs, per 49
positions on average there are 14 left heavies, 14 right heavies and 21
*gaps* containing no heavy letter. Each noncentral letter faces a central one.

1. The left terminal forms 14 pairs with one left heavy in each and leaves
   21 singletons. Within a pair a public swap places the heavy according to
   its subclass of size 5 (rare orientation) or 9 (ordinary orientation).
   The right terminal sees its two physical letters. Each pair and each
   singleton has one eligible spot with probability $2/5$ of a right heavy.
2. The right terminal attaches a singleton to each pair, requiring opposite
   right-heavy indicators in the two spots. A combination thus has exactly
   one gap. The seven further singletons are ordinary gaps. The two
   permutations are chosen jointly. At fixed counts every word has equally
   many choices by transitivity on pairs of patterns.
3. In a combination both terminals send one iff they see no thin letter.
   This tests for an all-central gap and earns at least the ordinary gap
   payoff. It succeeds with probability $3/7$ without locating the gap.
4. On success the right terminal knows the orientation if the right heavy
   is in the pair. It discloses whether that happened in the rare
   orientation. Discard these 10 of 70 cases. For the other 60, ask one
   more AND. The left sends one in the ordinary orientation, the right
   sends one for a heavy in the singleton. The weights before discard are

   | Left orientation | Heavy in pair | Heavy in singleton |
   | --- | ---: | ---: |
   | Rare | 10 | 15 |
   | Ordinary | 18 | 27 |

   The uncertain fibres have ratios $27:18$ and $27:15$. The independent
   central letters are enumerated in physical order in [Clean.lean](Clean.lean).

## Dependence from the matching

A packet of combinations with a prescribed number of pair heavies has
dependent orientations of the right heavy across the packet. Simply
multiplying the reference payoff by packet length would need justification.

[Robust.lean](Robust.lean) scores a query at a sample by the sum of its
two conditional surprises less the price of a use. Under restriction to
any subset, subtract the mean loss of log fibre size for each view. These
corrections telescope exactly through paid queries. Upon a local disclosure
each correction can only decrease by the [log-sum inequality](Penalty.lean).
[Plan.lean](Plan.lean) allows the restriction to correlate a combination
with all remaining combinations. Hence one correction per terminal suffices
for the whole packet.

Each correction is bounded by the negative log probability of the subset.
For a packet of length $k$, specifying a count therefore costs on average
at most $2\log(k+1)$. [Profile.lean](Profile.lean) selects a count close to
$2k/5$ retaining the desired score. At fixed count, all patterns have
equally many ways of assigning the reference law's private labels of
multiplicities 2 and 3. [Tags.lean](Tags.lean) discharges these labels.

## Rate accounting

Use nats and charge $b=2(0.6331358)\log 2$ for a channel use. Write
$E(a,c)=(a+c)\log(a+c)-a\log a-c\log c$. The gap and combination scores
are bounded below respectively by

$$
g=2E(9,6)/21-b, \qquad
t=g+3\big(9E(3,2)+3E(9,5)-60b\big)/490.
$$

With tolerance $10^{-7}$, take a common large multiple of 14,000,000
combinations and 7,000,000 further gaps from 14,000,014 pairs and
21,000,021 singletons, themselves formed from 49,000,098 zeros.
[Scale.lean](Scale.lean) checks that typical counts suffice.
[Estimates.lean](Estimates.lean) includes the two shortage losses and
bounds the payoff per zero below by 0.0446255. This makes the total
payoff per opening strictly positive,

$$
40E(20,9)/841-b+(441/841)\,0.0446255>0.
$$

Disclosures use the conditional compression and supplementary-message
accounting of [BlackwellCorner](../BlackwellCorner/README.md).
[Rates.lean](Rates.lean) pairs the strategy with its reflection to equalize
the directional gains. The minimum-time argument absorbs the supplementary
messages, leaving an ordinary fixed-length feedback code.
