# Large-alphabet capacity of multiple deletion traces

Send one word through $t$ independent deletion channels. Each reader
misses each input letter with probability $d$ and sees the others in
order. Fix $0<d<1$ and use natural logs. Write $q$ for alphabet size and
$C_{q,t}$ for capacity per input symbol.

Two losses have different scales. An input site vanishes with probability
$d^t$. Two successive sites have **no reader in common** with probability
$B^t$, where $B=d(2-d)$. In particular, even if the surviving letters
are all distinct, their order can be ambiguous.

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) state and
prove both terms in a growing range of trace counts. For any integer sequence $t=t(q)\to\infty$ eventually satisfying
$t\le c_d\log q$,

$$
\log q-C_{q,t}=d^t\log q + (\log 2+o(1)) B^t.
$$

Here $c_d>0$ is explicit in [Statement.lean](Statement.lean) (analyzed in
[Regime.lean](Regime.lean)) as `Parameter.slope`. The two terms exchange dominance when
$(2-d)^t$ is on the scale of $\log q$. This includes the transition
$t\sim\log\log q/\log(2-d)$ well inside the allowed range.
The theorem `capacity_many` takes the block length limit separately
at each $(q,t)$.

## Fixed trace count

For each input position let its mask be the set of readers seeing that
position. Let $S_m$ be the alignment of all slots in the $t$ output
strings from $m$ inputs. It records which slots came from the same
input position. It includes the output lengths and omits the original
indices. Write $h$ for binary entropy. Define

$$
a_t=\inf_{m\ge1} H(S_m)/m,\qquad L_t=t h(d)-a_t.
$$

For every fixed integer $t\ge1$, `capacity_limit` gives

$$
\lim_{q\to\infty}\big[(1-d^t)\log q-C_{q,t}\big]=L_t.
$$

The [upper](Converse.lean) and [lower](Lower.lean) estimates place
capacity between $(1-d^t)\log q-L_t-O_{d,t}(\log q/q)$ and
$(1-d^t)\log q-L_t+O_{d,t}(1/q)$. All constants are specified in
Lean. The lower estimate holds already with iid uniform input.
[Alignment.lean](Alignment.lean) gives finite brackets
$0\le H(S_m)/m-a_t\le t\log(m+1)/m$. One can enumerate $S_m$
by grouping the $2^{tm}$ masks by their partitions of slots.

For $t\ge2$ the loss $L_t$ strictly exceeds $h(d^t)$, the large-alphabet
loss for a receiver given the ordered union of all survivors. The latter
channel is [single deletion](../LargeAlphabetDeletion/README.md) with
deletion probability $d^t$. Quantitatively, put
$D_t=(B^t-2d^t+d^{2t})/(1-d^t)$ and $R=d+(1-d)d^2<B$.
[Order.lean](Order.lean) and [Many.lean](Many.lean) prove

$$
0<(\log 2)D_t\le L_t-h(d^t)
  \le(\log 2)\left(D_t+\frac{R^t}{1-d}\right).
$$

## Problem and scope

[Cheraghchi and Ribeiro, Section 7](https://arxiv.org/abs/1910.07199)
ask for nontrivial multi-use deletion capacity bounds beyond small
deletion probabilities. Their Theorem 13 describes small-$d$ results
of Haeupler and Mitzenmacher for a uniform codebook.
[Brakensiek, Li and Spang, Theorems 1.12–1.13](https://arxiv.org/abs/1908.03996)
match the order of the number of traces needed at rate $1-\varepsilon$
with a sufficiently large alphabet. They ask how alphabet size trades
off against trace count. Our results give an additive capacity expansion
for arbitrary fixed deletion probability in the large-alphabet regime.
They leave open the general fixed-alphabet problem, including the
binary case, and do not give efficient codes.

[Statement.lean](Statement.lean) (with basic properties in [Model.lean](Model.lean)) defines the information capacity checked here,

$$
C_{q,t}=\inf_{n\ge1}\frac1n\sup_{P_{X^n}} I(X^n;Y_1,\ldots,Y_t).
$$

The supremum covers arbitrary input laws. Each source is a finitely
supported expectation on words of the prescribed length.
[Rows.lean](Rows.lean) proves conditional independence with the
ordinary deletion transition probabilities. The receiver gets only the
ordered tuple of strings. In Lean, `noise` is **negative** binary entropy.

The operational identification is external. Revealing a cut in each
read makes two independent block channels conditional on the inputs.
Data processing and entropy subadditivity therefore make the
unnormalized block maxima subadditive, identifying the infimum with the
limit. [Con and Ribeiro, Theorems 4 and 10](https://ronicon.bitbucket.io/PapersPDF/Corr_Sync_Channels_CR.pdf)
identify information and coding capacities. Each component here is
admissible with itself as the auxiliary channel. Output entropy is
linear at most, concatenation is deterministic, and the per-block
cut information and the log of the maximum number of segmentations
are each bounded by $\log(m+1)$ per read for blocks of length $m$.
A fixed prefix or suffix needs just its output length. The rate
preservation condition for the tuple is immediate with this choice.

## Proof outline

**Converse.** [Read.lean](Read.lean) represents an alignment by the set
of all possible colorings of its slots by natural numbers. Two distinct
origin classes can always receive different colors. Under uniform iid
input, conditional on $S_m$, the colors of the live classes are iid
uniform. Consequently the expected log cost of the reference law on
$(S_m,Y)$ is $H(S_m)+m(1-d^t)\log q$ under *any* source
([Marked.lean](Marked.lean)). Repeated input letters can reduce
$H(Y\mid X)$. The [two-lag score](../LargeAlphabetDeletion/Converse.lean)
in a single read, scaled by $t$, pays for this reduction. Its exponential
moment under the reference law is at most $(1+K_{d,t}/q)^m$
([Score.lean](Score.lean)). A weighted entropy inequality now bounds
the actual output entropy plus the score, with no restriction on
source correlations.

**Inferring alignment.** To bound $H(S_m\mid Y)$ under iid input, cut at
the next mask containing every reader, or at the end. Guess the first
symbol common to all reads, minimizing the maximum prefix length needed
to see it. For a segment of $k$ inputs this identifies the cut and
its alignment if its letters are distinct and none appears in the
next $k$ slots of any read ([Detect.lean](Detect.lean)). Conditional
on any masks, the failure probability is at most $(t+1)k^2/q$.
[Probe.lean](Probe.lean) gives the default guess odds $q$ to one
against guessing a mask sequence with a stop token. Thus an exceptional
segment costs at most $\log(q+1)+(k+1)\log(2^t+1)$. Charging the
cubic waiting time at every possible starting site avoids conditioning
on previous guesses. Its expectation is uniformly bounded in block
length by [Moments.lean](Moments.lean). The stochastic guess enters
only through an entropy inequality.

**Order.** Remove blank columns and condition on the live count.
[Mixture.lean](Mixture.lean) bounds the cost of the count by
$\log(m+1)$. In the resulting iid sequence of nonempty masks, measure
the extra entropy of revealing the first mask given the alignment.
This also determines where to cut each read to obtain the tail
alignment. If the first two masks are disjoint, swapping them preserves
the alignment. For the two possible starts, the sum of the negative
log posterior probabilities is at least $2\log 2$. Averaging over the
swap gives the lower bound without having to select disjoint pairs of
positions ([Swaps.lean](Swaps.lean)).

Conversely, a candidate for the first mask must be disjoint from
every mask before its occurrence. For a nonempty mask $a$ let $r(a)$
be the chance an independent active mask misses it. This is at most
$d$. A uniform guess among $j$ candidates costs $\log j\le(j-1)\log 2$.
The expected candidate count is at most
$1+\mathbb E r+\mathbb E r^2/(1-d)$
([ChoiceMean.lean](ChoiceMean.lean)). The first extra term matches
the swap bound. Restoring the active fraction, the second moment
is at most $R^t$ by independence across readers
([Disjoint.lean](Disjoint.lean)). Finally [Scale.lean](Scale.lean)
bounds the alphabet errors exponentially in $t$, giving the joint limit.
