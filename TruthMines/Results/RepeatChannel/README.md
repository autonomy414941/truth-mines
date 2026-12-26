# Sharp large-alphabet loss for repeat channels

An input symbol independently produces $N$ copies of itself. The receiver
gets their concatenation without boundary marks. Let $d=\Pr(N=0)$,
$p=1-d$, $0<d<1$ and $h(d)=-d\log d-p\log p$. Use nats per input symbol.
Suppose the positive support of $N$ contains $i,j,i+j$ for some positive
integers $i,j$, possibly equal. Then at fixed copy law,

$$
C_q=p\log q-h(d)-
  \left(\frac{p^2}{-\log d}+o(1)\right)\frac{\log\log q}{q}.
$$

In particular, for Poisson repetition with any fixed mean $\lambda>0$,
the coefficient of the loss below the mask benchmark is
$(1-e^{-\lambda})^2/\lambda$. The same theorem covers independent
deletion, transmission and duplication with any three positive probabilities.
The two limits are `capacity_expansion` and `poisson_expansion` in
[Solution.lean](Solution.lean) (stated as `Claim.capacity_expansion` and
`Claim.poisson_expansion` in [Statement.lean](Statement.lean)).

## Context and scope

[Cheraghchi and Ribeiro](https://arxiv.org/abs/1910.07199) discuss repeat
channels in Section 1 and the large-alphabet problem in Sections 3 and 6.
They describe leading-order scaling results of Mercier, Tarokh and Labeau,
including channels with deletions and replications.
[Aghajan and Duman](https://arxiv.org/abs/2611.36585) compare binomial and
Poisson repetition in their work on high deletion.
[Kovačević](https://arxiv.org/abs/2607.28281) determines capacity for
a family of sticky channels, for which $d=0$.
Here the overlap in the support implies that a single surviving symbol and
two identical consecutive survivors can produce the same observed length.
Any fixed positive overlap suffices. For [pure deletion](../LargeAlphabetDeletion/README.md)
there is no such overlap and the first correction is positive of order $1/q$.
The new law therefore gives both a different sign and a different scale.

[Statement.lean](Statement.lean) (with helper lemmas in [Copies.lean](Copies.lean)) starts with any probability mass function on
the nonnegative integers. [Statement.lean](Statement.lean) and [Channel.lean](Channel.lean) factor the channel
into independent thinning and independent draws of the total length for
each constant run of survivors. Given $k$ survivors in a run the length
is the sum of $k$ iid draws of $N$ conditional on $N>0$. Output coordinates
are the run labels and their lengths. At resolution $m$, each total is
capped at $m+1$. Positive summands can be capped during the addition too.
[Statement.lean](Statement.lean) and [Information.lean](Information.lean) use the expected log likelihood
ratio and define the information capacity by

$$
\inf_{n\ge1}\ \sup_{P_{X^n},\,m\ge0}\ \frac{I(X^n;Y_m)}{n}.
$$

The expansion for this definition is checked in Lean. The usual
identifications are external. For each fixed input law and block length,
censoring can only decrease mutual information. The full output is
recoverable from $Y_m$ except when some length reaches the cap. The
information gap is at most the probability of this event times $n\log q$,
since the event is itself visible. It tends to zero by almost sure
finiteness. The supremum over resolutions thus recovers the countable
output formula. For finite mean, including the Poisson example, the
operational interpretation uses Dobrushin's coding theorem and block
subadditivity as in [Cheraghchi and Ribeiro, Theorems 3 and 5](https://arxiv.org/abs/1910.07199).
We make no operational claim for infinite mean and no uniformity claim
as the copy law varies with $q$.

## Converse

Write $S$ for the sequence of survivors before replication and $Z$ for
its run labels. Put $D=|S|-|Z|$. Two mechanisms compete. Equal adjacent
survivors lose some fraction of $\log q$ through merging. Avoiding them
deprives the output of matches at a growing number of short distances.

* [Overlap.lean](Overlap.lean) and [RunCost.lean](RunCost.lean) bound
  the information obtainable from run lengths by comparing to a common
  distribution. Normally use the law for a singleton. With probability
  $1/q$ choose a geometric number of extra survivors, capped
  at $n$, and simulate a run length accordingly. The cost for
  one survivor is at most $2/q$. A run with two survivors gets a discount
  on a common atom with the singleton. At three or more survivors the
  geometric component already suffices. The resulting price for each
  extra survivor is at most $(1-\delta)\log q$ for a fixed $\delta>0$,
  uniformly in resolution for large $q$.
* For $0\le r<1$ let $P_r(s)$ sum $r^{j-i-1}$ over equal pairs $i<j$
  in $s$. Thus $P_0(S)=D$. [Collapsed.lean](Collapsed.lean) controls
  ambiguity of deletion flags given $Z$ and the input by a constant times
  $\mathbb E P_{1/2}(S)$ plus $n/q$. If the current letter differs from
  the preceding survivor, a deletion can imitate retention only if the
  next survivor matches one of them. The [first-flag bound](FlagCost.lean)
  uses the first two positions of the future trace to handle small
  probabilities. A boundary term carries half the usual credit.
* [Partition.lean](Partition.lean) tests avoidance among the preceding
  $J$ run labels. Each match costs $B$, and a slower geometric score $P_t$
  rewards matches farther away. A sum of prefix deficits pays for repeated
  letters inside the window. The saving per label is
  $(1-e^{-B})J/q-O_t(1/q)$. All short-match charges are bounded by
  $(B+1)r^{-J}P_r$ for $1/2\le r<t<1$. Moving between $Z$ and $S$ costs
  at most a constant times $D$ per geometric statistic.
* [Pairs.lean](Pairs.lean) gives exactly
  $\mathbb E[P_r(S)\mid X=x]=p^2P_{d+pr}(x)$.
  [Tuning.lean](Tuning.lean) splits input lags at $\log\log q/|\log d|$.
  At shorter lags the discount $\delta\log q$ on adjacent matches pays
  the charges, and at longer lags the $P_t$ reward pays them.
  For every $A<p/|\log d|$ one can take $J=\lfloor A\log\log q\rfloor$
  by fixing $r$ close enough to one and $t=1-(1-r)^2$.
  [Necessary.lean](Necessary.lean) gives the full coefficient by taking
  $A$ arbitrarily close and $B$ arbitrarily large.

## Matching source

Choose $K=\lceil\log\log q/|\log d|\rceil$. Generate from right to left,
uniformly excluding the next $K$ letters. [Decoder.lean](Decoder.lean)
uses only the run labels. Guess the deletion flags with their true
probabilities and, for each survivor, guess with probability $1/q$ that
it repeats the previous survivor. Keep the contribution of the true
choices to the guessing weight. The expected number of repeats after
thinning is at most $npd^K/(q-K)$.

At a deleted coordinate the following $K$ input letters are already
available when summing over completions. A second set of exclusions
comes from visible letters on the other side. [Reservation.lean](Reservation.lean)
records their remaining lifetimes. An overlap between the two sets needs
an equal pair within distance $2K$ and costs at most $K$ exclusions.
[SourcePairs.lean](SourcePairs.lean) controls this error. The second set
reduces the leading loss from $pK/q$ to $p^2 K/q$.

[Construction.lean](Construction.lean) gives the rate for every block
length. [Sufficient.lean](Sufficient.lean) bounds the loss by
$(p^2 K + 6K^2/q + 4)/q$ for $2K\le q$ and $d^K\log q\le 1$.
