# Uniform large-alphabet deletion capacity

Write $p=1-d$ for the survival probability, $L=\log q$ for the log alphabet
size, and $h(p)=-p\log p-d\log d$. All units are nats. The capacity per
surviving symbol satisfies

$$
\frac{C_q(d)}p = L - \frac{h(p)}p + F(pL) + O\!\left(\frac{\log L}{L}\right)
\quad\text{uniformly for }0<p<1,
\qquad
F(A)=\max_{k=1,2,\ldots}\left(\log k-\frac{(k-1)A}{2}\right).
$$

For survival $p=A/\log q$ with fixed $A>0$, the gain over the full
deletion-mask benchmark therefore converges to $F(A)$. The maximizing
integer can be taken to be $\lceil 1/(\exp(A/2)-1)\rceil$. For example,
there is no limiting gain at or above $2\log 2$. Between $2\log(3/2)$ and
$2\log 2$ the gain is $\log 2-A/2$ and repeating each independent uniform
symbol twice attains it to vanishing error. Successive repetitions $k$
and $k+1$ tie at $2\log(1+1/k)$. These are transitions in the asymptotic
formula. No exact finite-$q$ optimality of a particular source is assumed.

[Statement.lean](Statement.lean) declares `gain`, `copies`, `envelope`, and the
claims `Claim.crossover_bounds`, `Claim.capacity_crossover`, and
`Claim.crossover_limit`; [Solution.lean](Solution.lean) proves
`capacity_crossover`, `crossover_limit` and the explicit `crossover_bounds`. The signed error lies between $-6/L$ and
$142\log L/L$ when $L\ge4$, $\log L\ge1$ and $132\log L\le L$.
[Envelope.lean](Envelope.lean) proves the integer optimization.
The [channel definition](../LargeAlphabetDeletion/Statement.lean) uses
independent deletions, with all distributions on length-$n$ input words
allowed. Capacity is the infimum of normalized maximum block mutual
information. Its operational interpretation uses the external Dobrushin
coding theorem and block subadditivity as in
[Cheraghchi and Ribeiro, Theorems 3 and 5](https://arxiv.org/abs/1910.07199).

## Comparison

[Cheraghchi and Ribeiro, equation (19)](https://arxiv.org/abs/1910.07199)
discuss the Mercier–Tarokh–Labeau relative large-alphabet asymptote.
The [fixed-deletion expansion](../LargeAlphabetDeletion/README.md)
has a first correction per survivor of $(2^{2d/p}-1)/q$. Extrapolating
this correction to $p=A/L$ would give exponential growth in $L$ when
$A<2\log 2$, exceeding even the available gap to the erasure rate.

[Mergen's high-deletion analysis, Theorem 4](https://www.gokhanmergen.com/agentic-information-theory/papers/qary-deletion-large-alphabet.pdf)
gives precise estimates for the nested limit taking $p$ to zero first.
Here the retention probability can depend arbitrarily on $q$.
In particular, at positive fixed $pL$ the integer constraint on
multiplicities survives in the limit. The finer estimates in the two
endpoint regimes remain useful there.

## Converse

Take $n=\lceil L/p\rceil$. For a fixed input with letter counts $k_a$,
each copy of $a$ in the trace has at most $k_a$ possible input positions.
Ignoring the order and distinctness restrictions on these assignments
gives the following conditional entropy lower bound in
[Alignments.lean](Alignments.lean).

$$
H(Y\mid X=x)\ge n h(p)-\sum_a pk_a\log k_a .
$$

Let $m=|Y|$ and let $D(Y)$ count all appearances of a letter beyond its
first, including those separated by other letters. Its conditional
expectation is $\sum_a(pk_a-1+d^{k_a})$. With $s=1/L$, use output weights

$$
\frac{s}{1+s}\exp\left((L+2\log s)D(Y)-(L+s)m-s^2m^2\right).
$$

Their sum over traces is at most one. At most $m$ letters can make a new
repeat when prepended, and the quadratic length penalty pays for the
increase in total weight due to those choices. This normalization
in [RepeatScore.lean](RepeatScore.lean) costs $O(\log L)$ nats per
block even for arbitrarily small $p$. Using the number of possible
output lengths directly could cost $\log(n+1)$, which is unbounded at
fixed $L$ as $p$ falls.

[BlockBound.lean](BlockBound.lean) applies the log-sum inequality for this
single output law. The gain per survivor, apart from the normalization
cost, is at most the maximum over $1\le k\le n$ of

$$
\log k-(L-2\log L)\frac{pk-1+d^k}{pk}.
$$

[Collisions.lean](Collisions.lean) bounds the fraction below by
$(k-1)p/(2(1+kp))$. [Optimization.lean](Optimization.lean) shows that
when $(k-1)pL\le32\log L$ we can use the reduced price $L-66\log L$
in the integer maximization. Changing the price back costs at most
$132\log L/L$ because the maximizing length at price $A$ satisfies
$(k-1)A\le 2$. Larger groups already lose at least $4\log L$ to
repeats and are dominated by comparison with $\lceil 1/(pL)\rceil$.

## Achievability

When $k=1$ the ordinary uniform-input lower bound suffices. For a larger
maximizer, $kp\le4/L$. Send independent uniform letters in groups of $k$
identical copies, with a possibly shorter final group.

[Decoder.lean](Decoder.lean) bounds information below by the expected log
ratio of a randomized guessing weight to the source prior. For each full
group, guess the cut in the received word with geometric weights of mean
$\mu=pk$. If the guess is positive, read the first remaining symbol and
drop the guessed number of letters. Otherwise guess the source letter
uniformly. This procedure sums over possible cuts, and the term from
the true cut alone suffices even if adjacent groups contain the same
letter. No group boundaries are supplied to the receiver.

[LengthGuess.lean](LengthGuess.lean) and [Repetition.lean](Repetition.lean)
give at least $(1-d^k)L+\mu(\log\mu-1-\mu)$ nats per full group.
The last group needs no length guess. The expected repeat fraction
is at most $(k-1)p/2$, and [Lower.lean](Lower.lean) proves the claimed
lower bound at every positive blocklength.
