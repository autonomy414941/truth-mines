# Blackwell's binary multiplying channel near a one-way corner

Let $F(d)$ be the supremum of forward rates in bits per channel use
with reverse rate at least $1-d$. Then

$$
\boxed{\displaystyle
\lim_{d\downarrow0}\frac{F(d)-\tfrac12 h_2(d)}{d^{3/2}}=\frac1{\ln 2}.}
$$

[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves `TruthMines.Results.BlackwellSharp.corner_limit`.
The formal forward rate and entropy are in nats, so the limit there is
one. The deficit $d$ is in bits throughout. Both sides of the limit use
the same [operational region](../../Core/InformationTheory/BinaryMultiplyingChannel/RateDefinitions.lean). Two
independent uniform messages must be recovered with vanishing joint
error by deterministic, fixed-length [feedback codes](../../Core/InformationTheory/BinaryMultiplyingChannel.lean).
The only physical channel use is a pair of simultaneously chosen bits
whose AND is observed by both terminals.

## Context

Shannon's [two-way channel paper](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=392)
introduced the example. The exact region remains open. See also
[Schalkwijk, Meeuwissen and Bloemen (1995), §V](https://ris.utwente.nl/ws/portalfiles/portal/265803473/60_03_1995.pdf#page=13)
on bootstrapping and [Bloemen (1996), chapter 6](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf)
on outer bounds.

The December 3, 6 and 8 attempts at
[Agentic Information Theory](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html)
ask how much of the Hekstra–Willems outer expansion is operational.
The December 3 write-up derives the same coefficient for an **outer**
region. It also reports an independent-input correction of order
$d^2\log(1/d)$. The December 8 feedback construction gains only
$d^{\Theta(\log(1/d))}$ above independent signaling near the corner.
These comparisons are to unrefereed analyses. The earlier
[pair construction](../BlackwellCorner/README.md) in this repository
attains one eighth of the proposed outer coefficient. The result here
settles the coefficient for the actual channel, with an independent
proof of the requisite upper bound. It does not determine the symmetric
capacity.

## Lower bound

Use natural logs and write $x=\sqrt d$. The opening chooses a left
silence with probability $p$ and a fair right bit. It earns $h(p)/2$
and $(1-p)\ln 2$ in the two directions. Among zero outputs, right
ones occur only at left silences. The silences are rare, so each can
be placed at a hidden uniform location among many slots by disclosing
a permutation. The location carries a label known on the left and
visible on the right exactly at a right one. [Slots.lean](Slots.lean)
and [Arrange.lean](Arrange.lean) implement this using two disjoint
sets of slots per pair in the existing grouping theorem.

### A pool of hidden indices

Pool $k$ such labels and disclose the number $m$ of right ones. Their
locations form a uniform $m$-subset $J$ of the $k$ positions. On
average at least $k\ln 2-\ln(k+1)$ nats of index entropy remain.
Give every label independent shares indexed by all subsets. The tape
for an $m$-subset $S$ is the sum of its shares in $S$. The right knows
the tape for $J$. Every other $S$ contains a position outside $J$, so
its tape can be translated arbitrarily without changing the observation
or any other tape. [Shares.lean](Shares.lean) and
[Projection.lean](Projection.lean) prove the full conditional counting
identities needed to run a projected protocol and finish the original
source. No secrecy assumption or extra channel is used.

### Repeated queries

Let $q=1/\ell$ for an integer $\ell\ge 8$. On an ordinary row the
left chooses one of $\ell$ bins uniformly and sends one. On an exceptional
row it sends zero. The exceptional probability is $\alpha=qx/(1+qx)$.
The right is instructed to send one on an exceptional row or when the
index is in the chosen bin. Otherwise it learns the bin and uses a
private coin. The left discloses an action vector masked with fresh
letters of the tapes, so the right can unmask just its own entry.
See [Keys.lean](Keys.lean) and [Condition.lean](Condition.lean).

While all posterior atoms have mass at most $q^2$, rebalance the bins.
Each bin has probability $z\le q+q^2$. The coin bias $(1/2-z)/(1-z)$
makes the output fair on every ordinary row. At each forced action
the ratio of exceptional to ordinary labels is $x$. Thus a query earns
at least

$$
\frac{q}{1+qx}\big[(1+x)\ln(1+x)-x\ln x\big],
\qquad \frac{\ln 2}{1+qx}.
$$

After the query disclose the row. The expected cost in index entropy
is at most $q\ln 2+9q^2$ by [EntropyCost.lean](EntropyCost.lean).
For a heavier atom, test membership and stop on a hit. With
$C=q\ln 2+10q^2$ and $t$ elapsed queries or tests,
[Iteration.lean](Iteration.lean) guarantees at least

$$
\max\{0,(H(J)-2/q^2-tq^2)/C\}
$$

additional queries in expectation, with $H(J)$ the current posterior
entropy. The offset released on a hit covers the entropy of each
heavy test. The potential is zero by a finite horizon uniform in $m$.
Choose $q$ small, then $k$ large, so the number $\beta$ of queries
per opening silence satisfies $\beta q$ arbitrarily close to one.
The slot alphabet can be large but is fixed before $d$ tends to zero.

### Actual rates

Disclosures and private labels are charged through the
[unequal-rate coding argument](../BlackwellCorner/README.md).
The construction uses independent payloads in both directions and
takes a limit of fixed-length codes. [Yield.lean](Yield.lean) and
[Approximate.lean](Approximate.lean) obtain the opening rates plus
$p\beta$ times the two query yields, divided by $1+p\beta$.
Choosing $p=d/(1+\beta\alpha)$ suffices for the reverse rate. The
$-x\ln x$ term compensates for decreasing $p$ from $d$. The remaining
term gives coefficient $\beta q$ in the limit. See
[Balance.lean](Balance.lean) and [Lower.lean](Lower.lean).

## Upper bound

[Support.lean](Support.lean) and [Prices.lean](Prices.lean) apply three
sequential Kraft inequalities to an arbitrary code. Fix the left
message, the common past, and the right input history. The right
next-bit frequency $b$ is now known. Charge the right receiver's
log loss with weight one, the left receiver's with weight $L$, and
the right's own input loss with weight $\nu$. The left prediction
does not use $b$. Each receiver predicts only when it sends one.

Put $s=-\ln x$, $A=d(1+2s)$, $L=(s+A/2)/\ln 2$ and
$\nu=x/(\ln 2-h(e))$ for a small fixed $e>0$. Predict a left silence
on the right with odds $\exp(-s/b)$ when $b>0$. The residual cost
$b\exp(-s/b)$ has tangent $d/2+A(b-1/2)$ at $1/2$.
[Tangent.lean](Tangent.lean) covers the tangent error using the
$\nu$-weighted saving over a fair prediction of the right's own input.
For $b\ge 1-e$ the saving is at least $\ln 2-h(e)$, enough for a
residual as large as $x$. A tilted left prediction cancels the slope.
[Direction.lean](Direction.lean) gives, in nats,

$$
R_1+(L+\nu)R_2\le (L+\nu)\ln 2+d/2+A^2.
$$

At $R_2=(1-d)\ln 2$, the upper coefficient is at most
$\ln 2/(\ln 2-h(e))$ as $d$ tends to zero. Now let $e$ tend to zero.
[Upper.lean](Upper.lean) proves the resulting bound uniformly over
achievable rates.
