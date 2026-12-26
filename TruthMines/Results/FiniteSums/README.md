# Dimension-free Rényi comparison for independent finite sums

Let $S=X_1+\cdots+X_n$ in any abelian group. The variables are independent
with finite, possibly different supports. Suppose each nonzero atom of each
$X_i$ is at least $\delta>0$. For every integer $k\ge1$ and real order
$\alpha\ge 2^{-k}$,

$$
H_\alpha(S)\le \frac{16(k+1)}{\delta} H_\infty(S).
$$

The same constant works for arbitrary groups, including those with
2-torsion. The theorem includes Shannon entropy at $\alpha=1$.
It answers the two positive-order questions of
[Jiange Li, Section 4](https://arxiv.org/pdf/2609.01529#page=10).
For biased Bernoulli sums use the common lower bound on both bit
probabilities. For uniform $q$-ary sums take $\delta=1/q$, even if
some labels coincide after weighting. Neither the alphabet nor the
weights have to follow an arithmetic progression.

In [Theorem.lean](Theorem.lean), in the namespace
**TruthMines.Results.FiniteSums.Law**, the three statements **dyadic_comparison**,
**entropy_comparison** and **dimension_free** give the power-sum estimate,
the displayed inequality and the existential formulation. A law gives
its exact finite support and real probabilities, **roll** is repeated
independent convolution, **R** is Rényi entropy in nats, and **Hinf** is
minus the log of the largest probability. The method loses a logarithmic
factor as $\alpha$ tends to zero. Madiman's sharp endpoint remains open.

## A fair comparison sum

Write $M_a(P)=\sum_x P(x)^a$ for a probability mass $P$, and $H$ for
Shannon entropy. For each summand choose a reference $u_i$ in its
support. Give each label $b$ one independent fair bit of weight $b-u_i$.
Let $F$ be the sum of these bits over all labels and summands. We show

$$
M_a(S)\le M_{a/2}(F)^2 \quad(0<a\le1),\qquad
H(F)\le 4H_\infty(S)/\delta.
$$

The first estimate holds for every choice of references. The second
holds for a suitable choice.

### The two marginals

Start with a uniform subset $A$ of the labels of a summand of law $p$.
For each $b\in A, c\notin A$, swap $b,c$ with probability $4p(b)p(c)$,
using the remaining probability for no change. The sum of the swap
probabilities is $4p(A)(1-p(A))\le1$. The transition is symmetric, so
the resulting subset is again uniform. For $b\ne c$ the unconditional
probability of this ordered swap is $p(b)p(c)$. The change in the sum of
the selected weights has the distribution of the difference of two
independent draws from $p$.

Applying the construction independently to all summands represents
$S-S'$ as the difference of two dependent copies of $F$, where $S'$ is
an independent copy of $S$. The formal proof uses just the dual inequality
**Cover** for tests $h(x-y)\le u(x)+v(y)$, established by averaging over
cuts in [Cross.lean](Cross.lean) and [Cover.lean](Cover.lean).
It composes under independent addition. In [Joint.lean](Joint.lean) it gives

$$
\Pr(S-S'=t)\le\sum_x\min(\Pr(F=x),\Pr(F=x-t)).
$$

Raise to the power $a$, use subadditivity and bound the minimum by the
geometric mean. Summing over $t$ gives the square of $M_{a/2}(F)$.
Concavity gives $M_a(S)\le M_a(S-S')$.

### Paying for the labels

For an existing fair sum $Q$, let $d_b$ be its Shannon entropy gain
from adding one fair bit of weight $b-u$. Each gain is in $[0,\log 2]$
and decreases under further independent convolution. This follows by
expressing the gain as the maximum log score for predicting the added
bit, relative to the fair prior. See [Reward.lean](Reward.lean) and
[Gain.lean](Gain.lean).

A draw from $p$ has the law of a fair choice between two independent
candidates $u,b$ from $p$. For each $u$ write $D=\sum_b d_b$ over the
support. The lower bound on positive probabilities gives

$$
\mathbb E_b e^{-d_b/2}\le 1-\tfrac14\sum_b p(b)d_b
\le e^{-\delta D/4}.
$$

Inductively, for each atom of $S+Q$ we can select references for $S$
so the atom is at most $\exp(-C(Q,F))$, where

$$
C(Q,F)=H(Q)/2+\tfrac{\delta}{4}(H(Q+F)-H(Q)).
$$

With no summands left this uses the fair bound below. For the first
summand, condition on the two candidates, move the constant $u$ to the
target, and add the selected coin to $Q$ to form $Q'$. Whatever the
comparison sum $R$ for the remaining variables, appending the full
block $B$ of coins for this summand gives

$$
C(Q,B+R)\le C(Q',R)+\delta D/4-d_b/2.
$$

Indeed the remaining coins in that block cost at most $D-d_b$ by
diminishing returns. The expected exponential of the last two terms is
at most one, so one can select a pair of candidates and continue.
[Selection.lean](Selection.lean) implements this argument. Taking $Q=0$
and a largest atom gives the required reference choice.

### The fair bound

[Mask.lean](Mask.lean), [Pair.lean](Pair.lean) and [Dyadic.lean](Dyadic.lean)
adapt [Li's Theorem 1.4](https://arxiv.org/pdf/2609.01529#page=5).
Two independent copies of $F$ form a mixture of pairs
$(U+V,c+U-V)$ with $U,V$ independent fair subsums. This follows by
splitting the bit positions according to agreement. Test at a largest
atom $t$ of mass $\rho$ using the function
$\mathbf1_{y=t}\Pr(F=x)^{a-1}$. On each component use
$\Pr(F=u+v)\ge\Pr(U=u)\Pr(V=v)$ and sum over $v=c+u-t$.
The arithmetic-geometric mean inequality bounds the expectation by
$(M_{2a}(U)+M_{2a}(V))/2$. There is no need to divide a group element
by two. Each subsum has maximum mass at least $\rho$, giving

$$
\log M_{2^{-k}}(F)\le k H_\infty(F),\qquad H(F)\le 2H_\infty(F).
$$

Together these arguments give $\log M_{2^{-k}}(S)\le
8(k+1)H_\infty(S)/\delta$. Monotonicity then gives the result.
