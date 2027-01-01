# Large-alphabet deletion capacity at fixed deletion probability

Let $C_q(d)$ be the capacity in nats per input symbol of the independent
deletion channel on $q$ letters. Write $s=1-d$ and
$h(d)=-d\log d-s\log s$. For every fixed $0<d<1$ we prove

$$
C_q(d)=s\log q-h(d)+\frac{s(2^{2d/s}-1)}q+o_d(1/q).
$$

The exact limit of $q(C_q(d)-s\log q+h(d))$ is
`capacity_coefficient` in [Solution.lean](Solution.lean) (declared as
`Claim.capacity_coefficient` in [Statement.lean](Statement.lean)).
A symmetric first-order Markov source realizes this correction.
For example at $d=1/2$ the coefficient is $3/2$ nats.

In particular the loss from the erasure rate tends to **exactly the
entropy of one deletion flag**. The correction above this asymptote is
positive. Explicitly, let $A=d(1-\log d-\log s)/s$ and
$B=-d^2\log d/s^2$. For all $q\ge 2$,

$$
\frac{2ds\log 2}{q}
\le C_q(d)-(s\log q-h(d))
\le s\log\left(1+\frac{e^{A+B}-1}{q}\right)
\le \frac{s(e^{A+B}-1)}q .
$$

See `capacity_ge` in [Main.lean](Main.lean) and `capacity_le`,
`capacity_bounds`, `correction_order`, and `capacity_limit` in
[Solution.lean](Solution.lean) (declared in [Statement.lean](Statement.lean)). These explicit bounds
hold down to $q=2$. The asymptotic expansion is for fixed $d$ and no
uniformity as $d$ tends to one is asserted.

## Comparison

The expansion matches a constructive lower bound with a converse for
arbitrary input processes.
[Cheraghchi and Ribeiro, equation (19)](https://arxiv.org/abs/1910.07199)
describe the large-alphabet problem and the Mercier–Tarokh–Labeau
relative asymptotic $C_q(d)\sim s\log q$.
[Rahmati and Duman](https://arxiv.org/abs/1301.6599) obtain
$C_{2K}(d)\le C_2(d)+s\log K$ by fragmentation. Even using the true
binary capacity in this expression leaves a positive constant above
$s\log(2K)-h(d)$, as the lower bound here at $q=2$ illustrates.

The order of the lower bound already follows from the
Diggavi–Grossglauser bound $\log q-d\log(q-1)-h(d)$, recalled in
[Tavakoli, Nguyen and Bose, equation (15)](https://arxiv.org/abs/2607.19559).
Their Theorems 1 and 4 give the erasure upper bound and the exact
uniform-input formula with a correction counting equivalent masks.
We give a self-contained lower bound to accompany the upper bound.
[Mergen's high-deletion analysis](https://www.gokhanmergen.com/agentic-information-theory/papers/qary-deletion-large-alphabet.pdf)
takes $d$ to one first, a different regime.

## Model and bounds for every alphabet

[Statement.lean](Statement.lean) (with basic lemmas in [the Core deletion kernel](../../Core/InformationTheory/DeletionChannel/Words.lean)) defines the law by independently dropping
or retaining each successive letter, with output in all words of lengths
zero through the input length. The input ranges over all probability
weights on length-$n$ words. Lean starts from the standard information
formula $\inf_{n\ge1}\sup_{P_{X^n}} I(X^n;Y)/n$ for capacity.
The operational interpretation via Dobrushin's coding theorem and
subadditivity is external, as in
[Cheraghchi and Ribeiro, Theorems 3 and 5](https://arxiv.org/abs/1910.07199).

1. **First flag.** For fixed input $ax$ let $W_x(y)$ be the probability
   that $x$ gives trace $y$. In [Ambiguity.lean](Ambiguity.lean) we write
   $-H(W_{ax})=-H(W_x)-h(d)+L(a,x)$. The last term sums
   $m(dW_x(ay),sW_x(y))$ over $y$, where
   $m(u,v)=(u+v)\log(u+v)-u\log u-v\log v$.
2. **Two output positions.** Write $p,r$ for the probabilities that
   the first and second letters of the trace of $x$ equal $a$, counting
   absence as a miss. Pooling cells gives $L\le m(dp,s)$. An induction
   in [Price.lean](Price.lean) proves
   $p\log p\ge p\log s+(d\log d/s)r$. It follows that
   $L\le s(Ap+Br)$. This handles even very rare matches without a
   factor of $\log q$ in the bound.
3. **Common output measure.** Give a trace energy $E$ equal to $A$
   times its count of matched pairs at distance one plus $B$ times
   the count at distance two. The preceding estimate telescopes
   against the expected energy, input by input. On prepending a
   letter the sum of exponentiated rewards over all choices is at most
   $Z=q+e^{A+B}-1$. Hence the weights $\exp E(y)/Z^{|y|}$ have total
   mass at most $n+1$ across all lengths. The log-sum inequality in
   [Converse.lean](Converse.lean) yields
   $I(X^n;Y)\le n(s\log Z-h(d))+\log(n+1)$ for every input law.
4. **Attainability to matching order.** In [Uniform.lean](Uniform.lean),
   each adjacent equal pair guarantees $2ds\log 2$ in its first-flag
   term by swapping which letter survives. These contributions add even
   for overlapping pairs. A uniform input averages $(n-1)/q$ such pairs.
   For $n\ge1$ the output probability of any $y$ times $q^{|y|}$ is at
   most $1-ds$ by the length recursion. The resulting entropy gain
   covers the boundary term, so the lower bound holds for every block.

## Why the coefficient is exact

Let $\alpha=2d\log 2/s$ and $u=e^\alpha-1$. Consider an input pair at
distance $k$ carrying the same letter. The two ways of keeping one member
and dropping the rest of the interval each have probability $sd^k$.
The two members become an adjacent output pair with probability
$s^2d^{k-1}$. The ratio of the swap entropy to this probability is
$\alpha$, independent of $k$. The proof makes this observation robust
to all the other occurrences of the same letter.

### Achievability

The [Markov source](Markov.lean) starts uniformly and has transitions
$K_{ab}=(s+u\,\mathbf{1}_{a=b})/(sq+u)$. The kernel for the next
surviving letter is $T_{ab}=(1+u\,\mathbf{1}_{a=b})/(q+u)$, as verified
by $T=dKT+sK$. The log probability of a transition is exactly
$\alpha\,\mathbf{1}_{a=b}-\log(q+u)$.

- [Swap.lean](Swap.lean) and [MarkovRows.lean](MarkovRows.lean) bound
  the positive part of $s\alpha p-L(a,x)$. Until the next copy of $a$
  this shortfall contracts by a factor $d$ per step. At a copy of $a$
  a further occurrence is needed to have a shortfall. Two transition
  bounds then give an expected shortfall at most $\alpha D^2$ per step
  for $D=(1+u)/(sq)$.
- [Boundary.lean](Boundary.lean) proves a finite-block inequality.
  From any previous state the probability of an exact trace is at most
  $q/(q+u)$ times its cylinder mass under $T$ for every positive block
  length, once $q$ is sufficiently large. The factor follows from the
  block of length one and propagates by the kernel identity. It cancels
  the initial uniform factor in the bound on trace probabilities.
- [Achievability.lean](Achievability.lean) therefore yields
  $C_q(d)\ge s\log(q+u)-h(d)-\alpha D^2$.

### Converse

For each trace $y$ put $A_y=dW_x(ay)$ and $B_y=sW_x(y)$.
When $B_y\le A_y$ we have $m(A_y,B_y)\le 2A_y\log 2$.
On the other cells, an asymmetric entropy tangent bounds $m$ by
$t B_y+\log(1+1/t) A_y$ for any $t>0$.

[Collisions.lean](Collisions.lean) bounds the mass $A_y$ on these
exceptional cells by charging it to two visible repeats. If $y=bz$
with $b\ne a$, then $B_y>A_y$ implies
$sW_x(abz)\le dW_x(babz)$, by considering which of $a,b$ occurs first.
The witness trace after prepending the retained $a$ starts with $abab$.
For $b=a$ it starts with $aaa$. The witness map is injective, and the
empty suffix has zero exceptional mass.

If the probability $p$ of the first match is bounded below, a suitable
$t$ makes the summed $tB_y$ term at most $s\varepsilon p$.
For small $p$, [LongSkips.lean](LongSkips.lean) proves that the next
two positions are relatively so much likelier to match that the earlier
two-price bound costs at most $\varepsilon$ per such output match.

[SharpPrice.lean](SharpPrice.lean) combines the cases. At the front of a
trace charge $\alpha$ for an adjacent match, $\varepsilon$ per match at
distances one through three, and a bounded surcharge per double match.
Write $F$ for the number of matches at distances one and two from the
front. [Potential.lean](Potential.lean) adds the boundary term
$\varepsilon F$ to the total charge. If the suffix already has $F\ge1$,
the factor $e^{-\varepsilon F}$ in the extension weights absorbs the
surcharge for large $q$. Otherwise the surcharge vanishes. The one-step
partition bound is $q+e^{\alpha+5\varepsilon}-1$ in both cases.
[SharpConverse.lean](SharpConverse.lean) uses it to give
$C_q(d)\le s\log(q+e^{\alpha+5\varepsilon}-1)-h(d)$ for all sufficiently
large $q$. Letting $\varepsilon$ tend to zero matches the source.
