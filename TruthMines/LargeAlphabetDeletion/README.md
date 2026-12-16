# Large-alphabet deletion capacity at fixed deletion probability

Let $C_q(d)$ be the capacity in nats per input symbol of the independent
deletion channel on $q$ letters. Write $s=1-d$ and
$h(d)=-d\log d-s\log s$. For every fixed $0<d<1$ we prove

$$
C_q(d)=s\log q-h(d)+\Theta_d(1/q).
$$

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

See `capacity_ge`, `capacity_le`, `capacity_bounds`, `correction_order`
and `capacity_limit` in [Main.lean](Main.lean). These bounds leave the
coefficient of $1/q$ open and are not uniform as $d$ tends to one.

## Comparison

The main advance is the converse for arbitrary input processes.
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

## Model and proof

[Channel.lean](Channel.lean) defines the law by independently dropping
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
