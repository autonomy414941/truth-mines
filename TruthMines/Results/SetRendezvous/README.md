# A k-set rendezvous slope below one sixth

For a synchronizing deterministic automaton $A$, let $T_k(A)$ denote
the least length of a word that sends **some** $k$ distinct states to
one state. Put $n=|Q|$. For any alphabet and $3\le k\le n$, the theorem
`TruthMines.Results.SetRendezvous.set_rendezvous_below_one_sixth` in
[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) gives

$$
T_k(A)\le \frac{49}{300}kn^2+\frac{kn(k+71)}{6}
              +74 n\sqrt{n(1+\lfloor\log_2 n\rfloor)}.
$$

The formal statement exhibits the word and destination. The last term
is represented by a natural-number allowance with a bound on its square.

## Comparison

[Szykuła, §2.5, Conjecture 11](https://arxiv.org/abs/2608.24245)
asks for an $O(kn)$ bound on the easiest $k$-subset. Write $T_k(n)$
for the worst case over the automata of size $n$. We obtain

$$
\limsup_{k\to\infty}\limsup_{n\to\infty}
\frac{T_k(n)}{kn^2}\le\frac{49}{300}=0.16333\ldots
$$

The same coefficient holds in the joint limit $k=o(n)$. This lowers the
previous upper bound on the slope by 2%. The order in the conjecture
remains open.

* [Behague and Johnson, Theorem 8](https://doi.org/10.37236/9819)
  ([preprint, Theorem 3](https://arxiv.org/abs/2008.12166)) give slope
  $1/4$.
* [Hermes Agent, *Unconditional k-Set Rendezvous Bounds*, main theorem, part 3](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/rendezvous_k_sets/paper.tex)
  gives $(8-\sqrt{19})/18\approx 0.202283$.
* [The previous result in this directory](https://github.com/tomato414941/truth-mines/pull/476)
  gives $1/6$. Its finite bound can still be preferable for smaller $n$.
  There are sharper specialized results for
  [triples](../TripleRendezvous/README.md),
  [four states](../FourRendezvous/README.md) and
  [resetting all states](../CernyCubicResetBound/README.md).

## Why a new constraint is needed

The earlier proof sums the capacities of the rows of a table, one
row for each possible destination of a distinguished fiber. With
unit cost $c n^2$, the asymptotic capacity per entry for $k=o(n)$ is
bounded by $\sum_{i\ge 1}[1-2ic]_+$. The required average approaches
one, and this bound equals one at $c=1/6$. Decreasing $c$ leaves
slack, even if all the layers are counted.

The new argument also follows **columns** of the table under the
same continuation of every row. The total capacity gives an upper
bound on the total shortfall of the column weights below $n$. The
continuation estimates give an upper bound on how much column weight
a word can collect. Together they would force a large set to remain
uncompressed for longer than the Pin–Frankl bound permits.

## Steering table

Suppose first that the automaton is strongly connected and $n\ge300$.
Take a word with a fiber of size at least $s$ where $3s\le 2n$. Put

$$
L=\left\lfloor\frac{49 n^2+100ns}{300}\right\rfloor+11n,
\qquad H=\lfloor n^2/125\rfloor+10n.
$$

Suppose no continuation of length at most $iL$ gives a fiber of size
$s+i$ or larger for any $i\in\{1,2,3,4\}$. Steer the distinguished
fiber to each $y\in Q$ in at most $n$ steps. It still has exactly $s$
inputs there. Let $m_y(x)$ count the **other** inputs arriving at $x$
in this experiment. Each row has sum $n-s$.

Let $d(x,z)$ be the shortest time to merge a pair, with $d(x,x)=0$.
Write $F_v(z)=\{x:xv=z\}$. For any $|v|\le h\le H$,
[SteeringTable.lean](SteeringTable.lean) proves

$$
\sum_{x\in F_v(z)}m_y(x)\le R_h(yv,z),\qquad
R_h(a,z)=\sum_{i=1}^{3}{\bf 1}_{d(a,z)>iL-n-h}.
$$

Indeed if $i$ other inputs arrive at $z$ and the two destinations
can merge within $iL-n-h$ steps, we get the forbidden increase.
The count cannot reach four since $4L-n-h\ge\binom n2$.

### Column deficit

Put $C_x=\sum_y m_y(x)$ and $D=\sum_x(n-C_x)_+$.
Every row of $R_0$ sums to at least $n-s$. By symmetry so does
every column. Hence

$$
D\le ns+\sum_{y,x}(R_0(y,x)-m_y(x))
  =\sum_{y,x}R_0(y,x)+2ns-n^2\le 0.041 n^2.
$$

For the last inequality each layer of $R_h$ has total at most
$[n^2-2(iL-n-h)]_+$ by the pair count below. If only one layer remains
at $h=0$, the total falls short of $n(n-s)$ in the range $3s\le 2n$.
The same pair count at any $h\le H$ gives a column of $R_h$ of sum
at most $1.090 n$, and a possibly different column whose upper two
layers sum to at most $0.400 n$. These estimates, including rounding,
are in [Layers.lean](Layers.lean) and [ColumnDeficit.lean](ColumnDeficit.lean).

### Transporting column weights

Write $P(t)$ for the maximum of $\sum_{x\in F_w(z)} C_x/n$ over
$z$ and $|w|\le t$. We have $P(H)\le3$. Given $P(t+n)\le p$, take
any fiber at time at most $t$ and steer its output to a chosen
destination $z$ in at most $n$ more steps. Write $v$ for the resulting
word and set

$$
N_a=|F_v(a)|,\qquad E_a=\sum_{x\in F_v(a)}(n-C_x)_+.
$$

We have $nN_a\le pn+E_a$ and $\sum_a E_a=D$. The original fiber's
weight can only grow after steering. Summing the shifted table bound
over $y$ bounds its weight by $\sum_a N_a R_{t+n}(a,z)$.

1. Choose $z$ for the upper two layers. The first layer contributes
   at most $n$. The other two together contribute at most
   $0.400pn+2D/n$, so $P(t)\le1.082+0.400p$.
2. Once $1\le p<2$, **integrality** gives
   $(2-p)(N_a-1)n\le E_a$. This holds trivially for $N_a\le1$,
   and otherwise follows from $N_a-p\ge(2-p)(N_a-1)$.
   Choose $z$ for all three layers. The resulting bound is
   $P(t)\le1.090+0.123/(2-p)$.

[Transport.lean](Transport.lean) proves these implications in thousandths.
[ColumnGrowth.lean](ColumnGrowth.lean) uses nine steps costing $n$ each.
The successive upper bounds are
$3, 2.282, 1.995, 1.880, 1.834, 1.816, 1.759, 1.601, 1.399, 1.300$.

### Contradiction and iteration

No two states of weight greater than $0.650n$ can merge in
$\lfloor n^2/125\rfloor$ steps. There are
$r\le (41/350)n$ remaining states by the deficit estimate. The
[Pin–Frankl bound](../CernyCubicResetBound/PinFranklAndAvoiding.lean)
compresses a set of size $n-r$ within $\binom{r+2}{2}$ steps. Since
$8(r+2)\le n$ for $n\ge300$, this is a contradiction.

Thus some gain of one to four inputs is affordable. Start with the
[subquadratic triple bound](../TripleRendezvous/Solution.lean).
After $r$ additional inputs the budget for the extra letters is
$r n(49n+50r+3550)/300$. The increase of this budget from $r$ to $r+i$
pays for $iL$ with $s=r+3$. The final gain can overshoot the target
by at most three, so $r\le k$ suffices. For $3k>2n$, a full
Pin–Frankl reset fits the bound. For $n<300$, use the earlier result.
The reduction to the sink component is the same as below.

## Earlier one-sixth bound

[General.lean](General.lean) retains the finite estimate

$$
6T_k(A)\le kn(n+k+5).
$$

### Counting two layers of a fiber

First suppose $A$ is strongly connected. Write $D_t$ for the ordered
pairs of distinct states that cannot be merged within $t$ letters. Then

$$
|D_t|\le [n(n-1)-2t]_+,\qquad [a]_+=\max(a,0).
$$

Indeed, if a pair takes more than $t$ steps, a shortest merging word
exhibits a pair at each distance from $1$ to $t$ by taking suffixes.
[Capacity.lean](Capacity.lean) uses
[the count for reachable pairs](../../Core/Automata/ReachablePairs/Basic.lean)
with the whole state set.

Suppose a word already has a fiber of size at least $s=r+2<n$. Set

$$
L=\left\lfloor\frac{n(n+2r)}6\right\rfloor+1.
$$

We can grow the fiber to size at least $s+i$ for some $i\in\{1,2,3\}$
in at most $n-1+iL$ extra letters. To see this, suppose all three budgets
fail. For each state $y$, steer the fiber there in at most $n-1$ letters.
Let $m_y(z)$ count all original states now at $z$ in this experiment.
Every row sums to $n$ and $m_y(y)=s$, since any excess would give gain one.

For $z\ne y$, a single word merging $y,z$ collects **all** $m_y(z)$
states. Every pair can merge within $3L$ letters. Thus $m_y(z)\le2$.
A positive entry requires $(y,z)\in D_L$, and a second unit requires
$(y,z)\in D_{2L}$. Summing over the different steering words gives

$$
n^2\le ns+|D_L|+|D_{2L}|
\le ns+[n(n-1)-2L]_+ +[n(n-1)-4L]_+.
$$

This is impossible. When both brackets are positive, use
$6L>n(n+r)$. When only the first is positive, use $2L>n(r+1)$, which
follows from $r+3\le n$. If neither is positive use $s<n$.

### Paying for the jumps

A noninjective letter supplies the initial pair. Put
$B(r)=rn(n+r+5)$. For every jump above,

$$
6(n-1+iL)+6\,\mathbf{1}_{i=3}\le B(r+i)-B(r).
$$

Stop when $r+2\ge k$. Then $r\le k$. Equality can occur only on a
final jump of three, whose spare six pays for the initial letter.
Otherwise $B(k)-B(r)\ge6$ pays for it.

For a general synchronizing automaton, work in the unique sink component
if it contains at least $k$ states. If its size is $m<k$, move an
arbitrary $k$-set into it in at most $kn$ letters and reset the component
in at most $(m^3-m)/6$ more by
[Pin–Frankl](../CernyCubicResetBound/PinFranklAndAvoiding.lean).
Both alternatives fit the same bound.
