# The rate of unlabeled compression under repeated joins

Let $F$ be any nonempty binary class on a finite set $X$, let $d=\mathrm{VC}(F)$
and let $u_n=\mathrm{UCS}(F^{*n})$. Each of the $n$ disjoint copies can
carry a different row. The encoder sees a realizable partial labeling
and sends an unordered subset of the observed sites. The decoder sees
just those sites, with no labels or extra bits, and must predict correctly
on every observed site. Its output can be outside the class.

Pálvölgyi and Tardos discuss amplification on
[page 5](https://arxiv.org/pdf/1811.12471#page=5) and ask about the
limit on [page 8](https://arxiv.org/pdf/1811.12471#page=8) of
[*Unlabeled Compression Schemes Exceeding the VC-dimension*](https://doi.org/10.1016/j.dam.2019.09.022).
Subadditivity already implies existence. The result here determines its
value by a test on **one copy**.

## Formula

Write $s=(A,f)$ for an observed domain and a witnessing row in $F$.
For nonnegative weights $w_s$ and a message $T\subseteq X$, put

$$L_w(T,g)=\sum_{s=(A,f):\,T\subseteq A,\,g|_A=f|_A} w_s.$$

The maximum below ranges over all binary functions on $X$. Repeated
witnesses for the same partial labeling can be combined by adding their
weights. Then $\lim_{n\to\infty}u_n/n$ is the **least** real $r\ge d$
such that, for every $0<z\le 1$ and every $w\ge0$,

$$\sum_{T\subseteq X} z^{|T|}\max_g L_w(T,g) \ \ge\ z^r \sum_s w_s.$$

[Rate.lean](Rate.lean) proves convergence and the comparison with any
real threshold. [Solution.lean](Solution.lean) gives two formulations
in the namespace `TruthMines.Results.CompressionRate`.

* `repeated_join_rate` compares the limit to any rational $a/b$ with
  $b>0$. Substitute $z=x^b$. Failure of the inequality is a finite
  system of real polynomial inequalities in $x,w$ and upper bounds
  $p_T\ge L_w(T,g)$ for all $g$. For fixed $x$, normalize the weights
  to sum to one and minimize $\sum_T x^{b|T|}p_T$ by linear programming.
* `linear_excess_iff` says the existence of a witness at $a=d,b=1$
  is equivalent to some $\epsilon>0$ satisfying
  $u_n\ge n(d+\epsilon)$ for **every** $n\ge1$.

The theorem supplies a test for any given finite class. Whether some
class passes the strict lower-bound witness test remains open.

## Why the formula holds

**Lower bound.** Use product weights on words of observations. For any
fixed word of messages and any joint decoder, the weight of inputs
successfully covered is a product of local loads. Sum over message
words, discounting each by $z$ raised to its total cost. A scheme of
size $u_n$ contributes at least $z^{u_n}(\sum_s w_s)^n$. The upper bound
on this sum is the $n$th power of the left side in the formula. Counting
on a shattered set gives $u_n\ge nd$. See [Basic.lean](Basic.lean) and
[Lower.lean](Lower.lean).

**Two disjoint parts of the decoder table.** Call a block large if its
observed domain has more than $d$ sites. Fix a small $\delta>0$. For
words with fewer than $\delta n$ large blocks, send disagreements with
a default prediction on each observed domain. The total cost is at most
$nd+\delta n|X|$.

The default depends on the number $j$ of earlier messages larger than
$d$. Enumerate the subsets of $X$ as $R_j$. If $|R_j|>d$, take the
default opposite on $R_j$ to a trace absent from $F$. Ordinary marks
can never equal $R_j$, since every marked site is observed. Reserve
every message word exhibiting such an equality for a second table.

Any sample with more than $2^{|X|}$ large blocks can be confined to
that second table. In the first $2^{|X|}$ large blocks prescribe full
domains or empty sets so that the count $j$ selects the domain of the
next large block. Prescribe its full domain there. All intervening small
blocks have too few observed sites to affect the count. The number of
prescriptions depends only on $X$. See [Ordinary.lean](Ordinary.lean)
and [Markers.lean](Markers.lean).

**Weighted coverage on the reserved part.** Assume the test holds at
$r$ and fix $a>r$. Write $z=e^{-t}$. A block contributes an exponential
gain $e^c$ for some $c>0$ on large domains, relative to the benchmark
$e^{-ta}$. At prices bounded away from zero this follows from $a>r$.
Near zero, choose the default above for a designated large observation.
Reassign its unused message to its witnessing row. Every sample
retains an ordinary success and the designated one has a second success.
Average over the finite choices. See [Discount.lean](Discount.lean)
and [Margin.lean](Margin.lean).

For bounded prices, the local requirements can be accommodated at a
loss $e^{-\eta}$ per position for arbitrarily small $\eta>0$, with an
additional constant factor per prescribed position. To see this,
allocate a small fraction of the bound to averaging over constant
decoder tables. Each prescribed input is served by at least one of
them. See [Restricted.lean](Restricted.lean).

To enforce a cost limit choose $b>0$, $q=C/n$ with $Cb^2\ge |X|$.
For cost excess $x$ over $a$ per processed block, use potential

$$\Phi(x)=\exp(-q\max(x,0)^2),\qquad t=2q\max(x,0).$$

This price stays bounded. A message of size $j$ changes the potential
by a factor at least $\exp(-t(j-a)-q(|X|+a)^2)$. At each prefix apply
the weighted test to the still compatible inputs, including future
gain factors in their weights. Induction gives a table whose weighted
number of successes, with final potential included, is at least
$\exp((\delta c-\eta)n-O(1))$ times the initial weight whenever every
input has at least $\delta n$ large domains. Take $\eta=\delta c/2$.
All messages above $n(a+b)$ together contribute at most the initial
weight, since there are $2^{n|X|}$ messages and the potential of each
overrun is at most $\exp(-Cnb^2)$. See [Potential.lean](Potential.lean),
[Paths.lean](Paths.lean), [Cutoff.lean](Cutoff.lean) and
[Growth.lean](Growth.lean).

**One deterministic table.** Minimize $\sum_s 2^{-m_s}$, where $m_s$
counts successful eligible messages within budget for input word $s$.
Changing any one decoder entry cannot improve this objective. Summing
these comparisons bounds the success weight of any other table at
weights $w_s=2^{-m_s}$ by $2\sum_s m_s w_s$. If some input is uncovered,
the initial weight is at least one. Terms with $m_s$ above the base-two
logarithm of the number of inputs times the number of messages contribute
at most one in total to $\sum_s m_s w_s$. This gives a linear upper bound
on the ratio, contradicting the exponential gain for large $n$. Thus one
table covers all these inputs. Combining it with the ordinary table and
taking the cost slack arbitrarily small proves the upper bound. See
[Rounding.lean](Rounding.lean), [Cover.lean](Cover.lean) and
[Upper.lean](Upper.lean).
