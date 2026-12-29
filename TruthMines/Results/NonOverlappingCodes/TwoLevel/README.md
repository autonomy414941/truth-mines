# Exactly which alphabets are exceptional?

Let $S_n(q)$ be the largest size of a set of length-$n$ words on $q$
symbols for which no nonempty proper prefix of one word is a suffix
of any word in the set, including itself. The split construction takes
all words in $I^{n-1}J$ for a partition of the alphabet. Its best size
is $B_n(q)=\max_{1\le s<q}s^{n-1}(q-s)$.

[Chee, Section IV](https://arxiv.org/abs/2611.28776) asks for all pairs
with $S_n(q)>B_n(q)$. The following rule answers that question. It uses
two second-order linear recurrences, with no search over partitions.

## Classification

For $n,q\ge2$ the pair is exceptional precisely in one of these cases.

1. $n\ge5$ and $2\le q\le n-2$.
2. $n\ge6$ and $q\ge n+2$, and the test $T>B$ below succeeds.

For the second case put

$$
a=\left\lfloor\frac{(n-1)q}{n}\right\rfloor,\quad
b=q-a,\quad
m=\left\lfloor\frac{\max(0,(n-2)b-a)\,(n-2)q}{(n-1)^2}\right\rfloor .
$$

For each $k\in\{m,m+1\}$ start with $R_1(k)=b$ and
$R_2(k)=ab-k$. For $j\ge3$ compute
$R_j(k)=aR_{j-1}(k)+kR_{j-2}(k)$. Take

$$
B=\max(a^{n-1}b,(a+1)^{n-1}(b-1)),\qquad
T=\max(R_n(m),R_n(m+1)).
$$

Throughout $n\ge6,\ q\ge n+2$ one has **$B_n(q)=B$ and
$S_n(q)=\max(B,T)$**. Thus the same test returns the exact optimum
in this range. For example, at $n=11,\ q=15$ one gets $a=13$, $b=2$,
$m=6$. The split gives $289254654976$ and the transfer of seven words
gives $290831844585$. At $q=14$ the split wins.

The entry points in [Classification.lean](Classification.lean) are
`chee_exceptional_iff` and `exact_size` in the namespace
`TruthMines.NonOverlappingCodes.TwoLevel`. They refer to the maximum over
actual codes in [Statement.lean](../Statement.lean) (re-exported via [Basic.lean](../Basic.lean)).

## What the proof adds

[Wu and Peng](https://hexagonmath.org/abs/2611.01321v1) gave a
one-word transfer, an asymptotic threshold and the exact answers at
lengths five and six. [Yoshida](https://doi.org/10.5281/zenodo.25095998)
determined the largest exception. His [threshold argument](https://github.com/Crazykimwipe/non-overlapping-code-thresholds)
reduces potential exceptions at or above that last exception to a
two-letter parameter for large lengths. Below it, known bands and the
[asymptotic density](../README.md) leave individual alphabets undecided.

The main step here is to dominate **every** improving profile by a
two-level profile, down to alphabet size $n+2$. Rounding is critical
because the amount of mass above level two can be arbitrarily small
compared with a unit of the second-level grid. The final reduction
to two explicit indices avoids even a search over two-level profiles.

### Compression and rounding for $n\ge11$

Use the integer left and right counts $\ell_i,r_i$ of a nested
partition. Orient it so that $\ell_1\ge r_1$ and move the last left
level to the right, which cannot decrease the size. For the positive
root $z$ of $\sum_{i<n}\ell_i z^i=1$, set $A_i=\ell_i z^i$,
$C_i=r_i z^i$, $C_0=-1$, and $C_n=M$ equal to the size times $z^n$.
Chee's polynomial identity gives

$$
d=qz-1=M+\sum_{1\le i,j<n,\ i+j>n} A_i C_j.
$$

If the profile beats both adjacent splits, then $az<1<(a+1)z$
by Bernoulli's inequality ([Root.lean](Root.lean)). Put $u=1-az$.
The real trial moves all remaining scaled left mass to level two.
Its scaled right sequence obeys $g_0=-1$, $g_j=d-u g_{j-1}$.
Let $p=z^2\lfloor u/z^2\rfloor$. Interpolating the two trials with
second masses $p,p+z^2$ cancels the linear term. A bound on the
second divided difference in [Rounding.lean](Rounding.lean) keeps
the loss below $\frac35 d\min(u-p,z^2/4)$.

* If $\ell_1<a$, charging the interior products of total degree $n$
  to two groups of products in the tail bounds $M$ by
  $(1-(u+z)/2)d$. Each group separately uses distinct entries.
  A rounded trial reaches at least this bound and at least $9d/10$
  ([Localization.lean](Localization.lean)).
* If $\ell_1=a$, put $s_0=-1$ and $s_j=C_j-u s_{j-1}$. The change
  in size is exactly
  $$g_n-M=\sum_{i=3}^{n-1}A_i\sum_{j=n+1-i}^{n-2}s_j.$$
  For $M\ge9d/10$ the inner sums are at least $2d/5$.
  If $u-A_2\le3z^2/8$, the same identity at index $n-2$ sharpens
  this to $3d/5$. Since $A_2\le p$, the gain covers the rounding
  loss in both cases ([Compression.lean](Compression.lean)).

[Integer.lean](Integer.lean) returns to integer counts. The resulting
transfer index is at most $a+1$, hence feasible. [Short.lean](Short.lean)
handles $6\le n\le10$ with the existing tables and two kernel-checked
finite bounds at length six.

### Choosing the transfer index

Write $k=x(a+x)$ for $0\le x\le1$. With
$D=(n-2)b-a$, $y=\max(0,D/(n-1))$, the unrounded index is
$K=y(a+y)$, so $m=\lfloor K\rfloor$.
Up to positive scaling the derivative of the trial objective is

$$
(D-(n-1)x)(a+2x)+2x(b-x)+E,\qquad |E|\le x/8.
$$

The error comes from the negative characteristic root. The derivative
is nonnegative for $0<k\le K$ and nonpositive for $k\ge K+1/2$
within this interval ([Slope.lean](Slope.lean)). The signs of the
divided differences give a tangent upper bound at $m$ and make each
forward difference nonpositive once its midpoint is at least $K+1/2$
([Shape.lean](Shape.lean)). This leaves only $m,m+1$
([Candidates.lean](Candidates.lean)).
