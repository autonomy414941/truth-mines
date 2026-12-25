# A factorial bound for Irving's numbers

Let $M(r,k)$ be the largest $N$ for which a $k$-colouring of $[1,N]$ avoids
a monochromatic solution of $x_1+\cdots+x_r=y$ with **pairwise distinct**
positive summands. For every fixed $r\ge 3$ we prove

$$
M(r,k) = O_r\big(k!\,(r-1)^k\big).
$$

This answers [Lucas Masbatin, *Schur and weak Schur numbers*, §7, question 4,
p. 35 (30 November 2026)](https://doi.org/10.5281/zenodo.24688855).
For fixed $r\ge 3$, both [R. W. Irving, Theorem 2 (1973)](https://matwbn.icm.edu.pl/ksiazki/aa/aa25/aa2516.pdf)
and [Masbatin, Theorem 5.10 and Remark 5.16](https://zenodo.org/records/24688855/files/schur_weak_schur_numbers.pdf#page=26)
give upper bounds of order $k\cdot k!\,(r-1)^k$. In particular, the last
summand of Masbatin's $U(r,k)$ alone is

$$
k!\,(r-1)^{k-1}\left(r + k\frac{(r+1)(r-2)}{2}\right).
$$

The improvement is asymptotic in $k$. The constant here is large, and
Masbatin already gives a much sharper factorial bound for $r=2$.

## Formal statement

In [Statement.lean](Statement.lean) (proved in [Solution.lean](Solution.lean)), `Claim.irving_fixed_arity` (`irving_fixed_arity`)
quantifies the positive real constant before the number of colours, the
interval length and the colouring. More explicitly, set $a=r-1$ and
$b=3\lceil\log_2 a\rceil+11$. For $r\ge 2$, `Claim.irving_bound` (`irving_bound`) and
`Claim.constant_le` (`constant_le`) give

$$
N+1 \le C(a)\,k!\,a^k,\qquad
C(a)=16(1+2a^2b)(1+2ab)e^{10}
\le 8464 e^{10}a^3(1+\lceil\log_2 a\rceil)^2.
$$

The hypothesis [`Avoids`](Statement.lean) ranges over finite sets
of $r$ positive integers of sum at most $N$. In each such set at least
one element must differ in colour from the sum. A colouring is a function
`ℕ → Fin k`.
Only its restriction to $[1,N]$ occurs in this condition, so every interval
colouring with $k\ge 1$ can be used by extending it arbitrarily.

## How the proof removes the factor of k

The difficulty is that a colour already used at a pivot can still occur
on later differences. Counting exceptions separately for each used colour
can cost a factor of $k$. We bound the number of exceptional pairs on
every subset and assign a weight to each point. Two ways to rank a point
allow us to count it twice precisely when its weight has to decrease.

### Two ranks and the exceptional pairs

Work with $S\subseteq[0,N]$ and a set of $f$ available colours. Call a pair
$x<y$ old if $\chi(y-x)$ is unavailable. Each point has a nonnegative
integer charge $d(x)$. The invariant [`Sparse`](Sparsity.lean) requires
every $T\subseteq S$ to induce at most

$$
\sum_{x\in T}\left(2a\,d(x)+
\mathbf{1}_{\{x\text{ is not a midpoint of two distinct points of }S\}}\right)
$$

old pairs. Initially all colours are available and all charges are zero.

Fix a pivot $p\in S$ and an available colour $c$. Consider the points
$x>p$ in $S$ with $\chi(x-p)=c$. [Representations.lean](Representations.lean)
uses representations of $x-p$ as a sum of $m$ distinct positive integers
of colour $c$, for $1\le m\le a$.

* $H(x)$ is the largest such $m$.
* $L(x)$ is the largest $m$ for which $m=1$ or a representation can be
  found avoiding any prescribed set of at most $a+1-m$ integers.

Thus $1\le L(x)\le H(x)\le a$. Call $x$ flexible if $L(x)<H(x)$.
Pass to a subset with a common upper or lower rank and remove $c$.
For a new old pair $x<y$ we have $\chi(y-x)=c$.

* With a common upper rank, every such forward difference from $x$ lies
  in any fixed maximal representation of $x-p$. Otherwise appending it
  increases the rank at $y$ or produces the forbidden sum.
* With common lower rank $m$, each $y$ has at most $2a$ such predecessors.
  Indeed, for any forbidden set $F$ of size at most $a-m$, at most
  $2|F|+1$ predecessors have $x-p\in F$, $y-x\in F$ or $2x=p+y$.
  Any remaining predecessor gives a representation of $y-p$ avoiding $F$
  of length $m+1$. For $m=1$ use $x-p,y-x$. Otherwise represent $x-p$
  avoiding $F\cup\{y-x\}$ and append $y-x$. This contradicts the lower
  rank or the avoidance hypothesis.

When $L(x)\ne H(y)$ the endpoint used in the corresponding count is
flexible. Increase each flexible point's charge by one. In the remaining
case $L(x)=H(y)$, avoiding just $y-x$ forces the common value to be one
and $y-x=x-p$. There is at most one such $y$ per $x$. Now $x$ was the
midpoint of $p,y$ but cannot be a midpoint of two distinct retained points
$u,v$, since $y-p=(u-p)+(v-p)$ would contradict $H(y)=1$ or avoidance.
The newly available midpoint term pays for this pair. This proves
[`Sparse.child`](Sparsity.lean).

### Averaging and descent

[Weights.lean](Weights.lean) gives each point weight $w(d)=(1+1/a)^{-d}$.
For each cut $1\le t\le a$, form $a$ subsets indexed by $j$.
For $j\le t$ take $L=j$. For $j>t$ take $H=j$ and $L\ge t$.
Every point occurs once per cut, with one extra occurrence for a flexible
point when $t=L$. Since $(a+1)w(d+1)=a\,w(d)$, summing over cuts and
dividing by $a$ pays for every increase in charge. If the total weight
in each child is at most $K_{f-1}$, the eligible successors of the pivot
therefore have total weight at most $X=faK_{f-1}$.

[Selection.lean](Selection.lean) and [Descent.lean](Descent.lean) impose
$d(x)\le a(f+b)$. Write $D_f=1+2a^2(f+b)$. Every induced graph on $T$
has at most $D_f|T|$ old pairs. For $f=0$ all pairs are old, giving
$K_0=2D_0+1$. For $f>0$ we use the density bound twice.

1. Greedily deleting a vertex of degree at most $2D_f$ and its neighbours
   finds an independent subset of size at least $|S|/(2D_f+1)$.
   On that subset reset charges to zero and take the least point as pivot.
   All successors are eligible, so $|S|\le (2D_f+1)(X+1)$.
2. Set $q=16D_0\,2^f$. Among the first $qD_f$ points there is a pivot
   with at most $|S|/q$ forward old pairs, by averaging. If $S$ is smaller,
   its entire weight is at most $qD_f$. Discard the prefix through the
   pivot, its old successors and points with $d(x)\ge a(f-1+b)$.
   Each point in the last group has weight at most $2^{-(f-1+b)}\le 1/q$.
   The remaining points meet the next cutoff even after a charge increase.

Consequently it suffices to take

$$
K_f=X+qD_f+\frac{2(X+1)(2D_f+1)}{q}.
$$

[FactorialBound.lean](FactorialBound.lean) bounds this recurrence by
$B_f=16D_0(1+2ab)e^{4+2\Phi_f}f!\,a^f$ with
$\Phi_f=3-(f+3)/2^f$. At $X=faB_{f-1}$ we have
$X\ge16D_0^2\,4^f$ by $4^f/f!\le e^4$. Using $D_f\le D_0(f+1)$,
each error term is at most $X(f+1)/2^f$. The increment
$\Phi_f-\Phi_{f-1}=(f+1)/2^f$ thus absorbs both errors by $1+u\le e^u$.
Finally $\Phi_f\le 3$, and the initial set $[0,N]$ has weight $N+1$.

## Verification

Run from the repository root.

```sh
lake build TruthMines.Results.IrvingNumbers.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/IrvingNumbers/*.lean
```
