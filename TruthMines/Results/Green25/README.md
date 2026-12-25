# A two-thirds exponent for Green’s Problem 25

For a coloring of $[N]=\{1,\ldots,N\}$, let $V$ be the set of sums
$x+y$ of **distinct** same-colored integers. [Green, Problem 25](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=15)
asks for which $k$ every partition into $k$ classes gives $|V|\ge N/10$.

For every $N\ge3$ and every positive integer $A$, there is a coloring
with $A|V|<N$ using at most $k$ colors where

$$
(\log k)^3 \le 512^3 (\log N)^2
  \big(1+\log\log N+\log(A+1)\big).
$$

This is [`Claim.green25_quantitative`](Statement.lean) (proved in [Solution.lean](Solution.lean)). The set [sums](Statement.lean)
counts each ordinary integer sum just once across all classes. Nonempty
color classes form a partition, and splitting classes can only remove
sums. Taking $A=10$ gives counterexamples with
$\log k=O((\log N)^{2/3}(\log\log N)^{1/3})$.
[`Claim.green25_ball_coloring`](Statement.lean) (proved in [Solution.lean](Solution.lean)) gives the asymptotic formulation
$k\le\exp((\log N)^{2/3+\varepsilon})$ for each fixed $A$ and
$\varepsilon>0$. The exact threshold remains open.

The closest bound we found is [Kravatskiy, *Multiscale Colorings with
Few Monochromatic Sums*](https://mathnotslop.github.io/notes/green25-monochromatic-sums/note.pdf),
which gives $\log k=O((\log N)^{4/5}\log\log N)$ at fixed $A$.
That construction uses Hamming separation at the highest differing bit.
Here we use the Euclidean distance of the pair to choose a scale. The
transfer to arbitrary intervals adapts [PR #870](https://github.com/tomato414941/truth-mines/pull/870).

## One distance scale

Fix $M$ points in $\mathbb R^d$, a scale $s>0$ and $K$ colors.
Choose a partial coloring, with uncolored set $U$, and a set $E$ of
allowed midpoints among the points. Whenever a same-colored pair has
distance in $[s,2s]$ and its midpoint is among the points, require the
midpoint to lie in $E$. Minimize $|U|+P|E|$ for a penalty $P>0$.
Leaving everything uncolored gives $P|E|\le M$.

Choose a least-used color, counting also the arbitrary labels assigned
to uncolored points. Its fiber $F$ has size at most $M/K$.
For any center $p$, make the following [exchange](Exchange.lean).

1. Uncolor the old points of this color in the closed ball $B(p,R+2s)$.
2. Assign this color to the previously uncolored points in $B(p,R)$.
3. Add all points in $B(p,r)$ to $E$, where $r^2\ge R^2-s^2/4$.

An old point retaining this color is more than $2s$ from every new
point. For two new points at distance at least $s$, the parallelogram
identity places their midpoint in $B(p,r)$. Optimality now bounds the
number of new points by $|F\cap B(p,R+2s)|+P|X\cap B(p,r)|$,
where $X$ is the whole point set.

[Integrate](Volume.lean) over $p$. Each point contributes the volume
of a ball of the corresponding radius, so the unit ball volume cancels.

$$
|U|R^d\le (M/K)(R+2s)^d + PMr^d.
$$

Put $d=tL^2$, $R=Ls$, $r=R(1-1/(8L^2))$, $K=2^{4tL}$ and
$P=e^{t/16}$. The [volume ratios](Scales.lean) satisfy
$(1+2/L)^d\le K/P$ and $(r/R)^d\le P^{-2}$.
Thus $|U\cup E|\le3M/P$. All colors share this one exceptional set.

## From lattice points to integers

Use the box $\{0,\ldots,2^L-1\}^d$, of size $M=2^{Ld}$.
A [greedy coloring](Lattice.lean) with $16^d$ colors separates
pairs closer than $\sqrt d$. Indeed the sum of $e^{-\|x-y\|^2}$
over $y$ in the box is at most $4^d$ by taking a product of geometric
series bounds. Every such nearby point contributes at least $e^{-d}$.

All remaining distances lie in the $L$ scales $s=2^j\sqrt d$ for
$0\le j<L$. [Record](Box.lean) the short-distance color, the $L$
scale colors and all digit parities. The palette has size $2^{9d}$.
Outside the union $D$ of the exceptional sets, every distinct
same-colored pair has integral midpoint in $D$, with
$|D|\le 3LM/P$. Encoding digits in base $2^L$ preserves the midpoint
identity by linearity.

For $2N\le M$, [transfer](Transfer.lean) the coloring to $[N]$ using
at most $Ld$ translations. At each step choose $0\le u<M-N$ and color
the remaining vertices whose translates avoid $D$. Each new sum $v$
satisfies $\lfloor v/2\rfloor+u\in D$. Each vertex or sum hits $D$
for at most $|D|$ shifts. If $(2+2ALd)|D|<M-N$, weighted averaging
gives a shift leaving at most half the remaining vertices uncolored
and allowing fewer than $N/(ALd)$ new sums. Use separate palettes
for the shifts.

Finally [choose](Parameters.lean)
$t=\lceil192(1+\log\log N+\log(A+1))\rceil$. If $t>32\log N$,
singleton colors already meet the stated bound. Otherwise take the
least $L$ with $tL^3\ge4\log N$. Then $4\log N\le Ld\le32\log N$,
and $P>6(2+2ALd)L$ suffices for the averaging step. The result follows
from $\log k\le8d$ and $d^3=t(Ld)^2$.
