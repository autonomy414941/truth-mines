# A fixed-diameter limit for undirected circulants

For **every fixed** $h\ge2$ there is a constant $0<C_h\le1/h!$ with

$$
 \lim_{d\to\infty}\frac{CC(d,h)}{d^h}=C_h .
$$

Here $CC(d,h)$ is the largest order of an undirected circulant of
**exact** degree $d$ and diameter $h$. The limit runs through **all**
degrees. It stays the same if one requires the order to be a multiple
of any fixed positive integer.

The same constant also describes a relaxation. Take the largest cyclic
group having a symmetric set of at most $d$ nonzero jumps such that at
most $E(d)$ targets fail to be reachable from zero in at most $h$ steps.
Any $E(d)=o(d^h)$ is allowed. Dividing this maximum by $d^h$ again
gives limit $C_h$.

[Solution.lean](Solution.lean) proves both assertions in `undirected_limit`.
[Statement.lean](Statement.lean) defines the extrema, taking an empty maximum
to be zero. The exact graph predicate is
[`CirculantBases.Circulant`](../CirculantBases/Statement.lean) with sign
count two. Its jump set includes zero for padding, giving cardinality
$d+1$. The diameter test asks for full reachability in $h$ steps and
failure in $h-1$. Translation invariance makes it enough to start at zero.

## What this determines

[Bevan, Erskine and Lewis, Section 1](https://arxiv.org/pdf/1506.04962#page=2)
study the asymptotics of $CC(d,h)$ using the separate constants
$L_C^-(h)$ and $L_C^+(h)$. This proves they are equal, with the following
variational formula over finite lists.

$$
 C_h=\sup\frac{w}{(2t)^h}.
$$

Take the supremum over $w,t>0$ and lists $a_1,\ldots,a_t$ in
$\mathbb Z/w\mathbb Z$ such that **every** element, including zero, is
a signed sum of exactly $h$ terms on **distinct indices**.
The values on different indices can coincide. These finite tests are
the [`Restricted` predicate](../CirculantBases/Statement.lean) with two signs.
The formula reduces even the relaxed asymptotic problem to exact finite
covers. Counting $h$-subsets of the $2t$ signed indices gives
$h!w\le(2t)^h$ ([Rates.lean](Rates.lean)).

[CirculantBases](../CirculantBases/README.md) determines the exponential
rate as $h$ grows. [FixedOrderBases](../FixedOrderBases/README.md) and
[PrescribedBases](../PrescribedBases/README.md) give the sharp counting
constant without inverse closure. In that construction the same
support could require different reserved rows when some signs are
reversed. The value of $C_h$, including whether it equals $1/h!$,
remains open here. There is also no claim about every prescribed
group order.

## Enlarging signed lists

For fixed $h,t$ and a required factor $L$, at every sufficiently large
integer scale $X$ construct $t$ lists of length $W=X+O(1)$ in a cyclic
group of order $X^h\le M\le W^h$, where $L\mid M$. Taking **any** $h$
distinct lists and arbitrary fixed signs gives the entire group by
summing one signed entry from each list.

A difficulty with the coprime-radix construction of
[`simultaneous_directions`](../CirculantBases/Directions.lean) is that
the common determinant factor can be even. In particular an odd starting
group may keep producing odd orders, which cannot support an undirected
circulant of odd degree.

Use integer columns in $h$ rows with every $h$-column matrix $A$
nonsingular and the first column of $A^{-1}$ integral. The simultaneous
construction is [`quiet_directions`](../FixedOrderBases/Quiet.lean),
using its front rows. Take $D$ divisible by $L$, $(h-1)!$ and all
the nonzero absolute determinants. Use row moduli

$$
 m_0=P,\qquad m_{j+1}=P+1+Dj\quad(0\le j<h-1).
$$

Choose $P=D+D\prod_{j}(1+Dj)\,s$ just above $X$. All moduli are
pairwise coprime. The first is coprime to every offset $1+Dj$, while
any prime dividing a difference of two of those offsets divides $D$.
The product $M$ realizes the rows in a cyclic group
([Offsets.lean](Offsets.lean), [Directions.lean](Directions.lean)).

Let $\Lambda=\operatorname{diag}(m_i)$. Then
$A^{-1}(\Lambda-I)$ is integral. Indeed, each column except the first
has its denominators cleared by $D$, and the exceptional column was
already integral. Thus $Ax\equiv y\bmod\Lambda$ has an integral solution
$A^{-1}(I-\Lambda)y$. The columns of $A^{-1}\Lambda A=PI+O(1)$ are
allowed moves in the kernel. A solution minimizing the sum of absolute
coordinate values has all coordinates bounded by $(P+O(1))/2$, since
otherwise a signed move decreases the cost. Take one common integer
interval containing these coordinates and their negatives. This handles
all choices of signs ([Boxes.lean](Boxes.lean)).

Each label $a_i$ now yields $W$ labels modulo $wM$ by adding $w$ times
the entries of list $i$ to a representative of $a_i$. A representation
modulo $w$ on distinct indices can hit every point of the corresponding
fiber by the property above. The kernel consists of the multiples of
$w$, with no coprimality assumption between $w$ and $M$
([Fibers.lean](Fibers.lean)).

## Exact degree and diameter

Apply the construction with the prescribed factor doubled. Every
candidate uses $tW$ indices. A common shift by a multiple of $w$ does
not affect the covering property since the discrepancy can still be
corrected on every chosen support. At most $2tW$ shifts put a label at
zero or the antipode. There are $M$ choices, so avoid both
([Shift.lean](Shift.lean)). Use the labels and their negatives, dropping
duplicates. Pad by opposite pairs and, precisely for odd degree, by
the antipode ([Padding.lean](Padding.lean)).

Take $X=\lfloor d/(2t)\rfloor-B$, where $W=X+B$. We get $2tW\le d$,
and eventually $(d+1)^{h-1}<M$. Even ordered shorter walks cannot
cover all vertices, so the diameter is exactly $h$. The limiting lower
bound from this one list is $w/(2t)^h$
([Graph.lean](Graph.lean), [Lower.lean](Lower.lean)).

## The reverse comparison, allowing holes

Start with $d$ available jumps, zero for padding and $E$ missed targets
modulo $w$. Retaining one label per negation orbit uses $2t\le d+3$,
including the possible fixed points. Throw out targets with repeated
indices in the chosen representations. A repeated pair can be specified
by deleting one summand and giving a position to copy and a sign.
Thus at most

$$
 K=E+2(h-1)(d+3)^{h-1}
$$

targets need repair ([Pairs.lean](Pairs.lean),
[Repetitions.lean](Repetitions.lean)).

Choose any positive integer $r$ with $r^h\ge K$. Enlarge the partial
list as above with $W\ge r^{h-1}$. To cover all high digits in the
discarded fibers use $h-1$ shared digits of radix $rW$, and one final
digit of length $\lfloor W/r^{h-1}\rfloor+1$ for each discarded target.
Each position has separate indices. This costs at most $(h+1)rW$
additional labels ([Repair.lean](Repair.lean)). The enlarged list
qualifies for the exact supremum, giving the finite bound

$$
 w\le C_h\big(d+4+2(h+1)r\big)^h.
$$

Here one unit absorbs the bounded additive change from $X$ to $W$
by choosing $X$ sufficiently large after fixing the starting list
([Complete.lean](Complete.lean)). For $E=o(d^h)$, one can take $r=o(d)$.
[Holes.lean](Holes.lean) and [Upper.lean](Upper.lean) take
$r=\lfloor d/m\rfloor+1$ for successively larger fixed $m$.
[Squeeze.lean](Squeeze.lean) proves convergence for every extremum
between the exact and relaxed problems.
