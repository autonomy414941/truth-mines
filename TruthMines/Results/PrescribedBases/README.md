# Restricted additive bases in every large cyclic group

For every fixed integer $h\ge2$ and $\varepsilon>0$, **every sufficiently
large integer $n$** admits a set $A\subseteq\mathbb Z/n\mathbb Z$ such that

$$
 |A|^h\le(h!+\varepsilon)n
$$

and each residue is the sum of **exactly $h$ pairwise distinct** elements
of $A$. The counting inequality $n\le\binom{|A|}h$ gives the other
direction. Thus the minimum size is $(1+o(1))(h!n)^{1/h}$.

Import `TruthMines.Results.PrescribedBases.Solution`. The following declarations are
in `TruthMines.Results.PrescribedBases` (with definitions `Restricted` and `AllDirections` in [Statement.lean](Statement.lean)).

| Declaration | Statement |
| --- | --- |
| [`sharp_prescribed`](Solution.lean) | The construction above with $n$ prescribed |
| [`restricted_count` and `restricted_lower`](Solution.lean) | The binomial bound and $h!\,n\le \lvert A\rvert^h$ |
| [`green_33_strong`](Solution.lean) | For all large $n$, $A+A=\mathbb Z/n\mathbb Z$ and the distance from $\lvert A\rvert/\sqrt n$ to $\sqrt2$ is arbitrarily small |
| [`sharp_directions`](Solution.lean) | For every sufficiently large prime $p$, a set in $\mathbb F_p^2$ determining all directions with size squared at most $(2+\varepsilon)p$ |

## External questions

[Green's Problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18)
asks for infinitely many such moduli at $h=2$ and raises the prime
variant. Both follow here. For the direction question of Granville
discussed there and by
[Caprace and de la Harpe, pp. 38–39](https://arxiv.org/pdf/1807.04992#page=38),
use $(x,x^2)$ for $x\in A$. Each slope $x+y$ is attained by a genuine
secant because the summands are distinct. Add $(0,0)$ and $(0,1)$ for
the vertical direction. The elementary lower bound counts at least
$p+1$ unordered pairs, so this gives the sharp leading constant in
the prime plane. The exact minimum at each prime remains a separate
question.

[Jia and Shen](https://doi.org/10.1137/15M1013237) study the largest
cyclic group that can be covered with a given size budget.
[FixedOrderBases](../FixedOrderBases/README.md) attains the sharp
leading coefficient $1/h!$ for that problem with the group order
chosen for the budget. Its construction uses specially factored orders.
Here we must handle every $n$ with no factorization hypotheses. Simply
changing the modulus to a nearby one can destroy all the sums that
wrap around.

The [two-summand sketch for Green 33](https://github.com/1337isnot1337/solved-conjectures/issues/1556)
and the [Davis quasi-Sidon lift](https://github.com/1337isnot1337/solved-conjectures/blob/a86ffb2afdd3490c3ea73829e9b96f75854173a8/research/erdos-819-quasi-sidon/sharp/lifting.md)
are important antecedents. In particular the latter uses a position
row to recognize a carry in an interval packing. We use $h-1$ such
rows, compensate in advance for reducing modulo $n$, and move the
interval for the remaining variable to guarantee exact covering.

## Selecting edges for consecutive residues

Fix $t\ge h$ labels and $g=\binom th$. An edge consists of $h$
differently labelled vertices. Its mark is the sum of their values.
We need $g$ edges at each retained mark, one for each label set.
Group consecutive marks into buckets of some large fixed width $b$.
Two conditions are crucial.

1. All $bg$ edges in a full bucket form a matching.
2. For each of these edges the only full bucket incident to all its
   vertices is its own.

Start with a cyclic layer of order $q$ from
[`simultaneous`](../FixedOrderBases/Tests.lean). Recall its properties.
There are maps $A_\ell:U\to\mathbb Z/q\mathbb Z$ with $|U|^h\le q$ and
any $h$ distinct labels cover a fraction $1-\delta$ or more by sums.
For a family of partner sets $P_i$ put $a_i=h-|P_i|$. A family is
critical if it has between two and $h$ members, all $a_i>0$, and is
minimal among subfamilies with at least two members satisfying

$$
 \left|\bigcap_i P_i\right|+\sum_i a_i\ge h.
$$

For any such family, any nonempty proper subset $J$ of its indices
and **arbitrary offsets** $v_i$, at most $\delta q$ values of $x$ allow

$$
 \bigcap_i\left(v_i+1_{i\in J}x+\sum_{\ell\in P_i} A_\ell(U)\right)
 \ne\varnothing.
$$

Stack the layer with itself in radix $q$ to get order $Q=q^2$.
Translate the labels independently, then divide all marks by
$1+qz$ with $z$ uniform modulo $q$. This is always a unit, with inverse
$1-qz$.

For a fixed input edge, consider witnesses covering its vertices at
the same bucket. A witness has a tag consisting of a label set and a
position in the bucket. Assign each input vertex to one witness tag.
With at least two tags used, take a critical subfamily of the partner
sets left over after removing the assigned vertices. This is possible
because the assigned counts sum to $h$.

* If two label sets differ, vary a translation on a distinguishing
  label. The lower digit alone gives the required sparsity test.
* If all label sets agree, any two partner sets have union of size at
  most $h$. This already gives the critical inequality, so minimality
  leaves just a pair. Their offsets differ by $d$ with $0<d<b$.
  Undoing the dilation makes the relative displacement $d+dqz$.
  The upper digit now tests $dz$. Multiplication by $d$ loses at most
  a factor $d$, even when $q$ shares a factor with $d$. Carries into the
  offsets cost at most $h^h$ possibilities.

See [Dilation.lean](Dilation.lean) through [Concurrence.lean](Concurrence.lean).
The number of possible assignments per input edge is bounded in terms
of $b,t,h$ alone. The total number of input edges is at most $gQ$.
Taking $\delta$ sufficiently small makes the fraction of unusable
marks arbitrarily small ([Usable.lean](Usable.lean)). Selecting safe
edges gives both conditions. Two overlapping edges in a bucket would
give a forbidden assignment, as would a second common bucket
([Safe.lean](Safe.lean), [Grid.lean](Grid.lean)).

Discard incomplete buckets and a margin of $h+1$ cells at both ends of
each full bucket. Given any fixed $C$, choose $b$ large enough, then $q$
large enough and $\delta$ small enough to leave an exceptional set $H$
of cells with $C|H|\le Q$ ([Boundary.lean](Boundary.lean), [Plan.lean](Plan.lean)).
Here a cell with index $j$ will correspond to the integer interval
$[jM,(j+1)M)$.

## The lift

Write $k=h-1$, $a=Qh+1$ and $D=ah+1$. The formalization allocates
space for $Q$ bucket indices, including unused ones. Use $D$ pairwise
coprime row moduli $m_j$ in $[P,P+B]$ for fixed $B$, and put
$M=\prod_j m_j$. We will arrange $n\le QM$ with $QM-n$ small.
A vertex of mark $v\in[0,Q)$ is replaced by integers

$$
 Mv+\sum_j (M/m_j)Y_j,
$$

reduced modulo $n$ only at the end. Row $j$ of an integer $y$ is read
by dividing $y$ by the unit $M/m_j$ modulo $m_j$.

Each vertex has one position variable $T$, one private variable per
row type and bucket, and one slot digit in $[0,L]$. There are $h$ row
types, one for the slot and $k$ for positions. Each type has $h$ rows
per bucket plus a global row. An additional balancing row makes
$\sum_j Y_j=T$.

In each type and bucket, the private variable multiplies a fixed
integer column. Use the mask completion from
[FixedOrderBases](../FixedOrderBases/Masks.lean) to set the first
entry to zero on incident vertices. The other $h-1$ rows are in
general position. Any $h$ columns remain independent whenever one of
their first entries is unmasked. The global row sums the original
unmasked first contributions over all buckets.

For an edge at cell $s$, write its **integer** mark sum as $s+wQ$.
In the first rows at its bucket, place one slot value and the first
$k$ position variables. In each of these rows the remaining vertex
adds the row digit of $wn$ to the prescribed contributions. The
matching allows each vertex to determine these instructions from
the bucket alone. Use the radix slot assignment from
[Slots.lean](../FixedOrderBases/Slots.lean), taking $g$ slots of length
$(L+1)^h$. Their combined length $W=g(L+1)^h$ exceeds every row modulus.
These offsets are reduced in their own rows and balanced in the last
row ([Coordinates.lean](Coordinates.lean), [Wrap.lean](Wrap.lean)).

Prescribe the slot and first $k$ positions, and remove these $h$ rows.
The square system in the private variables and the last position has
zero kernel. In a homogeneous solution the removed rows also vanish.
Summing all rows forces the last position to vanish. For each type,
the other buckets are nonsingular by property 2, so the global row
completes the block at the chosen bucket
([Kernel.lean](Kernel.lean), [Square.lean](Square.lean)).
Choose $m_j=P+dj$ with $d$ divisible by all the nonzero determinants
and $D!$, and $P\equiv1\bmod d$. The
[integer box lemma](../CyclicTripleBasis/LiftMatrix.lean) solves all
these congruences with variables of absolute value at most $(P+B)/2$
for a sufficiently large constant $B$. Subtracting a known shift from
the target lets us center the last variable's interval wherever needed.

## Why these integer sums cover

Take $0\le y<n$ with $\lfloor y/M\rfloor\notin H$. Its bucket is known.
Read the first $k$ positions from $y$, using centered representatives.
Write $T_0$ for their sum. Round $y/M-T_0/P$ to the nearest integer
$s$. The margin ensures that $s$ belongs to the same bucket. Read the
slot row of $y$ to choose an edge at $s$ and its slot digits. We now
know $w$. The compensation built into the selected rows makes them
agree with $y+wn$ exactly modulo their row moduli. Solve the remaining
rows, obtaining an integer sum congruent to $y+wn$ modulo $M$
([Congruence.lean](Congruence.lean)).

Let $z=Py-MT_0-MPs$, so $2|z|\le MP$. Center the last variable's
interval at $R$ if $z\ge0$, at $-R$ otherwise. Here $4R\le P$ and
$P+B+2R<W\le2P$. The private and position inputs all fit in the
same centered alphabet of width $W$. Write $T$ for the last position
and $\Delta$ for the integer sum minus $y+wn$. Then

$$
 P\Delta=MT-z+e+w(QM-n)P,\qquad |e|\le ME.
$$

The constant $E$ is independent of the scale. Indeed all row sums
are $O(P)$, $m_j-P\le B$ and the balancing row gives the sum of the
positions ([Bounds.lean](Bounds.lean), [Estimate.lean](Estimate.lean)).
Moving the center gives

$$
 2|MT-z|\le M(P+B)+MP-2MR.
$$

Require $4(E+B+1)\le R$ and $4h(QM-n)P\le MR$. Since $0\le w\le h$,
this gives $|\Delta|<M$. The congruence now forces $\Delta=0$
([Rounding.lean](Rounding.lean), [Exact.lean](Exact.lean), [Alignment.lean](Alignment.lean)).

## Size, distinctness and the choice of scale

Put $X=(L+1)W^a$, so $gX^h=W^D\ge M$. The main set has at most
$tQ^{1/h}X$ points. For the $|H|$ exceptional cells use $h-1$ shared
low digits and a final digit translated by the start of the cell.
This costs at most $vX$ points with
$v^h\le(2(h+1))^h|H|g$ ([Exceptions.lean](Exceptions.lean)).

Write each main point as $u+v'$ by separating the slot digit from all
other inputs. The ranges have sizes at most the number of vertices
times $L+1$ and $W^a$ respectively, both $o(X)$. Write a repair point
as itself plus zero. For any repeated summand $u+v'$, use the pair
$2u+j,2v'-j$ instead. Among $2h+2$ consecutive choices for $j$, at
most $2h$ meet an existing summand and at most one makes the new pair
equal for large $n$. Maximizing the number of distinct summands finishes
the argument ([Shifts.lean](Shifts.lean), [Distinct.lean](Distinct.lean)).
With $C=(2h+4)^h(2(h+1))^h g$, [Budget.lean](Budget.lean) and
[Finite.lean](Finite.lean) give $|A|^h\le(t+1)^h QX^h$.

Finally take a multiple $x$ of $d$ such that

$$
 Q(gx^h)^D\le n\le Q(g(x+d)^h)^D.
$$

Set $P=g(x+d)^h+1$. The difference of $P+B$ from $gx^h$ is bounded by
a fixed multiple of $g(x+d)^{h-1}$. The product estimate in
[Products.lean](Products.lean) gives
$(QM-n)P\le QD(P+B-gx^h)M$. Thus a sufficiently large fixed multiple
of $g(x+d)^{h-1}$ works for $R$, and a fixed additive enlargement of
$x+d$ suffices for $L$ ([Accuracy.lean](Accuracy.lean)). This is where
$h\ge2$ ensures the available shift grows. The resulting size ratio is

$$
 \frac{|A|^h}{n}\le
 \frac{(t+1)^h}{\binom th}\left(\frac{L+1}{x}\right)^{hD}.
$$

First choose $t$ large, then the finite design, then take $n$ large.
The second factor tends to one with the design fixed, while the
first can be made arbitrarily close to $h!$. The construction gives
no practical bound on the threshold.
