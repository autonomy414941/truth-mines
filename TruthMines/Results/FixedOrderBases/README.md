# Sharp cyclic additive bases at every fixed order

[Solution.lean](Solution.lean) proves `TruthMines.Results.FixedOrderBases.sharp_fixed_order`.
Fix **any** integer $h\ge2$ and $\varepsilon>0$. For **every sufficiently
large integer $d$**, there are $n>0$ and $A\subseteq\mathbb Z/n\mathbb Z$
such that

$$
 |A|\le d,\qquad hA=\mathbb Z/n\mathbb Z,\qquad
 d^h\le (h!+\varepsilon)n.
$$

Here $hA$ means sums of exactly $h$ elements with repetitions allowed
([Statement.lean](Statement.lean)). The modulus is chosen for the budget. The
result gives neither control of the prime factors of $n$ nor a useful
numerical threshold.

## The extremal constant

The matching upper bound is the number $\binom{d+h-1}h$ of unordered
sums. See [`CirculantBases.HasBasis.counting`](../CirculantBases/FactorialBound.lean)
with step $1$. Thus the largest possible group order is
$(1/h!+o(1))d^h$. This also gives the leading coefficient of the
maximum order of a directed circulant of outdegree at most $d$ and
diameter at most $h$. Use the nonzero elements as jumps. In the other
direction adjoin zero to the jumps to pad short paths, giving the upper
bound $\binom{d+h}h$. These graph interpretations follow from the
formal sumset statement.

[Bevan, Erskine and Lewis](https://arxiv.org/abs/1506.04962) study the
fixed-diameter constants. [Madrigal](https://doi.org/10.5281/zenodo.25319955)
and [CirculantBases](../CirculantBases/README.md) address the exponential
rate as $h$ grows. The general-order theorem
[`Cslib.CyclicBasis.exists_basis`](https://github.com/cslib-community/cslib-frontier/blob/f94cbdcf742ad773666384ac98f30f0ee19763e7/CslibFrontier/Foundations/Combinatorics/Additive/CyclicBasisBounds.lean#L119)
has $(d-C)^h\le 16h(\lfloor\log_2 h\rfloor+2)h!\,n$ for $C$ depending
on $h$. Here the excess factor over the counting bound can be made
arbitrarily small at each fixed $h$.

At $h=2$ this includes the subsequence in
[Green's Problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18).
The [two-summand discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1556)
and [quasi-Sidon construction](https://github.com/1337isnot1337/solved-conjectures/tree/a86ffb2afdd3490c3ea73829e9b96f75854173a8/research/erdos-819-quasi-sidon/sharp)
motivate the use of sparse differences and a lift with slots.
[CyclicTripleBasis](../CyclicTripleBasis/README.md) proves the sharp
order-three case and supplies several of the tools used here. At higher
orders there can be many competing representations with dependent
translation differences. The main new step is to extract a minimal
family and impose one sparse condition on a single varying translation.

## Selecting representations

Fix a set $T$ of $t\ge h$ labels and put $g=\binom th$. We first
construct maps $A_\ell:U\to G=\mathbb Z/Q\mathbb Z$, with $|U|^h\le Q$,
such that sums using any $h$ distinct labels cover at least
$(1-\delta)Q$ residues. We also impose a finite list of sparsity
conditions described below. Take $\delta$ arbitrarily small for fixed
$t,h$.

A vertex is a label and an input. Translate the maps independently by
uniform residues. An edge uses one vertex of each label in an $h$-set
and has its sum as mark. At almost all marks we want to select one
edge per label set, with two properties.

1. The $g$ edges at a mark form a matching.
2. For every selected edge the only retained mark incident to all its
   vertices is its own.

Fix an input edge before translation. Consider a possible mark at which
its vertices can be supplied by edges with distinct label sets $S_i$,
at least two of them. Assign each original vertex to one supplying edge.
If $a_i>0$ vertices are assigned to edge $i$, the partner set $P_i$
of its remaining labels has size $h-a_i$. We have $\sum_i a_i=h$.
This includes the case where two edges at the original mark share one
vertex, by assigning the remaining vertices to the original edge. At
another mark a single edge could never supply all vertices.

Choose a minimal subfamily $J$ with at least two members and

$$
 \left|\bigcap_{i\in J}P_i\right|+\sum_{i\in J}a_i\ge h.
$$

The whole family qualifies ([Partners.lean](Partners.lean)). Vary one
translation by $x$ on a label distinguishing two $S_i$ in $J$. Its
incidence set $b\subset J$ is nonempty and proper. For **arbitrary**
offsets $v_i$ require at most $\delta Q$ values of $x$ to admit a common
$y$ with

$$
 y\in v_i+1_{i\in b}x+\sum_{\ell\in P_i} A_\ell(U)
 \qquad(i\in J).
$$

All the fixed input values and initial shifts go into $v_i$. The
unknown partners are quantified inside this test. Averaging over the
extra translation preserves the uniform law of shifts, even if its label
also occurs in the original edge. There are at most $g^t$ assignments
per input edge and at most $gQ$ input edges. Including missing marks,
[Clean.lean](Clean.lean) discards at most $g(1+g^t)\delta Q$ marks for
some choice of translations. [Design.lean](Design.lean) verifies both
selection properties.

It suffices to realize each test in its own cyclic block. Stack two
blocks by taking the standard lower representative plus the lower
modulus times the upper representative. Fix one input for each lower
sum and the upper sum merely translates by a carry. Thus coverage
fractions multiply. Sparsity below survives by projection. For a test
above, fix the low digit of $x$ and count possible carries into the
offsets, at most $\prod_i(1+|P_i|)$ choices. This fixed cost can be
absorbed by taking better accuracy in that block
([Carry.lean](Carry.lean), [Join.lean](Join.lean), [Tests.lean](Tests.lean)).

## A circuit of linear forms

Suppose $|J|\ge3$ or the minimal-family inequality is strict. Index
$|J|$ of the $h$ coordinates by $J$ and choose $r\in J\setminus b$.
Take $\alpha_i$ to be coordinate $i$ for $i\ne r$ and $\alpha_r$ to
be minus their sum. For each label $\ell$ seek a direction in

$$
 V_\ell=\{v\in\mathbb Q^h:\alpha_i(v)=0\text{ whenever }\ell\in P_i\}.
$$

Every $h$ chosen directions must be independent. Here is why the
necessary dimension inequalities hold. For a nonempty set $L$ of at
most $h$ labels let $W=\sum_{\ell\in L}V_\ell$. Identify $i,j$ when
$e_i-e_j\in W$. Write $c$ for the number of classes. The root axis and
unused axes belong to $W$. Adding one axis per nonroot class therefore
spans the space, so $\dim W\ge h+1-c$.

For $c\ge2$, each label in $L$ can be missing from partner sets in only
one class, since a common omission puts the corresponding difference
in $W$. Put $D_C=\bigcap_{i\notin C}P_i$ for each class $C$, and
$D=\bigcap_{i\in J}P_i$. Counting the repeated core gives

$$
 |L|+(c-1)|D|\le\sum_C |D_C|
 \le ch-(c-1)\sum_{i\in J}a_i.
$$

Each complement of size at least two saves one more unit by minimality.
When $|J|\ge3$ there are at least $c-1$ such complements. In the strict
case the full inequality itself saves $c-1$ after multiplication.
Either way $|L|\le h+1-c$. The case $c=1$ is immediate.
[Components.lean](Components.lean) and [Circuit.lean](Circuit.lean)
prove these bounds. [Rado.lean](Rado.lean) shrinks the spaces to
lines, avoiding the finitely many sums of other spaces that do not
contain the space being shrunk. This preserves the dimension conditions.
Clear denominators to get integer directions.

Use distinct nearby primes as row moduli and multiply each direction
by a scalar input in a slightly shortened interval. The
[linear decoder](../CyclicTripleBasis/Window.lean) gives injectivity
for any $h$ labels. The primes are congruent to each other modulo the
relevant determinants. For a test, take integer representatives in
every row. The equations hold up to bounded multiples of the respective
primes, as the directions are fixed. Apply $\alpha_i$ to equation $i$
and sum. Every partner term vanishes and $y$ cancels. A coordinate of
$x$ has coefficient one, since $b$ is nonempty and omits the root.
Fixing the other coordinates and the bounded carries determines this
one. The fraction tends to zero
([LinearConstraint.lean](LinearConstraint.lean), [Linear.lean](Linear.lean)).

## The remaining pair

With two witnesses and equality, $|P_1\cup P_2|=h$. Choose two labels
exclusive to opposite sides. Call the other $k=h-2$ labels of the
union quiet. We need a small support for the difference of the two
special images plus the differences of the quiet images. A label used
on only one side can be padded on the other with a fixed input at the
cost of translating the support ([Signed.lean](Signed.lean)).

Use a cyclic sequence of main digits and a fixed number of starters.
Each digit has a first row, $k$ auxiliary rows and a high row. The
main first rows have radices $p_j-1$ packed into a single integer,
where $p_j$ is the corresponding high prime. All other rows use
distinct nearby primes. The packing and short-interval decoder come
from [CyclicTripleBasis](../CyclicTripleBasis/README.md).

* On the main run the special inputs use $(u,0,g_j^u)$ and its negative
  with $g_j$ primitive modulo $p_j$. On starters use $(u,0,u)$ and
  $(u,0,2u)$.
* Ordinary inputs use $(mu,au,bu)$, with $a$ a $k$-vector and the
  last contribution delayed to the **next** high row. In the main
  run the quiet labels use $(0,e_i,0)$. Any $k$ ordinary columns
  must be independent on the auxiliary rows, any $k+1$ on the first
  and auxiliary rows, and any $k+2$ on all rows.

For the last two inversions in the main run the first column of the
inverse must be integral to allow the exceptional radix $p_j-1$.
[Directions.lean](Directions.lean) and [Quiet.lean](Quiet.lean)
adjoin a first unit vector, then shear the other rows by multiples
of the first using a common multiple of the determinants. This keeps
the inverse condition and fixes the quiet columns. Avoiding finitely
many spans restores independence on projecting off the first row in
both matrices. For each ordinary $(k+1)$-tuple include a starter with
the delayed coefficients masked to zero on that tuple. A generic last
row works for all masks leaving at least one entry on any selected
$k+2$ columns, by a nonzero cofactor
([Masks.lean](Masks.lean), [Array.lean](Array.lean)).

With only ordinary labels use the first and auxiliary rows and the
next high row. With one special label the high row following the
designated starter reveals the special input. Decode the ordinary
inputs from the remaining rows and continue around the cycle. Both
procedures visit the main run in carry order. With both specials
recover the ordinary inputs from the auxiliary rows. For unequal
special inputs the difference of exponents and difference of powers
recover the two inputs. The exclusions cost a vanishing fraction as
the alphabet grows ([Decoding.lean](Decoding.lean), [Coverage.lean](Coverage.lean)).

In the signed support the special inputs are interchangeable at each
main digit. They cost at most $\binom{N+1}2\le 3N^2/4$ possibilities
for alphabet size $N\ge2$. The quiet labels use only the auxiliary rows
there. On a starter each quiet input difference costs at most $2N$.
Thus each main digit saves a factor $3/4$ and each starter costs at
most $2^k$ relative to the upper row scale. Choose the main run long
enough and then take the primes sufficiently close in relative terms
([Compression.lean](Compression.lean), [Savings.lean](Savings.lean)).

## Exact lift and size budget

Take $d_0=hQ+1$ rows, a block of $h$ per mark and one global row. For
large multiples $L$ of a fixed $D$ use row moduli $gL^h+1+Dj$ for
$0\le j<d_0$. Include $Q$, $d_0!$ and the relevant determinants as
divisors of $D$. This gives pairwise coprimality including with $Q$.
Write $M$ for the product of the row moduli and $X=g^Q(L+1)^{d_0}$.

Give each vertex an integer column with the last $h-1$ entries in
general position and a first entry from the same mask completion
lemma. Each vertex gets one variable of width $g(L+1)^h$ per block.
In the first row at a mark mask precisely the incident vertices.
For an edge at $s$ all blocks away from $s$ are invertible by the
unique common mark property. At $s$ the first row is free for $g$
consecutive slots, one per selected edge. A single additional digit
per vertex in $[0,L]$ fills a slot in radix $L+1$. The matching ensures
that the position and slot can be read from the vertex at that mark.
The global row sums the original unmasked first entries times their
variables over all blocks. Subtract the known contributions away from
$s$ and use this row to complete the block at $s$. Bounded corrections
in the [integer box lemma](../CyclicTripleBasis/LiftMatrix.lean) give
exact coverage. The cost is at most $X$ points per vertex
([Frame.lean](Frame.lean) through [Good.lean](Good.lean)).

For $K>0$ exceptional marks choose $Kg\le r^h\le 2^h Kg$. Since
$M\le gX^h$, use $h-1$ common digits of width $rX$ and a final digit
of width $\lfloor gX/r^{h-1}\rfloor+1$ per exception. For $L\ge Q$
this costs at most $(h+1)rX$ points. Take $K/Q\le 1/((2(h+1))^h g)$
in the selection step. This makes the repair cost at most $Q^{1/h}X$,
also true if $K=0$. [LiftBound.lean](LiftBound.lean) gives

$$
 n\ge Q(gL^h)^{d_0},\qquad |A|^h\le(t+1)^h QX^h.
$$

[Limit.lean](Limit.lean) fits any sufficiently large budget between
consecutive size bounds. Their ratio tends to one with $t,Q$ fixed.
Finally $(t+1)^h/\binom th$ tends to $h!$ as $t$ grows.
