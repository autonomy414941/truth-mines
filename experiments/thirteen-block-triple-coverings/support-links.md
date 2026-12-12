# A strict fractional bound of 21/11 for thirteen blocks

Let $S$ be a family of subsets of thirteen labels. Suppose every three
members have a common label, allowing repetitions. Give the members
nonnegative real weights with load at most $K>0$ on each label. Then

$$
\boxed{11\sum_{s\in S}w_s < 21K.}
$$

In a triple covering, use the set of blocks containing a point as its
support. Give a support its multiplicity as weight. Any one, two or three
points can be extended to a triple for $3\le k\le v$, so at most thirteen
blocks would give $11v<21k$. Combining this with the
[affine fourteen-block construction](../../TruthMines/ThirteenBlockTripleCoverings/AffineAttainment.lean)
gives

$$
C(v,k,3)=14\quad (3\le k\le v\le 2k-2,\quad 21k\le 11v).
$$

Equivalently, **$C(2k-c,k,3)=14$ for $c\ge2$ and $k\ge11c$**.
In particular,

$$
C(63,33,3)=C(65,34,3)=C(67,35,3)=C(69,36,3)=14.
$$

[Gardiner's Theorem 1 and §8](https://github.com/renidrag/covering/blob/26628d5f9a21b4262aa6b540163e37c87041d97f/coverings/2k-minus-c-k-3/proof.md)
give $k\ge25c$ in general, $k\ge59$ at offset three, and the construction.
The [earlier price certificates](https://github.com/tomato414941/truth-mines/pull/232) give $k>12c$. This
adds the entire interval $11c\le k\le12c$ to that bound for every $c\ge3$.
[Offsets one and two](sources.md) already have stronger results. Searches
on 12 December 2026 for the offset family, the endpoint $C(63,33,3)$ and
the fractional bound found no matching settlement. The comparison is with
the named results. The [seventeen-point witness](sources.md) leaves the
maximum fractional density in $[17/9,21/11)$. A maximum exists since each
of finitely many families has a compact feasible polytope at unit capacity.

## Normalization and incidence budgets

[SupportLinks.lean](../../TruthMines/ThirteenBlockTripleCoverings/SupportLinks.lean)
defines the exact instance `Compressed`. By `reduction`, if the strict
bound fails we can scale to mass **exactly 21** with capacity 11, and
[compress](../../TruthMines/ThirteenBlockTripleCoverings/PositiveWeighting.lean)
to at most thirteen distinct supports of positive weight. We call these
rows, their sizes degrees and the labels columns. The proof below excludes
this instance even at equality.

A pair intersection hits every row, so it has at least two labels.
If it has just two, the mass containing both labels is at most $22-21=1$.
Thus a heavy row ($w_s>1$) meets every row in at least three labels.

Every row has degree at least six (`six_floor`). Otherwise summing its
at most five loads gives at most 55, below $3\cdot21$. So this row meets
some other row in just two labels $a,b$. The families avoiding $a$ and
avoiding $b$ are disjoint and each has mass at least ten. Each pair
across them must meet in one of the at most three remaining labels of
the original row. At each label the two loads sum to at most eleven, so
their product is at most $(11/2)^2$. This gives the contradiction
$100\le3(11/2)^2$ by `cross_bound`.

A heavy six-set would cost at least $63+3w_s>66$ across its six loads.
Call a heavy of degree seven regular and one of higher degree exceptional.
The bounds for one, two and three seven-sets are $7/2,6,9$, respectively
(`seven_weight`, `seven_pair`, `seven_triple`). Indeed a regular $s$ costs
at least $63+4w_s$ across its seven loads. Two regulars sharing three
labels cost at least $21+2(w_s+w_t)$ on those labels. If they share
four or more, $4w_s+w_t$ and $4w_t+w_s$ are each at most 14. A light row
weighs at most one. Summing the pair bounds gives the triple bound.

Let $H$ be the $h$ heavies with mass $W$ and $L$ the $l$ six-sets with
mass $U$. The remaining $13-h$ available places for lights (weight at most
one) and the total incidence bound $\sum_s |s|w_s\le143$ give

$$
8+h\le W,\qquad
W+\sum_{s\in H}(|s|-7)w_s\le17,\qquad
4+\sum_{s\notin L}(|s|-7)w_s\le U\le l.
$$

The incidence inequalities subtract $6\cdot21$ and $7\cdot21$,
respectively. We split at eight heavies. This allows different ways of
handling the two-label intersections that become possible at this density.

## Up to seven heavies

[heavy_prefixes.cpp](heavy_prefixes.cpp) chooses the regulars first in
decreasing weight order, then exceptional rows in nondecreasing degree
order. For a prefix $P$ containing all regulars, subtract the upper bound
on incidence excess from twice the lower bound on $W$. Every remaining
row has degree at least eight, so replacing weights by one in the
nonnegative excess terms gives `prefix_mass`,

$$
\sum_{s\in P}w_s\ge 2h-1+
 \sum_{s\in P}(|s|-7)+\sum_{s\in H\setminus P}(|s|-8).
$$

There is a heavy by $W\ge8+h$, and the displayed inequality forces a
regular. If all $h$ are regular their average is at least $1+8/h\ge15/7$.
If there is an exception, the $r\le6$ regulars weigh at least
$2h-1\ge2r+1$, giving average at least $13/6$. Every initial segment of the
regulars has at least the relevant average.

Suppose we want to append an exceptional row of degree $d$ to a prefix
of length $j$ and excess $e=\sum_{s\in P}(|s|-7)$. Require both

$$
j+1+e+d-7<9,\qquad
\sum_{s\in P}w_s\ge 2(j+1)-1+e+d-8.
$$

The first follows from the incidence budget since the weighted excess is
strictly larger than the unweighted excess when an exception occurs. The
second follows from the prefix inequality. At every eligible length the
search tests completion if the heavy mass can reach $8+h$. It considers
extensions independently of whether that test passes.

### Pricing prefixes and possible light rows

For a label set $B$ meeting every row in at least $b$ labels,
summing loads and subtracting $21b$ gives the inequality `price`,

$$
\sum_s (|B\cap s|-b)w_s\le11|B|-21b.
$$

The coefficients are nonnegative, so any subset of variables suffices
for a necessary condition. Use individual labels with $b=0$, all labels
with $b=6$, each chosen heavy with $b=3$ and each three-label intersection
of two chosen heavies with $b=1$. Shift each heavy weight down by one,
subtracting the corresponding coefficient from every right side.
A nonpositive shifted right side is impossible. The original right side
was positive, so some heavy has positive coefficient and strictly positive
weight after shifting.

For a proposed complete heavy family, include every possible light row.
It has degree at least six, differs from each heavy, meets each heavy
in at least three labels and hits every heavy pair intersection. Assign
weight zero to unused rows.

**A cap in thirds.** Put $e(s,t)=|s\cap t|-3$. Suppose a light six-set
$t$ has a two-label intersection with another row. Those two labels hit
every row and each heavy contains exactly one of them (`split_pair`).
If no such pair exists inside $t$, every row meets $t$ at least three
times. Summing its six loads gives `light_cap`,

$$
3w_t+\sum_{s\in H} e(t,s)\le 66-3\cdot21=3.
$$

Set $p_t=3-\sum_{s\in H}e(t,s)$ in this case and $p_t=3$ otherwise.
Discard nonpositive caps. For the remaining variables $w_t\le p_t/3$
with $p_t\in\{1,2,3\}$. Since there are at most $13-h$ positive lights,
we can add the inequality `count_charge` with integer coefficients,

$$
\sum_{t\text{ light}} (6/p_t) w_t\le2(13-h).
$$

**Checking an upper bound.** Write $Ax\le b$ for the shifted inequalities
including this last one when using lights. For nonnegative integer prices
$y$ and denominator $D>0$, calculate $c_t=(y^TA)_t$ and require $c_t\ge D$
for every heavy. The lemma `capped_dual` gives

$$
D\left(h+\sum_t x_t\right)
\le hD+y^Tb+\sum_{t\text{ light}}\frac{p_t}{3}\max(0,D-c_t).
$$

Here $h$ is the number of chosen heavies, so for a prefix without lights
the left side prices just that prefix. For full profiles we require the
right side to be **strictly below** $21D$. The checker multiplies through
by three. It computes $c_t$ by summing prices on the labels in $t$,
subtracting the common floor contribution and adding the light count
charge when applicable.

An integer simplex routine suggests prices using a subset of light
variables and individual cap constraints. The checker ignores the
suggested multipliers for the individual caps and computes the gap term
on **every** light in the pool, including those omitted by the optimizer.
If pricing alone fails, split on a suggested six-set $s$. In the absence
branch erase it. In the presence branch retain only $t$ with
$|s\cap t|\ge2$ and $s\cap t$ meeting every heavy and every previously
assumed light. These necessary conditions keep $s$ itself. Both branches
must be excluded.

## At least eight heavies

By `large_shape`, $l$ is four or five and every other row has degree
seven. Indeed $4\le U\le l\le5$. A row of degree at least eight would
have weight at most $U-4\le1$, using up a further light place and forcing
$l\le4$, hence weight zero. With four six-sets all have weight one and
there are eight or nine seven-sets, at most one light. With five six-sets
all eight seven-sets are heavy. In each case every seven-set meets every
other row in at least three labels.

For a six-set $s$, summing the six loads yields

$$
\sum_{t\ne s}e(s,t)w_t\le3(1-w_s).
$$

Any two six-sets have combined weight at least one since the other
six-sets weigh at most three. If their excess is negative the intersection
has size two and the combined weight is exactly one. Summing the last
display thus gives a **signed** bound

$$
\sum_{\{s,t\}\subseteq L}e(s,t)+
\sum_{s\in L,\ t\notin L}e(s,t)w_t\le3(l-U).
$$

The Lean form `signed_excess` doubles the inequality and includes the
diagonal contribution $3l$. There are three cases.

- With four six-sets the right side is zero and every term is nonnegative.
  All excesses involving six-sets vanish.
- With five six-sets and no two-label intersection, the unweighted sum
  of excesses involving six-sets is at most three since all seven-sets
  are heavy.
- With a two-label intersection $x\cap y$, the other three six-sets
  weigh one each. They meet every other row in at least three labels.
  The individual inequality forces all excesses involving those three
  to vanish. Every row besides $x,y$ contains exactly one label of
  $x\cap y$ since $x,y$ already exhaust the allowed weight one on both.
  This is the unique negative pair. Its contribution is $-1$, so mixed
  weighted excess is at most four. The mixed **integer** excess is at
  most three because each seven-set weighs strictly more than one.

[six_set_links.cpp](six_set_links.cpp) generates the six-sets first,
starting with the negative pair when present. Sort all eligible seven-sets
by the mixed excess they cost. Choose increasing subsequences, requiring
the remaining budget, pair and triple intersections at each extension.
Stop if there are too few candidates or even repeating the cheapest
remaining cost would exceed the budget.

Each column carries at least ten units. Indeed total incidence is
$147-U\ge142$ and the other twelve columns carry at most 132.
Its complement weighs at least $21-11=10$ as well. If a side has $a$
six-sets and $b\le3$ seven-sets, it must satisfy
$a+(0,7/2,6,9)_b\ge10$. This remains valid with one light seven-set by
using its unit cap and the bound on the other $b-1$ regulars. Each
surviving family requires a price certificate on the thirteen labels.
The checker verifies $y_i\ge0$, $D>0$, $\sum_{i\in s}y_i\ge D$ for
every row and $11\sum_i y_i<21D$, contradicting total mass 21.

## Exhaustiveness and replay

In [support_links.hpp](support_links.hpp) a row is a thirteen-bit mask.
When adding a heavy or six-set, permute columns identical on all earlier
rows to choose an initial segment of each class. For these prefixes,
`key` orders rows by sorted lists of pairwise intersection sizes,
permutes ties, and takes the least sorted multiset of column masks.
Equal keys exhibit actual permutations of rows and columns. The unique
two-label pair, when present, is preserved. Weights and all extensions
transport along these permutations. The price tests on a prefix are
symmetric. Decreasing weight order justifies the necessary average test
for each length, and no ordering constraint on past weights is imposed
in later steps.

| Heavy search | Surviving regular prefixes by length | Complete heavy profiles | Light splits |
|---|---|---:|---:|
| All regular | 1, 3, 13, 118, 692, 1862, 790 | 920 | 131 |
| With exceptions | 1, 3, 13, 109, 544, 1454 | 1,927 | 537 |

| Six-sets | Seven-sets | Two-label pair | Six-set families | Completions | Priced |
|---:|---:|---|---:|---:|---:|
| 4 | 8 | No | 7 | 21,759,811 | 120 |
| 4 | 9 | No | 7 | 48,015,075 | 1,048 |
| 5 | 8 | No | 357 | 86,720,745 | 100 |
| 5 | 8 | Yes | 12 | 21,321 | 0 |

Lean proves the reduction, inequalities and consequences conditional on
excluding `Compressed` (`density_of_exclusion`, `fourteen_of_exclusion`
and `offset_of_exclusion`). The finite exclusion is external to the kernel.
It uses exhaustive generation with checked integer price certificates.
The trusted code includes generation, symmetry, filters, inequality
construction and bound checks. The simplex routine only proposes
multipliers and splitting choices. Replay regenerates each certificate,
checks it from the inequalities and fails on any unresolved branch.
The totals above are additional regression checks. At 156,516,952
completions plus the heavy searches, full kernel evaluation is impractical.

Run from the repository root with Python 3 and a C++20 compiler (`g++`).
The Python entry points compile in temporary directories with signed
overflow traps. The controls include a separate pair scan for the light
caps, rejected prices and explicit triple checks on all four new
offset-three examples.

```sh
lake build TruthMines.ThirteenBlockTripleCoverings.SupportLinks
python3 -B tools/verify_lean.py --compiled TruthMines/ThirteenBlockTripleCoverings/SupportLinks.lean
cd experiments/thirteen-block-triple-coverings
python3 -E -B -O verify_regular_heavies.py
python3 -E -B -O verify_exceptional_heavies.py
python3 -E -B -O verify_six_set_links.py
python3 -E -B -O -m unittest -v test_support_links
```
