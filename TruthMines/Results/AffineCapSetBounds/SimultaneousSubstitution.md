# Ternary caps from simultaneous substitution

Let $B(n)$ be the sequence `Simultaneous.bound`. For every $n\ge 21$,
`hasCap_bound` constructs a subset of $\mathbb F_3^n$ of size $B(n)$ with no
three distinct collinear points. These are the first five dimensions where it
beats **every product** from the larger of the two comparison tables below.

| Dimension | Largest product | $B(n)$ | Factor dimensions attaining the product |
|---:|---:|---:|:---|
| 23 | 75,213,824 | **76,666,880** | 17 + 6 |
| 24 | 170,270,464 | **171,950,080** | 18 + 6 |
| 26 | 792,200,192 | **796,459,008** | 20 + 6 |
| 27 | 1,758,281,728 | **1,770,782,720** | 21 + 6 |
| 29 | 8,762,410,496 | **8,841,986,048** | 17 + 12 |

Lean checks these entries and factorizations in `first_gains` and
`first_maximizers`. The comparison permits any number of factors, in any
order, with repetitions.
The gain holds in every dimension from **135** onward. The cutoff is sharp for
this sequence and table. At 134, taking five factors of dimension 18 and two
of dimension 22 gives a larger product (`last_exception`).

## Construction

[Holden](https://arxiv.org/abs/2611.19543) uses a noncentral 45-point section
of Hill's 112-cap to obtain a 5,744-cap in dimension 11.
[SimultaneousSubstitution.lean](SimultaneousSubstitution.lean) treats an
arbitrary list of linear forms whose common kernel is zero. For each of the
first $k$ forms we replace a value of one by the 80-point part of the Hill
triple and the other values by its two distinct 32-point parts. Each remaining
form contributes a single coordinate.

A zero sum of three output points forces a zero sum of the three source points.
Indeed, within any block, two different parts have a disjoint union which is a
cap. A zero sum therefore has either all labels equal or all labels distinct.
The common-kernel condition recovers the source equation from its coordinates.
Over one source point the choices form a Cartesian product of caps. This also
proves that three sets avoiding a mixed zero sum retain that property after
the same substitution. See `expand_cap`, `expand_avoid` and `expand_card`.

In [CapSectionRecurrence.lean](CapSectionRecurrence.lean), the same six rows
`hillRows` work for both Hill caps and the intervening axis layer of the
Calderbank–Fishburn cap. The first three affine hyperplanes meet each Hill cap
in the following pattern (`hill_hit_profile`).

| Number of hyperplanes containing a point | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Number of points | 23 | 51 | 30 | 8 |

Thus the section in dimension 21 has size

$$23\cdot32^3+51\cdot80\cdot32^2+30\cdot80^2\cdot32+8\cdot80^3=15{,}171{,}584.$$

We track a cap of size $a$ in dimension $d+1$ and its last-coordinate-one
section of size $b$ in dimension $d$. Substituting the 7-dimensional
triple from [NoncentralSubstitutionRecords.lean](NoncentralSubstitutionRecords.lean)
sends this state to

$$(d+6,\ 64a+108b,\ 32a+48b).$$

We can keep the whole cap or project its section. The two components satisfy
the same recurrence, so the six choices in `term` give

$$B(n+12)=112B(n+6)+384B(n)\qquad(n\ge 21).$$

The first twelve terms are checked in `first_bounds`. Two other starting
states give 91,884,617,728 points in dimension 32 and 4,813,098,057,728 in
dimension 37. The comparisons use the unmodified recurrence.

## Two precise comparisons

1. [CapProductComparison.lean](CapProductComparison.lean) fixes the table
   `benchmark` through dimension 22 from the original [package](README.md).
   Below 21 we set $B(n)$ equal to that table entry. Our sizes in dimensions
   21 and 22 are 15,171,584 and 34,250,752, compared with 15,051,776 and
   34,068,736. For every $n\ge21$, `beats_product_closure` beats all table
   products $P$ of total dimension $n$. In fact, for $n\ge23+22k$ it gives
   $B(n)>(257/250)^{k+1}P$. The key inequality
   $250B(m+n)>257B(m)B(n)$ holds for any positive $m,n$ with $m+n\ge21$.
   The positive recurrence propagates the check on $1\le m,n\le32$ in each
   variable separately (`bound_supermultiplicative`).

2. [SecantProductComparison.lean](SecantProductComparison.lean) raises the
   targets in dimension 12 and dimensions 14 through 22 to the sizes in
   [the secant colouring construction](https://github.com/tomato414941/truth-mines/pull/212).
   The fixed list `secantTable` specifies the comparison. The proof uses
   only its numerical values. `secant_product_iff` gives the precise set of winning dimensions,
   namely `earlyGains` and all $n\ge135$. For $n<159$ a dynamic program takes
   the maximum over the last factor. Lean proves both the upper bound and
   attainment (`product_max`). From dimension 159, $B(n)>2.2052^n$ whereas
   each table product is at most $2.2052^n$. Both inequalities use exact
   integer arithmetic.

These results address finite-dimensional lower bounds for the largest cap.
Completeness, optimality and an improvement to the asymptotic capacity record
are outside the claims. For comparison, [I. and K. Karapetyan](https://www.csit.am/2025/proceedings/DMCA/DMCA_2.pdf)
construct **complete** caps of sizes 13,991,936 and 30,294,016 in dimensions
21 and 22.

Build all four modules with `lake build TruthMines.Results.AffineCapSetBounds.SecantProductComparison`.
