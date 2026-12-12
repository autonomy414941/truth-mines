# A fractional bound of 23/12 for thirteen blocks

Let a family of subsets of thirteen labels have a common label in every
three members, allowing repetitions. Give its members nonnegative real weights
so that each label carries at most $K>0$. **The total weight is at most
$23K/12$.**

For $3\le k\le v$, encode each point of a triple covering by the set of blocks
containing it. At most thirteen blocks give a family as above, with weights
equal to multiplicities and $K=k$. Thus $12v\le23k$. Together with the
fourteen-block construction this gives

$$
C(v,k,3)=14 \quad (23k<12v,\ v\le 2k-2),\qquad
C(2k-c,k,3)=14 \quad (c\ge2,\ k>12c).
$$

The [point encoding](../../TruthMines/ThirteenBlockTripleCoverings/Defs.lean)
and [affine construction](../../TruthMines/ThirteenBlockTripleCoverings/AffineAttainment.lean)
are already proved in Lean. In particular $C(71,37,3)$, $C(73,38,3)$ and
$C(75,39,3)$ all equal **14**.

## Comparison

[Gardiner's Theorem 1 and §8](https://github.com/renidrag/covering/blob/26628d5f9a21b4262aa6b540163e37c87041d97f/coverings/2k-minus-c-k-3/proof.md)
give $k\ge25c$ in general, $k\ge59$ at offset three, and the construction.
The [previous bound in this repository](../../TruthMines/ThirteenBlockTripleCoverings/DensityBound.lean)
gives $k>13c$. The interval added here is $12c<k\le13c$ for each $c\ge3$.
[Separate results at offsets one and two](sources.md) are stronger there.
A search on 12 December 2026 for the three exact parameters above, the
offset family and the density $23/12$ found no matching settlement.
The comparison is with these named results. The [seventeen-point example](sources.md)
leaves the sharp fractional maximum in $[17/9,23/12]$.

## Reduction to five profiles

[SupportPrices.lean](../../TruthMines/ThirteenBlockTripleCoverings/SupportPrices.lean)
proves the reduction, including the seven-heavy intersection bound and the
arithmetic behind the dual certificates. Suppose the bound fails. Scale to
capacity twelve and total $M>23$. The rank argument in
[SupportCompression.lean](../../TruthMines/ThirteenBlockTripleCoverings/SupportCompression.lean)
retains at most thirteen positive weights. Call their supports rows, the
labels columns and the size of a row its degree.

By [WeightProfile.lean](../../TruthMines/ThirteenBlockTripleCoverings/WeightProfile.lean)
every row has degree at least six. Distinct rows whose weights sum to more than
one have intersection size at least three. In particular every heavy row
(weight above one) meets every row at least three times and has degree at
least seven. A regular row is a heavy of degree seven. One, two, three or
four regular rows have total weight at most $15/4,13/2,39/4,13$, respectively.

Write $h,W$ for the number and mass of heavy rows and $r,R$ for those of
regular rows. The light mass is at most $13-h$. Counting incidences gives

$$
W>10+h,\qquad 2W-R\le\sum_s (|s|-6)w_s\le156-6M<18.
$$

Hence $h\le7$ and $R>2h+2$. With all heavies regular the small-set bounds
give $h\ge5$. With any exception, $h\le6$ since it costs more than one
extra unit of incidence. Then $r\ge4$ by $R>2r+4$, and $r=4$ forces $h=5$
since $R\le13$. So there is exactly one exception. Its weight exceeds two
if $h=5$ and one if $h=6$. Degree nine or higher would cost at least twice
that weight on top of $W$, exceeding the budget. The possibilities are

| Regular rows | Degree-eight heavies | Necessary regular mass |
|---:|---:|---:|
| 4 | 1 | $R>12$ |
| 5 | 0 | $R>15$ |
| 5 | 1 | $R>14$ |
| 6 | 0 | $R>16$ |
| 7 | 0 | $R>17$ |

## Pricing the first four profiles

The [verifier](verify_support_prices.py) orders regular rows by decreasing
weight for the purpose of the proof. In the first four cases every prefix
of $n$ such rows has mass above $8n/3$. Five regulars in one column would
weigh at most twelve. Even a sixth regular adds at most $15/4$, so such
a column is impossible in these cases.

For a proposed prefix, bound its mass by a linear program in just those
weights. For any label set $B$ meeting every row in at least $b$ labels,
summing its loads and subtracting $bM$ gives

$$
\sum_t (|B\cap t|-b)w_t \le 12|B|-23b.
$$

All coefficients are nonnegative, so variables may be dropped. Use each
single column with $b=0$, each known heavy row with $b=3$, and each
three-element intersection of two known heavy rows with $b=1$. The last
choice uses the three-wise property. Also include the degree budget with
right hand side 18.

Discard a prefix when the upper bound is at most $8n/3$. At lengths four
and five, also test the exceptional case if the regular mass can exceed
$2n+4$. Append each compatible eight-set and price again. At lengths five
and six test the all-regular case directly. In either case the completed
heavy family must allow $W>10+h$.

Ten families pass that test. For each, include **every** possible additional
light row as a variable. It must have at least six labels, differ from the
heavies, meet each heavy at least three times and hit each heavy pair's
intersection. Unused rows get weight zero. Allow the light weights to vary
independently in $[0,1]$ subject to the same inequalities and total light
mass at most $13-h$. This relaxation even allows mutually incompatible
light rows. All ten bounds on the full mass are at most 23.

### Checking the certificates

Write the unshifted inequalities as $Ax\le b$. If the mandatory first unit
of each heavy variable already violates a row, nonnegativity proves
infeasibility. Otherwise an integer simplex routine suggests nonnegative
integer multipliers $y$ and an integer denominator $D>0$. For each variable
put $g_j=D-(y^TA)_j$. The independent check requires $g_j\le0$ on every
heavy variable and uses

$$
D\sum_j x_j\le y^Tb+\sum_{j\text{ heavy}}g_j+
                 \sum_{j\text{ light}}\max(0,g_j).
$$

Indeed $g_j x_j\le g_j$ on the heavies and $g_j x_j\le\max(0,g_j)$
on the lights. This is the Lean lemma `dual_bound`. The optimizer can work
with a few light variables at a time. The checker recomputes the bound on
the original system with **all** variables every time, using exact integers.
Optimality and the pivot sequence play no role in the proof.

## Seven heavy rows

Here $17<W<18$. There are exactly six light rows with mass $L>5$.
If any had degree above six, the other five could account for at most five
units of mass and the degree budget would exceed 18. Every pair of light
weights sums to more than one. Put $e(s,t)=|s\cap t|-3\ge0$.
Summing the six loads of a light row $s$ gives

$$
\sum_{t\ne s} e(s,t) w_t\le 72-3M-3w_s < 3(1-w_s).
$$

Summing over light rows costs less than $3(6-L)<3$. Each unordered light
pair is charged its excess times the sum of its weights. Each mixed pair
is charged its excess times the heavy weight. Thus the **integer sum of
excesses over unordered pairs involving a light is at most two**.
The lemma `seven_heavies` counts light-light pairs twice and includes
the diagonal of 18, so its equivalent strict bound is 24.

Enumerate the six lights first, then all eligible seven-sets as candidates
for the heavy rows. Form increasing subsequences of seven candidates in
order of mixed excess, breaking ties by mask. Enforce the remaining budget,
pair intersections of size at least three and all triple intersections.
A branch with too few candidates or with cheapest possible completion
already over budget cannot succeed.

Every column carries more than eleven units, since total incidence is
$6M+W>155$ and the other twelve columns carry at most 144. Its complement
also weighs more than eleven since $M>23$. For a side with $a$ lights and
$b\le3$ heavies use the upper bound $a+(0,15/4,13/2,39/4)_b$ on its mass.
Every one of the 30,024 completions fails this test on some side of a column.

## Enumeration and replay

Each row is a thirteen-bit mask. To append a row, partition columns by
membership in all previous rows. A permutation within a class fixes those
rows, so every choice can be moved to an initial segment in each class.
For regular prefixes and light families the verifier also identifies
equivalent row orders. Sort rows by their lists of pairwise intersection
sizes, permute ties and store the sorted multiset of column masks for each
ordering. Equal keys exhibit an actual bijection of columns and rows.
The tests on a prefix are symmetric. Even when a representative has a
different row order, any extension of the original set transfers by the
same bijection. Weights can be carried along it. No ordering inequality
enters a pricing problem.

The surviving regular prefix counts are $1,2,4,19,20,7$. The six-light
search gives 361 representatives. These counts serve as regression checks.
The verifier regenerates the certificates and checks each exclusion.
The finite search, including systems with up to 2,933 light variables and
the 30,024 completions, is checked in Python outside the Lean kernel.
This avoids reducing the full enumeration and the integer matrix products
by kernel evaluation. The trusted computational part is the generation of
cases and inequalities and the arithmetic check in `check_prices`.

Run from the repository root with Python 3.10 or later.

```sh
lake build TruthMines.ThirteenBlockTripleCoverings.SupportPrices
python3 -B tools/verify_lean.py --compiled TruthMines/ThirteenBlockTripleCoverings/SupportPrices.lean
cd experiments/thirteen-block-triple-coverings
python3 -E -B -O verify_support_prices.py
python3 -E -B -O -m unittest -v test_support_prices
```

The tests include malformed certificates, direct subset checks of the
symmetry reduction, independent generation of the 2,933 light candidates,
and explicit affine coverings of the three new offset-three instances.
