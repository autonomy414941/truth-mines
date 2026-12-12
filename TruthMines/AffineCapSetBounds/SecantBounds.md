# Ternary caps from secant colourings

A cap in $\mathbb F_3^d$ contains no three distinct points on a line.
Equivalently, every zero-sum triple in it is constant.
[SecantBounds.lean](SecantBounds.lean) gives larger caps in ten dimensions.
The first comparison is with `edelCapTwelve` and the others are with the
exact affine sizes in [NoncentralSubstitutionRecords.lean](NoncentralSubstitutionRecords.lean).
The theorem names are in `TruthMines.AffineCapSetBounds.SecantExtension`.

| Dimension | Earlier size | Certified size | Gain | Construction | Theorem |
|---:|---:|---:|---:|:---|:---|
| 12 | 12,928 | **13,048** | 120 | Hill colouring | `twelve` |
| 14 | 59,904 | **60,704** | 800 | Hill colouring after reflection | `fourteen` |
| 15 | 129,088 | **129,792** | 704 | Three layers | `fifteen` |
| 16 | 294,400 | **296,192** | 1,792 | Two ovoid colourings | `sixteen` |
| 17 | 664,832 | **671,552** | 6,720 | Substitution in dimension 12 | `seventeen` |
| 18 | 1,490,944 | **1,520,272** | 29,328 | Two Hill colourings | `eighteen` |
| 19 | 3,137,024 | **3,261,440** | 124,416 | Three layers | `nineteen` |
| 20 | 6,905,856 | **7,073,216** | 167,360 | Two Hill colourings after reflection | `twenty` |
| 21 | 15,051,776 | **15,698,944** | 647,168 | Substitution in dimension 16 | `twentyOne` |
| 22 | 34,068,736 | **35,840,000** | 1,771,264 | Two ovoid colourings | `twentyTwo` |

The dimension-14 comparison concerns affine size only. The earlier theorem
also proves central symmetry for its own witness. The new witnesses in
dimensions 16 and 22 are centrally symmetric and exclude zero.
[ProjectiveCaps.lean](ProjectiveCaps.lean) takes one representative of
each pair $\{x,-x\}$ and proves the homogeneous-coordinate cap condition.
It rules out opposite representatives and any dependence with three
nonzero coefficients on three distinct representatives. This gives
**148,096** points in $\mathrm{PG}(15,3)$ (`projectiveFifteen`) and
**17,920,000** in $\mathrm{PG}(21,3)$ (`projectiveTwentyOne`).

The results concern finite-dimensional lower bounds. We make no claim of
optimality, completeness, or improvement to the asymptotic cap-set capacity.

## Why a single colouring works

Take an extendable collection of caps $T=(T_0,T_1,T_2)$ with sizes
$(b,a,a)$. The forbidden patterns for zero-sum triples are permutations
of $001$, $002$ and $012$. In [ExtendableProducts.lean](ExtendableProducts.lean)
we use Hill's collection with $(d,a,b)=(6,112,12)$ and transfer the
avoidance conditions through [Holden's reflection lift](https://arxiv.org/pdf/2611.19543)
to obtain $(8,512,80)$.

[SecantExtension.lean](SecantExtension.lean) partitions the 112 points of
Hill's cap into $R,B$ of sizes 55 and 57. It supplies a disjoint 42-cap
$E$ such that if two distinct points of Hill's cap complete a line with
a point of $E$, their colours differ. Form the union

$$
(T_1\times R)\ \cup\ (T_2\times B)\ \cup\ (T_0\times E).
$$

A line meeting the extension once would have pattern $012$, and a line
meeting it twice would have pattern $001$ or $002$. Within each product
the cap property follows by projection. This gives $112a+42b$ points.
The gain in dimension 12 comes from replacing the 32 extension addresses
in Edel's construction by 42, each carrying 12 points.

The search used the linear form $f(x)=x_2+x_3+x_4$ with zero-based
coordinates. The two nonzero slices of Hill's cap received opposite
colours. In the central slice, candidate extension points came from
affine images of a 45-point slice in five coordinates. Each candidate
imposes an edge between the endpoints of every secant through it. Keeping
a subset whose graph is bipartite gives a valid colouring. Lean checks
the resulting lists directly, independently of the search.

## How to use two colourings at once

For extendable collections $T,U$ of sizes $(b,a,a)$ and $(l,k,k)$,
assign an address set $D_{ij}$ to each pair of labels. Form the nine boxes
$T_i\times U_j\times D_{ij}$. [TwoColourings.lean](TwoColourings.lean)
requires each $D_{ij}$ to be a cap. For each triple of box indices,
including repetitions, either all indices agree, one coordinate has a
forbidden pattern, or the three address sets exclude a zero sum.
A point common to two boxes would give a zero sum by taking it three
times, so the boxes are disjoint even when their addresses overlap.

The table entries below count addresses with neither, just the first,
just the second, or both labels zero. Each code in the lists is
$\sum_i x_i3^i$, and the list for labels $(i,j)$ has index $3i+j$.

| Certificate | Neither | First only | Second only | Both | Total cap size |
|:---|---:|---:|---:|---:|:---|
| [OvoidColourings.lean](OvoidColourings.lean) | 20 | 16 | 16 | 16 | $20ak+16(bk+al)+16bl$ |
| [HillColourings.lean](HillColourings.lean) | 112 | 42 | 42 | 17 | $112ak+42(bk+al)+17bl$ |

In the Hill certificate the two colourings differ on four original points.
For each address with just one zero label the other label is a binary
choice. Fixing the original two colourings turns a potential line involving
one original point and two addresses with complementary zero labels into
a forbidden pair of choices.
This allows a search by Boolean constraints. Using addresses with both
labels zero adds $16bl$ or $17bl$ points to the one-colouring construction
on the product collection.

## Products, layers and sections

The recursively admissible product of [Edel and Tyrrell](https://arxiv.org/pdf/2209.10045)
uses the words $01,20$ for the middle part and $11,22$ for the large parts.
We allow different input dimensions. The new parameters are
$(d+n,ak,bk+al)$. Placing the three parts on separate parallel layers
gives $2ak+bk+al$ points in dimension $d+n+1$.
Using blocks of dimensions 6 and 8 gives the dimension-15 row.
Three 6-dimensional blocks give dimension 19. Two 6-dimensional blocks
also give 27,776 in dimension 13, a size already reported in
[A New Method for Constructing Cap Sets](https://ieeexplore.ieee.org/abstract/document/11764092).
We omit that dimension from the improvements.

For the substitution rows a cap of size $N$ with a hyperplane section of
size $F$ yields $32N+48F$ points in five more dimensions. The section of
the dimension-12 cap where the first six coordinates sum to 1 has
$45\cdot112+6\cdot42=5,292$ points. For the dimension-16 cap take the final four
coordinates $y$ with $y_0+2y_1+2y_2+2y_3=2$. The ovoid address counts
become $(9,6,6,4)$, giving $F=129,600$. The theorems `twelve_section`
and `Ovoid.section_card` verify the counts.

## External comparisons and verification

[Bierbrauer and Edel](https://www.yvesedel.de/Papers/CapSurvey.pdf) describe
the 6,464-point projective cap underlying the 12,928-point affine benchmark.
[Karapetyan and Karapetyan](https://www.csit.am/2025/proceedings/DMCA/DMCA_2.pdf)
give 274,432, 13,991,936 and 30,294,016 in dimensions 16, 21 and 22.
Their [dimension-15 construction](https://arxiv.org/pdf/2601.16917) gives 124,928.
For these four dimensions the comparison table above uses the larger sizes
already proved in this package.

Run from the repository root in Bash.

```bash
lake build TruthMines.AffineCapSetBounds.ProjectiveCaps
python3 -B tools/verify_lean.py --compiled \
  TruthMines/AffineCapSetBounds/{SecantExtension,ExtendableProducts,TwoColourings,HillColourings,OvoidColourings,SecantBounds,ProjectiveCaps}.lean
```
