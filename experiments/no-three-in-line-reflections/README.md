# Fully symmetric no-three-in-line sets on odd grids

How many points of an $n \times n$ integer grid can we select with no three
collinear if the set must have all eight symmetries of the square?
The defect is $2n$ minus the maximum size. In the `full` column of
[Flammenkamp's minimal-defect table](https://wwwhomes.uni-bielefeld.de/~achim/no3in/table_min_defect)
(May 3, 2026), orders 35, 37 and 39 have defect six without counts. The
odd entries from 41 onward are blank. His
[table of solutions](https://wwwhomes.uni-bielefeld.de/~achim/no3in/table.html)
concerns the threshold of exactly $2n$ points.

The following computation gives the missing counts and extends the odd-order
maxima through 65. At order 47 a unique configuration attains the upper bound
$2n-2$. At order 61 the maximum stays at 112 even though the grid has grown
from order 59. Each fully symmetric set is fixed by the entire dihedral group,
so counting different subsets of the given grid also counts dihedral classes.

| Order | Maximum | Defect | Number attaining maximum |
| ---: | ---: | ---: | ---: |
| 35 | 64 | 6 | 17 |
| 37 | 68 | 6 | 5 |
| 39 | 72 | 6 | 17 |
| 41 | 76 | 6 | 3 |
| 43 | 80 | 6 | 12 |
| 45 | 84 | 6 | 3 |
| 47 | 92 | 2 | 1 |
| 49 | 92 | 6 | 4 |
| 51 | 96 | 6 | 6 |
| 53 | 100 | 6 | 1 |
| 55 | 104 | 6 | 2 |
| 57 | 108 | 6 | 1 |
| 59 | 112 | 6 | 5 |
| 61 | 112 | 10 | — |
| 63 | 116 | 10 | — |
| 65 | 120 | 10 | — |

[orbits.txt](orbits.txt) lists all 77 maximizers through order 59 in this
table and one witness for each remaining order. A dash means the number of
maximizers was left undetermined. Each line starts with the grid order,
followed by orbit representatives `a,b` in centered coordinates. For example,
`3,0` stands for the four points on the axes at distance three from the center.

## Why the enumeration suffices

Write $n=2m+1$ and center the board at zero. A set of size greater than one
cannot contain zero. Otherwise the center, a nonzero point and its negative
would be collinear. Each remaining orbit has a unique representative
$(a,b)$ with $1\le a\le m$ and $0\le b\le a$. Take all signs and both
coordinate orders. The orbit occupies the positive coordinate radii
$\{a,b\}\setminus\{0\}$ and has four points per occupied radius.

In the sector $x>0, y\ge0$, at most one point can occur in each column.
If there were two, reflecting the higher point in the horizontal axis would
supply a third. Thus distinct orbits have disjoint radii. Four quarter-turn
images of this sector partition the noncentral points. With $d$ omitted radii
among $1,\ldots,m$, the exact size is

$$4(m-d) = 2n-2-4d.$$

[FullSymmetryRadii.lean](../../TruthMines/NoThreeInLine/FullSymmetryRadii.lean)
proves this identity and the equivalence between size at least $2n-6$ and
$d\le1$. Consequently, if the search for $d\le1$ is empty, a single witness
with $d=2$ proves optimality. This is how orders 61, 63 and 65 are verified.

## Independent replay

The discovery search extended lines through pairs of points, fixing one
orbit representative by symmetry, and searched separately by defect.
Replaying hundreds of millions of branches in the Lean kernel is impractical.
The independent checker rebuilds the constraints from whole lattice lines and
enumerates both admissible defects in a single traversal. It takes only the
grid orders as input. Its upper bounds and counts depend on this exhaustive
computation. [ReflectionExtrema.lean](../../TruthMines/NoThreeInLine/ReflectionExtrema.lean)
also proves the maximum at 47 directly in Lean. Uniqueness there uses the
computation.

1. [enumerate.cpp](enumerate.cpp) walks every maximal lattice line with at
   least three grid points on the largest board $[-32,32]^2$. The primitive
   step has both components of absolute value at most 32 since two steps
   must fit. Orient it rightward or vertically upward. Start where the
   predecessor is outside and the second successor is inside. This visits
   every relevant line once. All triples on each line are considered, even
   when their points are far apart. Restricting to a smaller board is exact
   because every point of an orbit fits whenever its representative fits.
2. Keep the orbit index of each noncentral point on a line, including repeated
   indices. A triple in one orbit forbids that orbit. A triple in two orbits
   forbids selecting them together. For three distinct indices, selecting
   any two forbids the third. The candidate mask removes these conflicts and
   any orbit sharing a radius with a chosen orbit.
3. Partition the search by the decision at radius one. Either omit it or
   choose its partner from $0,\ldots,m$ (including itself). Subsequently
   take the remaining radius with fewest available orbits. Either omit it
   if the omission is still available, or choose one incident orbit and
   remove its radii. Each admissible completion follows exactly one branch
   at every step. A leaf has no remaining radii.
4. [radii.py](radii.py) expands the certificate and the independently
   enumerated solutions and tests the integer determinant of every triple.
   It checks the maximum sizes, counts and exact sets of maximizing covers,
   and verifies the absence of larger sets at the three defect-ten orders. For orders 5 and 9 an
   additional brute-force check tries every subset of noncentral orbits
   without the radius reduction. The controls also compare maxima and counts
   against Flammenkamp's table at orders 17, 19, 25 and 33.

Run the verifiers from this directory with Python 3.9+ and a C++20 compiler
(`g++` with OpenMP). Each compiles the checker in a temporary directory.

```sh
python3 -E -B -O verify_census.py
python3 -E -B -O verify_defect_ten.py
python3 -E -B -O verify_order_sixty_five.py
```
